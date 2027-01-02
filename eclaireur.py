"""Éclaireur — tableau de bord documentaire pour vidéos YouTube.

Installation (Python 3.10+ recommandé) :
    python -m pip install "streamlit>=1.40" requests yt-dlp "youtube-transcript-api>=1.2"
    python -m pip install -U selenium spacy
    python -m pip install openpyxl    # obligatoire pour le classeur Excel
    # Google Chrome doit être installé ; Selenium Manager gère ChromeDriver.
    python -m spacy download fr_core_news_sm
    python -m spacy download en_core_web_sm    # facultatif (vidéos anglaises)

Lancement :
    python -m streamlit run eclaireur_bibliotheque.py --theme.base dark --server.fileWatcherType none

Aucune clé API nécessaire. spaCy est facultatif. Pour un déploiement public,
prévoir une base de données et une authentification par utilisateur : ce script
est prévu pour une utilisation locale et sa bibliothèque est partagée.
"""
from __future__ import annotations

import html
import ipaddress
import socket
import random
import copy
import importlib.util
import threading
import tempfile
import os
import base64
import calendar
from difflib import SequenceMatcher
from functools import lru_cache
import hashlib
import unicodedata
from html.parser import HTMLParser
import json
import re
import sqlite3
import shutil
import zlib
import subprocess
import sys
import time
from collections import Counter
from bisect import bisect_right
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta
from pathlib import Path
from urllib.parse import parse_qs, quote, urlsplit, urljoin

import requests
import streamlit as st

st.set_page_config(page_title="Éclaireur · Recherche vidéo", page_icon="◈", layout="wide",
                   initial_sidebar_state="collapsed")

DB = Path(__file__).resolve().with_name("eclaireur.sqlite3")
LIBRARY_XLSX = DB.with_name("eclaireur_bibliotheque.xlsx")
@st.cache_resource(show_spinner=False)
def excel_lock():
    return threading.RLock()
LIBRARY_EXPORT_LOCK = excel_lock()

@st.cache_resource(show_spinner=False)
def github_state():
    return {"target":None,"base":None,"error":"","checked":False,"pending":None}

GH_STATE=github_state()

@st.cache_resource(show_spinner=False)
def github_sync_locks():
    return threading.RLock(),threading.Lock()

GITHUB_SYNC_LOCK,GITHUB_QUEUE_LOCK=github_sync_locks()



def git_excel_id(content):
    # Identifiant de fichier attendu par l'API Contents de GitHub.
    return hashlib.sha1(b"blob "+str(len(content)).encode()+b"\0"+content).hexdigest()


def configure_excel_backup():
    s=GH_STATE
    try:
        cfg=st.secrets.get("github",{})
    except Exception:
        cfg={}
    repo=str(cfg.get("repo","")).strip()
    branch=str(cfg.get("branch","main")).strip()
    token=str(cfg.get("token","")).strip()
    if (repo.lower(),branch)!=("mdlvgn/youtube","main") or not token:
        s.update(token="",error="Vérifiez les Secrets [github] du site (repo mdlvgn/youtube, branch main, token).")
        return
    # Une lecture de page ne doit pas attendre la fin d'un export Excel.
    if s.get("checked") and s.get("token")==token:return
    with LIBRARY_EXPORT_LOCK:
        if s.get("token")!=token:
            s.update(token=token,target=(repo,branch),checked=False)
        if not s["checked"]:
            sync_excel_backup(startup=True)



def verified_recovery_records(data):
    """Vérifier l'intégralité du ZIP, la base cachée et le dictionnaire avant restauration."""
    from io import BytesIO
    from zipfile import ZipFile
    from openpyxl import load_workbook
    with ZipFile(BytesIO(data)) as book:
        if book.testzip() is not None:raise ValueError("Une partie du fichier GitHub est corrompue.")
    rows=read_excel_records(BytesIO(data))
    if rows is None:raise ValueError("Le fichier GitHub n'est pas une bibliothèque Éclaireur.")
    wb=load_workbook(BytesIO(data),read_only=True)
    try:
        required={"Vidéos","Personnes","Mots-clés","Publications","Autres vidéos","Transcriptions","Transcription OCR","Descriptions",DICTIONARY_SHEET,STORE_SHEET}
        if not required.issubset(wb.sheetnames):raise ValueError("Des onglets Excel sont absents de la copie GitHub.")
        dictionary_rows_from_sheet(wb[DICTIONARY_SHEET])
    finally:wb.close()
    return rows


def sync_excel_backup(startup=False):
    from io import BytesIO
    # Une sauvegarde réseau ne monopolise plus le verrou du classeur local.
    with GITHUB_SYNC_LOCK:
        s=GH_STATE
        if not s.get("token"):
            return
        repo,branch=s["target"]
        url=f"https://api.github.com/repos/{repo}/contents/eclaireur_bibliotheque.xlsx"
        headers={"Authorization":"Bearer "+s["token"],"Cache-Control":"no-cache"}
        def fetch():
            r=requests.get(url,params={"ref":branch},headers={**headers,"Accept":"application/vnd.github.raw+json"},
                           timeout=(6,45),allow_redirects=False)
            if r.status_code!=200:
                raise RuntimeError(f"Lecture GitHub impossible (HTTP {r.status_code}).")
            return r.content
        s.update(checked=True,syncing=True,error="")
        try:
            original_stamp=workbook_file_stamp(LIBRARY_XLSX)
            raw=LIBRARY_XLSX.read_bytes() if LIBRARY_XLSX.exists() else None
            remote=fetch()
            sha=git_excel_id(remote)
            from zipfile import is_zipfile,BadZipFile
            if not is_zipfile(BytesIO(remote)):
                raise RuntimeError("Copie GitHub invalide : le fichier n'est pas un Excel .xlsx lisible. Aucun fichier ne sera écrasé.")
            if startup and raw is not None and not is_zipfile(BytesIO(raw)):
                # Le fichier local n'est pas un ZIP Excel. Celui de GitHub doit
                # être vérifié AVANT toute substitution ; conserver le local.
                try:valid=verified_recovery_records(remote)
                except Exception as exc:
                    raise RuntimeError("Copie GitHub inutilisable : "+type(exc).__name__+". Le fichier local est conservé.") from exc
                if not valid or (s.get("count") and len(valid)<s["count"]):
                    raise RuntimeError("Copie GitHub incomplète : restauration annulée pour protéger les vidéos.")
                if workbook_file_stamp(LIBRARY_XLSX)!=original_stamp:
                    raise RuntimeError("Conflit : le fichier local a changé. Réessayez la vérification.")
                with tempfile.NamedTemporaryFile(dir=LIBRARY_XLSX.parent,prefix="eclaireur_excel_invalide_",suffix=".bak",delete=False) as archive:
                    archive.write(raw)
                with tempfile.NamedTemporaryFile(dir=LIBRARY_XLSX.parent,prefix=".eclaireur_recovery_",suffix=".xlsx",delete=False) as tmp:
                    tmp.write(remote);tmp.flush();os.fsync(tmp.fileno());tmpname=tmp.name
                try:os.replace(tmpname,LIBRARY_XLSX)
                finally:Path(tmpname).unlink(missing_ok=True)
                s["recovered_notice"]=f"Bibliothèque restaurée depuis GitHub : {len(valid)} fiches vérifiées. Ancien fichier local conservé en secours."
                raw=remote
            if startup and raw!=remote:
                # Un redémarrage avant la fin de GitHub ne doit jamais effacer
                # des ajouts/exclusions du dictionnaire qui sont déjà dans Excel local.
                if raw:
                    from openpyxl import load_workbook
                    def dictionaries(data):
                        wb=load_workbook(BytesIO(data),read_only=True)
                        try:return dictionary_rows_from_sheet(wb[DICTIONARY_SHEET]) if DICTIONARY_SHEET in wb.sheetnames else None
                        finally:wb.close()
                    local_dictionary,remote_dictionary=dictionaries(raw),dictionaries(remote)
                    if local_dictionary is not None and remote_dictionary is not None and local_dictionary!=remote_dictionary:
                        raise RuntimeError("Conflit au démarrage : les dictionnaires Excel local et GitHub diffèrent. Copie locale conservée ; vérifiez les deux versions avant synchronisation.")
                rows=read_excel_records(BytesIO(remote))
                if rows is None or (not raw and s.get("count") and len(rows)<s["count"]):
                    raise RuntimeError("Copie GitHub incomplète : restauration annulée pour protéger les vidéos.")
                local=read_excel_records(BytesIO(raw)) if raw else []
                by_id={r["id"]:r for r in rows}
                if any(by_id.get(r["id"])!=r for r in local):
                    raise RuntimeError(f"Conflit au démarrage. GitHub contient {len(rows)} fiches, la copie locale {len(local)}. Aucun écrasement.")
                if workbook_file_stamp(LIBRARY_XLSX)!=original_stamp:
                    raise RuntimeError("Conflit : le fichier local a changé. Réessayez la vérification.")
                if raw:
                    with tempfile.NamedTemporaryFile(dir=LIBRARY_XLSX.parent,suffix=".bak",delete=False) as archive:
                        archive.write(raw)
                with tempfile.NamedTemporaryFile(dir=LIBRARY_XLSX.parent,suffix=".xlsx",delete=False) as tmp:
                    tmp.write(remote)
                os.replace(tmp.name,LIBRARY_XLSX)
                raw=remote
            if raw!=remote:
                if sha not in (s["base"],s["pending"]):
                    raise RuntimeError("Conflit avec le fichier sur GitHub. Envoi interrompu.")
                count=len(read_excel_records(BytesIO(raw)))
                s.update(base=sha,pending=git_excel_id(raw))
                payload={"message":f"Éclaireur · {count} vidéos","branch":branch,"sha":sha,
                         "content":base64.b64encode(raw).decode("ascii")}
                response=requests.put(url,headers=headers,json=payload,timeout=(6,60),allow_redirects=False)
                if response.status_code!=200:
                    raise RuntimeError(f"Écriture refusée (HTTP {response.status_code}). Vérifiez Contents → Read and write et les règles de branche.")
                remote=fetch()
                if remote!=raw:
                    raise RuntimeError("Le fichier relu sur GitHub diffère de la sauvegarde. Réessayez la vérification.")
            count=len(read_excel_records(BytesIO(remote)))
            sha=git_excel_id(remote)
            s.update(base=sha,pending=None,error="",verified=sha,count=count,
                     verified_time=datetime.utcnow().strftime("%H:%M:%S UTC"))
        except RuntimeError as err:
            s["error"]=str(err) if str(err).startswith(("Lecture GitHub","Conflit","Écriture refusée","Le fichier relu","Copie GitHub")) else "Erreur de synchronisation."
        except Exception as exc:
            s["error"]=f"Vérification impossible ({type(exc).__name__}). Ne redémarrez pas le site."
        finally:
            s["syncing"]=False


def schedule_excel_backup():
    """Un seul envoi à la fois, fusion des demandes rapprochées ; pas d'attente réseau UI."""
    if not GH_STATE.get("token"):return
    with GITHUB_QUEUE_LOCK:
        GH_STATE["backup_requested"]=True
        if GH_STATE.get("backup_running"):return
        GH_STATE["backup_running"]=True
    def run():
        while True:
            # Regrouper les écritures rapprochées pour éviter les mises à jour
            # GitHub à chaque mot, sans ralentir la confirmation Excel locale.
            time.sleep(3)
            with GITHUB_QUEUE_LOCK:
                GH_STATE["backup_requested"]=False
            try:
                local=git_excel_id(LIBRARY_XLSX.read_bytes())
                if GH_STATE.get("verified")!=local or GH_STATE.get("error"):
                    sync_excel_backup()
            except Exception as exc:
                GH_STATE["error"]=f"Synchronisation impossible ({type(exc).__name__})."
            with GITHUB_QUEUE_LOCK:
                if GH_STATE.get("backup_requested") and not GH_STATE.get("error"):continue
                GH_STATE["backup_running"]=False
                return
    threading.Thread(target=run,name="eclaireur-github-backup",daemon=True).start()


@st.fragment(run_every=5.0)
def github_indicator(show_brand=False):
    if show_brand:
        slot=st.empty()
        logo='<span class="brand-icon">◈</span> Éclaireur'
        slot.markdown(f'<div class="brand">{logo}</div>', unsafe_allow_html=True)
    s=GH_STATE
    if not LIBRARY_EXPORT_LOCK.acquire(blocking=False):
        st.caption("Enregistrement en cours…")
        return
    try:
        try:
            local=git_excel_id(LIBRARY_XLSX.read_bytes())
        except OSError:
            local=None
        if s.get("error"):
            st.warning("GitHub non confirmé · "+s["error"])
        elif s.get("syncing") or s.get("backup_running"):
            st.caption("Excel local enregistré · GitHub en arrière-plan (ne redémarrez pas encore)…")
        elif local and s.get("verified")==local:
            info=f"🟢 GitHub · {s['count']} vidéos vérifiées sur main · {s['verified_time']} · {local[:8]}"
            if show_brand:
                slot.markdown(f'<div class="brand">{logo}<span class="gh-note">{safe(info)}</span></div>', unsafe_allow_html=True)
            else:
                st.caption(info)
        else:
            st.warning("Copie locale non confirmée sur GitHub. Ne redémarrez pas.")
        if s.get("token") and not (s.get("syncing") or s.get("backup_running")) and (s.get("error") or not local or local!=s.get("verified")):
            if st.button("Réessayer la synchronisation GitHub"):
                if s["base"] is None:sync_excel_backup(startup=True)
                else:schedule_excel_backup()
                st.rerun()
    finally:
        LIBRARY_EXPORT_LOCK.release()


ID_PATTERN = re.compile(r"[A-Za-z0-9_-]{11}")
YOUTUBE_HOSTS = {"youtube.com", "www.youtube.com", "m.youtube.com",
                 "music.youtube.com", "youtu.be", "www.youtu.be",
                 "youtube-nocookie.com", "www.youtube-nocookie.com"}

CSS = """
<style>
:root {color-scheme:dark; --ink:#e7edf5; --muted:#a2afc3; --surface:#151c28; --edge:#2b384a; --accent:#9daaff;}
.stApp, [data-testid="stAppViewContainer"] {background:#0d121b!important;color:var(--ink)!important;}
[data-testid="stHeader"] {background:#0d121b!important;}
[data-testid="stToolbar"] {visibility:hidden;}
[data-testid="stSidebar"] {background:#111824!important;}
.block-container {max-width:none!important;width:100%!important;padding:0.65rem 1rem 0.55rem!important;}
 .st-key-result_bridge{height:0!important;min-height:0!important;overflow:hidden!important;margin:0!important;padding:0!important;}
/* Le composant principal utilise toute la hauteur disponible ; le CSS reste
   opérationnel si le navigateur n'autorise pas le redimensionnement fin. */
.st-key-dashboard_full [data-testid="stElementContainer"]:has(iframe[data-testid="stIFrame"]) {
  height:var(--dashboard-height, max(440px,calc(100dvh - 170px)))!important;
}
.st-key-dashboard_full iframe[data-testid="stIFrame"] {
  width:100%!important;height:var(--dashboard-height,max(440px,calc(100dvh - 170px)))!important;
}
@media(max-width:700px){.block-container{padding:.5rem .65rem!important;}}
[data-testid="stMainBlockContainer"] {padding-top:0.65rem!important;}
[data-testid="stVerticalBlock"] {gap:0.4rem;}
[data-testid="stHorizontalBlock"] {gap:0.65rem;}
[data-testid="stHeader"] {display:none!important;}
h1,h2,h3,h4,p,label,[data-testid="stMarkdownContainer"] {color:var(--ink);}
h1,h2,h3 {letter-spacing:-.035em;}
h1 {font-size:clamp(2rem,4vw,3rem)!important;margin:0;}
[data-testid="stCaptionContainer"],[data-testid="stCaptionContainer"] p,small {color:var(--muted)!important;}
a {color:#b4bdff!important;}
[data-testid="stVerticalBlockBorderWrapper"],[data-testid="stExpander"] {
  border:1px solid var(--edge)!important;border-radius:16px!important;background:var(--surface)!important;
}
[data-testid="stTextInput"] input,[data-testid="stTextArea"] textarea,
[data-testid="stDateInput"] input,[data-testid="stNumberInput"] input {
  background:#101723!important;color:var(--ink)!important;
}
[data-baseweb="input"],[data-baseweb="textarea"],[data-baseweb="select"] > div,
[data-testid="stForm"] {background:#101723!important;border-color:var(--edge)!important;border-radius:12px!important;}
[data-baseweb="select"] * {color:var(--ink);}
[data-baseweb="popover"],[data-baseweb="menu"],[data-baseweb="calendar"] {background:#192233!important;color:var(--ink)!important;}
[data-testid="stForm"] {padding:0.45rem 0.6rem;}
.stButton button,.stDownloadButton button,.stLinkButton a,[data-testid="stFormSubmitButton"] button {
  background:#202b3d!important;color:var(--ink)!important;border:1px solid #35445a!important;
  border-radius:10px!important;font-weight:600;min-height:34px;
}
.stButton button:hover,.stDownloadButton button:hover,.stLinkButton a:hover {border-color:var(--accent)!important;}
button[kind="primary"],button[data-testid="stBaseButton-primary"],
[data-testid="stFormSubmitButton"] button {background:#9daaff!important;color:#111726!important;border:0!important;}
button[kind="primary"] *,[data-testid="stFormSubmitButton"] button * {color:#111726!important;}
[data-testid="stExpander"] summary {color:var(--ink)!important;}
hr {border-color:var(--edge)!important;}
.st-key-library_dice button{min-width:32px!important;padding:0!important;height:40px}
.st-key-library_dice button p{font-size:1.35rem!important}
.brand{display:flex;align-items:center;gap:12px;font-size:1.28rem;font-weight:750;letter-spacing:-.04em}
.gh-note{margin-left:18px;font-size:.84rem;letter-spacing:normal;font-weight:400;color:#a2afc3;line-height:1.35}
@media(max-width:950px){.brand{flex-wrap:wrap;row-gap:2px}.gh-note{margin-left:0;font-size:.75rem}}
.brand-icon{display:inline-grid;place-items:center;width:32px;height:32px;color:#0d121b;
  background:#a6b0ff;border-radius:12px;font-size:1.5rem;}
.hero {padding:1rem 0 0.1rem;}
.hero p{color:var(--muted);max-width:620px;font-size:1.04rem;line-height:1.65;}
.section{display:flex;align-items:center;gap:11px;margin-top:1.2rem;margin-bottom:.3rem;}
.section i{color:var(--accent);font-style:normal;font-size:1.2rem;}
.section b{font-size:1.2rem;letter-spacing:-.025em;}
.count{padding:2px 9px;border-radius:20px;background:#242d44;color:#c3cbff;font-size:.8rem;}
.paper-title{font-size:1.02rem;line-height:1.5;font-weight:650;color:var(--ink);margin:0 0 6px;}
.library-dates{display:grid;grid-template-columns:fit-content(52%) minmax(0,1fr);gap:4px 14px;margin:7px 0 9px;line-height:1.4;align-items:baseline}
.library-dates span{font-size:.84rem;color:var(--muted);font-weight:400}
.library-dates .value{color:#dce1ff;font-variant-numeric:tabular-nums}
.library-dates strong.value{font-size:.92rem;font-weight:700}
.watch-line[data-watch-id]{display:block;clear:both;line-height:1.55;min-height:1.55em;margin:4px 0;color:#bac6ff;font-size:.86rem}
.watch-line[data-watch-id]::before{content:attr(data-status)}
.watch-line[data-bar="yes"]::after{content:"";display:block;width:100%;max-width:320px;height:6px;border-radius:4px;margin:4px 0;background:linear-gradient(to right,#9daaff var(--watched),#35445a var(--watched))}
.paper-meta{font-size:.87rem;color:var(--muted);line-height:1.5;}
.video-title{font-size:clamp(1rem,1.65vw,1.35rem);line-height:1.2;font-weight:730;color:var(--ink);margin:0;}
.compact-meta{font-size:.77rem;line-height:1.4;color:var(--muted);margin-top:3px;}
[data-testid="stPopover"] button {min-height:34px;}
</style>
"""
st.markdown(CSS, unsafe_allow_html=True)


def safe(value) -> str:
    return html.escape(str(value or ""), quote=True)


def video_id(value: str) -> str:
    value = value.strip().replace(r"\&", "&")
    if ID_PATTERN.fullmatch(value):
        return value
    url = urlsplit(value if "://" in value else "https://" + value)
    if url.scheme not in ("http", "https") or url.hostname not in YOUTUBE_HOSTS:
        raise ValueError("Collez un lien YouTube valide.")
    parts = url.path.strip("/").split("/")
    if url.hostname in ("youtu.be", "www.youtu.be"):
        candidate = parts[0]
    elif url.path.rstrip("/") == "/watch":
        candidate = parse_qs(url.query).get("v", [""])[0]
    elif len(parts) >= 2 and parts[0] in ("shorts", "embed", "live", "v"):
        candidate = parts[1]
    else:
        candidate = ""
    if not ID_PATTERN.fullmatch(candidate):
        raise ValueError("Ce lien ne contient pas d'identifiant vidéo valide.")
    return candidate


def watch_url(vid: str) -> str:
    return f"https://www.youtube.com/watch?v={vid}"


def new_record(vid: str) -> dict:
    return dict(id=vid, title=f"Vidéo YouTube · {vid}", channel="", date="",
                description="", transcript="", language="", people=[], terms="",
                source="", transcript_note="", recent=[], older=[], searched=False,
                saved_at="", analysis_finished_at="")


STOPWORDS = set("""avec dans pour sans chez sous entre contre voici comment pourquoi
quand quel quelle quelles quels cette ceci cela leur leurs plus moins tout toute toutes
tous nous vous ils elles une des les sur par qui que quoi sont est aux ses ces
vidéo video youtube documentaire reportage enquête enquêtes officiel officielle arte
episode épisode extrait replay interview bande annonce full film the and for with
from that this what how why into about are was were official channel video""".split())


def keywords(title: str) -> str:
    # On privilégie la partie avant le séparateur de chaîne / collection.
    title = re.split(r"\s+[|｜]\s+", title)[0]
    words = re.findall(r"[^\W\d_]+(?:[-’'][^\W\d_]+)*", title.lower(), re.UNICODE)
    return " ".join(dict.fromkeys(w for w in words if len(w) >= 3 and w not in STOPWORDS))[:200]


PRODUCTION_MONTHS = {normalized_name:idx for idx,normalized_name in enumerate(
    ("janvier","fevrier","mars","avril","mai","juin","juillet","aout","septembre","octobre","novembre","decembre"),1)}
PRODUCTION_DATE_TOKEN = r"(?:\d{4}-\d{2}-\d{2}|\d{1,2}[/.\-]\d{1,2}[/.\-]\d{4}|\d{1,2}\s+(?:janvier|f[ée]vrier|mars|avril|mai|juin|juillet|ao[uû]t|septembre|octobre|novembre|d[ée]cembre)\s+\d{4}|(?:janvier|f[ée]vrier|mars|avril|mai|juin|juillet|ao[uû]t|septembre|octobre|novembre|d[ée]cembre)\s+\d{4}|\d{4})"


def parse_production_date(value):
    value=" ".join(value.strip().split())
    if re.fullmatch(r"\d{4}",value):
        return value if 1900<=int(value)<=date.today().year+1 else ""
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}",value):
        d=iso_date(value)
        return d.isoformat() if d and 1900<=d.year<=date.today().year+1 else ""
    m=re.fullmatch(r"(\d{1,2})[/.\-](\d{1,2})[/.\-](\d{4})",value)
    if m:
        try: return date(int(m[3]),int(m[2]),int(m[1])).isoformat() if 1900<=int(m[3])<=date.today().year+1 else ""
        except ValueError: return ""
    m=re.fullmatch(r"(?:(\d{1,2})\s+)?([a-z]+)\s+(\d{4})",normalized(value))
    if m and m[2] in PRODUCTION_MONTHS and 1900<=int(m[3])<=date.today().year+1:
        year,month=int(m[3]),PRODUCTION_MONTHS[m[2]]
        try: return date(year,month,int(m[1])).isoformat() if m[1] else f"{year:04d}-{month:02d}"
        except ValueError: return ""
    return ""


def production_date_from_description(description):
    """Repère les crédits d'origine, non les dates évoquées dans le récit."""
    candidates=[]
    # Une date de disponibilité ou de rediffusion ne décrit pas la réalisation.
    exclusion=re.compile(r"rediffusion|disponible|jusqu[’']?au|replay|expire|availability|available|until|date de mise en ligne|upload",re.I)
    label=re.compile(r"(?:date\s+de\s+production|ann[ée]e\s+de\s+production|produit(?:e)?\s+en|r[ée]alis[ée](?:e)?\s+en|tourn[ée](?:e)?\s+en|premi[èe]re\s+diffusion|diffus[ée](?:e)?\s+pour\s+la\s+premi[èe]re\s+fois|date\s+de\s+sortie|sorti(?:e)?\s+le|production(?:\s+originale)?|release date|produced in|first aired|original air date)\s*[:–—,]?\s*(?:le\s+|en\s+)?("+PRODUCTION_DATE_TOKEN+r")",re.I)
    credit=re.compile(r"\(([^()\n]{2,130})\)")
    country=re.compile(r"(?:France|Suisse|Belgique|Allemagne|Canada|Royaume-Uni|États-Unis|Etats-Unis|USA|UK|Espagne|Italie|Australie|Japon|Germany|United Kingdom|United States|Spain|Italy|Portugal|Brésil|Brazil|Mexique|Mexico|Argentine|Pays-Bas|Netherlands|Autriche|Austria|Pologne|Norvège|Suède|Danemark|Finlande|Grèce|Irlande|Inde|India|Chine|China|Russie|Russia|Afrique du Sud|South Africa|International|Europe)",re.I)
    duration=re.compile(r"\d{1,3}\s*(?:mn|min(?:utes?)?|h(?:eures?)?)\b",re.I)
    rows=description.splitlines()
    for i,line in enumerate(rows):
        if not line.strip() or exclusion.search(line): continue
        for match in label.finditer(line):
            d=parse_production_date(match[1])
            if d: candidates.append((0,d))
        # Formats de générique : « Série documentaire (France, 2018, 27mn) »,
        # « Documentary (UK, 2017) », ou crédits seuls sur la ligne suivante.
        prev=rows[i-1] if i>0 else ""
        genre=bool(re.search(r"documentaire|documentary|film|reportage|s[ée]rie|[ée]mission|production",line+" "+prev,re.I))
        for m in credit.finditer(line):
            content=m[1]
            if not (country.search(content) and (duration.search(content) or genre)): continue
            fields=[x.strip() for x in re.split(r"[,;]",content)]
            for field in fields:
                if re.fullmatch(PRODUCTION_DATE_TOKEN,field,re.I):
                    d=parse_production_date(field)
                    if d: candidates.append((1,d))
        if genre and country.search(line) and duration.search(line):
            m=re.search(r"(?:,|/|–|—)\s*("+PRODUCTION_DATE_TOKEN+r")\s*(?:,|/|–|—)",line,re.I)
            if m:
                d=parse_production_date(m[1])
                if d: candidates.append((1,d))
    if not candidates: return ""
    # Priorité aux libellés explicites, puis date la plus ancienne si plusieurs crédits.
    return min(candidates,key=lambda x:(x[0],x[1]))[1]


def resolve_video_date(record):
    """Conserve la plus ancienne entre production attestée et mise en ligne."""
    if record.get("date_source")=="manual":
        return False
    old=record.get("date","")
    upload=record.get("upload_date","")
    # Compatibilité avec les analyses sauvegardées avant la séparation des dates.
    if not upload and not record.get("date_source") and len(old)==10 and date_bounds(old):
        upload=old
        record["upload_date"]=old
    production=production_date_from_description(record.get("description",""))
    record["production_date"]=production
    prod_bounds=date_bounds(production)
    upload_bounds=date_bounds(upload)
    chosen=upload or old
    source="upload" if upload else record.get("date_source","")
    if prod_bounds and prod_bounds[0]<=date.today() and (not upload_bounds or prod_bounds[0]<=upload_bounds[0]):
        chosen=production;source="production"
    if chosen:
        record["date"]=chosen
        record["date_source"]=source
    return chosen!=old


def metadata(vid: str) -> tuple[dict, list[str]]:
    result = new_record(vid)
    url = watch_url(vid)
    notes = []
    try:
        # oEmbed : titre et chaîne, sans clé.
        response = requests.get("https://www.youtube.com/oembed",
                                params={"url": url, "format": "json"}, timeout=10)
        response.raise_for_status()
        info = response.json()
        result.update(title=info.get("title") or result["title"],
                      channel=info.get("author_name") or "", source="YouTube oEmbed")
    except Exception:
        notes.append("Métadonnées oEmbed indisponibles.")
    try:
        from yt_dlp import YoutubeDL
        opts = {"quiet": True, "no_warnings": True, "skip_download": True,
                "noplaylist": True, "socket_timeout": 10, "retries": 0,
                "extractor_retries": 0, "ignore_no_formats_error": True}
        with YoutubeDL(opts) as ydl:
            info = ydl.extract_info(url, download=False) or {}
        result.update(title=info.get("title") or result["title"],
                      channel=info.get("channel") or info.get("uploader") or result["channel"],
                      description=(info.get("description") or "")[:40000],
                      language=info.get("language") or "",
                      duration=info.get("duration") or 0,
                      source="YouTube · yt-dlp")
        raw = info.get("upload_date") or info.get("release_date")
        if raw:
            try:
                result["upload_date"] = datetime.strptime(raw, "%Y%m%d").date().isoformat()
                result["date"] = result["upload_date"]
                result["date_source"] = "upload"
            except ValueError:
                pass
    except Exception:
        notes.append("Description et date automatiques non disponibles : vous pouvez les compléter.")
    result["terms"] = keywords(result["title"]) if result["source"] else ""
    resolve_video_date(result)
    return result, notes


def clock(seconds: float) -> str:
    n = max(0, int(seconds))
    h, rest = divmod(n, 3600)
    m, sec = divmod(rest, 60)
    return f"{h}:{m:02d}:{sec:02d}" if h else f"{m}:{sec:02d}"


def api_subtitles(vid: str) -> tuple[str, str, str]:
    try:
        from youtube_transcript_api import YouTubeTranscriptApi
        # Ajoute un délai maximal aux appels HTTP de la bibliothèque.
        class TimedSession(requests.Session):
            def request(self, *args, **kwargs):
                kwargs.setdefault("timeout", 12)
                return super().request(*args, **kwargs)
        with TimedSession() as session:
            api = YouTubeTranscriptApi(http_client=session)
            tracks = api.list(vid)
            try:
                track = tracks.find_transcript(["fr", "fr-FR", "fr-CA", "en", "en-US", "en-GB"])
            except Exception:
                track = next(iter(tracks))
            fetched = track.fetch()
            content = "\n".join(f"[{clock(s.start)}] {s.text.strip()}" for s in fetched if s.text.strip())
            return content, track.language_code, "Sous-titres YouTube · API"
    except Exception as exc:
        return "", "", ("Sous-titres indisponibles ou accès refusé par YouTube "
                         f"({type(exc).__name__}).")


# Lecteur du panneau public de transcription YouTube. Aucun téléchargement vidéo,
# aucun cookie de votre navigateur habituel, aucune résolution automatique de CAPTCHA.
SEGMENT_SELECTOR = ("ytd-transcript-segment-renderer, "
                    "transcript-segment-view-model, "
                    "yt-transcript-segment-view-model")
SEGMENT_JS = r"""(selector) => {
  const clean = s => (s || '').replace(/\s+/g,' ').trim();
  return [...document.querySelectorAll(selector)].map(e => {
    const stamp = e.querySelector('.ytwTranscriptSegmentViewModelTimestamp, .segment-timestamp, #segment-timestamp, .transcript-segment-view-model__timestamp, [class*="timestamp"]');
    const text = e.querySelector('.segment-text, #segment-text, .transcript-segment-view-model__text, [class*="segment-text"], [class*="segmentText"], .ytwTranscriptSegmentViewModelText') || e.querySelector('span.ytAttributedStringHost[role="text"], span[role="text"]');
    let t = clean(stamp?.innerText || stamp?.textContent);
    let v = clean(text?.innerText || text?.textContent);
    /* Certaines variantes de YouTube mettent l'heure et le texte dans un bouton. */
    if (!v || !t) {
      const match = clean(e.innerText || e.textContent).match(/^(\d{1,3}:\d{2}(?::\d{2})?)\s+(.+)$/);
      if (match) { t = t || match[1]; v = v || match[2]; }
    }
    return {t, v};
  }).filter(x => x.v && /^\d{1,3}:\d{2}(?::\d{2})?$/.test(x.t));
}"""
METADATA_JS = r"""() => {
  const p = window.ytInitialPlayerResponse || {};
  const v = p.videoDetails || {};
  const m = p.microformat?.playerMicroformatRenderer || {};
  const meta = name => document.querySelector('meta[itemprop="'+name+'"]')?.content || '';
  const d = document.querySelector('#description-inline-expander #expanded #attributed-snippet-text, #description-inline-expander #expanded, ytd-text-inline-expander #expanded');
  return {
    title: v.title || meta('name') || '',
    channel: v.author || '',
    description: v.shortDescription || d?.innerText || '',
    date: m.publishDate || m.uploadDate || meta('datePublished') || meta('uploadDate') || '',
    duration: Number(v.lengthSeconds || document.querySelector("video")?.duration || 0) || 0,
    language: v.defaultAudioLanguage || ''
  };
}"""


def click_visible(driver, selector: str, label=None):
    """Clique sur le premier bouton visible correspondant au libellé demandé."""
    from selenium.webdriver.common.by import By
    from selenium.common.exceptions import WebDriverException
    if label:
        # Filtre dans le DOM en un seul appel au pilote : évite des centaines
        # d'allers-retours WebDriver sur une page contenant de nombreux boutons.
        elements = driver.execute_script(r"""
          const rx = new RegExp(arguments[1], 'i');
          return [...document.querySelectorAll(arguments[0])].filter(e =>
            [e.innerText, e.getAttribute('aria-label'), e.title].some(x => x && rx.test(x.trim())) &&
            e.getClientRects().length > 0).slice(0, 12);
        """, selector, label.pattern)
    else:
        elements = driver.find_elements(By.CSS_SELECTOR, selector)
    for element in elements[:12]:
        try:
            if not element.is_displayed() or not element.is_enabled():
                continue
            element.click()
            return True
        except WebDriverException:
            continue
    return False


def browser_eval(driver, function: str, *args):
    """Exécute une fonction JS locale dans la page Selenium, et renvoie son résultat."""
    arguments = ",".join(f"arguments[{i}]" for i in range(len(args)))
    return driver.execute_script(f"return ({function})({arguments});", *args)


def timestamp_seconds(value):
    try:
        parts = [int(x) for x in value.split(":")]
        return sum(n * 60 ** i for i, n in enumerate(reversed(parts)))
    except (ValueError, AttributeError):
        return 0


# Les libellés accessibles de YouTube peuvent être inclus dans innerText.
# Ne retire une durée en toutes lettres que si elle correspond au repère.
SPOKEN_TIMESTAMP_PREFIX=re.compile(
    r"^\s*(?:(?P<h>\d+)\s+(?:heures?|hours?)(?:\s*(?:,\s*|(?:et|and)\s+))?\s*)?"
    r"(?:(?P<m>\d+)\s+minutes?(?:\s*(?:,\s*|(?:et|and)\s+))?\s*)?"
    r"(?:(?P<s>\d+)\s+(?:secondes?|seconds?))?(?=\s|$)",re.I)


def clean_accessibility_prefix(text, seconds):
    text=str(text or "").strip()
    match=SPOKEN_TIMESTAMP_PREFIX.match(text)
    if not match or not any(match.group(k) is not None for k in ("h","m","s")):return text
    value=sum(int(match.group(k) or 0)*factor for k,factor in (("h",3600),("m",60),("s",1)))
    if value==seconds:
        return text[match.end():].lstrip()
    return text


def clean_transcript_text(value):
    lines=[]
    for line in str(value or "").splitlines():
        match=re.match(r"^(\s*\[?(\d{1,3}:\d{2}(?::\d{2})?)\]?)[ \t]+(.*)$",line)
        if match:
            cleaned=clean_accessibility_prefix(match[3],timestamp_seconds(match[2]))
            if cleaned:lines.append(match[1]+" "+cleaned)
        else:lines.append(line)
    return "\n".join(lines)


def format_transcript(rows: list[dict]) -> str:
    seen = set()
    unique = []
    for row in rows:
        t, v = row.get("t", "").strip(), row.get("v", "").strip()
        if t:v=clean_accessibility_prefix(v,timestamp_seconds(t))
        if t and v and (t, v) not in seen:
            unique.append((t, v))
            seen.add((t, v))
    unique.sort(key=lambda pair: timestamp_seconds(pair[0]))
    return "\n".join(f"[{t}] {v}" for t, v in unique)


class TranscriptHTMLParser(HTMLParser):
    """Lit les segments publics du HTML copié, sans exécuter son contenu."""
    segment_tags = {"transcript-segment-view-model", "yt-transcript-segment-view-model",
                    "ytd-transcript-segment-renderer"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows = []
        self.segment = None
        self.row = {}
        self.field = None
        self.capture_tag = None
        self.capture_depth = 0

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        classes = set((attrs.get("class") or "").split())
        if tag in self.segment_tags:
            self.segment = tag
            self.row = {"t": "", "v": ""}
            self.field = None
            self.capture_depth = 0
            return
        if not self.segment:
            return
        if self.field:
            if tag == self.capture_tag:
                self.capture_depth += 1
            if tag == "br":
                self.row[self.field] += " "
            return
        if classes & {"ytwTranscriptSegmentViewModelTimestamp", "segment-timestamp",
                      "transcript-segment-view-model__timestamp"} or attrs.get("id") == "segment-timestamp":
            self.field = "t"
        elif ((tag == "span" and attrs.get("role") == "text") or
              classes & {"segment-text", "transcript-segment-view-model__text"} or attrs.get("id") == "segment-text"):
            self.field = "v"
        if self.field:
            self.capture_tag = tag
            self.capture_depth = 1

    def handle_data(self, data):
        if self.segment and self.field:
            self.row[self.field] += data

    def handle_endtag(self, tag):
        if tag == self.segment:
            t = " ".join(self.row["t"].split())
            v = " ".join(self.row["v"].split())
            if re.fullmatch(r"\d{1,3}:\d{2}(?::\d{2})?", t) and v:
                self.rows.append({"t": t, "v": v})
            self.segment = None
            self.field = None
            return
        if self.field and tag == self.capture_tag:
            self.capture_depth -= 1
            if self.capture_depth <= 0:
                self.field = None


def parse_transcript_html(raw: str) -> str:
    parser = TranscriptHTMLParser()
    parser.feed(raw)
    parser.close()
    return format_transcript(parser.rows)


PANEL_HTML_JS = r"""() => {
  const panel = [...document.querySelectorAll(
    'yt-section-list-renderer[data-target-id="PAmodern_transcript_view"],'+
    'yt-section-list-renderer[panel-target-id="PAmodern_transcript_view"],'+
    'ytd-transcript-segment-list-renderer'
  )].find(el=>el.querySelector('transcript-segment-view-model,yt-transcript-segment-view-model,ytd-transcript-segment-renderer'));
  return panel ? panel.outerHTML : '';
}"""


def panel_rows(driver):
    # La nouvelle interface place les horaires accessibles à côté des phrases.
    markup=browser_eval(driver,PANEL_HTML_JS)
    if markup:
        parser=TranscriptHTMLParser()
        parser.feed(markup)
        parser.close()
        if parser.rows:
            return parser.rows
    return browser_eval(driver,SEGMENT_JS,SEGMENT_SELECTOR)


def collect_segments(driver):
    """Parcourir les lignes avec recouvrement et vérifier la fin du panneau."""
    scroll=r"""(selector,action)=>{
      let e=document.querySelector(selector);
      while(e && e!==document.body){
        if(e.clientHeight>30 && ['auto','scroll'].includes(getComputedStyle(e).overflowY)
           && e.scrollHeight>e.clientHeight+1)break;
        e=e.parentElement;
      }
      if(!e||e===document.body)return [0,0,false];
      if(action==='top')e.scrollTop=0;
      if(action==='next')e.scrollTop+=Math.max(1,Math.floor(e.clientHeight*.65));
      const busy=!!e.querySelector('[aria-busy="true"],tp-yt-paper-spinner[active]');
      return [e.scrollTop,Math.max(0,e.scrollHeight-e.clientHeight),busy];
    }"""
    browser_eval(driver,scroll,SEGMENT_SELECTOR,"top")
    rows={}
    previous=set()
    stable=0
    end=None
    deadline=time.monotonic()+80
    while time.monotonic()<deadline:
        time.sleep(.25)
        pos,maximum,busy=browser_eval(driver,scroll,SEGMENT_SELECTOR,"read")
        batch=panel_rows(driver)
        if busy or not batch:
            stable=0
            continue
        keys={(x["t"],x["v"]) for x in batch}
        if not previous and pos>2:
            return []
        if previous and not keys.intersection(previous):
            return []
        previous=keys
        for x in batch:
            rows[(x["t"],x["v"])]=x
        if pos<maximum-0.5:
            stable=0
            end=None
            browser_eval(driver,scroll,SEGMENT_SELECTOR,"next")
            continue
        state=(maximum,len(rows),batch[-1]["t"],batch[-1]["v"])
        stable=stable+1 if state==end else 0
        end=state
        if stable>=6:
            return list(rows.values())
    return []


def caption_coverage(text,duration):
    """Écarter les pistes manifestement tronquées. Les génériques peuvent être muets."""
    stamps=[timestamp_seconds(t) for t in re.findall(r"(?m)^\[(\d{1,3}:\d\d(?::\d\d)?)\]",text or "")]
    if not stamps or any(b<a for a,b in zip(stamps,stamps[1:])):
        return False
    duration=duration_seconds(duration)
    if duration>=300:
        margin=min(180,max(45,duration*.08))
        if stamps[0]>margin or stamps[-1]<duration-margin:
            return False
        if any(b-a>max(120,margin) for a,b in zip(stamps,stamps[1:])):
            return False
    return True


def browser_worker(vid: str) -> dict:
    from selenium import webdriver
    from selenium.webdriver.chrome.options import Options
    from selenium.webdriver.common.by import By
    from selenium.common.exceptions import TimeoutException

    if not ID_PATTERN.fullmatch(vid):
        raise ValueError("Identifiant vidéo non valide")
    options = Options()
    options.add_argument("--headless=new")
    options.add_argument("--window-size=1440,1000")
    options.add_argument("--lang=fr-FR")
    options.add_argument("--mute-audio")
    options.add_experimental_option("prefs", {"intl.accept_languages": "fr-FR,fr,en"})
    options.page_load_strategy = "eager"

    # Chrome en arrière-plan, profil temporaire distinct du navigateur personnel.
    # Selenium Manager réalise la résolution automatique de ChromeDriver.
    driver = webdriver.Chrome(options=options)
    try:
        driver.set_page_load_timeout(30)
        driver.set_script_timeout(15)
        try:
            driver.get(watch_url(vid) + "&hl=fr")
        except TimeoutException:
            pass  # Le DOM peut déjà être accessible quand des ressources tardent.

        consent = re.compile(r"^(Tout refuser|Reject all|Refuser tout)$", re.I)
        transcript_button = re.compile(r"Afficher la transcription|Show transcript|Voir la transcription", re.I)
        expand_button = re.compile(r"^(Plus|More|…plus|…more|Show more|Afficher plus|Afficher la description complète)$", re.I)
        buttons = "button, [role='button'], tp-yt-paper-button"
        deadline = time.monotonic() + 50
        last_expand = -100.
        last_click = -100.
        while time.monotonic() < deadline:
            if panel_rows(driver):
                break
            # Refus des cookies facultatifs ; aucune tentative de contourner un contrôle d'accès.
            if click_visible(driver, buttons, consent):
                time.sleep(0.8)
                continue
            now = time.monotonic()
            if now - last_click >= 6:
                if click_visible(driver, "ytd-video-description-transcript-section-renderer button") or click_visible(driver, buttons, transcript_button):
                    last_click = now
                    time.sleep(0.8)
                    continue
            if now - last_expand >= 5 and not driver.find_elements(By.CSS_SELECTOR, "transcript-segment-view-model"):
                # Ne clique pas sur « moins » et évite de replier la description.
                if click_visible(driver, "ytd-watch-metadata #expand, #description-inline-expander #expand, tp-yt-paper-button#expand") or click_visible(driver, buttons, expand_button):
                    last_expand = now
            time.sleep(0.5)

        data = browser_eval(driver, METADATA_JS)
        if not panel_rows(driver):
            data["transcript"] = ""
            data["note"] = "Selenium : aucun segment accessible dans YouTube. La vidéo, les sous-titres ou un contrôle d’accès peuvent empêcher la lecture."
            return data
        # Stoppe le défilement synchronisé avec la lecture.
        browser_eval(driver, "() => document.querySelector('video')?.pause()")
        browser_eval(driver, r"""selector => {
          let e=document.querySelector(selector);
          while(e && e!==document.body) {
            if(e.scrollHeight>e.clientHeight+10 && e.clientHeight>30 &&
               ['auto','scroll'].includes(getComputedStyle(e).overflowY)) {e.scrollTop=0; break;}
            e=e.parentElement;
          }
        }""", SEGMENT_SELECTOR)
        time.sleep(0.35)
        rows = collect_segments(driver)
        data["transcript"] = format_transcript(rows)
        data["note"] = f"Selenium · Chrome en arrière-plan · {len(data['transcript'].splitlines())} segments horodatés récupérés."
        data["language"] = ""
        return data
    finally:
        driver.quit()


def browser_subtitles(vid: str) -> dict:
    # Processus isolé pour borner la récupération Selenium sans bloquer indéfiniment.
    try:
        import importlib.util
        if importlib.util.find_spec("selenium") is None:
            return {"note": "Selenium n’est pas installé dans le Python de Streamlit. Exécutez : python -m pip install -U selenium, puis relancez avec python -m streamlit."}
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)  # pas de console supplémentaire sous Windows
        completed = subprocess.run([sys.executable, str(Path(__file__).resolve()), "--youtube-browser", vid],
                                   capture_output=True, encoding="utf-8", errors="replace", timeout=185,
                                   creationflags=flags)
        if completed.returncode != 0:
            return {"note": "Le processus Selenium a échoué. Vérifiez Chrome et l’installation de Selenium."}
        return json.loads(completed.stdout.strip().splitlines()[-1])
    except subprocess.TimeoutExpired:
        return {"note": "Délai Selenium dépassé. Réessayez ou utilisez l’import du panneau HTML."}
    except (OSError, ValueError, IndexError):
        return {"note": "Impossible de lire le résultat de Selenium."}


def transcript_bookmarklet() -> str:
    """Option de secours : lecture locale de l'onglet que l'utilisateur a ouvert."""
    # Pas de requête réseau. Copie uniquement les segments du panneau ouvert.
    js = ("(()=>{if(!['www.youtube.com','youtube.com','m.youtube.com'].includes(location.hostname))"
          "{return;}"
          "const rows=(" + SEGMENT_JS + ")(" + json.dumps(SEGMENT_SELECTOR) + ");"
          "if(!rows.length)return;"
          "const text=[...new Set(rows.map(r=>'['+r.t+'] '+r.v))].join('\\n');"
          "const fallback=()=>{const t=document.createElement('textarea');t.value=text;"
          "Object.assign(t.style,{display:'block',width:'100%',height:'10em',background:'#fff',color:'#111'});"
          "t.placeholder='Ctrl+C ou Cmd+C pour copier, Échap pour fermer';document.body.prepend(t);t.focus();t.select();"
          "t.addEventListener('keydown',e=>{if(e.key==='Escape')t.remove()});"
          "};"
          "if(navigator.clipboard&&navigator.clipboard.writeText){navigator.clipboard.writeText(text)"
          ".catch(fallback);}"
          "else fallback();})()")
    return "javascript:" + " ".join(line.strip() for line in js.splitlines())



def decimal_transcript_numbers(raw, trim):
    """Convertir les nombres romains en contexte, sans déplacer de texte."""
    roman=re.compile(r"([MDCLXVI]+)(er|re|e|ème|eme|ᵉ|ᵉʳ|ʳᵉ)?",re.I)
    valid=re.compile(r"M{0,3}(?:CM|CD|D?C{0,3})(?:XC|XL|L?X{0,3})(?:IX|IV|V?I{0,3})")
    values=dict(zip("MDCLXVI",(1000,500,100,50,10,5,1)))
    labels=set("chapitre tome livre volume partie acte scène épisode section article annexe page tableau numéro dynastie république concile guerre".split())
    rulers=set("napoleon cleopatre ptolémée ptolemee ramses clement innocent pie urban urbain calixte sixte gregoire alexandre benoit elisabeth louis henri charles francois philippe").union(FIRST_NAME_KEYS)
    tokens=[v.strip(trim) for v in raw]
    converted=set()
    for i,token in enumerate(tokens):
        m=roman.fullmatch(token)
        if not m:continue
        digits=m[1].upper()
        if not valid.fullmatch(digits):continue
        numbers=[values[c] for c in digits]
        number=sum(-v if v<w else v for v,w in zip(numbers,numbers[1:]+[0]))
        before=tokens[i-1].lower().split("’")[-1].split("'")[-1] if i else ""
        following=tokens[i+1].lower() if i+1<len(tokens) else ""
        century=following in {"siècle","siècles","siecle","siecles"}
        ordinal=century or following in {"république","dynastie","millénaire"}
        ruler=number<40 and normalized(before) in rulers
        series=i>=2 and i-2 in converted and before in {"et","à","ou"}
        if not (ordinal or ruler or series or before in labels or
                (m[2] and number<100) or (m[1].isupper() and len(digits)>=2 and number<40)):
            continue
        # Éviter les mots ordinaires « le », « vie », « vieil », « dix », etc.
        if token.lower() in {"vie","le","me","ce","de","dix","cie","lie","mie"} and not ordinal:
            if not (token=="VIe" or token=="DIX" and before in labels):continue
        if not m[1].isupper() and not (ordinal or before in labels or ruler or series):continue
        if m[2] and m[2].isupper() and not (ordinal or ruler or before in labels):continue
        suffix={"ème":"e","eme":"e","ᵉ":"e","ᵉʳ":"er","ʳᵉ":"re"}.get(m[2],m[2] or "")
        if ordinal and not suffix:suffix=("re" if following in {"république","dynastie"} else "er") if number==1 else "e"
        raw[i]=raw[i].replace(token,str(number)+suffix.lower(),1)
        converted.add(i)


def punctuate_transcript(text, language=""):
    """Correction locale. Lire le contexte entre segments, modifier chaque mot sur place."""
    if not text or re.match(r"^(?:en|de|es|it|pt|nl)(?:$|[-_ ])",str(language),re.I):
        return text
    cue=re.compile(r"\[\d{1,3}:\d\d(?::\d\d)?\]|(?m:^[ \t]*\d{1,3}:\d\d(?::\d\d)?(?=[ \t]))")
    masked=cue.sub(lambda m:" "*len(m[0]),text)
    words=list(re.finditer(r"\S+",masked))
    if not words:return text
    raw=[m[0] for m in words]
    trim='«»"“”.,;:!?…*()'
    decimal_transcript_numbers(raw,trim)
    keys=[v.lower().replace("’","'").strip(trim) for v in raw]
    subjects=set("je tu il elle on nous vous ils elles ce cela ça c'est j'ai j'étais j'en j'y j'aime".split())
    articles=set("le la les un une ce cette ces".split())
    open_end=set("de du des le la les un une au aux en à dans par pour avec sur sans et ou que qui dont mais car quand si comme son sa ses leur leurs cette ces mon ma mes notre votre".split())
    incomplete=open_end|subjects|set("ne pas très plus est sont a ont va vont se où lorsque puisque parce alors".split())
    question=re.compile(r"^(?:pourquoi|comment|quand|où|combien|est-ce|qu'est-ce|avez-vous|êtes-vous|peut-on|faut-il|saviez-vous)\b")
    spelling={"coeur":"cœur","coeurs":"cœurs","soeur":"sœur","soeurs":"sœurs",
              "oeuvre":"œuvre","oeuvres":"œuvres","oeil":"œil","oeufs":"œufs","oeuf":"œuf",
              "voeu":"vœu","voeux":"vœux","noeud":"nœud","noeuds":"nœuds"}
    feminine={"royal":"royale","principal":"principale","national":"nationale",
              "officiel":"officielle","français":"française","ancien":"ancienne"}
    nouns=set("favorite épouse famille cour résidence maison capitale langue histoire bibliothèque école reine princesse ville".split())
    # Les indices restent ceux du texte source, y compris pour un article manquant.
    prefix={}
    commas=set()
    stops=set()
    enumerations=set()
    for i,k in enumerate(keys):
        prev=keys[i-1] if i else ""
        following=keys[i+1:i+5]
        if k in {"qu'il","qu'elle","qu'ils","qu'elles","que","qu'on"} and prev in {"celles","ceux"} and len(following)>1 and following[1] in {"vu","connu","rencontré","choisi","invité","aimé","retrouvé"} and following[0] in {"a","ont","avait","avaient","avons","avez","ai","as"}:
            form=following[1]
            raw[i+2]=raw[i+2].replace(form,form+("es" if prev=="celles" else "s"),1)
        if k in {"finit","finissent","devait","doit","peut","semble"} and following[:1]==["pourtant"] and raw[i].endswith(",") and not raw[i+1].endswith(","):
            raw[i]=raw[i][:-1]
        if k=="voir" and keys[max(0,i-4):i]==["comme","vous","pouvez","le"]:
            commas.add(i)
        if k in spelling or (prev in nouns and k in feminine):
            fixed=spelling.get(k) or feminine[k]
            original=raw[i].strip(trim)
            if original.isupper():fixed=fixed.upper()
            elif original.istitle() and k in spelling:fixed=fixed.capitalize()
            raw[i]=raw[i].replace(original,fixed,1)
            keys[i]=fixed
        if k=="eu" and prev in {"a","ont","avait","avaient","ai","avons","avez","as"} and i>=3:
            if keys[i-2] in {"qu'il","qu'elle","qu'ils","qu'elles","que","qu'on"}:
                antecedent=keys[i-3]
                if following[:1]==["à"]:continue
                if antecedent in {"celles","femmes","années","occasions","idées","chances","expériences"}:
                    raw[i]=re.sub("eu","eues",raw[i],count=1)
                elif antecedent in {"celle","chance","idée","occasion","expérience"}:
                    raw[i]=re.sub("eu","eue",raw[i],count=1)
        if k in {"toutes","tous"} and following[:1] in (["celles"],["ceux"]) and prev in {"de","parmi"} and i>=3 and keys[i-3] in articles:
            if keys[i-2] not in incomplete and keys[i-2] not in {"partie","ensemble","plupart","nom","liste"}:
                for j in range(i+2,min(i+14,len(keys))):
                    if re.search(r"[.!?…]$",raw[j-1]):break
                    if keys[j]=="qui" and keys[j-1] not in {"celles","ceux"}:
                        commas.update((i-2,j-1))
                        break
        # Superlatif relatif. Éviter les négations et les comparaisons « plus que ».
        if k in {"plus","moins"} and prev=="le" and i>=2 and keys[i-2] in {"ressemble","ressemblent","plaît","plaisent"} and following and following[0] in articles and "qui" in keys[max(0,i-6):i]:
            stops.add(i)
        if k in {"plus","moins"} and prev in {"ressemble","ressemblent","plaît","plaisent","aime","préfère","intéresse","marque","touche"}:
            context=keys[max(0,i-18):i]
            if ("qui" in context[-5:] and any(x in context for x in ("celles","ceux","celle","celui","tous","toutes"))
                    and not {"ne","pas","jamais"}.intersection(context[-5:])
                    and not any(x.startswith("n'") for x in context[-5:])
                    and not re.search(r"[.!?…]", " ".join(raw[max(0,i-4):i]))
                    and (not following or following[0] in articles|{"et","mais","car","puis","alors","donc","pourtant","dans","au"} or re.search(r"[.,;!?…]$",raw[i]))):
                prefix[i]="le "
                if following and following[0] in articles:stops.add(i)
        # Énumérations à amorce répétée, même de part et d'autre d'un minutage.
        if k in {"sur","dans","avec","pour","à","par","sans","au","en"} and i:
            size=3 if following and following[0] in articles else 2
            phrase=keys[i:i+size]
            for j in range(i-2,max(-1,i-13),-1):
                if re.search(r"[.!?…]$",raw[j]):break
                if len(phrase)==size and keys[j:j+size]==phrase and keys[i-1] not in {"et","ou", "ni"}:
                    commas.add(i-1)
                    enumerations.add(i)
                    break
        if k in {"sa","son","ses","leur","leurs"} and i and raw[i-1].strip(trim)[:1].isupper() and following:
            if following[0] in {"premier","première","seul","seule","ancien","ancienne","plus","principal","principale","propre"}:
                commas.add(i-1)
    start=0
    for i,value in enumerate(raw):
        key=keys[i]
        if re.fullmatch(r'\[.+\]',value):
            start=i+1
            continue
        if i==start and not value.strip(trim)[:1].isdigit():
            raw[i]=re.sub(r"[^\W\d_]",lambda m:m[0].upper(),value,count=1)
        if re.search(r'[.!?…][»"”)*]*$',value) and key not in {"m","mme","dr","pr","etc"} and not re.fullmatch(r"[A-Z]\.",value):
            start=i+1
            continue
        if not re.search(r"[\w»”)]\**$",value) or value.startswith(("http","[")):continue
        n=i-start+1
        nxt,after,third=(keys[i+1:i+4]+[""]*3)[:3]
        asking=bool(question.match(keys[start]) or (i>start and keys[start]=="mais" and question.match(keys[start+1])))
        boundary=((nxt=="mais" and after in {"pourquoi","comment","est-ce","qu'est-ce"})
                  or nxt in {"ensuite","néanmoins","enfin","puis","alors"}
                  or (nxt in {"pourquoi","comment","quand","où"} and "-" in after)
                  or nxt in {"est-ce","qu'est-ce","savez-vous","avez-vous","saviez-vous"})
        restart=(nxt in subjects and not asking and (n>=5 or (n>=3 and nxt==keys[start] and after==keys[start+1])))
        if nxt=="ce" and (after in {"qui","que","dont"} or after.startswith("qu'")):
            restart=False
        if n>=3 and nxt=="nous" and after=="allons" and third in {"voir","découvrir","retrouver"}:
            restart=True
        nominal=(n>=4 and nxt in articles and (third in {"se","est","sont","a","ont","va","vient","fait","décide","arrive"}
                 or (third=="et" and keys[i+4:i+5] in (["elle"],["lui"],["eux"],["elles"]))))
        stop=(i in stops or i==len(words)-1 or (i not in commas and key not in incomplete and
              ((n>=3 and boundary) or restart or nominal
               or (n>=8 and nxt=="et" and after in subjects and any(j in enumerations for j in range(i-6,i)))
               or (n>=12 and nxt in {"mais","or","donc","car"}))))
        if stop:
            raw[i]+="…" if not nxt and key in open_end else (" ?" if asking else ".")
            start=i+1
        elif nxt and (i in commas or (nxt in {"mais","car"} and n>=2)
                       or (n==1 and key in {"oui","non","enfin","ensuite","cependant","pourtant","néanmoins"})
                       or (n==2 and (keys[start],key) in {("en","effet"),("en","revanche"),("par","exemple")})):
            raw[i]+=","
    pieces=[]
    cursor=0
    for i,m in enumerate(words):
        pieces.extend((text[cursor:m.start()],prefix.get(i,""),raw[i]))
        cursor=m.end()
    result="".join(pieces)+text[cursor:]
    return result if cue.findall(result)==cue.findall(text) else text


def import_caption_text(raw):
    raw=raw.lstrip("\ufeff").replace("\r\n","\n").replace("\r","\n").strip()
    if not raw:return ""
    if re.search(r"<(?:yt-section-list-renderer|(?:yt-)?transcript-segment-view-model|ytd-transcript-segment-renderer|!doctype html|html)\b",raw,re.I):
        return parse_transcript_html(raw)
    cue=r"(?:\d{1,3}:)?\d{1,2}:\d{2}"
    if "-->" in raw:
        rows=[]
        previous=[]
        for block in re.split(r"\n[ \t]*\n",raw):
            match=re.search(r"(?m)^("+cue+r")[.,]\d+\s*-->[^\n]*\n",block)
            if not match:continue
            lines=[html.unescape(re.sub(r"<[^>]*>","",line)).strip() for line in block[match.end():].splitlines()]
            lines=[line for line in lines if line]
            fresh=lines
            if raw.startswith("WEBVTT") and previous and lines and lines[0]==previous[-1]:
                fresh=lines[1:]
            previous=lines
            if fresh:rows.append(dict(t=match[1],v=" ".join(fresh)))
        return format_transcript(rows)
    rows=[]
    for line in raw.splitlines():
        line=line.strip()
        stamp=re.match(r"^\[?("+cue+r")\]?(?:\s+|$)(.*)$",line)
        if stamp:
            rows.append(dict(t=stamp[1],v=stamp[2]))
        elif rows and line:
            rows[-1]["v"]=(rows[-1]["v"]+" "+line).strip()
    return format_transcript(rows) if rows else clean_transcript_text(raw)


@st.dialog("Importer depuis YouTube")
def caption_rescue(vid):
    item=st.session_state.get("current") or {}
    if (not vid or item.get("id")!=vid or (item.get("transcript") or "").strip()
        or writes_blocked()):
        return
    st.markdown(f"[Ouvrir cette vidéo sur YouTube]({watch_url(vid)})")
    raw=st.text_area("Transcription à coller",key="paste_"+vid,height=180)
    if st.button("Importer et sauvegarder",key="import_"+vid,disabled=not raw.strip()):
        text=import_caption_text(raw) if len(raw)<=12000000 else ""
        if text.strip() and not caption_coverage(text,item.get("duration")):
            st.warning("Transcription incomplète ou sans horaires. Collez le texte intégral avec les horaires.")
            return
        if not text.strip() or len(text)>4000000:
            st.warning("Vérifiez le texte collé.")
            return
        current=next((x for x in load_library() if x["id"]==vid),None)
        if not current or (current.get("transcript") or "").strip() or current.get("transcript_manual"):
            st.warning("Fiche absente ou déjà complétée. Rouvrez la vidéo depuis la bibliothèque.")
            return
        current=copy.deepcopy(current)
        current["language"]="fr"
        text=punctuate_transcript(text,"fr")
        current["transcript_note"]="Import manuel"
        status={"lock":threading.Lock(),"text":"Import de la transcription…"}
        nonce=str(time.time_ns())
        future=analysis_pool().submit(transcript_edit_worker,vid,current,status,text,nonce,"save")
        st.session_state["analysis_job"]={"id":vid,"status":status,"future":future,"kind":"transcript_edit","mode":"save","nonce":nonce}
        st.rerun()


def ytdlp_french_subtitles(vid):
    """Lire les pistes françaises JSON3 ou WebVTT sans télécharger le flux vidéo."""
    try:
        from yt_dlp import YoutubeDL
        with YoutubeDL(dict(quiet=True,no_warnings=True,skip_download=True,noplaylist=True,
                            socket_timeout=12,retries=0,extractor_retries=0,
                            ignore_no_formats_error=True)) as ydl:
            info=ydl.extract_info(watch_url(vid),download=False) or {}
            errors=[]
            for key in ("subtitles","automatic_captions"):
                tracks=info.get(key) or {}
                for lang in sorted(tracks,key=lambda k:k not in ("fr","fr-orig")):
                    if lang.split("-")[0]!="fr":
                        continue
                    for fmt in tracks[lang]:
                        url=fmt.get("url","")
                        parsed=urlsplit(url)
                        if (fmt.get("ext") not in ("json3","vtt") or parsed.scheme!="https" or
                            parsed.hostname not in YOUTUBE_HOSTS):
                            continue
                        try:
                            with ydl.urlopen(url) as response:
                                payload=response.read(12000000)
                            if fmt["ext"]=="vtt":
                                text=import_caption_text(payload.decode("utf-8-sig"))
                                if text and "-->" in payload.decode("utf-8-sig"):
                                    return text,"fr","Sous-titres français · WebVTT"
                                errors.append("VTT vide")
                                continue
                            data=json.loads(payload)
                            lines=[]
                            for event in data.get("events",[]):
                                text="".join(seg.get("utf8","") for seg in event.get("segs",[]))
                                text=" ".join(html.unescape(text).split())
                                if text and "tStartMs" in event:
                                    lines.append(f"[{clock(event['tStartMs']/1000)}] {text}")
                            if lines:
                                return "\n".join(lines),"fr","Sous-titres français · yt-dlp"
                            errors.append("piste vide")
                        except Exception as exc:
                            errors.append(type(exc).__name__)
                        if len(errors)>=3:
                            return "","","yt-dlp · "+", ".join(errors)
            return "","","yt-dlp · "+(", ".join(errors) or "aucune piste française JSON3 ou WebVTT accessible")
    except Exception as exc:
        return "","",f"yt-dlp · {type(exc).__name__}"


def enrich_transcript(record: dict, force_browser: bool = False):
    # Selenium est la méthode principale ; l'API reste un secours facultatif.
    data = browser_subtitles(record["id"])
    duration=record.get("duration") or data.get("duration")
    found = data.get("transcript", "")
    if not caption_coverage(found,duration):
        found=""
    api_note = ""
    if duration and not record.get("duration"):
        record["duration"]=duration_seconds(duration)
    if not found and not force_browser:
        found, lang, api_note = api_subtitles(record["id"])
        if not caption_coverage(found,duration):
            found=""
        if not found or not (lang or "").lower().startswith("fr"):
            french,code,note=ytdlp_french_subtitles(record["id"])
            if french and caption_coverage(french,duration):
                found,lang,api_note=french,code,note
            elif not found:
                api_note=" · ".join(filter(None,[api_note,note]))
        if found:
            data["language"] = lang
    if found:
        record.update(transcript=clean_transcript_text(found), language=data.get("language") or record.get("language", ""))
    record["transcript_note"] = api_note if found and api_note else " ".join(
        filter(None, [data.get("note", ""), api_note]))
    # Complète seulement les champs manquants de la fiche existante.
    if data.get("title") and not record.get("source"):
        record["title"] = data["title"]
        record["terms"] = record["terms"] or keywords(record["title"])
        record["source"] = "Page YouTube"
    for field in ("description", "channel"):
        if not record.get(field) and data.get(field):
            record[field] = data[field]
    raw_date = str(data.get("date") or "")[:10]
    if not record.get("upload_date") and raw_date and iso_date(raw_date):
        record["upload_date"] = raw_date
    resolve_video_date(record)
    if record.get("description") and record.get("date"):
        record["metadata_note"] = ""


def nlp_model(language: str):
    try:
        import spacy
        names = ["en_core_web_sm", "fr_core_news_sm"] if language.startswith("en") else [
            "fr_core_news_sm", "en_core_web_sm"]
        for name in names:
            try:
                return spacy.load(name)
            except OSError:
                continue
    except ImportError:
        pass
    return None


def nlp_entities_worker(job):
    model=nlp_model(str(job.get("language","")))
    if model is None:return []
    return [[idx,ent.text,ent.start_char] for idx,doc in enumerate(model.pipe(job["texts"],batch_size=32))
            for ent in doc.ents if ent.label_ in {"PER","PERSON"}]


@st.cache_data(show_spinner=False,max_entries=24)
def isolated_nlp_entities(language, texts):
    """En cas de conflit natif spaCy/Thinc/OpenMP, seul le sous-processus s'arrête."""
    if not texts:return []
    try:
        if importlib.util.find_spec("spacy") is None:return []
        env={**os.environ,"OMP_NUM_THREADS":"2","MKL_NUM_THREADS":"2","OPENBLAS_NUM_THREADS":"1",
             "PYTHONIOENCODING":"utf-8"}
        run=subprocess.run([sys.executable,str(Path(__file__).resolve()),"--ner-worker"],
            input=json.dumps({"language":language,"texts":texts},ensure_ascii=True),
            capture_output=True,encoding="utf-8",errors="replace",env=env,timeout=90,
            creationflags=getattr(subprocess,"CREATE_NO_WINDOW",0))
        if run.returncode!=0:return []
        result=json.loads(run.stdout)
        return [(i,n,o) for i,n,o in result if isinstance(i,int) and 0<=i<len(texts) and isinstance(n,str) and isinstance(o,int) and 0<=o<len(texts[i])]
    except (OSError,ValueError,TypeError,ImportError,subprocess.TimeoutExpired):return []


# Les rôles proviennent uniquement des propos prononcés, pas de biographies inventées.
HISTORICAL_TITLES = r"roi|reine|tsar(?:ine)?|czar(?:ine)?|kaiser|empereur|impératrice|prince(?:sse)?|duc|duchesse|comte(?:sse)?|marquis(?:e)?|baron(?:ne)?|sultan(?:e)?|pharaon|pape|king|queen|emperor|empress"
ROLE_WORDS = (HISTORICAL_TITLES+"|""archéologue|archaeologist|ethnobotaniste|ethnootaniste|ethnologue|"
              "architecte|architect|géochéologue|géoarchéologue|géochimiste|géophysicien(?:ne)?|écologue|"
              "botaniste|biologiste|chimiste|physicien(?:ne)?|chemist|physicist|historien(?:ne)?|anthropologue|sociologue|"
              "paléontologue|géologue|scientifique|chercheur(?:se)?|professeur(?:e)?|"
              "enseignant(?:e)?|médecin|chirurgien(?:ne)?|journaliste|présentateur(?:rice)?|"
              "réalisateur(?:rice)?|écrivain(?:e)?|économiste|philosophe|linguiste|"
              "diplomate|psychologue|ingénieur(?:e)?|expert(?:e)?|directeur(?:rice)?|doctorant(?:e)?|"
              "explorateur(?:rice)?|narrateur(?:rice)?|spécialiste|doctor|researcher|"
              "scientist|professor|historian|engineer|journalist")
NAME_WORD = r"[A-ZÀ-ÖØ-ÞĂȘŞȚŢ][a-zà-öø-ÿășşțţ]+(?:[-’'][A-Za-zÀ-ÖØ-öø-ÿĂăȘșŞşȚțŢţ]+)*"
REGNAL_ORDINAL = r"(?:(?=[IVX])X{0,3}(?:IX|IV|V?I{0,3})(?i:er|re|e)?|(?:[1-9]|[1-3][0-9])(?i:er|re|e|ème|eme)?)(?!\w)"
HISTORICAL_EPITHET = r"(?:le|la)\s+(?:grand(?:e)?|petit(?:e)?|pieux|pieuse|bel|belle|hardi(?:e)?|conqu[ée]rant(?:e)?|terrible|sage|chauve|gros|long|juste|bon(?:ne)?|brave)"
NAME = rf"{NAME_WORD}(?:\s+{REGNAL_ORDINAL})?(?:\s+(?i:{HISTORICAL_EPITHET})\b)?(?:\s+(?:(?:de|du|des|van|von)\s+(?:(?:la|le|les)\s+)?|[dD][’']\s*)?{NAME_WORD}){{0,3}}"
ROLE = rf"(?P<role>(?i:{ROLE_WORDS}))\b"
PEOPLE_RULES = [
    re.compile(rf"(?P<name>{NAME})\s*(?:,\s*|\s+)(?:(?i:qui est|est|was|is)\s+)?(?:(?i:un|une|le|la|the|a|an|premier|première)\s+){{0,3}}{ROLE}"),
    re.compile(rf"(?i:je m['’]appelle|mon nom est|my name is|je suis|j['’]ai rencontré)\s+(?P<name>{NAME})"),
    re.compile(rf"\b{ROLE}\s+(?P<name>{NAME})"),
]
ROLE_RE = re.compile(rf"\b(?:{ROLE_WORDS})\b", re.I)


def normalized(value):
    return "".join(c for c in unicodedata.normalize("NFKD", value.casefold()) if not unicodedata.combining(c))


def transcript_segments(transcript: str) -> list[dict]:
    segments = []
    for line in clean_transcript_text(transcript).splitlines():
        match = re.match(r"^\s*\[?(\d{1,3}:\d{2}(?::\d{2})?)\]?\s+(.+)$", line)
        if match:
            segments.append({"time": timestamp_seconds(match[1]), "text": match[2].strip()})
        elif line.strip():
            if segments:
                segments[-1]["text"] += " " + line.strip()
            else:
                segments.append({"time": None, "text": line.strip()})
    return segments



def contiguous_transcript_groups(segments):
    """Texte continu entre sous-titres proches, avec correspondance aux passages."""
    start=0
    while start<len(segments):
        end=start+1
        while end<len(segments):
            a,b=segments[end-1]["time"],segments[end]["time"]
            if a is not None and b is not None and not 0<=b-a<=30:break
            end+=1
        group=segments[start:end]
        offsets=[];pos=0
        for seg in group:
            offsets.append(pos)
            pos+=len(seg["text"])+1
        yield group," ".join(seg["text"] for seg in group),offsets
        start=end


def name_match(text, name):
    return re.search(r"(?<!\w)" + re.escape(normalized(name)) + r"(?!\w)", normalized(text)) is not None


# Dictionnaire ouvert de prénoms, indépendant de toute vidéo. Il sert à
# repérer les mentions, pas à inventer des noms de famille ou des fonctions.
FIRST_NAMES = list(dict.fromkeys("""
Jules Néron Caligula Tibère Tiber Tibert Aaron Abdel Adam Adèle Adolf Adrian Adrien Agathe Ahmed Alain Alba Albert Alberto Alexandre
Alexandra Alice Alicia Aline Alison Amélie Ana André Andrea Andrés Angela Anissa Anne
Annie Antoine Antoinette Anton Antonio Arthur Audrey Barbara Barbu Bastien Béatrice Benjamin Bernard
Bill Bilal Bram Bruno Camille Carel Karel Carla Carlos Caroline Catherine Cécile Céline Charles Charlotte
Gilles Guy Chloé Christian Christine Clara Clark Claude Clément Colette Comfort Damien Daniel Danielle David
Denis Diana Diego Dominique Don Dracula Dacula Édouard Éléonore Elena Élise Elizabeth Élizabeth Emmanuel
Emma Émilie Éric Estelle Eva Fabien Fabrice Fatima Felipe Félix Florence François
Francisco Frank Gabriel Gabrielle Gérard Giulia Guillaume Hannah Henri Hugo Ibrahim
Ileana Inès Irène Isabelle Ivan Jack Jacques Jade James Jamal Jean Jeanne Jean-Paul Jean-Pierre
Jérémy Jérôme Jesús Jessica Jill Jim Joan Joana João John José Joseph Julia Julien Julie
Juliette Karim Laura Laurent Léa Leon Léon Leonardo Léonie Liam Lisa Loïe Louis Louise Luc
Lucas Lucia Lucie Ludovic Luis Maëlle Magda Marc Marco Margaux Maria Marie Mary Marine Mario Marion
Martin Mathieu Matthieu Maxime Maya Mehdi Mélanie Michael Michel Mickaël Mircea Miriam Mohamed
Mohammed Mona Nadia Nathalie Nathan Nicolas Nicole Nina Noémie Nora Olivier Oscar
Pascal Patrick Paul Paula Pauline Peter Philippe Pierre Quentin Rafael Raphaël Rebecca
René Richard Robert Roger Rosa Sabrina Samuel Sarah Sébastien Simon Sofia Sophie
Stéphane Stephen Steve Suzanne Sylvain Sylvie Thomas Tim Tom Tony Tristan Valérie
Victor Victoria Vincent William Xavier Youssef Zacharie Zoé
Nikola Nikolai Nikolay Nicola Nikolas Niklas Nikita Niko Nikolaj Nicolai
Albertine Abel Abigail Abraham Achille Adalbert Adélaïde Adil Adriana Agnès
Agnieszka Aïcha Aïssatou Akira Akiko Akram Alejandra Alessandro Alex Alexis
Alfonso Alfred Alicja Alina Alisa Alistair Amandine Amara Ambroise Amelia
Amine Amira Amos Anabel Anastasia Anastasiya Anatole Anatoly Anders Andrei
Andréa Andreea Andriy Aneta Angel Angelica Angelina Annabelle Annette Annika
Anoushka Anselme Anselm Anthony Antonin Antonina Antonia Anwar Armand Arnaud
Artem Arthur Arturo Asma Astrid August Auguste Augustin Augusta Aurélie
Aurélien Ayaka Ayana Ayman Aylin Ayşe Aysel Aziza Balthazar Baptiste Beata
Benedikt Benedetta Benito Benjamin Benoît Bérénice Bernadette Bettina
Björn Bodil Boris Brigitte Bruce Caleb Callum Carl Carlo Carmela Carmen
Carol Carole Casper Cassandra Cassandre Célia Célestin César Chantal Chiara
Christophe Christoph Christopher Ciaran Cindy Claire Clarence Clarisse
Claudia Claudio Cléa Clementina Clotilde Coline Constance Coralie
Cornelia Cornelius Cyprien Cyril Dagmar Daisy Damian Dan Danica Daphné
Darius Daria Darío Dasha Deborah Déborah Delphine Dimitri Dmitri Dmitry
Dmitriy Dorian Dorothée Dorothy Douglas Duncan Ebrahim Edgar Edmond Edmund
Eduardo Edwin Eileen Ekaterina Éléna Elina Elio Elisabeth Elodie Élodie
Eloïse Éloïse Elsa Emil Emilia Emiliano Emilie Emilio Émile Émilien
Emmanuel Emmanuelle Enrico Enrique Enzo Erik Erika Ernest Ernesto Esmeralda
Esteban Esther Ethan Étienne Ethel Eugene Eugène Eugénie Ewa Federico
Ferdinand Fernand Fernando Fiona Flavia Florent Florian Floriane Francesca
Francesco Francis Francisca Franz Frederick Frederic Frédéric Friedrich
Fritz Gaël Gaëlle Galina Gareth Gaspard Gaston Gavin Geoffrey George Georg
Georges Georgia Georgina Gerhard Gian Giacomo Giorgio Giovanni Gisèle
Gisella Gladys Gloria Gordon Grace Grégory Gregor Greta Grigori Grigory
Gustav Gustave Guillermo Günter Hans Harald Harold Harriet Harry Hassan
Hélène Helene Helena Helga Henrique Henry Herbert Hermann Hilary Hilda
Hiroshi Hiroko Hiroyuki Horace Hortense Hubert Hubertine Hugues Ian
Igor Ilan Iliana Inga Ingrid Iñaki Iona Isaac Isadora Ismail Ismaël
Ivan Ivana Ivano Ivo Jacek Jacob Jacqueline Jadwiga Jaime Jana Jan Janek
Janet Janine Jared Jarosław Jasmine Jasmin Javier Jayden Jean-Baptiste
Jean-Claude Jean-François Jean-Luc Jean-Marc Jean-Marie Jean-Michel
Jean-Yves Jeannette Jennifer Jeremy Jerzy Joachim Joël Johan Johann Johannes
Johanna Jonathan Jorge Josef Josette Joshua Juan Judith Jürgen Justine
Kacper Kai Kaori Karl Karla Karolina Kasia Katarina Kate Katerina Katherine
Katharina Kathleen Katia Katja Katrina Kazuo Keiko Kenji Kenneth Kevin
Khadija Khaled Khalid Kirill Kjell Klara Klaus Konrad Konstantin
Kristina Kristof Krzysztof Kurt Lachlan Lars László Laila Leila Leïla
Lena Léna Leni Leopold Léopold Lev Levente Lidia Liliana Liliane Lillian
Lilly Linda Linnea Lionel Lisbeth Livia Lotte Louisette Luca Luciana Lucien
Luigi Luisa Luiz Luka Lukas Lukáš Lydia Madeleine Magdalena Mahmoud Maïa
Malika Malek Manfred Manuel Manuela Margaret Margareta Margarita Marguerite
Marianne Maribel Marija Marika Marisa Marisol Mark Markus Marlene Marlène
Martha Marta Martine Marvin Masako Mateo Matéo Matias Matthias Maud
Maurice Mauricio Max Maxwell Meera Melina Melissa Mélissa Mercedes Mert
Mia Michal Michał Michaela Michelle Mikhail Mikhaïl Milan Milena Miriam
Miroslav Mirjana Mona Monica Monique Morgan Moritz Moussa Mustafa Myriam
Naïma Naima Naomi Natacha Natalie Natalya Natasha Natascha Natalia Nawal
Nazim Neha Nelly Nestor Niels Nigel Nils Nino Noah Noé Norbert Nuria
Octave Octavia Octavio Odile Oksana Olga Omar Omer Oriana Orlando Oskar
Othman Oumar Ousmane Pablo Pao Paola Paolo Patrice Patrícia Pedro Pekka Petra
Petros Philipp Philippa Pilar Pranav Priya Pyotr Qasim Rachel Radek Radu
Rafael Raoul Raul Raúl Rayan Reiko Reinhold Remi Rémi Renata Renato Renée
Ricardo Riccardo Rina Rita Roberto Rodrigo Roland Roman Romain Romeo
Romy Romain Rosalie Rosanna Roseline Rosita Roxana Rudolf Rudolph Rupert
Ruslan Ryszard Sabina Sabine Salim Salma Salvador Samir Samira Santiago
Sara Satoshi Saul Scott Ségolène Selim Selma Serge Sergueï Sergei Sergio
Sergey Shirin Sidonie Sigrid Silas Silvia Simone Siobhan Sławomir Sören
Soraya Stanislas Stanislaw Stanisław Stefan Steffen Stephan Stéphanie
Stéphany Stéphen Steven Stevan Susanna Susanne Svetlana Sven Sybille
Sylvana Tabitha Tadeusz Tania Tatiana Tatyana Teresa Théo Theodore
Théodore Theodor Thérèse Thierry Timo Tobias Toma Tomas Tomás Tomáš
Torben Torsten Toshiro Toshiko Tove Udo Ugo Ulrich Ursula Valentina
Valentin Valeria Vanessa Vassili Vasili Vera Véronique Viktor Viktoria
Viktorija Vilma Violeta Virginia Vitali Vlad Vladimir Volker Walid Walter Wanda
Werner Wilfried Wilhelm Wilhelmina Willem Wolfgang Xenia Yacine Yara
Yasmin Yasmina Yasmine Yegor Yelena Yevgeny Yoko Yoshiko Yousef Yuki
Yukiko Yuri Youri Yvan Yves Yvette Zainab Zayd Zbigniew Zdeněk Zofia
Zoran Zuzana

Lara Abélia Abeline Abigaël Abigaëlle Abdon Abélard Acélie Achil Acelin Adaline Adélie Adeline
Adélina Adelphine Adémar Adhémar Adolphe Adolphine Adonis Adrienne Adéodat Aélys Aglaé Aimée 
Alain-Marie Alan Alban Albane Albéric Albérine Albert-Marie Albine Alceste Aldéric Aldine Alésia
Alexane Alexia Alexiane Alexina Alexandrine Alexis-Marie Alfonsine Alida Aliénor Alix Alizée Alizé
Aloïs Aloïse Aloys Aloyse Alphonse Alphonsine Alys Amalia Amance Amantine Amaury Amicie Amédée
Améliane Ameline Amelina Amélinda América Amilcar Anatolie Andéol Andrée Aline-Marie Anaé Anaëlle
Anaïs Anasthasie Andéline Andéoline Ange-Antoine Angèle Angeline Angélique Anicet Anicette Aniella
Anne-Aymone Anne-Catherine Anne-Cécile Anne-Charlotte Anne-Claire Anne-Élisabeth Anne-Flore Anne-
France Anne-Gaëlle Anne-Laure Anne-Lise Anne-Lou Anne-Marie Anne-Sophie Anne-Victoire Anne-Hélène
Anne-Julie Annick Anouck Anouk Antonelle Antonine Apolline Apollinaire Aquilina Ariane Arielle
Aristide Aristée Arlette Armance Armande Armel Armelle Arsène Arsénie Arthémise Artus Aubert Aubin
Aubine Audelin Audeline Audette Aude Augustinette Aurèle Aurélia Auréliane Aurore Ava Aveline Avélia
Axelle Axel Aymeric Aymar Aymée Aymerick Azélie Basile Basilide Bastienne Baudouin Bérangère
Bérenger Berthe Berthille Bertille Bertrand Bertrande Béryl Béril Blanche Blandine Brieuc Calixte
Calliste Capucine Cassien Cassie Cécilien Célian Céliane Célie Célina Célinda Célimène Célestine
Célestina Césaire Césarine Chanelle Charline Charlène Charlette Charlot Cybèle Côme Clairie Clarine
Clélia Clémentine Clémentin Clemencia Cléophée Cléophas Cléopâtre Clothilde Clovis Colombe Colombe-
Marie Colin  Constans Constantia Coraline Corentine Corentin Corine Corinne Cosette
Célestian Cyriaque Cyrielle Cyriane Cyrille Cyprienne Daphnée Darianne Delia Déliane Delphin
Delphine-Marie Désirée  Diane Doriane Dorianne Doris Doréane Édeline Édith Edmée Edmonde
Édouardine Édris Églantine Éléa Éléane Eléonora Élia Éliane Eliette Élisa Élise-Marie Elisabeth-
Marie Éloane Éloyne Élouan Elouane Elvire Elvira Emeric Émérine Émeline Émelie Émiliana Émilienne
Émilie-Rose Émily Emma-Lou Emmanuelle-Marie Emmie Emmy Enéa Enora Enorie Ermel Ermeline Ernestine
Erwana Erwan Erwann Estève Estéven Estévia Estéphane Estéphanie Estéline Eudoxie Eudoxe Eugénia
Eulalie Eulalia Euphémie Euphrasie Eusèbe Eustache Eustasie Evaëlle Évana Évan Évangéline Éveline
Évelyne Evodie Évrard Ewan Ewen Fabrice-Marie Fabienne Fabien-Marie Fanny Fantine Faustine Faustin
Félicie Félicienne Félicien  Féline Ferdinand-Marie Fernande  Fidélia Flavie 
Flore Florianne Florie Florine Florentin Florentine Florimond Florimonde France-Marie Franceline
Francette Francisque Francine Franck François-Xavier François-Marie François-Régis Françoise
Frédérique Frédérica Fulgence Gabin Gabine Gaétan Gaétane Gaspardine Gastonne Gauthier Gautier
Gautière Geneviève Geoffroy Gérald Géraldine Gérarde Gérôme Gervais Gervaise Ghislain Ghislaine
Gilberte Gilbert Gildas Gildase Gillon Gina Ginette Giseline Gladie Gonzague Goulven Gratien Gwenaël
Gwénaëlle Gwendal Gwendoline Gwenola Gwenn Gwennaël Gwennaëlle Hadrien Hadrienne Héloïse Héloïse-
Marie Héloyne Héloane Hélyne Hermine Hermeline Hermance Hérold Hervé Hilaire Hildegarde Honoré
Honorine Honorée Hortensia Hubert-Marie Huguette Hyacinthe Idalie Ida Ilyana Ilanne Ilona Iliane
Imelda Inaya Inès-Marie Irénée Irénie Isaline Isaure Isabeau Isabelle-Marie Iseult Isée Isoline
Jacinthe Jacquelin Jacqueline-Marie Janice Janique Janisse Jasmina Jehan Jehanne Jean-Albert
Jean-André Jean-Antoine Jean-Charles Jean-Christophe Jean-Daniel Jean-Denis Jean-Dominique Jean-
Édouard Jean-Emmanuel Jean-Étienne Jean-Félix Jean-Gabriel Jean-Hugues Jean-Henri Jean-Jacques Jean-
Joseph Jean-Louis Jean-Loup Jean-Noël Jean-Patrick Jean-Philippe Jean-René Jean-Robert Jean-
Sébastien Jean-Victor Jeanne-Marie Jenifer Jessy Jessye Joël-Marie Joëlle Joëlla Joëline Jocelyn
Jocelyne Jobert Joffrey Johan-Marie Johannie Jolène Jonas Jonatha Jonathan-Marie Josiane Josianne
Joséphine Joseline Joudicaël Judicaël Jules-Julien Julien-Marie Juliane Julienne Julietta 
Justine-Marie Justin Kanelle Katell Kellian Kerian Kélian Kéliane Killian Kilian Killyan Lætitia
Laëtitia Laure Laure-Anne Laureline Laurélie Laurène Laurine Laurence Laurent-Marie Lancelot Landry
Lara-Marie Laurian Laurianne Lauriane Léane Leana Leanne Léanna Léandre Léandrine Leïa Lénaïc Lénaïs
Lénaïg Léonard Léonard-Marie Léoncia Léonide Léontine Léonce Léonille Léonille-Marie Léopoldine Léor
Léora Léo Léo-Paul Léola Léo-Lou Lilas Lila Lilie Lilou Lily-Line Linaë Line Linette Linéa Lise
Liselle Lisette Lison Loanne Loan Loïc Loïck Loïs Loïse Lohan Lola Lolita Lorène Lorine Lorette
Loriane Lorianne Loriana Lorraine Lou Lou-Anne Lou-Ann Lou-Émilie Lou-Marie Louisa Louise-Marie
Louison Louna Louane Louann Louanne Luana Lucan Lucane Lucette Lucienne Lucille Lucine Lucius
Ludivine Ludivina Lysandre Lysandrine Mabille Macaire Madeline Madelon Maël Maëlan Maëlig Maëline
Maëlys Maëlyne Maëwenn Maïeul Maïlys Maïwenn Maïwen Mahaut Malou Malo Manon Manola Marcel Marcelle
Marceline Marcellin Marc-Antoine Marc-André Marc-Aurèle Marc-Olivier Margot Margaux-Marie Margerie
Margerite Marguerita Mariam Marianne-Marie Marie-Agnès Marie-Alix Marie-Amélie Marie-Ange Marie-Anne
Marie-Antoinette Marie-Astrid Marie-Aude Marie-Caroline Marie-Cécile Marie-Charlotte Marie-Christine
Marie-Claire Marie-Claude Marie-Dominique Marie-Ève Marie-Élisabeth Marie-Emmanuelle Marie-France
Marie-Françoise Marie-Gabrielle Marie-Hélène Marie-Isabelle Marie-Jeanne Marie-José Marie-Josée
Marie-Laure Marie-Line Marie-Lise Marie-Lou Marie-Louise Marie-Lucie Marie-Madeleine Marie-Noëlle
Marie-Odile Marie-Pascale Marie-Pierre Marie-Rose Marie-Sarah Marie-Solène Marie-Sophie Marie-
Thérèse Marie-Victoire Marie-Virginie Marielle Mariette Mariline Marilou Marilyne Marinette Marjorie
Marlaine Marlyne Marline Marjolaine Marthe Martial Mathéa Mathéïs Mathéus Mathilda Mathilde Mathis
Mathurin Maude Mauricette Maxence Maxime-Marie Maximin Maximine Maximilien Maximilienne Mégane
Mélinda Mélisande Mélissandre Mélissande Méline Mélodie Mélusine Mériadec Mériadek Mérédith Meryl
Michèle Michel-Ange Michel-Marie Micheline Miette Mylène Myléna Milla Mila Milou Minerve Mireille
Mirabelle  Morgane Morgann Morwenna Muriel Myriame Myrtille Nadège Nadine Naël Naëlle Naïa
Naïg Naïla Naoëlle Nataël Nathanaël Nathanaëlle Nathania Nathaniel Nélia Néliane Nelly-Marie Nérée
Nérine Nestorine Nicolas-Marie Nicolette Nicoline Ninon Nivard Noa Noaline Noam Noélie Noeline Noël
Noëlle Noëllie Noémy Nolann Nolan Nola Nolwenn Nolwen Normand Octavie Odeline Odette Odilia Odon
Olympe Olwenn Omeline Ondine Ophélie Oriane Orianne Orlane Orlann Orphée Oscarine Oswald Oswalde
Ottilie Ozana Pacôme Palmyre Pancrace Pascal-Marie Pascale Paterne Paula-Marie Paulette Paulin
Pauline-Marie Pauline-Rose Paul-Émile Paul-Henri Paul-Louis Paul-Marie Paul-André Pélagie Péline
Pénélope Perrine Perronelle Perrette Perceval Philiberte Philibert Philémon Philippine Philomène
Philothée Pierrick Pierre-Alexandre Pierre-André Pierre-Antoine Pierre-François Pierre-Henri Pierre-
Louis Pierre-Marie Pierre-Olivier Pierre-Yves Pierrine Pierreline Priscilla Priscille Prosper
 Quentin-Marie Quitterie Quirin Rachel-Marie Rachelle Raymonde Raymond  Renan Renée-
Marie René-Marie Réginald Régine Réjane Réjean Régis Régisse Renaud Rolandine Romane Romuald
Rosalie-Marie Rosamonde Rose-Marie Roselyne Rosette Roxane Rozenn Rozanne Rozenn-Marie Rudy Rufin
Sabine-Marie Salomé Salomée Sandrine Sarah-Marie Saturnin Sébastienne Séraphin Séraphine Séverin
Séverine Sévère Sidonie-Marie Sidonine Sigismond Silvère Silviane Simon-Marie Simone-Marie Siméon
Siméonne Sixtine Solange Solène Solenn Soline Solveig Sonia Sonya Soazic Soizic Soizick Soazig Souad
Stan Stella Sulpice Suzette Sylvaine Sylviane Sylvette Sylvianne Tanguy Tanneguy Tancrède Tatienne
Tessa Téva Théa Théana Théane Thélia Thélio Théo-Marie Théobald Théophile Théophane Théotime Théodora
Théodorine Théodore-Marie Thérèse-Marie Thibaut Thibaud Thibault Thierno Titouan Timéa Timéo Timothé
Timothée Tristan-Marie Tristane Tugdual Tugduale Ulysse Ursule Valérian Valériane Valérianne
Valérien Valère Valentin-Marie Valentine Valentina-Marie Valérine Venance Vénérand Vénérande Véran
Vérane Vérène Véronique-Marie Victoire Victoire-Marie Victoirine Victor-Emmanuel Victor-Marie
Victorien Victorine Vincent-Marie Violette Viviane Vivien Vivienne Vladimir-Marie Wallerand
Wandrille Wenceslas Wilfrid Willfried Xavière Yann Yannick Yanna Yanne Yannig Yannis Yano Ylann Yoan
Yoann Yolaine Yoland Yolande Yolène Yon Youna Younes Youren Yseult Ysée Ysline Yvon Yvonne Yvonnick
Yves-Marie Zélie Zélia Zéline Zénaïde Zénobie Zéphyrin Zéphyrine Zoélie Zohra
""".split()))


FIRST_NAME_KEYS = frozenset(normalized(x) for x in FIRST_NAMES)

LOWER_NAME_TOKEN = re.compile(r"[^\W\d_]+(?:[-’'][^\W\d_]+)*",re.UNICODE)
LOWER_NAME_PARTICLES={"de","du","des","del","della","di","da","dos","van","von","der","den"}
LOWER_NAME_BLOCK=set("""a au aux ai as aviez avons avait avaient avoir avec est et es être étais été
ont on les le la un une des du de dans en que qui quoi dont où ou sur sous son sa ses
il elle ils elles je tu nous vous mon ma mes ton ta tes leur leurs ce cet cette ces
se s'est c'est ne pas plus très bien non oui ici là devant derrière comme pour vers
par sans alors puis mais donc aussi même déjà encore toujours jamais tout tous toute
toutes lorsque lorsqu quand pendant parce depuis après avant entre contre chez
dit disait dire parle parler parlait raconte raconteur pense pensait penser regarde
regarder regardait travaille travaillait travailler contemple contemplait contempler joue jouait jouer
fait fais faisait faire découvre découvrait découvrir invente inventer inventait
crée créer étudie étudier étudié présente présenter présenté explique expliquer
observe observait observer veut voulait vouloir arrive arrivait arriver vient venu
vit vivait vivre devient devenait devenu devient décède meurt mourut mort né née
rencontre rencontrait rencontrer rencontre connaît connaissait connaître sait savais
peut pouvait pouvoir doit devait devoir va allait aller prend prenait prendre
montre montrait montrer trouve trouvait trouver utilise utilisait utiliser
commence commençait commencer termine terminer continue continuait continuer
the and of for from with to is was were are has have had at in on his her its
their this that then now says said speaks works worked born died known becomes
invented discovered found made professor chercheur scientifique ingénieur professeur
physicien chimiste docteur archéologue directeur historien monsieur madame""".split())
LOWER_NAME_BLOCK={normalized(x) for x in LOWER_NAME_BLOCK}
# Prénoms fréquents également détectés isolément en minuscules.
STANDALONE_FIRST_NAMES={"paul","jeanne","ileana","mircea","bram","vlad","magda"}
TITLED_PERSON_RE=re.compile(
    rf"(?<!\w)(?P<title>madame|marquise)\s+(?P<particle>de\s+|du\s+|des\s+|d['’])(?P<surname>(?:(?:la|le|les)\s+)?{LOWER_NAME_TOKEN.pattern})(?!\w)",re.I)
TITLED_PERSON_PREFIX=re.compile(r"^(?:madame|marquise)\s+(?:de|du|des)(?:\s|$)|^(?:madame|marquise)\s+d['’]",re.I)

def titled_person_parts(value):
    match=TITLED_PERSON_RE.fullmatch(str(value or "").strip())
    if not match:return None
    surname=normalized(match["surname"].split()[-1])
    if (len(surname)<2 or surname in LOWER_NAME_BLOCK or surname in NAME_ARTICLES
        or surname in {"madame","marquise"} or match["surname"].islower() and surname in {"cour","ville","maison","famille"} or ROLE_RE.fullmatch(match["surname"])):
        return None
    return match

def titled_person_name(match):
    surname=match["surname"]
    surname=display_name_case(surname) if surname.islower() else surname
    return match["title"].capitalize()+" "+match["particle"].lower()+surname

LOWER_AMBIGUOUS={"don","rose","grace","mai","max","angel","roman","olive","gaston","bill","marc","martin","peter","dan","jan","august","milan"}


def display_name_case(name):
    words=name.split()
    def word_case(word,index):
        if index and (normalized(word) in LOWER_NAME_PARTICLES or
                      (normalized(word) in {"la","le","les"} and normalized(words[index-1])=="de")):return word.lower()
        if index:
            elided=re.fullmatch(r"d['’](.+)",word,re.I)
            if elided:
                surname=elided[1]
                return "d'"+"-".join(part[:1].upper()+part[1:] for part in surname.split("-"))
        return "-".join(part[:1].upper()+part[1:] for part in word.split("-"))
    return " ".join(word_case(w,i) for i,w in enumerate(words))


def particle_name_mentions(text,dictionary):
    """Prénom(s) suivis d'un nom à particule, même si les sous-titres sont minuscules."""
    if not re.search(r"\s+(?:d['’]|(?:de|du|des|van|von)\s)",text,re.I):return
    tokens=list(LOWER_NAME_TOKEN.finditer(text))
    blocked=LOWER_NAME_BLOCK|NAME_ARTICLES|{normalized(x) for x in STOPWORDS}|KEYWORD_NOISE|PAPER_NOISE
    common={"abord","accord","apres","ailleurs","habitude","amour","honneur","etat","urgence","exemple","origine","autre","ici","eau","argent","or","air","interieur","exterieur","enfant","enfance","histoire","famille","maison","ville","cour","temps","jour","choix","vie","mort","guerre","paix","parole"}
    tail_pattern=rf"\s+(?P<particle>d['’]\s*|(?:de|du|des|van|von)\s+(?:(?:la|le|les)\s+)?)(?P<surname>{LOWER_NAME_TOKEN.pattern})(?!\w)"
    i=0
    while i<len(tokens):
        word=tokens[i]
        if normalized(word.group()) not in dictionary or not name_start_allowed(text,word.start()):
            i+=1;continue
        j=i+1
        while j<len(tokens) and j<i+3 and normalized(tokens[j].group()) in dictionary and text[tokens[j-1].end():tokens[j].start()].isspace():
            j+=1
        tail=re.match(tail_pattern,text[tokens[j-1].end():],re.I)
        if not tail:
            i+=1;continue
        surname=tail["surname"];key=normalized(surname)
        if len(key)<2 or key in common or key in blocked and key not in REGNAL_PLACES or ROLE_RE.fullmatch(surname):
            i+=1;continue
        particle=tail["particle"].lower().replace("’","'")
        if particle.startswith("d'"):particle="d'"
        else:particle=" ".join(particle.split())+" "
        given=" ".join(t.group() for t in tokens[i:j])
        name=display_name_case(given+" "+particle+surname)
        end=tokens[j-1].end()+tail.end()
        if not blocked_name_fragment(name):yield word.start(),end,name
        while i<len(tokens) and tokens[i].start()<end:i+=1


def repair_particle_name(name,context):
    """Récupérer une particule oubliée dans une ancienne fiche grâce à son extrait."""
    original=str(name or "")
    canonical=re.sub(r"\s+d['’]\s*", " d'",original,flags=re.I)
    if re.search(r"\s+(?:d['’]|de\s|du\s|des\s)",canonical,re.I):
        canonical=display_name_case(canonical)
    key=normalized(canonical).replace("’","'")
    if not key or key.split()[0] not in FIRST_NAME_KEYS:return canonical
    excerpt=str(context or "")
    if not re.search(r"(?<!\w)"+re.escape(key.split()[0])+r"(?!\w)",normalized(excerpt)):return canonical
    choices=[]
    for _,_,full in particle_name_mentions(excerpt,FIRST_NAME_KEYS):
        candidate=normalized(full).replace("’","'")
        if candidate==key or candidate.startswith(key+" ") or normalized_name_parts(full)==normalized_name_parts(canonical):
            choices.append(full)
    choices=list(dict.fromkeys(choices))
    return choices[0] if len(choices)==1 else canonical


HISTORICAL_MONONYMS={"neron","caligula","tiber","tibert","tibere"}
HISTORICAL_ALIAS_GROUPS=({"tiber","tibert","tibere"},)
EXCLUDED_NAME_SPELLINGS={"marié","rène"}
# Les articles, mots de liaison et mois isolés ne sont pas des identités.
# Les noms complets comme « Le Gall » restent admissibles.
NAME_ARTICLES={"le","la","les","un","une","du","des","car","pour","ce","cet","cette","ces","aucun","aucune","finalement","ici","quand","voici","voila","donc","alors","ensuite",
               "janvier","fevrier","mars","avril","mai","juin","juillet","aout",
               "septembre","octobre","novembre","decembre"}


def isolated_name_article(value):
    return normalized(str(value or "").strip(" .,;:!?")) in NAME_ARTICLES


# Un rôle ou un titre n'est pas une identité.
ROLE_LABEL_RE=re.compile(
    rf"^(?:(?:le|la|les|un|une|des|ce|cet|cette|ces|du|l['’])(?:\s+|(?<=['’])))?"
    rf"(?:(?:jeune|vieux|vieille|futur(?:e)?|ancien(?:ne)?|grand(?:e)?)\s+)?"
    rf"(?P<title>(?:{ROLE_WORDS})(?:s)?)(?!\w)(?:\s+(?P<name>.*))?$",re.I)


def role_label_parts(value):
    return ROLE_LABEL_RE.fullmatch(str(value or "").strip(" .,;:!?"))


def unnamed_role_label(value,dictionary=None):
    value=str(value or "").strip(" .,;:!?")
    if TITLED_PERSON_PREFIX.match(value):return titled_person_parts(value) is None
    if normalized(value) in {"madame","marquise"}:return True
    match=role_label_parts(value)
    if not match:return False
    tail=(match["name"] or "").strip()
    first=LOWER_NAME_TOKEN.match(tail)
    if not first:return True
    if dictionary is None:dictionary=FIRST_NAME_KEYS
    return normalized(first.group()) not in dictionary or isolated_name_article(first.group())


def strip_person_title(name):
    """Sépare la fonction de l'identité, y compris les résultats de spaCy."""
    name=str(name or "").strip()
    titled=titled_person_parts(name)
    if titled:return titled_person_name(titled),titled["title"].lower()
    match=role_label_parts(name)
    if match and match["name"]:
        candidate=match["name"].strip()
        return display_name_case(candidate) if candidate.islower() else candidate, match["title"].lower()
    return name,""


def royal_role_compatible(a,b):
    a,b=normalized(a or ""),normalized(b or "")
    groups=({"princesse","reine","duchesse","imperatrice"},{"prince","roi","duc","empereur"})
    return bool(a and b and (a==b or any(a in g and b in g for g in groups)))


AMBIGUOUS_PLACE_NAMES={"milan","florence"}


def spoken_interjection(name):
    word=normalized(str(name or "").strip(" .,;:!?"))
    return bool(re.fullmatch(r"(?:a+h+|o+h+|eh+|he+|euh+|ha+|hum+|hmm+|helas|tiens|voila|oui|non|alors|donc|enfin|pourtant|ici|ensuite|puis)",word))


def unsupported_title(name,role,dictionary):
    # Un titre suivant un mot isolé ne suffit pas à en faire un prénom.
    return (len(name.split())==1 and normalized(name) not in dictionary
            and bool(re.fullmatch(HISTORICAL_TITLES,role or "",re.I)))


def clean_saved_speech(record):
    changed=False
    for field in ("person_details","verified_person_details","people"):
        values=record.get(field)
        if not isinstance(values,list):continue
        kept=[p for p in values if not spoken_interjection(p.get("name") if isinstance(p,dict) else p)]
        if len(kept)!=len(values):
            record[field]=kept
            changed=True
    for field in ("person_details","verified_person_details"):
        values=record.get(field)
        if isinstance(values,list):
            merged=merge_leonard_mentions(values,record.get("id"))
            if merged==values and not any(spoken_identity(p.get("name",""))!=p.get("name","") or ordinary_name_phrase(p.get("name",""),p.get("context","")) or blocked_name_fragment(p.get("name","")) or repair_particle_name(p.get("name",""),p.get("context",""))!=p.get("name","") for p in values):
                continue
            revised=deduplicate_people(merged)
            if revised!=values:
                record[field]=revised
                changed=True
    for field,details in (("people","person_details"),("verified_people","verified_person_details")):
        if details in record:
            names=[p["name"] for p in record[details]]
            if names!=record.get(field):
                record[field]=names
                changed=True
    return changed


def adjective_name_context(name):
    """Noms communs ou lieux après lesquels le prénom est en fait un adjectif."""
    key=normalized(str(name or "")).split()
    if not key:return ()
    if key[0]=="blanche":return ("barbe","oie","oies")
    if key[0]=="aimee":return ("roumanie","france","russie","angleterre","allemagne","espagne","italie","patrie")
    return ()


def blocked_name_fragment(name):
    parts=normalized(str(name or "")).split()
    phrase=normalized(str(name or "")).replace("’","'")
    # « de » / « d' » peut introduire un infinitif et non un patronyme.
    # Liste explicite : ne pas exclure tous les noms terminés en -er, -ir ou -re.
    verbal_tail=re.match(r"^(.+?)\s+(?:de\s+|d'\s*)([^\W\d_]+)\b",phrase)
    if verbal_tail:
        given=verbal_tail[1].split()
        infinitives={
            "voyager","travailler","parler","partir","vivre","mourir","manger","boire",
            "revenir","venir","aller","faire","prendre","donner","recevoir","rester",
            "continuer","commencer","terminer","chercher","trouver","regarder","ecouter",
            "apprendre","comprendre","attendre","repondre","rencontrer","decouvrir",
            "essayer","utiliser","habiter","etudier","ecrire","lire","choisir","decider",
            "pouvoir","vouloir","devoir","etre","avoir","acheter","vendre","dormir",
            "courir","conduire","construire","devenir","retourner","arriver","quitter",
        }
        if given and all(w in FIRST_NAME_KEYS or w in {"madame","marquise","comtesse","monsieur","marquis","comte"} for w in given) and verbal_tail[2] in infinitives:
            return True
    return bool(parts and parts[0] in {"bw","aucun","aucune"}) or bool(
        re.match(r"^lois\s+de\s+l['\s]*etiquette(?:\b|$)",phrase) or
        re.match(r"^(?:(?:le|les|un|des|du)\s+)?systemes?\s+solaires?\b",phrase) or
        re.match(r"^(?:the\s+)?solar\s+system\b",phrase) or
        # Expressions nominales : « blanche » y est un adjectif.
        re.match(r"^(?:(?:la|les|une|des)\s+)?oies?\s+blanches?\b",phrase) or
        re.match(r"^(?:(?:la|une)\s+)?(?:"+"|".join(adjective_name_context("Aimée"))+r")\s+aimee\b",phrase) or
        # Adjectifs accolés à un mot qui peut aussi être un prénom.
        re.match(r"^(?:(?:la|une)\s+)?blanches?\s+(?:impressionnantes?|imposantes?|immaculees?|eclatantes?|eblouissantes?)\b",phrase) or
        re.match(r"^(?:(?:la|une)\s+)?marine\s+(?:anglaise|britannique|francaise|allemande|russe|espagnole|italienne|americaine|royale|nationale|militaire|marchande)\b",phrase))


def contextual_nonperson(name,text,offset=None):
    """Les mots ambigus restent permis comme prénoms hors d'un contexte de lieu."""
    target=normalized(str(name or "").strip())
    adjective_nouns=adjective_name_context(target)
    if not adjective_nouns and target not in AMBIGUOUS_PLACE_NAMES|{"barbe blanche","oie blanche","marine"}:return False
    value=normalized(str(text or ""))
    hits=list(re.finditer(r"(?<!\w)"+re.escape(target)+r"(?!\w)",value))
    if offset is not None:
        exact=[m for m in hits if m.start()==offset]
        if exact:hits=exact
    if not hits:return False
    def invalid(m):
        prefix=value[max(0,m.start()-80):m.start()]
        if target=="marine":return blocked_name_fragment(value[m.start():m.end()+45])
        if adjective_nouns:
            return bool(re.search(r"\b(?:"+"|".join(map(re.escape,adjective_nouns))+r")\s+$",prefix)) or blocked_name_fragment(value[m.start():m.end()+45])
        if target=="barbe blanche":return bool(re.search(r"\b(?:a|une|la|sa|de|cette)\s+$",prefix))
        if re.search(r"\b(?:ville|cite|commune|capitale|region|province|duche|quartier)\s+(?:de|d['’])?\s*$",prefix):return True
        if not re.search(r"\b(?:a|de|du|en|vers|depuis|dans|pres de|jusqu'a|autour de)\s+$",prefix):return False
        # « parle à Florence », « fille de Florence » : relation avec une personne.
        if re.search(r"\b(?:parle|parler|dit|demande|ecrit|repond|adresse|telephone|confie|mari|epoux|epouse|fille|fils|frere|soeur|ami|amie|portrait|nom|prenom)\s+(?:a|de)\s+$",prefix):return False
        return True
    return all(invalid(m) for m in hits)


def name_start_allowed(text, offset, previous=""):
    word=LOWER_NAME_TOKEN.match(text,offset)
    if not word:return False
    raw=word.group()
    if unicodedata.normalize("NFC",raw).casefold() in EXCLUDED_NAME_SPELLINGS:return False
    prefix=(previous+" " if previous else "")+text[:offset]
    preceding=re.search(r"([^\W\d_]+)\s+$",prefix)
    prev=normalized(preceding[1]) if preceding else ""
    if prev in adjective_name_context(raw):return False
    return prev not in {"un","une"} and not (prev=="droit" and normalized(raw)=="romain")


def historical_epithet(name):
    match=re.search(rf"\b{HISTORICAL_EPITHET}\b",name,re.I)
    return normalized(match.group()) if match else ""


def historical_special_mentions(text,dictionary,limit):
    for word in LOWER_NAME_TOKEN.finditer(text):
        if word.start()>=limit:break
        first=normalized(word.group())
        if first not in dictionary or not name_start_allowed(text,word.start()):continue
        tail=text[word.end():]
        epithet=re.match(rf"\s+({HISTORICAL_EPITHET})\b",tail,re.I)
        if epithet:
            article, value=epithet[1].split()
            name=display_name_case(word.group())+" "+article.lower()+" "+display_name_case(value)
            end=word.end()+epithet.end()
        elif first in HISTORICAL_MONONYMS:
            name=display_name_case(word.group())
            end=word.end()
        else:continue
        role=historical_role_before(text[max(0,word.start()-80):word.start()])
        after=re.match(r"[\s,]*(?:(?i:qui est|est|était)\s+)?(?:(?i:un|une|le|la)\s+)?"+ROLE,text[end:])
        if not role and after:role=after["role"]
        yield name,role,True,word.start()


def compound_name_mentions(text,dictionary):
    """Regroupe les prénoms consécutifs, en respectant les séparateurs."""
    tokens=list(LOWER_NAME_TOKEN.finditer(text))
    stop=LOWER_NAME_BLOCK|{normalized(x) for x in STOPWORDS}|KEYWORD_NOISE|PAPER_NOISE|NAME_ARTICLES
    i=0
    while i<len(tokens):
        word=tokens[i]
        if normalized(word.group()) not in dictionary or not name_start_allowed(text,word.start()):
            i+=1;continue
        j=i+1
        while j<len(tokens) and normalized(tokens[j].group()) in dictionary and text[tokens[j-1].end():tokens[j].start()].isspace():
            j+=1
        if j-i<2:i+=1;continue
        end=j
        # Un patronyme peut suivre les deux prénoms, éventuellement à particule.
        k=j
        while k<len(tokens) and normalized(tokens[k].group()) in LOWER_NAME_PARTICLES and text[tokens[k-1].end():tokens[k].start()].isspace() and k<=j+2:
            k+=1
        if k<len(tokens):
            raw=tokens[k].group(); sn=normalized(raw)
            if (text[tokens[k-1].end():tokens[k].start()].isspace() and len(sn)>=2
                and sn not in stop and sn not in {"madame","marquise","hautaine","meprisante"}
                and not ROLE_RE.fullmatch(raw) and not re.search(r"(?:aient|erent|ement|issant|issons|issez|eraient)$",sn)
                and (raw[0].isupper() or all(t.group().islower() for t in tokens[i:j]))):
                end=k+1
        name=display_name_case(" ".join(t.group() for t in tokens[i:end]))
        yield word.start(),tokens[end-1].end(),name
        i=end


def lowercase_name_candidates(text,dictionary,start_limit=None):
    tokens=list(LOWER_NAME_TOKEN.finditer(text))
    stop=LOWER_NAME_BLOCK|{normalized(x) for x in STOPWORDS}|KEYWORD_NOISE|PAPER_NOISE
    for i,word in enumerate(tokens):
        raw=word.group()
        first=normalized(raw)
        if start_limit is not None and word.start()>=start_limit:break
        if not raw.islower() or first not in dictionary or not name_start_allowed(text,word.start()):continue
        if first in HISTORICAL_MONONYMS or re.match(rf"\s+{HISTORICAL_EPITHET}\b",text[word.end():],re.I):continue
        # Cas explicite « je m'appelle ... », « le physicien ... ».
        prefix=text[max(0,word.start()-70):word.start()]
        preceding_role=historical_role_before(prefix)
        # Un titre situé dans la phrase précédente ne constitue pas un indice.
        local_prefix=re.split(r"[.!?;…]+",prefix)[-1]
        explicit=bool(preceding_role or ROLE_RE.search(local_prefix[-40:]) or re.search(r"(?:je m['’]appelle|mon nom est|my name is|nomm[ée]|appel[ée])\s*$",local_prefix,re.I))
        pieces=[raw];j=i+1
        while j<len(tokens) and normalized(tokens[j].group()) in LOWER_NAME_PARTICLES and j<=i+2:
            if not text[tokens[j-1].end():tokens[j].start()].isspace():break
            pieces.append(tokens[j].group());j+=1
        if j>=len(tokens): 
            if explicit or first in STANDALONE_FIRST_NAMES:
                yield display_name_case(raw), preceding_role, explicit,word.start()
            continue
        surname=tokens[j].group(); sn=normalized(surname)
        gap=text[tokens[j-1].end():tokens[j].start()]
        if j==i+1 and gap.isspace() and ROLE_RE.fullmatch(surname):
            yield display_name_case(raw),surname.lower(),True,word.start()
            continue
        # Les noms minuscules ne doivent pas absorber le verbe qui suit.
        plausible=(gap.isspace() and len(sn)>=2 and sn not in stop and not ROLE_RE.fullmatch(surname)
                   and (not surname.islower() or not re.search(r"(?:aient|erent|ement|issant|issons|issez|eraient)$",sn)))
        if first in STANDALONE_FIRST_NAMES and j==i+1 and (sn in STANDALONE_FIRST_NAMES or sn in {"madame","marquise"}):
            plausible=False
        last=j
        surnames=[surname]
        role_pattern=r"[,\s]*(?:(?i:qui est|est|was|is)\s+)?(?:(?i:un|une|le|la|a|an)\s+)?"+ROLE
        if plausible and start_limit is not None:
            # Deuxième patronyme à la coupure : une fonction explicite ou
            # la casse d'origine permet de distinguer le nom du texte courant.
            for k in range(j+1,min(len(tokens),j+3)):
                following=tokens[k].group()
                norm=normalized(following)
                if (not text[tokens[k-1].end():tokens[k].start()].isspace() or norm in stop
                    or norm in dictionary or len(norm)<2 or ROLE_RE.fullmatch(following)):
                    break
                has_role=re.match(role_pattern,text[tokens[k].end():tokens[k].end()+90])
                if tokens[k].start()>=start_limit and (following[0].isupper() or has_role):
                    surnames.append(following);last=k
                else:break
        after=text[tokens[last].end():tokens[last].end()+90]
        match=re.match(role_pattern,after)
        role=match.group("role") if match else preceding_role
        if plausible and (first not in LOWER_AMBIGUOUS or explicit or role or surname[0].isupper() or sn not in dictionary):
            name=display_name_case(" ".join(pieces+surnames))
            yield name,role,explicit or bool(role),word.start()
        elif explicit or first in STANDALONE_FIRST_NAMES:
            yield display_name_case(raw),role,explicit,word.start()


def arabic_regnal_token(value):
    m=re.fullmatch(r"([1-9]|[1-3][0-9])(?:er|re|e|ème|eme)?",str(value or ""),re.I)
    return int(m[1]) if m else None


def regnal_number(name):
    """Clé romaine interne, sans modifier la graphie arabe affichée."""
    parts=str(name or "").split()
    if len(parts)<2:return ""
    raw=parts[1]
    numeric=arabic_regnal_token(raw)
    if numeric is not None:
        tens,units=divmod(numeric,10)
        return "X"*tens+("", "I","II","III","IV","V","VI","VII","VIII","IX")[units]
    m=re.fullmatch(r"([IVX]+)(?:er|re|e)?",raw,re.I)
    if not m:return ""
    number=m[1].upper()
    if not re.fullmatch(r"(?=[IVX])X{0,3}(?:IX|IV|V?I{0,3})",number):return ""
    return number


def regnal_territory(parts):
    tail=parts[2:]
    if len(tail)>=2 and normalized(tail[0]) in {"de","du","des"} and normalized(tail[1]) in REGNAL_PLACES:
        return [tail[0].lower(),display_name_case(tail[1])]
    if tail:
        m=re.fullmatch(r"d['’](.+)",tail[0],re.I)
        if m and normalized(m[1]) in REGNAL_PLACES:
            return ["d'"+display_name_case(m[1])]
    return []


def regnal_territory_key(name):
    territory=regnal_territory(str(name or "").split())
    if not territory:return ""
    return normalized(territory[-1].split("'",1)[-1].split("’",1)[-1])


def format_regnal_name(name):
    parts=name.split()
    number=regnal_number(name)
    if not number:return name
    raw=parts[1]
    territory=regnal_territory(parts)
    parts=parts[:2]+territory
    if arabic_regnal_token(raw) is not None:
        # Garder exactement 7, 5, 2, 1er… tels qu'ils sont transcrits.
        parts[1]=raw
        if normalized(parts[0])=="edouard":parts[0]="Édouard"
        return " ".join(parts)
    if normalized(parts[0])=="francois" and number=="I":
        parts[0]="François";parts[1]="Ier"
        return " ".join(parts)
    suffix=re.search(r"(er|re|e)$",raw,re.I)
    parts[1]=number+(suffix[0].lower() if suffix else "")
    return " ".join(parts)


REGNAL_PLACES=set(normalized(x) for x in ("Russie Roumanie France Angleterre Écosse Espagne Portugal Prusse Allemagne Autriche Hongrie Grèce Italie Suède Norvège Danemark Belgique Hollande Pologne Bulgarie Serbie Égypte Perse Chine Inde Japon Naples Sicile Savoie Navarre Aragon Castille Bohême Bavière Luxembourg Bretagne Saxe Bourbon Habsbourg Windsor Grande-Bretagne Pays-Bas").split())


def historical_role_before(prefix):
    if re.search(r"(?<!\w)(?:s\.\s*m\.|sa majest[ée])\s+$",prefix,re.I):return "Sa Majesté"
    m=re.search(rf"\b(?P<title>{HISTORICAL_TITLES})\s+(?:(?:lib[ée]rateur|lib[ée]ratrice|ancien(?:ne)?|jeune|vieux|vieille|futur(?:e)?|grand(?:e)?)\s+)?$",prefix,re.I)
    if m:return m["title"].lower()
    m=re.search(rf"\b(?P<title>{HISTORICAL_TITLES})\s+(?:(?:de|du|des)\s+|d['’])(?P<place>{LOWER_NAME_TOKEN.pattern})\s+$",prefix,re.I)
    return m["title"].lower() if m and normalized(m["place"]) in REGNAL_PLACES else ""


REGNAL_NICKNAMES={"george":{"georgie","georgy"},
                  "nicolas":{"nicki","nicky","niki"},
                  "guillaume":{"willy","willie"},"wilhelm":{"willy","willie"}}


def regnal_nickname_start(text,offset,name):
    given=normalized(name.split()[0])
    before=re.search(r"([^\W\d_]+)\s+$",text[:offset])
    return before.start(1) if before and normalized(before[1]) in REGNAL_NICKNAMES.get(given,set()) else None


def historical_mentions(text,dictionary,limit):
    """Détecte chaque souverain numéroté, même dans une énumération."""
    word=LOWER_NAME_TOKEN.pattern
    ordinal=rf"(?i:{REGNAL_ORDINAL})"
    pattern=re.compile(rf"(?P<given>{word})\s+(?P<number>{ordinal})(?:\s+(?P<particle>de\s+|du\s+|des\s+|d['’])(?P<place>{word}))?",re.I)
    for m in pattern.finditer(text):
        if m.start()>=limit:break
        if normalized(m["given"]) not in dictionary:continue
        prefix=text[max(0,m.start()-80):m.start()]
        title=historical_role_before(prefix)
        after=text[m.end():]
        # Ne pas confondre l'âge ou une quantité ordinaire avec un numéro de règne.
        if arabic_regnal_token(m["number"]) is not None and not title and not m["place"] and re.match(r"\s+(?:ans?|ann[ée]es?|mois|jours?|heures?|minutes?|secondes?|fois|enfants?|kilom[èe]tres?|m[èe]tres?|euros?)\b",after,re.I):continue
        if re.fullmatch(r"[ivx]+",m["number"]) and not title and not m["place"]:continue
        name=display_name_case(m["given"])+" "+m["number"]
        if m["place"] and normalized(m["place"]) in REGNAL_PLACES:
            name+=" "+m["particle"].lower()+display_name_case(m["place"])
        following=re.match(rf"\s*,?\s*(?P<title>{HISTORICAL_TITLES})\b(?:\s+(?P<particle>de\s+|du\s+|des\s+|d['’])(?P<place>{word}))?",after,re.I)
        if following:
            title=title or following["title"].lower()
            if not m["place"] and following["place"] and normalized(following["place"]) in REGNAL_PLACES:
                name+=" "+following["particle"].lower()+display_name_case(following["place"])
        yield format_regnal_name(name),title,True,m.start()


def person_analysis_windows(segments):
    """Texte continu pour la détection, avec attribution au segment de départ."""
    windows=[]
    for idx,seg in enumerate(segments):
        pieces=[seg["text"]]
        for j in range(idx+1,min(idx+3,len(segments))):
            a,b=segments[j-1]["time"],segments[j]["time"]
            if a is not None and b is not None and not 0<=b-a<=30:
                break
            pieces.append(segments[j]["text"])
        windows.append(" ".join(pieces))
    return windows


# Variantes phonétiques attestées dans les sous-titres.
SPOKEN_IDENTITIES = (
    (r"adolf\s+hitler", "Adolf Hitler"),
    (r"magda\s+goebbels", "Magda Goebbels"),
    (r"carol\s+(?:ii|2)(?:\s+de\s+roumanie)?", "Carol II"),
    (r"magda\s+lupescu", "Magda Lupescu"),
    (r"vlad\s+[tțţ]epe[sșş]", "Vlad Țepeș"),
    (r"(?:auguste[\s‐‑–-]+f[ée]lix[\s‐‑–-]+charles\s+de\s+beaupoil|comte\s+de\s+saint[\s‐‑–-]+aulaire)", "Auguste-Félix-Charles de Beaupoil"),
    (r"radu\s+albu(?:\s*[-‐‑–—]\s*|\s+)com[ăa]nescu", "Radu Albu-Comanescu"),
    (r"(?:barbu\s+)?[sșş]tirbei", "Barbu Știrbei"),
    (r"d(?:r)?acula", "Dracula"),
    (r"l[ée]onard[ -]+(?:de[ -]+)?(?:vinc(?:i|y)?|fincy)", "Léonard de Vinci"),
    (r"(?:verokio|verro[kc]io|verrocchio|verrochio|v[ée]roquio)", "Verrocchio"),
    (r"saint[ -]+jean[ -]+baptiste", "Saint Jean-Baptiste"),
    (r"charles[ -]*(?:quint|quin)", "Charles Quint"),
    (r"(?:clone|claude)\s+nikola\s+ledoux|claude\s+nicolas\s+ledoux", "Claude Nicolas Ledoux"),
    (r"(?:nicki|nicky|niki)\s+nicolas\s+iart\s+de\s+russie", "Nicolas 2 de Russie"),
)
# Valeurs de départ uniquement : après création, Excel devient la source du dictionnaire.
DEFAULT_FIRST_NAMES=tuple(FIRST_NAMES)
DEFAULT_STANDALONE_NAMES=frozenset(STANDALONE_FIRST_NAMES)
DEFAULT_SPOKEN_IDENTITIES=tuple(SPOKEN_IDENTITIES)
DEFAULT_IDENTITY_ALIASES={
    "Adolf Hitler":("Hitler",),
    "Magda Goebbels":("Madame Goebbels","Mme Goebbels","Mme. Goebbels"),
    "Magda Lupescu":("Lupescu",),
    "Carol II":("Carol 2","Carol II de Roumanie","Carol 2 de Roumanie"),
    "Barbu Știrbei":("Știrbei","Stirbei","Ştirbei","Barbu Stirbei","Barbu Ştirbei"),
    "Vlad Țepeș":("Vlad","Vlad Tepes","Vlad Ţepeş","Vlad Țepes","Vlad Tepeș","Vlad Ţepes","Vlad Tepeş","Vlad Ţepeș","Vlad Țepeş"),
    "Radu Albu-Comanescu":("Radu Albu Comanescu","Radu Albu-Comănescu","Radu Albu Comănescu"),
    "Auguste-Félix-Charles de Beaupoil":("Auguste Felix Charles de Beaupoil","Comte de Saint-Aulaire"),
    "Dracula":("Dacula",),
    "Léonard de Vinci":("Leonard de Vinci","Léonard Vinci","Leonard Fincy"),
    "Verrocchio":("Verokio","Verrochio","Véroquio"),
    "Saint Jean-Baptiste":("Saint Jean Baptiste",),
    "Charles Quint":("Charles Quin",),
    "Claude Nicolas Ledoux":("Clone Nikola Ledoux","Claude Nikola Ledoux"),
    "Nicolas 2 de Russie":("Nicki Nicolas Iart de Russie","Nicky Nicolas Iart de Russie"),
}
DEFAULT_ALL_TIMES={"Léonard de Vinci","Barbu Știrbei","Vlad Țepeș","Magda Lupescu","Carol II","Adolf Hitler","Magda Goebbels"}
DICTIONARY_SHEET="Dictionnaire"
DICTIONARY_HEADERS=("Type","Prénom / identité","Alias (séparés par ;)","Prénom seul (Oui/Non)","Tous les horodatages (Oui/Non)","Motif technique facultatif")
DICTIONARY_ALIASES=dict(DEFAULT_IDENTITY_ALIASES)
DICTIONARY_ALIAS_MAP={normalized(alias):name for name,aliases in DICTIONARY_ALIASES.items() for alias in aliases}
DICTIONARY_SHORT_ALIASES={key for key in DICTIONARY_ALIAS_MAP if key in FIRST_NAME_KEYS and " " not in key}
DICTIONARY_ALL_TIMES=set(DEFAULT_ALL_TIMES)
DICTIONARY_REVISION="initial"
DICTIONARY_EXCLUSIONS=()
EGYPTIAN_DICTIONARY_ROWS=(
    ("Identité","Ramsès","Ramses","","Oui",""),
    ("Identité","Ramsès II","Ramses II; Ramsès 2; Ramses 2","","Oui",""),
    ("Identité","Séthi Ier","Sethi Ier; Séthi I; Sethi I; Séthi 1er; Sethi 1er; Séthi premier; Sethi premier","","Oui",""),
    ("Exclusion","Musique","","","",""),
)

def add_egyptian_dictionary_defaults(rows):
    # Respecter les identités, alias et exclusions déjà personnalisés.
    rows=list(rows)
    for row in EGYPTIAN_DICTIONARY_ROWS:
        config=parse_dictionary_rows(rows)
        kind,name,aliases,*_=row
        key=normalized(name)
        if kind=="Exclusion":
            if key not in config[8]:rows.append(row)
        elif key not in config[5] and key not in config[8]:
            aliases="; ".join(a.strip() for a in aliases.split(";") if normalized(a.strip()) not in config[5])
            rows.append((kind,name,aliases,"","Oui",""))
    return tuple(rows)


def initial_dictionary_rows():
    rows=[("Identité",name,"; ".join(DEFAULT_IDENTITY_ALIASES.get(name,())),"",
           "Oui" if name in DEFAULT_ALL_TIMES else "Non",pattern)
          for pattern,name in DEFAULT_SPOKEN_IDENTITIES]
    rows.extend(("Prénom",name,"","Oui" if normalized(name) in DEFAULT_STANDALONE_NAMES else "Non","","")
                for name in sorted(DEFAULT_FIRST_NAMES,key=lambda x:(normalized(x),x)))
    return add_egyptian_dictionary_defaults(rows)


def dictionary_literal_pattern(value):
    """Alias littéral : espaces souples et apostrophes/traits d'union équivalents."""
    pieces=re.split(r"([\s\-‐‑–—]+|['’]\s*)",value)
    return "".join(r"[\s\-‐‑–—]+" if re.fullmatch(r"[\s\-‐‑–—]+",part) else
                   r"['’]\s*" if re.fullmatch(r"['’]\s*",part) else
                   re.escape(part) for part in pieces)


def parse_dictionary_rows(rows):
    first=[];standalone=set();identities={};aliases={};all_times=set();exclusions=[]
    for line,row in enumerate(rows,2):
        kind,name,alias_text,alone,all_references,pattern=row
        if not any(row):continue
        kind=normalized(kind)
        if kind not in {"prenom","identite","exclusion"} or not name:
            raise ValueError(f"Dictionnaire, ligne {line} : choisissez Prénom, Identité ou Exclusion et saisissez le texte.")
        if kind=="exclusion":
            if not any(c.isalnum() for c in name):
                raise ValueError(f"Dictionnaire, ligne {line} : saisissez une expression à exclure.")
            exclusions.append(normalized(name))
            continue
        for flag in (alone,all_references):
            if normalized(flag) not in {"","oui","non","1","0","true","false"}:
                raise ValueError(f"Dictionnaire, ligne {line} : utilisez Oui ou Non.")
        if kind=="prenom":
            if alias_text or pattern:
                raise ValueError(f"Dictionnaire, ligne {line} : les alias appartiennent à une ligne Identité.")
            first.append(name)
            if normalized(alone) in {"oui","1","true"}:standalone.add(normalized(name))
        else:
            variants=aliases.setdefault(name,[])
            variants.extend(x.strip() for x in re.split(r"[;\n]+",alias_text) if x.strip())
            patterns=identities.setdefault(name,[])
            if pattern:
                try:
                    compiled=re.compile(pattern,re.I)
                    if compiled.search(""):raise ValueError("motif vide")
                except (re.error,ValueError) as exc:
                    raise ValueError(f"Dictionnaire, ligne {line} : motif technique invalide.") from exc
                patterns.append(pattern)
            if normalized(all_references) in {"oui","1","true"}:all_times.add(name)
    first=list(dict.fromkeys(first));keys=frozenset(normalized(n) for n in first)
    alias_map={}
    for name in identities:
        for variant in [name]+aliases[name]:
            key=normalized(variant.strip())
            if key in alias_map and alias_map[key]!=name:
                raise ValueError(f"Dictionnaire : « {variant} » désigne deux identités différentes.")
            alias_map[key]=name
    # Un prénom seul utilisé comme alias ne doit pas intercepter un autre nom complet.
    short={key for key,name in alias_map.items() if key in keys and " " not in key and key!=normalized(name)}
    standalone.update(short)
    spoken=[]
    for name,patterns in identities.items():
        literal=[name]+[v for v in aliases[name] if normalized(v) not in short]
        literal=sorted(set(literal),key=lambda v:(-len(v),v))
        alternatives=[dictionary_literal_pattern(v) for v in literal]+patterns
        spoken.append(("(?:"+"|".join(dict.fromkeys(alternatives))+")",name))
    return first,keys,standalone,tuple(spoken),{n:tuple(dict.fromkeys(v)) for n,v in aliases.items()},alias_map,short,all_times,tuple(dict.fromkeys(exclusions))


def dictionary_rows_from_sheet(ws):
    if tuple(next(ws.iter_rows(min_row=1,max_row=1,max_col=6,values_only=True),()))!=DICTIONARY_HEADERS:
        raise ValueError("Dictionnaire : les six en-têtes doivent rester inchangés.")
    rows=[]
    for values in ws.iter_rows(min_row=2,max_col=6,values_only=True):
        row=tuple(str(v).strip() if v is not None else "" for v in values)
        if any(row):rows.append(row)
    rows=tuple(rows)
    parse_dictionary_rows(rows)
    return rows


def workbook_file_stamp(path):
    try:
        stat=Path(path).stat()
        return (stat.st_mtime_ns,stat.st_ctime_ns,stat.st_size)
    except FileNotFoundError:return None


def small_excel_rows(path,sheet_name,max_col):
    """Lire uniquement la feuille ciblée, sans ouvrir les centaines de milliers
    de lignes d'autres onglets ; support des chaînes inline et partagées."""
    from zipfile import ZipFile
    from xml.etree import ElementTree as ET
    def local(node):return node.tag.rsplit("}",1)[-1]
    def child(node,tag):return next((x for x in node if local(x)==tag),None)
    def rich_string(node):
        if node is None:return ""
        return "".join((x.text or "") if local(x)=="t" else "".join(y.text or "" for y in x if local(y)=="t") if local(x)=="r" else "" for x in node)
    with ZipFile(path) as book:
        try:member=excel_sheet_member(book,sheet_name)
        except ValueError as exc:
            if str(exc)==f"Onglet Excel manquant : {sheet_name}":return None
            raise
        root=ET.fromstring(book.read(member))
        data=child(root,"sheetData")
        if data is None:raise ValueError("Données de feuille Excel absentes.")
        cells={};needed=set()
        for row in data:
            if local(row)!="row":continue
            for cell in row:
                if local(cell)!="c":continue
                match=re.fullmatch(r"([A-Z]+)([1-9]\d*)",cell.get("r",""))
                if not match:raise ValueError("Coordonnée de cellule Excel invalide.")
                col=0
                for c in match[1]:col=col*26+ord(c)-64
                if col>max_col:continue
                index=int(match[2]);typ=cell.get("t","n");v=child(cell,"v");f=child(cell,"f")
                value=v.text if v is not None else None
                if f is not None:value="="+(f.text or "");typ="str"
                elif typ=="inlineStr":value=rich_string(child(cell,"is"))
                elif typ=="s" and value is not None:
                    value=int(value);needed.add(value)
                elif typ=="b" and value is not None:value="True" if value=="1" else "False"
                elif typ=="n" and value is not None:
                    try:value=str(int(value)) if re.fullmatch(r"[+-]?\d+",value) else str(float(value))
                    except ValueError:pass
                cells.setdefault(index,{})[col]=(typ,value)
        shared={}
        if needed:
            if "xl/sharedStrings.xml" not in book.namelist():raise ValueError("Chaînes partagées Excel absentes.")
            counter=0
            with book.open("xl/sharedStrings.xml") as stream:
                for _,node in ET.iterparse(stream,events=("end",)):
                    if local(node)=="si":
                        if counter in needed:shared[counter]=rich_string(node)
                        node.clear();counter+=1
                        if len(shared)==len(needed):break
            if len(shared)!=len(needed):raise ValueError("Chaîne partagée Excel introuvable.")
        result=[]
        for index in sorted(cells):
            values=[]
            for col in range(1,max_col+1):
                typ,value=cells[index].get(col,("",None))
                values.append(shared[value] if typ=="s" and value is not None else value)
            result.append((index,tuple(values)))
        return result


@st.cache_data(show_spinner=False,max_entries=4)
def cached_dictionary_rows(path,stamp):
    cells=small_excel_rows(path,DICTIONARY_SHEET,6)
    if cells is None:return initial_dictionary_rows()
    if not cells or cells[0]!=(1,DICTIONARY_HEADERS):raise ValueError("Dictionnaire : les six en-têtes doivent rester inchangés.")
    rows=[]
    for _,values in cells[1:]:
        row=tuple(str(v).strip() if v is not None else "" for v in values)
        if any(row):rows.append(row)
    result=tuple(rows)
    parse_dictionary_rows(result)
    return result


def read_dictionary_rows(path):
    stamp=workbook_file_stamp(path)
    return cached_dictionary_rows(str(Path(path).resolve()),stamp) if stamp is not None else initial_dictionary_rows()


PROFESSION_SHEET="Professions"
PROFESSION_HEADERS=("Terme","Catégorie")
DEFAULT_TITLES="""roi reine prince princesse duc duchesse comte comtesse baron baronne
marquis marquise vicomte vicomtesse archiduc archiduchesse empereur impératrice tsar tsarine
czar czarine kaiser sultan sultane pharaon pharaonne pape dauphin dauphine chevalier
seigneur régent régente monarque cardinal évêque archevêque abbé abbesse impératrice""".split()
DEFAULT_JOBS="""architecte danseur danseuse historien historienne écrivain écrivaine auteur auteure
autrice essayiste romancier romancière biographe poète poétesse dramaturge scénariste traducteur
traductrice éditeur éditrice journaliste chroniqueur chroniqueuse documentaliste archiviste
bibliothécaire conservateur conservatrice restaurateur restauratrice commissaire diplomate
ambassadeur ambassadrice ministre président présidente député députée sénateur sénatrice
avocat avocate magistrat magistrate juge juriste notaire militaire général générale amiral
maréchal officier capitaine navigateur navigatrice explorateur exploratrice géographe
archéologue ethnobotaniste ethnologue géochéologue géoarchéologue géochimiste géophysicien géophysicienne écologue
botaniste biologiste chimiste physicien physicienne anthropologue sociologue paléontologue
géologue scientifique chercheur chercheuse professeur professeure enseignant enseignante
médecin chirurgien chirurgienne infirmier infirmière psychiatre psychologue sexologue
psychanalyste économiste philosophe linguiste ingénieur ingénieure expert experte directeur
directrice doctorant doctorante spécialiste mathématicien mathématicienne astronome
inventeur inventrice théologien théologienne musicien musicienne chanteur chanteuse
artiste peintre sculpteur sculptrice graveur graveuse photographe compositeur compositrice
pianiste violiniste chorégraphe acteur actrice comédien comédienne réalisateur réalisatrice
cinéaste producteur productrice narrateur narratrice présentateur présentatrice animateur
animatrice couturier couturière styliste jardinier jardinière artisan artisane ébéniste
prêtre moine religieuse religieux philosophe critique universitaire""".split()
DEFAULT_JOBS+=["maître de conférences","maîtresse de conférences","historien de l’art","historienne de l’art",
               "chef d’orchestre","cheffe d’orchestre","metteur en scène","metteuse en scène",
               "homme politique","femme politique","conservateur du patrimoine","conservatrice du patrimoine"]


def role_initial(value):
    """Mettre la première lettre en majuscule sans altérer les noms et sigles."""
    return re.sub(r"[^\W\d_]",lambda m:m[0].upper(),str(value or ""),count=1)


def initial_professions():
    return [(role_initial(word),kind) for kind,words in (("Titre",DEFAULT_TITLES),("Profession",DEFAULT_JOBS))
            for word in sorted(set(words),key=normalized)]


def profession_rows(wb):
    if PROFESSION_SHEET not in wb.sheetnames:return initial_professions()
    rows=wb[PROFESSION_SHEET].iter_rows(max_col=2,values_only=True)
    if next(rows,None)!=PROFESSION_HEADERS:
        raise ValueError("Professions : conservez les colonnes Terme et Catégorie.")
    result=[]
    for number,(term,kind) in enumerate(rows,2):
        word=" ".join(str(term or "").split())
        if not word:continue
        category=str(kind or "Profession").strip().casefold()
        if category not in ("profession","titre") or len(word)>100 or word.startswith("="):
            raise ValueError(f"Professions, ligne {number} : vérifiez le terme et choisissez Profession ou Titre.")
        result.append((role_initial(word),category.capitalize()))
    return result


@st.cache_data(show_spinner=False,max_entries=4)
def cached_professions(path,stamp):
    cells=small_excel_rows(path,PROFESSION_SHEET,2)
    if cells is None:return initial_professions()
    if not cells or cells[0]!=(1,PROFESSION_HEADERS):raise ValueError("Professions : conservez les colonnes Terme et Catégorie.")
    result=[]
    for number,(term,kind) in cells[1:]:
        word=" ".join(str(term or "").split())
        if not word:continue
        category=str(kind or "Profession").strip().casefold()
        if category not in ("profession","titre") or len(word)>100 or word.startswith("="):
            raise ValueError(f"Professions, ligne {number} : vérifiez le terme et choisissez Profession ou Titre.")
        result.append((role_initial(word),category.capitalize()))
    return result


def read_professions(path):
    stamp=workbook_file_stamp(path)
    return initial_professions() if stamp is None else cached_professions(str(Path(path).resolve()),stamp)


def write_professions(wb,rows):
    from openpyxl.styles import PatternFill,Font,Alignment
    from openpyxl.worksheet.datavalidation import DataValidation
    from openpyxl.comments import Comment
    ws=wb.create_sheet(PROFESSION_SHEET)
    ws.sheet_properties.tabColor="15877E"
    ws.sheet_view.showGridLines=False
    ws.freeze_panes="A2"
    ws.column_dimensions["A"].width=42
    ws.column_dimensions["B"].width=23
    ws.append(PROFESSION_HEADERS)
    ws.row_dimensions[1].height=28
    ws["A1"].comment=Comment("Un terme par ligne. Ajoutez les formes féminines et masculines séparément.","Éclaireur")
    ws["B1"].comment=Comment("Titre pour les titres historiques. Une case vide vaut Profession.","Éclaireur")
    for cell in ws[1]:
        cell.font=Font(color="FFFFFF",bold=True)
        cell.fill=PatternFill("solid",fgColor="145D62")
        cell.alignment=Alignment(vertical="center")
    for i,(word,kind) in enumerate(rows,2):
        ws.append([word,kind])
        if i%2==0:
            for cell in ws[i]:cell.fill=PatternFill("solid",fgColor="EFF6F7")
        ws.cell(i,2).font=Font(color="62489E" if kind=="Titre" else "106461",bold=True)
    choice=DataValidation(type="list",formula1='"Profession,Titre"',allow_blank=True)
    choice.showErrorMessage=True
    choice.error="Choisissez Profession ou Titre."
    ws.add_data_validation(choice)
    choice.add("B2:B1048576")
    ws.auto_filter.ref=ws.dimensions


def apply_professions(rows):
    global ROLE_WORDS,HISTORICAL_TITLES,ROLE,ROLE_RE,ROLE_LABEL_RE,PEOPLE_RULES
    titles={"king","queen","emperor","empress"}
    jobs=set("archaeologist architect chemist physicist doctor researcher scientist professor historian engineer journalist ethnootaniste".split())
    for word,kind in rows:
        target=titles if kind=="Titre" else jobs
        target.update((word.lower(),normalized(word)))
    def alternatives(words):
        return "|".join(re.escape(w).replace("’","['’]").replace(r"\ ",r"\s+") if "'" not in w
                        else re.escape(w).replace("'","['’]").replace(r"\ ",r"\s+")
                        for w in sorted(words,key=lambda v:(-len(v),v)))
    HISTORICAL_TITLES=alternatives(titles)
    ROLE_WORDS=alternatives(jobs|titles)
    ROLE=rf"(?P<role>(?i:{ROLE_WORDS}))\b"
    ROLE_RE=re.compile(rf"\b(?:{ROLE_WORDS})\b",re.I)
    ROLE_LABEL_RE=re.compile(ROLE_LABEL_TEMPLATE.replace(BASE_ROLE_WORDS,ROLE_WORDS),re.I)
    PEOPLE_RULES=[re.compile(pattern.replace(BASE_ROLE_WORDS,ROLE_WORDS)) for pattern in PEOPLE_TEMPLATES]


BASE_ROLE_WORDS=ROLE_WORDS
ROLE_LABEL_TEMPLATE=ROLE_LABEL_RE.pattern
PEOPLE_TEMPLATES=[rule.pattern for rule in PEOPLE_RULES]


def apply_dictionary_rows(rows,professions=None):
    global FIRST_NAMES,FIRST_NAME_KEYS,STANDALONE_FIRST_NAMES,SPOKEN_IDENTITIES
    global DICTIONARY_ALIASES,DICTIONARY_ALIAS_MAP,DICTIONARY_SHORT_ALIASES,DICTIONARY_ALL_TIMES,DICTIONARY_REVISION,DICTIONARY_EXCLUSIONS
    if professions is None:professions=initial_professions()
    revision=hashlib.sha256(json.dumps([rows,professions],ensure_ascii=False).encode("utf-8")).hexdigest()
    if revision==DICTIONARY_REVISION:return
    (FIRST_NAMES,FIRST_NAME_KEYS,STANDALONE_FIRST_NAMES,SPOKEN_IDENTITIES,
     DICTIONARY_ALIASES,DICTIONARY_ALIAS_MAP,DICTIONARY_SHORT_ALIASES,DICTIONARY_ALL_TIMES,DICTIONARY_EXCLUSIONS)=parse_dictionary_rows(rows)
    apply_professions(professions)
    DICTIONARY_REVISION=revision
    clear=getattr(name_identity_key,"cache_clear",None)
    if clear:clear()


def refresh_dictionary():
    path=globals().get("LIBRARY_XLSX")
    if path is not None:
        with LIBRARY_EXPORT_LOCK:
            apply_dictionary_rows(read_dictionary_rows(path),read_professions(path))


def write_dictionary_sheet(wb,rows):
    from openpyxl.styles import Alignment,Font,PatternFill
    from openpyxl.comments import Comment
    from openpyxl.worksheet.datavalidation import DataValidation
    from openpyxl.utils import get_column_letter
    ws=wb.create_sheet(DICTIONARY_SHEET)
    ws.sheet_properties.tabColor="9A71D4"
    ws.sheet_view.showGridLines=False
    ws.append(DICTIONARY_HEADERS)
    ws.freeze_panes="C2"
    for i,width in enumerate((16,42,76,23,27,65),1):
        ws.column_dimensions[get_column_letter(i)].width=width
        cell=ws.cell(1,i);cell.font=Font(bold=True,color="FFFFFF");cell.fill=PatternFill("solid",fgColor="504177");cell.alignment=Alignment(wrap_text=True,vertical="center")
    ws.row_dimensions[1].height=32
    tips=("Choisissez Prénom, Identité ou Exclusion.",
          "Saisissez un prénom, le nom complet à afficher ou une expression à exclure.",
          "Variantes ou noms abrégés, séparés par un point-virgule. Un alias ne peut désigner qu'une identité.",
          "Oui permet de reconnaître aussi le prénom sans nom de famille, même en minuscules.",
          "Oui affiche tous les repères de la personne, et non seulement les principaux.",
          "Réservé aux anciens motifs de reconnaissance. Laissez vide pour une nouvelle identité.")
    for i,tip in enumerate(tips,1):ws.cell(1,i).comment=Comment(tip,"Éclaireur")
    for index,row in enumerate(rows,2):
        ws.append(row)
        for cell in ws[index]:
            cell.data_type="s"
            cell.alignment=Alignment(vertical="top",wrap_text=True)
    ws.auto_filter.ref=f"A1:F{ws.max_row}"
    ws["H1"]="V55-Lupescu-Carol";ws["H2"]="V56-Hitler-Goebbels";ws["H3"]="V58-Exclusions";ws["H4"]="V63-Identites-transcription";ws.column_dimensions["H"].hidden=True
    for col,formula in (("A",'"Prénom,Identité,Exclusion"'),("D",'"Oui,Non"'),("E",'"Oui,Non"')):
        dv=DataValidation(type="list",formula1=formula,allow_blank=True)
        dv.showErrorMessage=True;dv.error="Choisissez une valeur de la liste."
        ws.add_data_validation(dv);dv.add(f"{col}2:{col}1048576")
    return ws


def update_dictionary_v55(ws):
    """Ajouter une fois les demandes V55, sans remplacer les autres lignes."""
    if ws["H1"].value=="V55-Lupescu-Carol":return False
    rows=dictionary_rows_from_sheet(ws)
    config=parse_dictionary_rows(rows)
    existing_aliases=config[5]
    if existing_aliases.get("lupescu") not in {None,"Magda Lupescu"}:
        raise ValueError("Dictionnaire : l'alias Lupescu est déjà associé à une autre identité. Corrigez la ligne dans Excel.")
    magda_row=None
    for i,cells in enumerate(ws.iter_rows(min_row=2,max_col=6,values_only=True),2):
        if normalized(str(cells[0] or ""))=="identite" and normalized(str(cells[1] or ""))=="magda lupescu":
            magda_row=i;break
    if magda_row is None:
        ws.append(("Identité","Magda Lupescu","Lupescu","","Oui",""))
    else:
        aliases=str(ws.cell(magda_row,3).value or "").strip()
        if existing_aliases.get("lupescu") is None:
            ws.cell(magda_row,3).value=(aliases+"; " if aliases else "")+"Lupescu"
        ws.cell(magda_row,5).value="Oui"
    if "carol" not in config[1]:
        ws.append(("Prénom","Carol","","Non","",""))
    # Si une identité Carol II a déjà été personnalisée, la garder telle quelle.
    if "carol ii" not in existing_aliases:
        ws.append(("Identité","Carol II","Carol 2; Carol II de Roumanie; Carol 2 de Roumanie","","Oui",""))
    ws["H1"]="V55-Lupescu-Carol";ws.column_dimensions["H"].hidden=True
    ws.auto_filter.ref=f"A1:F{ws.max_row}"
    dictionary_rows_from_sheet(ws)
    return True


def update_dictionary_v56(ws):
    """Migration additive des deux identités demandées, une seule fois."""
    if ws["H2"].value=="V56-Hitler-Goebbels":return False
    config=parse_dictionary_rows(dictionary_rows_from_sheet(ws))
    if "adolf" not in config[1]:ws.append(("Prénom","Adolf","","Non","",""))
    for name in ("Adolf Hitler","Magda Goebbels"):
        config=parse_dictionary_rows(dictionary_rows_from_sheet(ws))
        target=config[5].get(normalized(name),name)
        aliases=DEFAULT_IDENTITY_ALIASES[name]
        for alias in aliases:
            linked=config[5].get(normalized(alias))
            if linked and linked!=target:
                raise ValueError(f"Dictionnaire : « {alias} » est déjà associé à « {linked} ». Corrigez la ligne dans Excel.")
        row_index=None
        for i,cells in enumerate(ws.iter_rows(min_row=2,max_col=6,values_only=True),2):
            if normalized(str(cells[0] or ""))=="identite" and normalized(str(cells[1] or ""))==normalized(target):
                row_index=i;break
        if row_index is None:
            ws.append(("Identité",name,"; ".join(aliases),"","Oui",""))
        else:
            missing=[v for v in aliases if normalized(v) not in config[5]]
            if missing:
                old=str(ws.cell(row_index,3).value or "").strip()
                ws.cell(row_index,3).value="; ".join(([old] if old else [])+missing)
            ws.cell(row_index,5).value="Oui"
    ws["H2"]="V56-Hitler-Goebbels";ws.column_dimensions["H"].hidden=True
    ws.auto_filter.ref=f"A1:F{ws.max_row}"
    dictionary_rows_from_sheet(ws)
    return True


def update_dictionary_v58(ws):
    """Autoriser Exclusion dans les anciens classeurs, sans changer leurs lignes."""
    if ws["H3"].value=="V58-Exclusions":return False
    from openpyxl.comments import Comment
    from openpyxl.worksheet.datavalidation import DataValidation
    found=False
    for dv in ws.data_validations.dataValidation:
        if dv.type=="list" and "A2" in dv and dv.formula1 in ('"Prénom,Identité"','"Prénom,Identité,Exclusion"'):
            dv.formula1='"Prénom,Identité,Exclusion"';found=True
    if not found:
        dv=DataValidation(type="list",formula1='"Prénom,Identité,Exclusion"',allow_blank=True)
        dv.showErrorMessage=True;dv.error="Choisissez une valeur de la liste."
        ws.add_data_validation(dv);dv.add("A2:A1048576")
    ws["A1"].comment=Comment("Choisissez Prénom, Identité ou Exclusion.","Éclaireur")
    ws["B1"].comment=Comment("Saisissez un prénom, un nom complet ou une expression à exclure.","Éclaireur")
    ws["H3"]="V58-Exclusions";ws.column_dimensions["H"].hidden=True
    ws.auto_filter.ref=f"A1:F{ws.max_row}"
    return True


def update_dictionary_v63(ws):
    if ws["H4"].value=="V63-Identites-transcription":return False
    rows=dictionary_rows_from_sheet(ws)
    updated=add_egyptian_dictionary_defaults(rows)
    for row in updated[len(rows):]:
        ws.append(row)
        for cell in ws[ws.max_row]:cell.data_type="s"
    ws["H4"]="V63-Identites-transcription"
    ws.column_dimensions["H"].hidden=True
    ws.auto_filter.ref=f"A1:F{ws.max_row}"
    return True


def ensure_dictionary_sheet():
    """Migration additive : les fiches et les autres feuilles restent intactes."""
    from openpyxl import load_workbook
    with LIBRARY_EXPORT_LOCK:
        stamp=workbook_file_stamp(LIBRARY_XLSX)
        if stamp is None:return
        wb=load_workbook(LIBRARY_XLSX)
        try:
            added_professions=PROFESSION_SHEET not in wb.sheetnames
            professions=profession_rows(wb)
            if added_professions:write_professions(wb,professions)
            capitalized=False
            for sheet,column in ((PROFESSION_SHEET,1),("Personnes",3)):
                if sheet not in wb.sheetnames:continue
                for (cell,) in wb[sheet].iter_rows(min_row=2,min_col=column,max_col=column):
                    if cell.data_type=="s" and cell.value and cell.value!=role_initial(cell.value):
                        cell.value=role_initial(cell.value)
                        capitalized=True
            if DICTIONARY_SHEET in wb.sheetnames:
                changed_v55=update_dictionary_v55(wb[DICTIONARY_SHEET])
                changed_v56=update_dictionary_v56(wb[DICTIONARY_SHEET])
                changed_v58=update_dictionary_v58(wb[DICTIONARY_SHEET])
                changed_v63=update_dictionary_v63(wb[DICTIONARY_SHEET])
                if not (capitalized or added_professions or changed_v55 or changed_v56 or changed_v58 or changed_v63):return
                rows=dictionary_rows_from_sheet(wb[DICTIONARY_SHEET])
            else:
                rows=initial_dictionary_rows()
                write_dictionary_sheet(wb,rows)
            before=read_excel_records(LIBRARY_XLSX)
            if before is None:raise ValueError("Conversion Excel nécessaire avant le dictionnaire.")
            fd,tmp=tempfile.mkstemp(prefix=".eclaireur_dict_",suffix=".xlsx",dir=str(LIBRARY_XLSX.parent))
            os.close(fd)
            try:
                wb.save(tmp)
                if read_excel_records(tmp)!=before or read_dictionary_rows(tmp)!=rows or read_professions(tmp)!=professions:
                    raise ValueError("Échec du contrôle du nouvel onglet Dictionnaire.")
                if workbook_file_stamp(LIBRARY_XLSX)!=stamp:
                    raise ValueError("Le classeur a changé pendant la migration. Réessayez.")
                os.replace(tmp,LIBRARY_XLSX)
                sync_excel_backup()
            finally:Path(tmp).unlink(missing_ok=True)
        finally:wb.close()


NOUN_BEFORE_PERSON = re.compile(
    r"^(?:victoire|defaite|mort|naissance|regne|couronnement|mariage|portrait|"
    r"statue|tombeau|sacre|succession|cour|armee|chateau|palais|royaume|"
    r"bataille|politique|epoque|histoire|vie|oeuvre)\s+(?:de|du|des|d['’])\s*",re.I)


def spoken_identity(name):
    target=DICTIONARY_ALIAS_MAP.get(normalized(str(name or "").strip()))
    if target:return target
    for pattern,canonical in SPOKEN_IDENTITIES:
        if re.fullmatch(pattern, str(name or "").strip(), re.I):
            return canonical
    return name


def spoken_identity_mentions(text,pattern,identity):
    for hit in re.finditer(r"(?<!\w)(?:"+pattern+r")(?!\w)",text,re.I):
        key=normalized(hit.group())
        if key in DICTIONARY_ALIAS_MAP and key!=normalized(identity) and " " not in key and key not in FIRST_NAME_KEYS:
            # « Știrbei » seul renvoie à Barbu ; un autre prénom explicite
            # devant ce patronyme conserve en revanche son identité distincte.
            preceding=re.search(r"([^\W\d_]+)\s+$",text[:hit.start()])
            if preceding and normalized(preceding[1]) in FIRST_NAME_KEYS:
                continue
        yield hit


def merge_leonard_mentions(entries, video_id=None):
    """Fusionner les variantes explicites, et le prénom seul pour la fiche confirmée."""
    canonical="Léonard de Vinci"
    def full(p):
        return spoken_identity(p.get("name",""))==canonical
    def short(p):
        return normalized(p.get("name",""))=="leonard"
    full_entries=[p for p in entries if full(p)]
    # Si un autre documentaire évoque un Léonard, son prénom seul demeure distinct.
    if not full_entries:return list(entries)
    include_short=video_id=="QsYOzIgUcSY"
    matches=[p for p in entries if full(p) or (include_short and short(p))]
    original=next((p for p in full_entries if p.get("name")==canonical),full_entries[0])
    target=dict(original,name=canonical)
    for field in ("times","mentions","screen_times"):
        values={t for p in matches for t in (p.get(field) or []) if isinstance(t,(int,float)) and t>=0}
        if field in ("times","mentions"):
            values.update(t for p in matches for t in (p.get("times") or [])+(p.get("mentions") or []) if isinstance(t,(int,float)) and t>=0)
        if values or field in target:target[field]=sorted(values)
    target["aliases"]=list(dict.fromkeys(x for p in matches for x in [p.get("name","")]+(p.get("aliases") or []) if x and x!=canonical))
    result=[]
    added=False
    for p in entries:
        if full(p) or (include_short and short(p)):
            if not added:
                result.append(target)
                added=True
        else:result.append(p)
    return result


def ordinary_name_phrase(name,context):
    prefix=NOUN_BEFORE_PERSON.match(normalized(name))
    if not prefix:return False
    if normalized(name).startswith("victoire "):
        # Victoire est aussi un véritable prénom.
        pattern=re.escape(name)
        return bool(re.search(r"\bvictoire"+pattern[len("Victoire"):],context) or
                    re.search(r"\b(?:grande|petite|premiere|derniere|la|une|sa|cette)\s+"+pattern,context,re.I))
    return True


def normalize_spoken_entries(entries):
    """Réunir les variantes attestées et les compléments nominaux."""
    result=[]
    deferred=[]
    for raw in entries:
        p=dict(raw)
        name=p.get("name","")
        corrected=spoken_identity(repair_particle_name(name,p.get("context","")))
        if corrected!=name:
            p["name"]=corrected
            p["aliases"]=list(dict.fromkeys(p.get("aliases",[])+[name]))
        if p.get("name") in DICTIONARY_ALL_TIMES:
            p["times"]=sorted({t for t in (p.get("times") or [])+(p.get("mentions") or []) if isinstance(t,(int,float)) and t>=0})
        prefix=NOUN_BEFORE_PERSON.match(normalized(name))
        if prefix and ordinary_name_phrase(name,p.get("context","")):
            tail=name[prefix.end():].strip()
            context=p.get("context","")
            # Ne rattacher un fragment royal qu'à un numéro réellement attesté.
            if tail:
                m=re.search(r"(?<!\w)"+re.escape(tail)+r"\s+(1(?:er|re)|[IVX]+(?:er|re|e)?)(?!\w)",context,re.I)
                if m:
                    target=format_regnal_name(tail+" "+m[1])
                    if regnal_number(target):
                        p["name"]=target
                        deferred.append(p)
            continue
        result.append(p)
    for p in deferred:
        key=name_identity_key(p["name"])
        targets=[x for x in result if name_identity_key(x.get("name",""))==key]
        if targets:
            target=targets[0]
            target["times"]=sorted(set(person_times(target)+person_times(p)))
            target["mentions"]=sorted(set(target.get("mentions",[])+p.get("mentions",[])+target["times"]))
        else:
            result.append(p)
    return result


@lru_cache(maxsize=8)
def exclusion_patterns(exclusions):
    return tuple(re.compile(r"(?<!\w)"+dictionary_literal_pattern(value)+r"(?!\w)")
                 for value in exclusions)


def mask_dictionary_exclusions(text):
    """Masquer uniquement les occurrences interdites, à longueur inchangée."""
    if not DICTIONARY_EXCLUSIONS or not text:return text
    plain=[];positions=[]
    for i,char in enumerate(text):
        for c in normalized(char):
            plain.append(c);positions.append(i)
    key="".join(plain)
    matches=[(positions[m.start()],positions[m.end()-1]+1)
             for pattern in exclusion_patterns(DICTIONARY_EXCLUSIONS)
             for m in pattern.finditer(key)]
    if not matches:return text
    chars=list(text)
    for start,end in matches:
        while end<len(text) and unicodedata.combining(text[end]):end+=1
        for i in range(start,end):
            if not chars[i].isspace():chars[i]="."
    return "".join(chars)


def masked_person_segments(segments):
    """Traiter aussi les expressions coupées entre deux sous-titres proches."""
    if not DICTIONARY_EXCLUSIONS:return segments
    result=[]
    start=0
    while start<len(segments):
        end=start+1
        while end<len(segments):
            a,b=segments[end-1]["time"],segments[end]["time"]
            if a is not None and b is not None and not 0<=b-a<=30:break
            end+=1
        masked=mask_dictionary_exclusions(" ".join(seg["text"] for seg in segments[start:end]))
        pos=0
        for seg in segments[start:end]:
            length=len(seg["text"])
            result.append({**seg,"text":masked[pos:pos+length]})
            pos+=length+1
        start=end
    return result


def role_in_same_sentence(text,offset,role):
    """Le titre doit être attesté du même côté d'une ponctuation forte."""
    if not role:return True
    # S. M. contient des points d'abréviation et reste un titre explicite.
    if normalized(role)=="sa majeste" and historical_role_before(text[max(0,offset-80):offset])=="Sa Majesté":
        return True
    before=re.split(r"[.!?;…]+",text[:offset])[-1]
    after=re.split(r"[.!?;…]+",text[offset:],maxsplit=1)[0]
    return name_match(before+after,role)


def person_context(record: dict) -> list[dict]:
    """Recherche les noms, rôles, phrases et repères exclusivement dans le texte."""
    original_segments = transcript_segments(record.get("transcript", ""))
    original_windows = person_analysis_windows(original_segments)
    segments = masked_person_segments(original_segments)
    windows = person_analysis_windows(segments)
    extra = re.split(r"[,;\n]+", record.get("extra_first_names", "") or "")
    dictionary = {normalized(x.strip()) for x in FIRST_NAMES + extra if x.strip() and not isolated_name_article(x) and unicodedata.normalize("NFC",x.strip()).casefold() not in EXCLUDED_NAME_SPELLINGS}
    # Un prénom à traits d'union est valide si chaque prénom qui le compose
    # figure dans le dictionnaire, même si la combinaison exacte est nouvelle.
    for segment in segments:
        for token in LOWER_NAME_TOKEN.finditer(segment["text"]):
            key=normalized(token.group())
            parts=key.split("-")
            if 2<=len(parts)<=4 and all(part in dictionary for part in parts):
                dictionary.add(key)
    compound_spans=[list(compound_name_mentions(text,dictionary)) for text in windows]
    particle_spans=[list(particle_name_mentions(text,dictionary)) for text in windows]
    regnal_spans=[{item[3]:item for item in historical_mentions(text,dictionary,len(seg["text"]))}
                  for text,seg in zip(windows,segments)]
    # Une seule lecture des occurrences reconnues par identité et par fenêtre.
    # Le coût reste maîtrisé lorsque le dictionnaire Excel s'agrandit.
    identity_spans=[[(hit,identity) for pattern,identity in SPOKEN_IDENTITIES
                      for hit in spoken_identity_mentions(text,pattern,identity)] for text in windows]
    known_identity_names={v for _,v in SPOKEN_IDENTITIES}
    people = {}
    rejected = {normalized(x) for x in ("Les", "Des", "Une", "Nous", "Encore", "Amazonie",
                "Guyane", "France", "Bonjour", "Aujourd’hui", "Ainsi", "Et", "Mais",
                "Cest", "C'est", "Amazone", "Nouragues", "Amérindiens")}
    role_alias = {"ethnootaniste": "ethnobotaniste", "architect": "architecte"}
    def add(name, index, role="", explicit=False, source="texte", context=None, offset=None):
        previous=segments[index-1]["text"] if index and (segments[index]["time"] is None or segments[index-1]["time"] is None or 0<=segments[index]["time"]-segments[index-1]["time"]<=30) else ""
        if offset is not None and not name_start_allowed(windows[index],offset,previous):return
        name = " ".join(name.strip(" .,;:!?").split())
        if offset is not None:
            for hit in TITLED_PERSON_RE.finditer(windows[index]):
                if not titled_person_parts(hit.group()):continue
                if hit.start()<=offset<hit.end():
                    if offset!=hit.start():return
                    name=titled_person_name(hit)
                    role=hit["title"].lower()
                    explicit=True
                    break
                if offset<hit.start()<offset+len(name):
                    name=name[:hit.start()-offset].strip()
        if offset is not None:
            for start,end,full in particle_spans[index]:
                if start<=offset<end:
                    if offset!=start:return
                    name=full
                    break
        if normalized(name) in DICTIONARY_SHORT_ALIASES and offset is not None:
            # Ne pas transformer le fragment d'un autre nom complet.
            # Laisser également les souverains numérotés à la règle de règne.
            if regnal_spans[index].get(offset):
                name=regnal_spans[index][offset][0]
            else:
                full=re.match(NAME,windows[index][offset:])
                if full and normalized(full.group())!="vlad":name=full.group()
                for start,end,compound in compound_spans[index]:
                    if start==offset:
                        name=compound
                        break
        canonical=spoken_identity(name)
        # Les noms composés et les variantes ne doivent pas créer de fragments.
        if offset is not None:
            for hit,identity in identity_spans[index]:
                if hit.start()<=offset<hit.end():
                    if offset!=hit.start():return
                    canonical=identity
                    break
        name=canonical
        if offset is not None and canonical not in known_identity_names:
            royal=regnal_spans[index].get(offset)
            if royal:
                name,royal_role,explicit,_=royal
                role=royal_role or role
            else:
                for start,item in regnal_spans[index].items():
                    if offset==regnal_nickname_start(windows[index],start,item[0]):return
                for start,end,full in compound_spans[index]:
                    if start<=offset<end:
                        if offset!=start:return
                        # La règle à particule est plus complète que les seuls prénoms.
                        if not any(ps==offset for ps,_,_ in particle_spans[index]):name=full
                        break
                # Un nombre suivi d'une unité n'est pas un numéro de règne.
                if regnal_number(name) and arabic_regnal_token(name.split()[1]) is not None:
                    if re.match(r"\s+(?:ans?|ann[ée]es?|mois|jours?|heures?|minutes?|secondes?|fois|enfants?|kilom[èe]tres?|m[èe]tres?|euros?)\b",windows[index][offset+len(name):],re.I):
                        name=name.split()[0]
        if ordinary_name_phrase(name,windows[index]):return
        if spoken_interjection(name) or (name not in known_identity_names and unnamed_role_label(name,dictionary)):return
        name,title=(name,"") if name in known_identity_names else strip_person_title(name)
        role=title or role
        explicit=explicit or bool(title)
        # « architecte du château Carel Liman » : le complément désigne
        # l'édifice, tandis que le nom qui suit désigne la personne.
        if not role and offset is not None:
            prefix=windows[index][max(0,offset-100):offset]
            found=re.search(r"\b(?P<role>architecte|architect)\s+(?:(?:du|des|de la|de l['’]|de)\s*(?:ch[âa]teau(?:x)?|palais|[ée]difice|b[âa]timent|monument|projet|[ée]glise|cath[ée]drale|demeure|r[ée]sidence)\s+)?$",prefix,re.I)
            if found:
                role=found["role"].lower()
                explicit=True
        # Un sous-titre n'est pas forcément une phrase : si le titre se
        # termine juste avant la coupure, conserver le lien sans ponctuation.
        if not role and offset is not None and previous and not windows[index][:offset].strip():
            prefix=previous+" "
            preceding=historical_role_before(prefix)
            found=re.search(rf"\b(?P<role>{ROLE_WORDS})\s+(?:(?:jeune|vieux|vieille|futur(?:e)?)\s+)?$",prefix,re.I)
            role=preceding or (found["role"].lower() if found else "")
            if role:
                explicit=True
                context=original_segments[index-1]["text"]+" "+original_segments[index]["text"]
        # Même si une règle plus permissive ou le modèle a proposé un rôle,
        # ne jamais importer un titre provenant d'une autre phrase.
        if role and offset is not None:
            prefix=previous+" " if previous else ""
            if not role_in_same_sentence(prefix+windows[index],len(prefix)+offset,role):
                role=""
        if name.islower():name=display_name_case(name)
        name=format_regnal_name(name)
        if name and unicodedata.normalize("NFC",name.split()[0]).casefold() in EXCLUDED_NAME_SPELLINGS:return
        if not name or isolated_name_article(name) or blocked_name_fragment(name) or contextual_nonperson(name,windows[index],offset) or len(name) > 85 or normalized(name.split()[0]) in rejected:
            return
        if not any(ch.islower() for ch in name) or ROLE_RE.fullmatch(name):
            return
        key = normalized(name)
        entry = people.setdefault(key, {"name": name, "role": "", "context": "", "times": [],
                                        "mentions": [], "aliases": [], "explicit": False,
                                        "_best": -1, "_role_times": [], "_indexes": [], "_first_position": (index,offset if offset is not None else 10**9)})
        entry["_first_position"]=min(entry["_first_position"],(index,offset if offset is not None else 10**9))
        seg = segments[index]
        sec = seg["time"]
        if index not in entry["_indexes"]:
            entry["_indexes"].append(index)
        if sec is not None and sec not in entry["mentions"]:
            entry["mentions"].append(sec)
        if (explicit or not entry["times"]) and sec is not None and sec not in entry["times"]:
            entry["times"].append(sec)
        if role and sec is not None:
            entry["_role_times"].append(sec)
        if role and not entry["role"]:
            entry["role"] = role_alias.get(role.lower(), role.lower())
        # Priorité aux phrases de présentation contenant une fonction explicite.
        rank = 3 if role else 2 if explicit else 1
        if rank > entry["_best"]:
            entry["context"] = context if context is not None else original_segments[index]["text"]
            entry["_best"] = rank
        entry["explicit"] = entry["explicit"] or explicit

    special_by_index={}
    for idx, seg in enumerate(segments):
        text = windows[idx]
        core = seg["text"]
        limit=len(core)
        def context_for(name,role=""):
            if name_match(core,name) and (not role or name_match(core,role)):
                return original_segments[idx]["text"]
            return original_windows[idx]
        for hit,identity in identity_spans[idx]:
                if hit.start()<limit:
                    alias_role=""
                    if identity=="Dracula":
                        title=re.search(r"\b(comte)\s+$",text[max(0,hit.start()-50):hit.start()],re.I)
                        if title:alias_role=title[1].lower()
                    if identity=="Auguste-Félix-Charles de Beaupoil":
                        preceding=text[max(0,hit.start()-110):hit.start()]
                        if re.search(r"\bdiplomate\s+(?:le\s+)?(?:comte\s+de\s+saint[\s-]+aulaire,?\s+)?$",preceding,re.I):
                            alias_role="diplomate"
                        elif normalized(hit.group()).startswith("comte "):
                            alias_role="comte"
                    add(identity,idx,role=alias_role,explicit=True,source="variante attestée",context=original_segments[idx]["text"],offset=hit.start())
        for start,end,full in particle_spans[idx]:
            if start<limit:
                add(full,idx,source="nom à particule",context=context_for(full),offset=start)
        for start,end,full in compound_spans[idx]:
            if start<limit:
                add(full,idx,source="prénoms consécutifs",context=context_for(full),offset=start)
        for hit in TITLED_PERSON_RE.finditer(text):
            if hit.start()<limit and titled_person_parts(hit.group()):
                add(titled_person_name(hit),idx,hit["title"].lower(),True,
                    source="titre de civilité ou de noblesse",context=context_for(hit.group()),offset=hit.start())
        for title in re.finditer(rf"(?<!\w)(?:s\.\s*m\.|sa majest[ée])\s+(?P<given>{LOWER_NAME_TOKEN.pattern})",text,re.I):
            offset=title.start("given")
            if offset<limit and normalized(title["given"]) in dictionary:
                add(display_name_case(title["given"]),idx,"Sa Majesté",True,context=original_segments[idx]["text"],offset=offset)
        for title in re.finditer(rf"\b(?P<role>{ROLE_WORDS})\s+(?:(?:jeune|vieux|vieille|futur(?:e)?)\s+)?(?P<given>{LOWER_NAME_TOKEN.pattern})",text,re.I):
            offset=title.start("given")
            if offset>=limit or normalized(title["given"]) not in dictionary:continue
            add(display_name_case(title["given"]),idx,title["role"].lower(),True,
                context=context_for(title["given"],title["role"]),offset=offset)
        special=list(historical_special_mentions(text,dictionary,limit))+list(regnal_spans[idx].values())
        special_by_index[idx]={item[3]:item for item in special}
        special_offsets=set(special_by_index[idx])
        for name,role,explicit,offset in special:
            add(name,idx,role,explicit,source="titre historique",context=context_for(name,role),offset=offset)
        for name,role,explicit,offset in lowercase_name_candidates(text,dictionary,start_limit=limit):
            if offset not in special_offsets:
                add(name,idx,role,explicit,source="prénom minuscule",context=context_for(name,role),offset=offset)
        for pattern in PEOPLE_RULES:
            for m in pattern.finditer(text):
                if m.start("name")>=limit or m.start("name") in special_offsets:continue
                role = m.groupdict().get("role") or ""
                if pattern is PEOPLE_RULES[0] and unsupported_title(m.group("name"),role,dictionary):continue
                if pattern is PEOPLE_RULES[2] and normalized(m.group("name").split()[0]) not in dictionary:
                    continue
                if not role:
                    tail = text[m.end():m.end()+100]
                    found = re.match(r"[\s,]*(?i:je suis|I am|qui est|est)\s+(?:(?i:un|une|le|la|a|an)\s+)?"+ROLE,tail)
                    role = found.group("role") if found else ""
                add(m.group("name"),idx,role,True,context=context_for(m.group("name"),role),offset=m.start("name"))
        for word in re.finditer(NAME_WORD,text):
            if word.start()>=limit:break
            if normalized(word.group()) not in dictionary or word.start() in special_offsets:continue
            fragment=text[word.start():]
            direct=PEOPLE_RULES[0].match(fragment)
            if direct:
                add(direct.group("name"),idx,direct.group("role"),True,context=context_for(direct.group("name"),direct.group("role")),offset=word.start())
            else:
                full_match=re.match(NAME,fragment)
                candidate=full_match.group() if full_match else word.group()
                add(candidate,idx,source="prénom",context=context_for(candidate),offset=word.start())

    for idx,name,offset in isolated_nlp_entities(record.get("language",""),tuple(windows)):
        if offset<len(segments[idx]["text"]):
            context=original_segments[idx]["text"] if offset+len(name)<=len(segments[idx]["text"]) else original_windows[idx]
            special_match=special_by_index.get(idx,{}).get(offset)
            if special_match:
                name,role,explicit,_=special_match
                add(name,idx,role,explicit,source="spaCy",context=context,offset=offset)
            else:
                add(name,idx,source="spaCy",context=context,offset=offset)

    def combine(full, part, possible=False):
        if regnal_number(full["name"]) and regnal_number(full["name"])==regnal_number(part["name"]):
            own,other=full["name"].split(),part["name"].split()
            if arabic_regnal_token(other[1]) is not None and arabic_regnal_token(own[1]) is None:
                own[1]=other[1];full["name"]=" ".join(own)
        full["_first_position"]=min(full.get("_first_position",(10**9,10**9)),part.get("_first_position",(10**9,10**9)))
        if part["name"] != full["name"] and part["name"] not in full["aliases"]:
            full["aliases"].append(part["name"])
        for alias in part["aliases"]:
            if alias not in full["aliases"]:
                full["aliases"].append(alias)
        for field in ("mentions", "times", "_role_times", "_indexes"):
            full[field] = sorted(set(full[field] + part[field]))
        if part["_best"] > full["_best"]:
            full["context"] = part["context"]
            full["_best"] = part["_best"]
        if not full["role"] and part["role"]:
            full["role"] = part["role"]
        full["explicit"] = full["explicit"] or part["explicit"]
        if possible:
            full["possible_aliases"] = True

    # Le modèle peut proposer un nom tronqué au même passage. Ne fusionne
    # que les fragments préfixes ayant exactement le même contexte temporel.
    for key in list(people):
        part=people.get(key)
        if not part or len(part["name"].split())<2:continue
        matched=[full for full in people.values() if full is not part
                 and normalized(full["name"]).startswith(key+" ")
                 and set(part["_indexes"]).issubset(full["_indexes"])]
        if len(matched)==1:
            combine(matched[0],part)
            del people[key]

    for key in list(people):
        part=people.get(key)
        if not part or not regnal_number(part["name"]):continue
        pwords=part["name"].split()
        if len(pwords)!=2:continue
        matched=[full for full in people.values() if full is not part
                 and regnal_number(full["name"])==regnal_number(part["name"])
                 and normalized(full["name"].split()[0])==normalized(pwords[0])
                 and len(full["name"].split())>2
                 and set(part["_indexes"]).issubset(full["_indexes"])]
        if len(matched)==1:
            combine(matched[0],part)
            del people[key]

    # Le dernier patronyme n'est pas une nouvelle personne lorsqu'il
    # commence exactement le segment qui complète un nom déjà détecté.
    # Supprimer seulement les fragments dont toutes les occurrences sont
    # des continuations attestées ; conserver les mentions indépendantes.
    continuations={}
    continuation_targets={}
    for full in list(people.values()):
        words=normalized(full["name"]).split()
        if len(words)<2:continue
        for idx in full["_indexes"]:
            if idx+1>=len(segments):continue
            core=normalized(segments[idx]["text"])
            following=normalized(segments[idx+1]["text"])
            for split in range(1,len(words)):
                prefix=" ".join(words[:split])
                suffix=" ".join(words[split:])
                if (re.search(r"(?<!\w)"+re.escape(prefix)+r"$",core)
                    and re.match(re.escape(suffix)+r"(?!\w)",following)
                    and name_match(windows[idx],full["name"])):
                    continuations.setdefault(suffix,set()).add(idx+1)
                    continuation_targets.setdefault(suffix,set()).add(normalized(full["name"]))
    for key,indexes in continuations.items():
        part=people.get(key)
        if part and set(part["_indexes"]).issubset(indexes):
            targets=[people[k] for k in continuation_targets.get(key,set()) if k in people and k!=key]
            if len(targets)==1:
                combine(targets[0],part)
                del people[key]

    # Un patronyme qui est aussi un prénom ne crée pas une autre personne
    # lorsque toutes ses occurrences sont contenues dans le même nom complet.
    for key in list(people):
        part=people.get(key)
        if not part or len(part["name"].split())!=1:continue
        matched=[full for full in people.values() if full is not part
                 and normalized(full["name"]).endswith(" "+key)
                 and set(part["_indexes"]).issubset(full["_indexes"])]
        if len(matched)==1 and all(
            len(re.findall(r"(?<!\w)"+re.escape(key)+r"(?!\w)",normalized(segments[i]["text"])))==1
            and name_match(windows[i],matched[0]["name"]) for i in part["_indexes"]):
            combine(matched[0],part)
            del people[key]

    # Les prénoms seuls peuvent être rattachés à un nom complet uniquement
    # s'il n'existe pas plusieurs personnes portant le même prénom.
    for key in list(people):
        entry = people.get(key)
        if not entry or len(entry["name"].split()) != 1:
            continue
        choices = [other for other in people.values() if other is not entry and
                   len(other["name"].split()) > 1 and normalized(other["name"].split()[0]) == key]
        if len(choices) == 1:
            combine(choices[0], entry)
            del people[key]

    # Recherche prudente des variantes phonétiques d'un prénom. Un rapprochement
    # n'est proposé qu'à proximité de mentions, avec un seul nom complet plausible.
    # Les formes originales sont conservées et signalées comme incertaines.
    def near(a, b):
        if a["mentions"] and b["mentions"]:
            return min(abs(t-u) for t in a["mentions"] for u in b["mentions"]) <= 90
        return min(abs(t-u) for t in a["_indexes"] for u in b["_indexes"]) <= 12
    def similar(word, names):
        key = normalized(word)
        return len(key) >= 5 and any(len(other) >= 5 and key[:3] == other[:3] and
                    SequenceMatcher(None, key, other).ratio() >= .69 for other in names)
    def variants_for(entry):
        return [normalized(entry["name"].split()[0])] + [normalized(alias.split()[0]) for alias in entry["aliases"]]
    for key in list(people):
        part = people.get(key)
        if not part or len(part["name"].split()) != 1:
            continue
        candidates = [full for full in people.values() if full is not part
                      and len(full["name"].split()) > 1 and similar(part["name"], variants_for(full))
                      and near(part, full)
                      and (not full["role"] or not part["role"] or full["role"] == part["role"])]
        if len(candidates) == 1:
            combine(candidates[0], part, possible=True)
            del people[key]

    # Un prénom mal transcrit peut être absent du dictionnaire et du modèle spaCy.
    # Si une forme capitalisée revient et ressemble à un prénom déjà reconnu,
    # recherche un lien de proximité avant de proposer une variante.
    known = set(people)
    known.update(normalized(alias) for entry in people.values() for alias in entry["aliases"])
    unknown = {}
    for idx, seg in enumerate(segments):
        for m in re.finditer(NAME_WORD, seg["text"]):
            if any(start<m.start()<end for start,end,_ in compound_spans[idx]+particle_spans[idx]):continue
            word = m.group()
            key = normalized(word)
            if key not in known and key not in rejected and len(key) >= 5 and name_start_allowed(seg["text"],m.start()) and not contextual_nonperson(word,seg["text"],m.start()):
                unknown.setdefault(key, {"name": word, "indexes": []})["indexes"].append(idx)
    for item in unknown.values():
        idxs = sorted(set(item["indexes"]))
        if len(idxs) < 2:
            continue
        times = [segments[i]["time"] for i in idxs if segments[i]["time"] is not None]
        part = {"name": item["name"], "role": "", "context": "", "aliases": [], "mentions": times,
                "times": [times[0]] if times else [], "_role_times": [], "_indexes": idxs,
                "_best": 0, "explicit": False}
        candidates = [full for full in people.values() if len(full["name"].split()) > 1
                      and similar(part["name"], variants_for(full)) and near(part,full)]
        if len(candidates) == 1:
            combine(candidates[0],part,possible=True)

    output = list(people.values())
    for item in output:
        item["mentions"] = sorted(set(item["mentions"]))
        # Le premier repère et les moments de présentation sont privilégiés.
        first = item["mentions"][:1]
        item["times"] = sorted(set(first + item["_role_times"] + (item["mentions"] if regnal_number(item["name"]) or item["name"] in DICTIONARY_ALL_TIMES else item["times"][:2])))
        for field in ("_best", "_role_times", "_indexes"):
            item.pop(field, None)
    output.sort(key=lambda i: (min(i["times"] or i["mentions"] or [10**9]),i.get("_first_position",(10**9,10**9)),not i["explicit"],i["name"]))
    for item in output:item.pop("_first_position",None)
    return deduplicate_people(merge_leonard_mentions(output,record.get("id")))[:80]



# Compatibilité avec les anciennes fiches contenant des mentions visuelles.
# Aucun nouveau traitement d'image n'est lancé.
def merge_screen_people(spoken,screen):
    entries=[dict(p) for p in spoken]
    for visual in screen:
        name=visual["name"]; key=normalized(name)
        first=normalized(name.split()[0])
        candidates=[]
        for i,p in enumerate(entries):
            other=normalized(p["name"])
            same_first=other.split()[0]==first
            if other==key or name_identity_key(p["name"])==name_identity_key(name):
                candidates.append((3,i))
            elif regnal_number(p["name"]) or regnal_number(name):
                # Les formes numérotées sont arbitrées après réunion de toutes
                # les sources, sans fusion phonétique de numéros différents.
                continue
            elif same_first and len(other.split())==1 and any(abs(a-b)<=10 for a in person_times(p) for b in visual.get("times",[])):
                candidates.append((1,i))
            elif same_first and SequenceMatcher(None,other,key).ratio()>=.90 and any(abs(a-b)<=10 for a in person_times(p) for b in visual.get("times",[])):
                candidates.append((2,i))
        candidates.sort(reverse=True)
        if candidates and (len(candidates)==1 or candidates[0][0]>candidates[1][0]):
            i=candidates[0][1]; original=entries[i]
            aliases=list(dict.fromkeys(original.get("aliases",[])+([original["name"]] if original["name"]!=name else [])))
            times=sorted(set((original.get("times") or [])+visual["times"]))
            # Assure au moins un lien vers le bandeau même si le nom a été dit souvent.
            visual_first=visual["times"][0]
            kept=times
            entries[i]={**original,**visual,"context":original.get("context",""),
                        "role":visual["role"] if visual.get("screen_role") else original.get("role",visual["role"]),
                        "times":kept,"mentions":sorted(set(original.get("mentions",[])+visual["mentions"])),
                        "aliases":aliases}
        else:entries.append(dict(visual))
    return sorted(entries,key=lambda p:(min(p.get("times") or [10**9]),p["name"]))


def people_signature_for(record):
    return hashlib.sha256(json.dumps(["people-v62-role-phrase",DICTIONARY_REVISION,record.get("transcript",""),record.get("language",""),
                                record.get("extra_first_names","")],ensure_ascii=False,sort_keys=True).encode("utf-8")).hexdigest()


def people_need_refresh(record):
    return bool(record.get("people_analysis_stale") or (record.get("transcript") and record.get("people_signature")!=people_signature_for(record)))


def ensure_people(record):
    signature=people_signature_for(record)
    if record.get("people_signature") != signature:
        entries = person_context(record)
        record["person_details"] = entries
        record["people"] = [item["name"] for item in entries]
        record["people_signature"] = signature
        record["people_note"] = "Noms et fonctions déduits des présentations de la vidéo ; les transcriptions automatiques peuvent déformer les noms."
    return record.get("person_details", [])


def person_candidates(record: dict) -> tuple[list[str], str]:
    ensure_people(record)
    return record["people"], record["people_note"]


STORE_SHEET="_Eclaireur"
STORE_VERSION="Eclaireur-Excel-1"

def packed_record(record):
    raw=json.dumps(record,ensure_ascii=False,allow_nan=False,separators=(",",":")).encode()
    return base64.b64encode(zlib.compress(raw)).decode("ascii")

def apply_ocr_rows(records,rows):
    """Les colonnes A, C et D de la feuille OCR sont modifiables."""
    import datetime as dt
    texts={r["id"]:[] for r in records}
    for i,cells in enumerate(rows,2):
        vid,_,stamp,body,_=cells[:5]
        if body is None or not str(body).strip():continue
        if vid not in texts:raise ValueError(f"OCR ligne {i} : ID vidéo inconnu.")
        if isinstance(stamp,dt.time):
            stamp=stamp.strftime("%H:%M:%S")
        stamp=str(stamp or "").strip()
        if stamp and not re.fullmatch(r"(?:[0-9]+:)?[0-9]+:[0-5][0-9]",stamp):
            raise ValueError(f"OCR ligne {i} : utilisez m:ss ou h:mm:ss.")
        prefix=f"[{clock(timestamp_seconds(stamp))}] " if stamp else ""
        for part in str(body).splitlines():
            if part.strip():texts[vid].append(prefix+part.strip())
    count=set()
    for r in records:
        lines=texts[r["id"]]
        lines.sort(key=lambda t:timestamp_seconds(t.split("]",1)[0].lstrip("[")))
        text="\n".join(lines)
        previous=r.get("ocr_transcript") or ""
        previous_visible=ocr_record_text(r)
        if text==previous_visible:continue
        cleaned=normalize_manual_ocr(text) if r.get("ocr_text_manually_edited") else ocr_lines(text)
        if cleaned==previous_visible:
            r["ocr_transcript"]=cleaned
            count.add(r["id"])
            continue
        text=cleaned
        r.update(ocr_transcript=text,ocr_people=[],ocr_state="manual",ocr_note="Transcription éditée dans Excel.")
        r["ocr_people"]=recover_screen_people(r)
        count.add(r["id"])
    return count


def read_excel_records(path, import_edits=False):
    from openpyxl import load_workbook
    wb=load_workbook(path,read_only=True)
    try:
        if STORE_SHEET not in wb.sheetnames:
            expected={"Vidéos","Personnes","Mots-clés","Publications","Autres vidéos","Transcriptions","Descriptions"}
            if set(wb.sheetnames)!=expected:
                raise ValueError("Format du classeur inconnu. Aucun remplacement.")
            return None
        rows=wb[STORE_SHEET].values
        signature,count,digest,*_=next(rows)
        if signature!=STORE_VERSION:raise ValueError("Version Excel non prise en charge.")
        blocks={}
        for vid,num,part in rows:
            parts=blocks.setdefault(vid,[])
            if num!=len(parts)+1:raise ValueError("Partie de fiche absente.")
            parts.append(part)
        records=[]
        check=hashlib.sha256()
        for vid,parts in blocks.items():
            data="".join(parts)
            check.update(data.encode("ascii"))
            record=json.loads(zlib.decompress(base64.b64decode(data,validate=True)))
            if record["id"]!=vid or not ID_PATTERN.fullmatch(vid):raise ValueError("Identifiant invalide.")
            records.append(record)
        if count!=len(records) or digest!=check.hexdigest():raise ValueError("Classeur incomplet.")
        if import_edits:
            if "Transcription OCR" not in wb.sheetnames:raise ValueError("Onglet Transcription OCR absent.")
            sheet=wb["Transcription OCR"]
            if list(next(sheet.values))[:5]!=["ID vidéo","Titre","Horodatage","Texte à l’écran","Lien vidéo"]:
                raise ValueError("En-têtes OCR modifiés. Rétablissez les colonnes d’origine.")
            return records,apply_ocr_rows(records,sheet.iter_rows(min_row=2,max_col=5,values_only=True))
        return records
    finally:wb.close()

def migrate_library():
    from openpyxl import load_workbook
    with LIBRARY_EXPORT_LOCK:
        legacy=LIBRARY_XLSX.exists()
        if legacy and read_excel_records(LIBRARY_XLSX) is not None:return None
        if not DB.exists():
            if legacy:raise ValueError("Ancien export Excel détecté. Placez la base eclaireur.sqlite3 à côté du script pour la première conversion.")
            export_library_excel([])
            return None
        conn=sqlite3.connect(DB.resolve().as_uri()+"?mode=ro",uri=True)
        try:
            records=[]
            for vid,stamp,raw in conn.execute("SELECT id,saved_at,data FROM videos ORDER BY saved_at DESC"):
                r=json.loads(raw)
                if vid!=r.get("id") or not ID_PATTERN.fullmatch(vid):raise ValueError("Fiche SQLite invalide.")
                r.setdefault("saved_at",stamp)
                records.append(r)
        finally:conn.close()
        if legacy:
            wb=load_workbook(LIBRARY_XLSX,read_only=True)
            try:
                ids={row[0] for row in wb["Vidéos"].iter_rows(min_row=2,values_only=True) if row[0]}
                if ids-{r["id"] for r in records}:raise ValueError("Des vidéos Excel sont absentes de SQLite. Migration arrêtée pour les préserver.")
            finally:wb.close()
            folder=LIBRARY_XLSX.parent/"Archives_Eclaireur"
            folder.mkdir(exist_ok=True)
            shutil.copy2(LIBRARY_XLSX,folder/("export_"+datetime.now().strftime("%Y%m%d_%H%M%S_%f")+".xlsx"))
        export_library_excel(records)
        return len(records)

def excel_sheet_member(archive,sheet_name):
    from xml.etree import ElementTree as ET
    import posixpath
    book=ET.fromstring(archive.read("xl/workbook.xml"))
    rels=ET.fromstring(archive.read("xl/_rels/workbook.xml.rels"))
    for sheet in book.iter():
        if sheet.tag.rsplit("}",1)[-1]!="sheet" or sheet.get("name")!=sheet_name:continue
        rel_id=next((v for k,v in sheet.attrib.items() if k.endswith("}id")),None)
        for rel in rels:
            if rel.get("Id")==rel_id:
                target=rel.get("Target","")
                if rel.get("TargetMode")=="External":raise ValueError("Feuille Excel externe non prise en charge.")
                member=target.lstrip("/") if target.startswith("/") else posixpath.normpath(posixpath.join("xl",target))
                if member not in archive.namelist():raise ValueError("Feuille Excel introuvable.")
                return member
    raise ValueError(f"Onglet Excel manquant : {sheet_name}")


def excel_store_signature(path):
    # La feuille Dictionnaire peut changer sans changer une seule fiche.
    # Le cache des 105 vidéos dépend uniquement des données de la feuille masquée.
    from zipfile import ZipFile
    with ZipFile(path) as book:
        member=excel_sheet_member(book,STORE_SHEET)
        signature=[(member,book.getinfo(member).CRC,book.getinfo(member).file_size)]
        if "xl/sharedStrings.xml" in book.namelist():
            info=book.getinfo("xl/sharedStrings.xml")
            signature.append((info.filename,info.CRC,info.file_size))
        return tuple(signature)


@st.cache_data(show_spinner=False,max_entries=3)
def cached_library_records(path,store_signature):
    records=read_excel_records(path)
    if records is None:raise ValueError("Conversion Excel nécessaire.")
    return records


def load_library():
    with LIBRARY_EXPORT_LOCK:
        return cached_library_records(str(LIBRARY_XLSX.resolve()),excel_store_signature(LIBRARY_XLSX))

def save_record(record,dictionary_rows=None):
    with LIBRARY_EXPORT_LOCK:
        correct_bramly(record)
        stored={**record,"saved_at":datetime.now().isoformat(timespec="microseconds")}
        records=[item for item in load_library() if item["id"]!=stored["id"]]
        export_library_excel([stored]+records,dictionary_override=dictionary_rows)
        record["saved_at"]=stored["saved_at"]

def remove_record(vid):
    with LIBRARY_EXPORT_LOCK:
        export_library_excel([r for r in load_library() if r["id"]!=vid])

CLEANUP_TAG="eclaireur-v10-under-900s"

def cleanup_already_done(path):
    if not path.exists():
        return False
    from zipfile import ZipFile
    with ZipFile(path) as book:
        return ("docProps/core.xml" in book.namelist() and
                CLEANUP_TAG.encode() in book.read("docProps/core.xml"))


def export_library_excel(records, destination=None, dictionary_override=None, only_sheets=None):
    """Classeur autonome. Les feuilles visibles sont régénérées depuis les fiches complètes."""
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Font, PatternFill
    from openpyxl.utils import get_column_letter
    from openpyxl.cell.cell import ILLEGAL_CHARACTERS_RE
    destination=Path(destination or LIBRARY_XLSX)
    original_stamp=workbook_file_stamp(destination)
    dictionary_rows=read_dictionary_rows(destination) if dictionary_override is None else tuple(dictionary_override)
    parse_dictionary_rows(dictionary_rows)
    professions=read_professions(destination)
    wb=Workbook()
    if cleanup_already_done(destination):
        wb.properties.keywords=CLEANUP_TAG
    wb.remove(wb.active)
    row_counters={}
    def sheet(name, headers, widths):
        ws=wb.create_sheet(name)
        ws.append(headers)
        row_counters[name]=1
        for cell in ws[1]:
            cell.font=Font(bold=True,color="FFFFFF")
            cell.fill=PatternFill("solid",fgColor="283B60")
            cell.alignment=Alignment(vertical="center",wrap_text=True)
        ws.row_dimensions[1].height=30
        ws.freeze_panes="B2"
        for index,width in enumerate(widths,1):
            ws.column_dimensions[get_column_letter(index)].width=width
        return ws
    def add(ws, values, links=None):
        row_counters[ws.title]+=1
        row=row_counters[ws.title]
        for i,value in enumerate(values,1):
            cell=ws.cell(row,i)
            if isinstance(value,str):
                cell.value=ILLEGAL_CHARACTERS_RE.sub("",value)[:32767]
                cell.data_type="s" # never interpret external titles/transcripts as Excel formulas
            else:
                cell.value=value
            if isinstance(value,date):
                cell.number_format="dd/mm/yyyy" if not isinstance(value,datetime) else "dd/mm/yyyy hh:mm"
            cell.alignment=Alignment(vertical="top",wrap_text=True)
        for i,target in (links or {}).items():
            if isinstance(target,str) and target.startswith(("https://","http://")):
                cell=ws.cell(row,i)
                cell.hyperlink=target
                cell.font=Font(color="2059A5",underline="single")
    def excel_date(value):
        return iso_date(value) or str(value or "")
    def chunks(text):
        text=str(text or "")
        return [text[i:i+30000] for i in range(0,len(text),30000)] or [""]
    videos=sheet("Vidéos",["ID vidéo","Titre","Chaîne","Date de référence","Mise en ligne","Lien YouTube","Enregistrée le","Période historique","Dates du personnage du titre","Durée"],[16,65,28,21,21,45,24,24,29,16])
    persons=sheet("Personnes",["ID vidéo","Nom","Fonction","Extrait","Horodatage","Lien vidéo","Recherche Google","Naissance","Décès","Source dates"],[16,30,30,80,17,48,40,22,22,45])
    keys=sheet("Mots-clés",["ID vidéo","Mot-clé","Occurrences","Hashtag"],[16,38,16,14])
    papers=sheet("Publications",["ID vidéo","Période","Titre","Auteurs","Date","Revue","DOI"],[16,19,70,42,18,35,48])
    related=sheet("Autres vidéos",["ID vidéo source","Titre","Chaîne","Date","Lien YouTube","Lien avec le sujet"],[20,70,30,20,45,40])
    trans=sheet("Transcriptions",["ID vidéo","Horodatage","Texte","Lien vidéo"],[16,16,105,48])
    ocr=sheet("Transcription OCR",["ID vidéo","Titre","Horodatage","Texte à l’écran","Lien vidéo"],[17,46,16,85,23])
    ocr.sheet_properties.tabColor="198477"
    ocr.freeze_panes="D2"
    ocr.sheet_view.showGridLines=False
    for cell in ocr[1]:cell.fill=PatternFill("solid",fgColor="12665D")
    desc=sheet("Descriptions",["ID vidéo","Partie","Description"],[16,12,110])
    write_dictionary_sheet(wb,dictionary_rows)
    write_professions(wb,professions)
    for record in records:
        vid=str(record.get("id",""))
        if not ID_PATTERN.fullmatch(vid):continue
        url=watch_url(vid)
        saved=record.get("saved_at","")
        try:saved=datetime.fromisoformat(saved).replace(tzinfo=None)
        except (ValueError,TypeError):pass
        displayed=display_people(record) if only_sheets is None or {"Vidéos","Personnes"}&set(only_sheets) else []
        if only_sheets is None or "Vidéos" in only_sheets:
            period=historical_period_data(record,displayed)
            add(videos,[vid,record.get("title",""),record.get("channel",""),excel_date(record.get("date")),
                        excel_date(record.get("upload_date") or (record.get("date") if record.get("date_source")=="upload" else "")),url,saved,period.get("label",""),period.get("dates","")],{6:url})
            seconds=duration_seconds(record.get("duration"))
            if seconds:
                duration_cell=videos.cell(row_counters["Vidéos"],10,seconds/86400)
                duration_cell.number_format="[hh]:mm:ss"
        for person in (displayed if only_sheets is None or "Personnes" in only_sheets else []):
            name=str(person.get("name",""))
            google=person_google_url(person)
            life=person_life_data(record,person)
            times=person.get("times") or person.get("mentions") or [None]
            for sec in times:
                valid=isinstance(sec,(int,float)) and sec>=0
                play=url+"&t="+str(int(sec))+"s" if valid else ""
                add(persons,[vid,name,visible_person_role(person.get("screen_role") or person.get("role")),
                    person.get("context") or person.get("screen_text",""),clock(sec) if valid else "",play,google,life_date_label(life.get("birth")),life_date_label(life.get("death")),life.get("url","")],{6:play,7:google,10:life.get("url","")})
        for kw in (display_keywords(record) if only_sheets is None or "Mots-clés" in only_sheets else []):
            add(keys,[vid,kw.get("term",""),kw.get("count",0),"Oui" if kw.get("hashtag") else ""])
        for category,field in ((("Récentes","recent"),("Antérieures","older")) if only_sheets is None or "Publications" in only_sheets else []):
            for paper in sorted(record.get(field,[]),key=publication_date_key,reverse=True):
                doi=str(paper.get("doi") or "")
                add(papers,[vid,category,paper.get("title",""),paper.get("authors",""),excel_date(paper.get("date")),paper.get("journal",""),doi],{7:"https://doi.org/"+quote(doi,safe="/") if doi else ""})
        for item in (sort_related_dates(record.get("related",[])) if only_sheets is None or "Autres vidéos" in only_sheets else []):
            rid=str(item.get("id",""))
            if not ID_PATTERN.fullmatch(rid):continue
            rurl=watch_url(rid)
            add(related,[vid,item.get("title",""),item.get("channel",""),related_date_label(item),rurl,item.get("reason","")],{5:rurl})
        for segment in (transcript_segments(record.get("transcript","")) if only_sheets is None or "Transcriptions" in only_sheets else []):
            sec=segment["time"]
            play=url+"&t="+str(sec)+"s" if sec is not None else ""
            for part in chunks(segment["text"]):
                add(trans,[vid,clock(sec) if sec is not None else "",part,play],{4:play})
        for line in (ocr_record_text(record).splitlines() if only_sheets is None or "Transcription OCR" in only_sheets else []):
            if not line.strip():continue
            match=re.match(r"^\[(\d+(?::\d{2}){1,2})\]\s*(.*)$",line)
            stamp,text=match.groups() if match else ("",line)
            target=url+"&t="+str(timestamp_seconds(stamp))+"s" if stamp else url
            for part in chunks(text):
                add(ocr,[vid,record.get("title",""),stamp,part,"Voir le passage" if stamp else "Voir la vidéo"],{5:target})
                row=ocr.max_row
                ocr.cell(row,3).number_format="@"
                ocr.row_dimensions[row].height=34
                for c in ocr[row]:
                    c.alignment=Alignment(vertical="center",wrap_text=True)
                    if row%2==0:c.fill=PatternFill("solid",fgColor="EAF5F3")
        for i,part in enumerate(chunks(record.get("description","")) if only_sheets is None or "Descriptions" in only_sheets else [],1):
            if part:add(desc,[vid,i,part])
    for ws in wb:
        if ws.title!=DICTIONARY_SHEET:ws.auto_filter.ref=ws.dimensions
    wb.active=ocr
    store=wb.create_sheet(STORE_SHEET)
    store.sheet_state="veryHidden"
    store.append([STORE_VERSION,len(records),""])
    digest=hashlib.sha256()
    for record in records:
        data=packed_record(record)
        digest.update(data.encode("ascii"))
        for num,part in enumerate(chunks(data),1):
            store.append([record["id"],num,part])
            store.cell(store.max_row,3).data_type="s"
    store["C1"]=digest.hexdigest()
    # Fichier temporaire sur le même disque, remplacement atomique. Si Excel
    # verrouille le fichier sous Windows, la précédente copie reste intacte.
    fd,tmp=tempfile.mkstemp(prefix=".eclaireur_",suffix=".xlsx",dir=str(destination.parent))
    os.close(fd)
    try:
        wb.save(tmp)
        if read_excel_records(tmp)!=json.loads(json.dumps(records,ensure_ascii=False)):
            raise ValueError("Échec du contrôle de relecture Excel.")
        if read_dictionary_rows(tmp)!=dictionary_rows or read_professions(tmp)!=professions:
            raise ValueError("Échec du contrôle du dictionnaire Excel.")
        if workbook_file_stamp(destination)!=original_stamp:
            raise ValueError("Le classeur a changé pendant l'enregistrement. Réessayez.")
        os.replace(tmp,destination)
        if destination.resolve()==LIBRARY_XLSX.resolve():
            # Excel a été relu et remplacé : l'envoi GitHub est indépendant.
            # Un incident réseau ne doit ni bloquer ni déclarer cette écriture perdue.
            try:schedule_excel_backup()
            except Exception as exc:GH_STATE["error"]=f"Excel enregistré, GitHub non lancé ({type(exc).__name__})."
    finally:
        wb.close()
        Path(tmp).unlink(missing_ok=True)
    return destination



class FastExcelUnsupported(Exception):
    """Le fichier ne suit pas le format généré par Éclaireur : ne pas le modifier partiellement."""


# Les mises à jour partielles ne chargent jamais en mémoire les centaines de
# milliers de cellules. Les grosses feuilles décompressées sont lues via mmap.
_FAST_ROW=re.compile(rb'<row r="(\d+)"[^>]*>.*?</row>',re.S)
_FAST_LINK=re.compile(rb'<hyperlink\s[^>]*?/>')
_FAST_REL=re.compile(rb'<Relationship\s[^>]*?/>')
_FAST_ROW_REF=re.compile(rb'(<(?:row|c) r=")([A-Z]*)(\d+)(")')
_FAST_CELL_STYLE=re.compile(rb'(<c\b[^>]*?\bs=")(\d+)(")')


def fast_copy_range(data,out,start,end):
    while start<end:
        stop=min(end,start+1024*1024)
        out.write(data[start:stop]);start=stop


def fast_mapped_member(archive,member):
    """Contexte de lecture bornée, même pour une feuille XML de 200 Mo."""
    from contextlib import contextmanager
    import mmap
    @contextmanager
    def opened():
        with tempfile.TemporaryFile(dir=str(LIBRARY_XLSX.parent)) as file:
            with archive.open(member) as inp:shutil.copyfileobj(inp,file,1024*1024)
            file.flush()
            if file.tell()==0:raise FastExcelUnsupported("Partie XML vide.")
            with mmap.mmap(file.fileno(),0,access=mmap.ACCESS_READ) as data:
                yield data
    return opened()


def fast_style_map(old,new):
    from xml.etree import ElementTree as ET
    def signature(node):
        return (node.tag.rsplit("}",1)[-1],tuple(sorted(node.attrib.items())),node.text or "",
                tuple(signature(x) for x in node))
    def styles(raw):
        root=ET.fromstring(raw);ns={"m":root.tag.split("}")[0][1:]}
        groups={kind:[signature(x) for x in root.find("m:"+kind,ns)]
                for kind in ("fonts","fills","borders")}
        fmts={int(x.get("numFmtId")):x.get("formatCode") for x in root.findall("m:numFmts/m:numFmt",ns)}
        result=[]
        for xf in root.find("m:cellXfs",ns):
            attrs=dict(xf.attrib)
            for attr,kind in (("fontId","fonts"),("fillId","fills"),("borderId","borders")):
                attrs[attr]=groups[kind][int(attrs.get(attr,0))]
            fmt=int(attrs.get("numFmtId",0));attrs["numFmtId"]=fmts.get(fmt,fmt)
            result.append((tuple(sorted(attrs.items())),tuple(signature(x) for x in xf)))
        return result
    originals={sig:i for i,sig in enumerate(styles(old))}
    return {i:originals[sig] for i,sig in enumerate(styles(new)) if sig in originals}


def fast_rebase_row(row,offset,style_map=None):
    if offset:
        row=_FAST_ROW_REF.sub(lambda m:m[1]+m[2]+str(int(m[3])+offset).encode()+m[4],row)
    if style_map is not None:
        def remap(m):
            old=int(m[2])
            if old not in style_map:raise FastExcelUnsupported("Nouveau style Excel non disponible dans le classeur.")
            return m[1]+str(style_map[old]).encode()+m[3]
        row=_FAST_CELL_STYLE.sub(remap,row)
    return row


def fast_relationship_member(member):
    import posixpath
    directory,name=posixpath.split(member)
    return posixpath.join(directory,"_rels",name+".rels")


def fast_dimension(raw,max_row):
    # Le format natif utilise une étendue A1:<colonne><dernière ligne>.
    pattern=rb'(<(?:dimension|autoFilter) ref="A1:[A-Z]+)\d+(")'
    return re.sub(pattern,lambda m:m[1]+str(max_row).encode()+m[2],raw)


def fast_sheet_plan(source,small,member,small_member,vid,style_map,require_row=False):
    """Plan borné en mémoire : les seules cellules nouvelles proviennent d'un export d'une fiche."""
    small_raw=small.read(small_member)
    small_rows=[m.group() for m in _FAST_ROW.finditer(small_raw) if int(m[1])>1]
    small_rels=fast_relationship_member(small_member)
    rel_raw=small.read(small_rels) if small_rels in small.namelist() else b""
    with fast_mapped_member(source,member) as raw:
        sheet_begin=raw.find(b"<sheetData>");sheet_end=raw.find(b"</sheetData>")
        if sheet_begin<0 or sheet_end<0:raise FastExcelUnsupported("Format de feuille différent.")
        sheet_begin+=len(b"<sheetData>")
        header=raw[:sheet_begin]
        dim=re.search(rb'<dimension ref="A1:[A-Z]+(\d+)"/>',header)
        if not dim:raise FastExcelUnsupported("Dimensions Excel non standard.")
        max_row=int(dim[1])
        id_pattern=re.compile(rb'<row r="(\d+)"[^>]*><c r="A\1"[^>]*><is><t(?: [^>]*)?>'+re.escape(vid.encode("ascii"))+rb'</t></is></c>')
        matches=list(id_pattern.finditer(raw,sheet_begin,sheet_end))
        if require_row and not matches:raise FastExcelUnsupported("Fiche absente de la feuille visible.")
        if matches:
            first=int(matches[0][1]);last=int(matches[-1][1])
            if len(matches)!=last-first+1:raise FastExcelUnsupported("Les lignes de la fiche ne sont plus contiguës.")
            begin=matches[0].start();end=raw.find(b"</row>",matches[-1].end(),sheet_end)
            if end<0:raise FastExcelUnsupported("Ligne Excel incomplète.")
            end+=len(b"</row>")
        else:first=max_row+1;last=max_row;begin=end=sheet_end
        delta=len(small_rows)-len(matches)
        if max_row+delta>1048576:raise ValueError("Nombre maximal de lignes Excel dépassé.")
    # Chaque nouvelle relation a un identifiant unique. Les relations des autres
    # fiches restent exactement les mêmes, même si leurs numéros de ligne bougent.
    prefix=("rIdEcl"+os.urandom(8).hex()+"_").encode()
    link_map={}
    new_rels=[]
    for hit in _FAST_REL.finditer(rel_raw):
        entry=hit.group();rel=re.search(rb'\bId="([^"]+)"',entry)
        if not rel:raise FastExcelUnsupported("Relation Excel inconnue.")
        old=rel[1];new=prefix+old;link_map[old]=new
        new_rels.append(entry[:rel.start(1)]+new+entry[rel.end(1):])
    new_links=[]
    for hit in _FAST_LINK.finditer(small_raw):
        entry=hit.group()
        ref=re.search(rb'\bref="([A-Z]+)(\d+)"',entry)
        rid=re.search(rb'\br:id="([^"]+)"',entry)
        if not ref or not rid or rid[1] not in link_map:raise FastExcelUnsupported("Lien Excel non standard.")
        entry=entry[:rid.start(1)]+link_map[rid[1]]+entry[rid.end(1):]
        ref=re.search(rb'\bref="([A-Z]+)(\d+)"',entry)
        entry=entry[:ref.start(2)]+str(int(ref[2])+first-2).encode()+entry[ref.end(2):]
        new_links.append(entry)
    return {"first":first,"last":last,"begin":begin,"end":end,"data_begin":sheet_begin,
            "data_end":sheet_end,"delta":delta,"max_row":max_row+delta,
            "rows":[fast_rebase_row(row,first-2,style_map) for row in small_rows],
            "links":new_links,"rels":new_rels,"removed":set()}


def fast_write_sheet(source,member,out,plan):
    with fast_mapped_member(source,member) as raw:
        first,last,delta=plan["first"],plan["last"],plan["delta"]
        out.write(fast_dimension(raw[:plan["data_begin"]],plan["max_row"]))
        fast_copy_range(raw,out,plan["data_begin"],plan["begin"])
        for row in plan["rows"]:out.write(row)
        pos=plan["end"];stop=plan["data_end"]
        if delta:
            buffer=bytearray()
            for match in _FAST_ROW.finditer(raw,pos,stop):
                if raw[pos:match.start()].strip():raise FastExcelUnsupported("Structure des lignes Excel non reconnue.")
                buffer.extend(fast_rebase_row(match.group(),delta))
                pos=match.end()
                if len(buffer)>1024*1024:out.write(buffer);buffer.clear()
            if buffer:out.write(buffer)
            if raw[pos:stop].strip():raise FastExcelUnsupported("Fin de feuille non reconnue.")
        else:fast_copy_range(raw,out,pos,stop)
        links_start=raw.find(b"<hyperlinks>",stop)
        links_end=raw.find(b"</hyperlinks>",stop)
        if links_start<0:
            if links_end>=0:raise FastExcelUnsupported("Section de liens incomplète.")
            # La feuille sans lien peut en recevoir (un prénom ajouté, par exemple).
            where=raw.find(b"<pageMargins",stop)
            if where<0:raise FastExcelUnsupported("Fin de feuille non standard.")
            out.write(fast_dimension(raw[stop:where],plan["max_row"]))
            if plan["links"]:out.write(b"<hyperlinks>"+b"".join(plan["links"])+b"</hyperlinks>")
            fast_copy_range(raw,out,where,len(raw))
            return
        if links_end<links_start:raise FastExcelUnsupported("Section de liens incomplète.")
        begin=links_start+len(b"<hyperlinks>")
        out.write(fast_dimension(raw[stop:begin],plan["max_row"]))
        # Copier les grands blocs inchangés, pas un write() par ancien lien.
        cursor=begin;inserted=False;buffer=bytearray()
        def flush():
            if buffer:out.write(buffer);buffer.clear()
        for hit in _FAST_LINK.finditer(raw,begin,links_end):
            entry=hit.group()
            ref=re.search(rb'\bref="([A-Z]+)(\d+)"',entry)
            rid=re.search(rb'\br:id="([^"]+)"',entry)
            if not ref or not rid:raise FastExcelUnsupported("Lien de feuille non standard.")
            row=int(ref[2])
            if not inserted and row>=first:
                flush();fast_copy_range(raw,out,cursor,hit.start())
                out.write(b"".join(plan["links"]));cursor=hit.start();inserted=True
            if first<=row<=last:
                flush();fast_copy_range(raw,out,cursor,hit.start())
                plan["removed"].add(rid[1]);cursor=hit.end()
            elif delta and row>last:
                if cursor!=hit.start():
                    flush();fast_copy_range(raw,out,cursor,hit.start())
                buffer.extend(entry[:ref.start(2)]+str(row+delta).encode()+entry[ref.end(2):])
                cursor=hit.end()
                if len(buffer)>1024*1024:flush()
        flush();fast_copy_range(raw,out,cursor,links_end)
        if not inserted:out.write(b"".join(plan["links"]))
        fast_copy_range(raw,out,links_end,len(raw))


def fast_write_relationships(source,member,out,plan):
    if member not in source.namelist():
        if plan["removed"]:raise FastExcelUnsupported("Relations de liens absentes.")
        out.write(b'<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'+b"".join(plan["rels"])+b"</Relationships>")
        return
    with fast_mapped_member(source,member) as raw:
        stop=raw.rfind(b"</Relationships>")
        if stop<0:raise FastExcelUnsupported("Fichier de relations non standard.")
        cursor=0;removed=set()
        if plan["removed"]:
            for hit in _FAST_REL.finditer(raw,0,stop):
                rid=re.search(rb'\bId="([^"]+)"',hit.group())
                if rid and rid[1] in plan["removed"]:
                    fast_copy_range(raw,out,cursor,hit.start())
                    cursor=hit.end();removed.add(rid[1])
        if removed!=plan["removed"]:raise FastExcelUnsupported("Relations d'origine manquantes.")
        fast_copy_range(raw,out,cursor,stop)
        out.write(b"".join(plan["rels"]))
        fast_copy_range(raw,out,stop,len(raw))


def fast_store_xml(raw,records):
    """Recalcul du contrôle d'intégrité de la base cachée, sans réexport des autres feuilles."""
    digest=hashlib.sha256();body=bytearray();row=2
    for record in records:
        data=packed_record(record);digest.update(data.encode("ascii"))
        for index,pos in enumerate(range(0,len(data),30000),1):
            part=data[pos:pos+30000]
            body.extend(f'<row r="{row}"><c r="A{row}" t="inlineStr"><is><t>{record["id"]}</t></is></c><c r="B{row}" t="n"><v>{index}</v></c><c r="C{row}" t="inlineStr"><is><t>{part}</t></is></c></row>'.encode("ascii"))
            row+=1
    header=f'<row r="1"><c r="A1" t="inlineStr"><is><t>{STORE_VERSION}</t></is></c><c r="B1" t="n"><v>{len(records)}</v></c><c r="C1" t="inlineStr"><is><t>{digest.hexdigest()}</t></is></c></row>'.encode("ascii")
    start=raw.find(b"<sheetData>");end=raw.find(b"</sheetData>")
    if start<0 or end<0:raise FastExcelUnsupported("Base Excel non standard.")
    return fast_dimension(raw[:start],row-1)+b"<sheetData>"+header+body+raw[end:]



def transcript_cell_delta(previous,record):
    """Si les horaires et le nombre de cellules restent les mêmes, modifier uniquement les C concernées."""
    from openpyxl.cell.cell import ILLEGAL_CHARACTERS_RE
    def rows(r):
        for seg in transcript_segments(r.get("transcript","")):
            text=seg["text"]
            for pos in range(0,len(text),30000):
                yield seg["time"],ILLEGAL_CHARACTERS_RE.sub("",text[pos:pos+30000])
    old=list(rows(previous));new=list(rows(record))
    if len(old)!=len(new) or any(a[0]!=b[0] for a,b in zip(old,new)):return None
    return len(old),[(i,a[1],b[1]) for i,(a,b) in enumerate(zip(old,new)) if a[1]!=b[1]]


def fast_write_transcript_delta(source,member,out,record,delta):
    from xml.etree import ElementTree as ET
    count,changes=delta
    with fast_mapped_member(source,member) as raw:
        begin=raw.find(b"<sheetData>");end=raw.find(b"</sheetData>")
        if begin<0 or end<0:raise FastExcelUnsupported("Feuille de transcription non standard.")
        vid=record["id"].encode("ascii")
        pattern=re.compile(rb'<row r="(\d+)"[^>]*><c r="A\1"[^>]*><is><t(?: [^>]*)?>'+re.escape(vid)+rb'</t></is></c>')
        matches=list(pattern.finditer(raw,begin,end))
        if len(matches)!=count:raise FastExcelUnsupported("Le nombre de lignes visibles diffère de la fiche.")
        cursor=0
        for index,old,new in changes:
            row=matches[index];row_end=raw.find(b"</row>",row.end(),end)
            if row_end<0:raise FastExcelUnsupported("Ligne de transcription incomplète.")
            cell_pattern=re.compile(rb'<c r="C'+row[1]+rb'"[^>]*>.*?</c>',re.S)
            cell=cell_pattern.search(raw,row.end(),row_end)
            if not cell:raise FastExcelUnsupported("Cellule de transcription absente.")
            original=ET.fromstring(cell.group())
            text="".join(node.text or "" for node in original.iter("t"))
            if text!=old:raise ValueError("Le texte de la feuille Excel a changé depuis son ouverture. Sauvegarde annulée pour éviter un écrasement.")
            style=original.get("s")
            style_attr=f' s="{style}"' if style else ""
            escaped=html.escape(new,quote=False)
            space=' xml:space="preserve"' if new!=new.strip() else ""
            replacement=f'<c r="C{row[1].decode()}"{style_attr} t="inlineStr"><is><t{space}>{escaped}</t></is></c>'.encode("ascii","xmlcharrefreplace")
            fast_copy_range(raw,out,cursor,cell.start());out.write(replacement);cursor=cell.end()
        fast_copy_range(raw,out,cursor,len(raw))


def save_edited_record(record,status,kind="transcript"):
    """Écrire uniquement la vidéo éditée + les feuilles nécessaires, avec validation atomique."""
    from zipfile import ZipFile,ZIP_DEFLATED
    path=LIBRARY_XLSX
    with LIBRARY_EXPORT_LOCK:
        stamp=workbook_file_stamp(path)
        # Relecture du catalogue complet caché (compressé), pas des 105 transcriptions visibles.
        records=load_library()
        previous=next((x for x in records if x["id"]==record["id"]),None)
        if previous is None:
            save_record(record);return
        if previous.get("saved_at","")!=record.get("saved_at",""):
            raise ValueError("La fiche a été modifiée depuis son ouverture. Rouvrez la dernière version avant de sauvegarder.")
        correct_bramly(record)
        stored={**record,"saved_at":datetime.now().isoformat(timespec="microseconds")}
        expected=[stored if r["id"]==stored["id"] else r for r in records]
        sheets={
            "transcript_only":["Vidéos","Transcriptions"],
            "people":["Vidéos","Personnes","Mots-clés"],
            "ocr":["Vidéos","Personnes","Mots-clés","Transcription OCR"],
            "transcript":["Vidéos","Personnes","Mots-clés","Transcriptions"]
        }[kind]
        direct_delta=transcript_cell_delta(previous,stored) if kind=="transcript_only" else None
        if direct_delta is not None:sheets.remove("Transcriptions")
        with tempfile.TemporaryDirectory(prefix=".eclaireur_edit_",dir=str(path.parent)) as folder:
            small_path=Path(folder)/"single.xlsx";new_path=Path(folder)/"updated.xlsx"
            try:
                # Réutiliser exactement le même générateur de cellules pour cette seule fiche.
                export_library_excel([stored],destination=small_path,dictionary_override=read_dictionary_rows(path),only_sheets=sheets)
                with ZipFile(path) as source,ZipFile(small_path) as small:
                    if "xl/sharedStrings.xml" in source.namelist():
                        raise FastExcelUnsupported("Le classeur a été réenregistré par un autre logiciel.")
                    if len(source.namelist())!=len(set(source.namelist())):raise FastExcelUnsupported("Entrées ZIP dupliquées.")
                    style_map=fast_style_map(source.read("xl/styles.xml"),small.read("xl/styles.xml"))
                    plans={}
                    for name in sheets:
                        member=excel_sheet_member(source,name);mini=excel_sheet_member(small,name)
                        plans[member]=fast_sheet_plan(source,small,member,mini,stored["id"],style_map,
                            require_row=name=="Vidéos" or (name=="Transcriptions" and bool(previous.get("transcript","").strip())))
                    rel_plans={fast_relationship_member(member):plan for member,plan in plans.items()}
                    store=excel_sheet_member(source,STORE_SHEET)
                    delta_member=excel_sheet_member(source,"Transcriptions") if direct_delta is not None and direct_delta[1] else None
                    changed=set(plans)|set(rel_plans)|{store}
                    if delta_member:changed.add(delta_member)
                    original={info.filename:(info.CRC,info.file_size) for info in source.infolist()}
                    present=set(original)
                    with ZipFile(new_path,"w",compression=ZIP_DEFLATED,compresslevel=1,allowZip64=True) as target:
                        target.comment=source.comment
                        # Les feuilles doivent précéder leurs relations afin de connaître les liens supprimés.
                        if delta_member:
                            with target.open(delta_member,"w",force_zip64=True) as out:fast_write_transcript_delta(source,delta_member,out,stored,direct_delta)
                        for member,plan in plans.items():
                            with target.open(member,"w",force_zip64=True) as out:fast_write_sheet(source,member,out,plan)
                        for member,plan in rel_plans.items():
                            if member in present or plan["rels"]:
                                with target.open(member,"w",force_zip64=True) as out:fast_write_relationships(source,member,out,plan)
                        target.writestr(store,fast_store_xml(source.read(store),expected))
                        for info in source.infolist():
                            if info.filename in changed:continue
                            new_info=copy.copy(info)
                            if hasattr(new_info,"compress_level"):new_info.compress_level=1
                            elif hasattr(new_info,"_compresslevel"):new_info._compresslevel=1
                            with source.open(info) as inp,target.open(new_info,"w",force_zip64=info.file_size>=2**31) as out:
                                shutil.copyfileobj(inp,out,1024*1024)
                with status["lock"]:status["text"]="Vérification de la fiche Excel…"
                with ZipFile(new_path) as checked:
                    now={info.filename:(info.CRC,info.file_size) for info in checked.infolist()}
                    if any(now.get(name)!=sig for name,sig in original.items() if name not in changed):
                        raise ValueError("Une feuille non concernée a changé ; écriture annulée.")
                    if set(now)-present-set(rel_plans) or present-set(now):
                        raise ValueError("Structure Excel modifiée ; écriture annulée.")
                if read_excel_records(new_path)!=json.loads(json.dumps(expected,ensure_ascii=False)):
                    raise ValueError("Contrôle du catalogue après sauvegarde en échec.")
                if workbook_file_stamp(path)!=stamp:
                    raise ValueError("Le classeur a changé pendant l'enregistrement. Réessayez.")
                os.replace(new_path,path)
                record["saved_at"]=stored["saved_at"]
                try:schedule_excel_backup()
                except Exception as exc:GH_STATE["error"]=f"Excel enregistré, GitHub non lancé ({type(exc).__name__})."
            except FastExcelUnsupported as exc:
                # Les formats externes (p.ex. chaînes partagées) utilisent l'export
                # éprouvé plutôt qu'une modification XML incertaine.
                print(f"Éclaireur : export complet nécessaire ({exc})",file=sys.stderr,flush=True)
                with status["lock"]:status["text"]="Format Excel modifié : export complet nécessaire…"
                save_record(record)


def iso_date(value: str) -> date | None:
    try:
        return date.fromisoformat(value)
    except (ValueError, TypeError):
        return None


MONTHS_FR = ["janvier", "février", "mars", "avril", "mai", "juin",
             "juillet", "août", "septembre", "octobre", "novembre", "décembre"]
DATE_PRECISIONS = ["Inconnue", "Année seule", "Mois et année", "Date complète"]


RELATED_STOP = set(normalized(x) for x in ("""
absolument assez avoir avait avons ainsi alors après avant aussi aujourd'hui autre
mais bien ouais faut faut-il premiers premières voit voit-on allez allons
sais sait avons avez avait avaient peut-être beaucoup mème complètement
certainement naturellement naturel effectivement exactement évidemment finalement
devient deviennent devient donc simplement effectivement surtout vraiment
reperer repérer reperes repères premier première fait faire

autres beaucoup bon bonne certaines certains chose choses combien comme comment
complètement compris côté coup d'abord déjà depuis derrière dessus dessous
devant donc dont droit encore ensemble enfin ensuite entre environ être étaient
était été fait faire faits façon fois fort vraiment grand grande grandes grands
ici il y a jamais jour jours jusque là laquelle lequel lesquels longtemps lors
maintenant même merci mieux milliers millions moment monde notamment nouveau
nouvelle non oui on peut peu plein plutôt pourquoi premier première presque
puis puisque quand quelque quelques quelqu'un quelle quelles quoi raconter
regarder regardez reste rien savez selon seul seule simplement sinon surtout
temps tant tellement tenir toujours très trouver trouvé trouve toute tous
va vais vont vers voir voilà voulez vraiment vu vue vues
chose homme hommes gens personne personnes peuple peuples oublié oubliée
vidéo documentaire histoire épisode reportage reportage enquête enquêtes
c'est qu'il d'une d'un s'est n'est l'on c'était j'ai je n'ai
would could should been being they them their there here these those
some many much really also just like know think right good people
time years year going said says about into because thing things
""".split())) | {normalized(x) for x in STOPWORDS}


def related_tokens(text, exclude=()):
    banned = RELATED_STOP | set(exclude)
    return [word for word in re.findall(r"[^\W\d_]+", normalized(text)) if len(word) >= 4
            and word not in banned and not word.isnumeric()]


def topic_key(word: str) -> str:
    word = normalized(word).rstrip("s")
    return word[:6] if len(word) > 6 else word


def related_queries(record: dict, people: list[dict]) -> dict:
    """Requêtes construites à partir du sujet réel et des personnes, sans résultat préétabli."""
    names = {normalized(word) for p in people for word in p["name"].split()}
    names |= FIRST_NAME_KEYS
    anchors = list(dict.fromkeys(related_tokens(" ".join(x["term"] for x in record.get("manual_keywords",[]) or [])+" "+record.get("terms",""), names) +
                                 related_tokens(keywords(record.get("title","")), names)))[:4]
    # Fréquence dans plusieurs segments : évite qu'un seul passage domine.
    counts = Counter()
    pairs = Counter()
    actual = {}
    chunks = transcript_segments(record.get("transcript",""))
    for seg in chunks:
        words = related_tokens(seg["text"], names)
        keys = [topic_key(w) for w in words]
        for word,key in zip(words,keys):
            actual.setdefault(key,word)
        counts.update(set(keys))
        pairs.update(set(zip(keys,keys[1:])))
    anchor_keys = {topic_key(w) for w in anchors}
    inferred = [normalized(x["term"]) for x in display_keywords(record) if (x.get("count",0)>=2 or x.get("manual")) and topic_key(x["term"]) not in anchor_keys]
    topics = list(dict.fromkeys(inferred + [actual[k] for k,n in counts.most_common(18) if n>=2 and k not in anchor_keys]))
    # Une expression récurrente de deux mots ajoute du contexte à la recherche.
    pair_words = []
    for (a,b),count in pairs.most_common(10):
        if count>=2 and a!=b and a not in anchor_keys and b not in anchor_keys:
            pair_words=[actual[a],actual[b]]
            break
    if not anchors:
        anchors=topics[:2]
    selected=[]
    used=set()
    def push(query, kind, name=""):
        query=" ".join(query.split()).strip()
        key=normalized(query)
        if query and key not in used and len(query)>=4:
            used.add(key)
            selected.append({"query":query,"kind":kind,"name":name})
    if anchors:
        push(" ".join(anchors[:2]+topics[:2]), "sujet")
        push(" ".join(anchors[:2]+(pair_words or topics[2:4])),"sujet")
    # Les noms complets et les rôles explicites sont plus discriminants.
    full_names=[p for p in people if len(p.get("name","").split())>=2]
    full_names.sort(key=lambda p: (not p.get("explicit",False),p.get("times") or [10**9]))
    for person in full_names[:3]:
        # Ajoute le domaine pour éviter les homonymes.
        push(" ".join([person["name"]]+anchors[:1]), "personne", person["name"])
    if not full_names:
        for person in people[:2]:
            role=person.get("role","")
            if role and not role.startswith("Rôle non"):
                push(" ".join([person["name"],role]+anchors[:1]),"sujet")
    if len(selected)<2 and anchors:
        push(" ".join(anchors),"sujet")
    return {"queries":selected[:5],"anchors":anchors,"topics":topics[:12]}


SEARCH_RESULTS_JS = r"""() => {
  const clean=s=>String(s||'').replace(/\s+/g,' ').trim();
  const text=v=>{
    if(typeof v==='string')return clean(v);
    if(!v||typeof v!=='object')return '';
    if(v.simpleText)return clean(v.simpleText);
    if(v.content)return text(v.content);
    if(Array.isArray(v.runs))return clean(v.runs.map(r=>r.text||'').join(''));
    if(v.text)return text(v.text);
    return '';
  };
  const cleanTitle=v=>{
    const t=clean(v);
    if(!t||/^(\d{1,3}:\d{2}(?::\d{2})?)$/.test(t))return '';
    if(/(^\d{1,3}:\d{2})|(?:en cours de lecture|à regarder plus tard|ajouter à la file d['’]attente|watch later|add to queue|now playing)/i.test(t))return '';
    return t;
  };
  const out=[],byId=new Map();
  function add(id,title,channel,snippet,source,published){
    if(!id||!/^[-_A-Za-z0-9]{11}$/.test(id))return;
    title=cleanTitle(title);
    let old=byId.get(id);
    if(old){
      if(!old.title&&title){old.title=title;old.title_source=source}
      if(!old.channel&&channel)old.channel=clean(channel);
      if(!old.snippet&&snippet)old.snippet=clean(snippet).slice(0,350);
      if(!old.published_text&&published)old.published_text=clean(published);
      return;
    }
    const item={id,title,channel:clean(channel),snippet:clean(snippet).slice(0,350),title_source:source,published_text:clean(published)};
    byId.set(id,item);
    out.push(item);
  }

  // Les données déjà chargées par la page distinguent le titre de la miniature,
  // des contrôles de lecture, des badges de durée et des listes de lecture.
  const data=window.ytInitialData;
  const root=data?.contents?.twoColumnSearchResultsRenderer?.primaryContents||
             data?.contents?.singleColumnSearchResultsRenderer?.contents||data?.contents;
  const stack=root?[root]:[];
  let inspected=0;
  while(stack.length&&inspected++<15000&&out.length<20){
    const current=stack.pop();
    if(!current||typeof current!=='object')continue;
    const vr=current.videoRenderer;
    if(vr?.videoId){
      const snippets=(vr.detailedMetadataSnippets||[]).map(x=>text(x.snippetText)).join(' ');
      add(vr.videoId,text(vr.title),text(vr.ownerText||vr.longBylineText||vr.shortBylineText),
          snippets||text(vr.descriptionSnippet),'structured',text(vr.publishedTimeText));
    }
    const lock=current.lockupViewModel;
    if(lock?.contentId&&String(lock.contentType||'').includes('VIDEO')){
      const meta=lock.metadata?.lockupMetadataViewModel;
      const rows=meta?.metadata?.contentMetadataViewModel?.metadataRows||
                 meta?.metadata?.metadataRows||[];
      const channel=text(rows[0]?.metadataParts?.[0]?.text);
      const published=rows.flatMap(r=>(r.metadataParts||[]).map(p=>text(p.text))).find(t=>/il y a|ago|diffusé|streamed|premiere/i.test(t))||'';
      add(lock.contentId,text(meta?.title),channel,'','structured',published);
    }
    const children=Object.values(current);
    for(let i=children.length-1;i>=0;i--)
      if(children[i]&&typeof children[i]==='object')stack.push(children[i]);
  }

  // Repli DOM : l'URL de la miniature sert SEULEMENT à déterminer l'identifiant.
  // Le titre vient exclusivement d'un élément de titre, jamais de ce lien.
  for(const node of document.querySelectorAll('ytd-video-renderer, yt-lockup-view-model, ytd-rich-grid-media')){
    const titleEl=node.querySelector('a#video-title') ||
                  node.querySelector('a#video-title-link') ||
                  node.querySelector('a.yt-lockup-metadata-view-model__title') ||
                  node.querySelector('h3 a[href*="/watch"]') ||
                  node.querySelector('h3 .yt-lockup-metadata-view-model__title') ||
                  node.querySelector('.yt-lockup-metadata-view-model__title');
    const link=(titleEl?.href?titleEl:null) ||
               node.querySelector('a[href*="/watch?v="]') ||
               titleEl?.closest('a[href*="/watch"]');
    if(!link||!link.href)continue;
    let url;
    try{url=new URL(link.href,location.href)}catch(_){continue}
    const id=url.searchParams.get('v');
    const title=titleEl?cleanTitle(titleEl.getAttribute('title')||titleEl.innerText||titleEl.textContent):'';
    const channel=node.querySelector('ytd-channel-name a') ||
                  node.querySelector('#channel-name a') ||
                  node.querySelector('yt-lockup-metadata-view-model a[href^="/@"]') ||
                  node.querySelector('a[href^="/@"]');
    const desc=node.querySelector('.metadata-snippet-text') ||
               node.querySelector('#description-text');
    const published=[...node.querySelectorAll('#metadata-line span, .yt-content-metadata-view-model__metadata-text')].map(e=>clean(e.innerText||e.textContent)).find(t=>/il y a|ago|diffusé|streamed|premiere/i.test(t))||'';
    add(id,title,channel?.innerText,desc?.innerText,'dom',published);
    if(out.length>=20)break;
  }
  return out.slice(0,20);
}"""


def valid_video_title(title: str) -> bool:
    title = " ".join(str(title or "").split())
    if not title or re.fullmatch(r"\d{1,3}:\d{2}(?::\d{2})?",title):
        return False
    value=normalized(title)
    ui=("en cours de lecture","a regarder plus tard","ajouter a la file d'attente",
        "ajouter a la file d’attente","watch later","add to queue","now playing")
    if any(fragment in value for fragment in ui):
        return False
    return True


def resolve_related_metadata(candidates, original_id, verify_all=False):
    """Recoupe les titres manquants/douteux et, en dernier lieu, les vidéos
    retenues, avec les métadonnées publiques de YouTube (oEmbed)."""
    ids=[]
    for item in candidates:
        vid=str(item.get("id",""))
        if not ID_PATTERN.fullmatch(vid) or vid==original_id or vid in ids:
            continue
        if not item.get("title_verified") and (verify_all or not valid_video_title(item.get("title",""))):
            ids.append(vid)
    def lookup(vid):
        try:
            response=requests.get("https://www.youtube.com/oembed",params={"url":watch_url(vid),"format":"json"},timeout=5)
            response.raise_for_status()
            metadata=response.json()
            title=str(metadata.get("title") or "").strip()
            if valid_video_title(title):
                return vid,{"title":title,"channel":str(metadata.get("author_name") or ""),"title_verified":True}
        except (requests.RequestException,ValueError,TypeError):
            pass
        return vid,{}
    verified={}
    if ids:
        with ThreadPoolExecutor(max_workers=min(8,len(ids))) as pool:
            verified=dict(pool.map(lookup,ids[:40]))
    out=[]
    for item in candidates:
        updates=verified.get(item.get("id"),{})
        revised={**item,**{k:v for k,v in updates.items() if v}}
        if valid_video_title(revised.get("title","")):
            out.append(revised)
    return out


def related_browser_worker(queries: list[dict]) -> list[dict]:
    from selenium import webdriver
    from selenium.webdriver.chrome.options import Options
    from selenium.common.exceptions import TimeoutException
    options=Options()
    options.add_argument("--headless=new")
    options.add_argument("--window-size=1440,1000")
    options.add_argument("--lang=fr-FR")
    options.add_argument("--mute-audio")
    options.add_experimental_option("prefs", {"intl.accept_languages":"fr-FR,fr,en"})
    options.page_load_strategy="eager"
    driver=webdriver.Chrome(options=options)
    output=[]
    try:
        driver.set_page_load_timeout(12)
        driver.set_script_timeout(8)
        consent=re.compile(r"^(Tout refuser|Reject all|Refuser tout)$",re.I)
        for query in queries[:5]:
            phrase=str(query.get("query",""))[:180]
            if not phrase:
                continue
            try:
                driver.get("https://www.youtube.com/results?search_query="+quote(phrase)+"&hl=fr")
            except TimeoutException:
                pass
            deadline=time.monotonic()+9
            results=[]
            while time.monotonic()<deadline:
                if click_visible(driver,"button, [role='button']",consent):
                    time.sleep(.5)
                    continue
                results=browser_eval(driver,SEARCH_RESULTS_JS) or []
                if len(results)>=12:
                    break
                if results:
                    browser_eval(driver,"() => window.scrollBy(0, 650)")
                time.sleep(.4)
            for i,item in enumerate(results[:18]):
                output.append({**item,"query":phrase,"kind":query.get("kind","sujet"),
                               "person":query.get("name",""),"rank":i})
        return output
    finally:
        driver.quit()


def related_results_worker(queries: list[dict], timeout=125) -> list[dict]:
    if not queries:
        return []
    flags=getattr(subprocess,"CREATE_NO_WINDOW",0)
    result=subprocess.run([sys.executable,str(Path(__file__).resolve()),"--youtube-related"],
                          input=json.dumps(queries,ensure_ascii=True),capture_output=True,encoding="utf-8",
                          errors="replace",creationflags=flags,timeout=timeout)
    if result.returncode:
        raise RuntimeError("Recherche YouTube indisponible.")
    data=json.loads(result.stdout.strip().splitlines()[-1])
    if not isinstance(data,list):
        raise RuntimeError(data.get("error","Recherche YouTube indisponible."))
    return data


DISCOVERY_TOPICS = (
    "archéologie", "astronomie", "civilisations anciennes", "océans",
    "histoire de l'art", "biodiversité", "géologie", "exploration spatiale",
    "histoire des sciences", "anthropologie", "architecture", "climat",
    "physique", "chimie", "histoire médiévale", "grandes inventions", "préhistoire",
    "animaux sauvages", "géographie", "musique", "philosophie", "volcans",
    "forêts", "histoire contemporaine", "mathématiques", "cultures du monde",
    "médecine histoire", "patrimoine", "ethnologie", "expéditions scientifiques",
)


DISCOVERY_TTL = 7*24*3600


def discovery_rows(rows, max_age=None):
    now=time.time();unique={}
    for row in rows:
        if not isinstance(row,dict):continue
        vid=str(row.get("id",""))
        title=str(row.get("title",""))
        if not ID_PATTERN.fullmatch(vid) or not valid_video_title(title):continue
        cached=row.get("cached_at",now)
        if not isinstance(cached,(int,float)):continue
        if max_age is not None and not 0<=now-cached<=max_age:continue
        unique.setdefault(vid,{"id":vid,"title":title,"channel":str(row.get("channel","")),
                               "cached_at":cached})
    return list(unique.values())


def discovery_search_html(source):
    """Lit les vrais résultats HTML sans lancer Chrome ni ouvrir chaque vidéo."""
    match=re.search(r'(?:var\s+ytInitialData|window\[["\']ytInitialData["\']\]|\bytInitialData)\s*=\s*',source)
    if not match:return []
    data,_=json.JSONDecoder().raw_decode(source[match.end():].lstrip())
    def txt(v):
        if isinstance(v,str):return v
        if not isinstance(v,dict):return ""
        if isinstance(v.get("simpleText"),str):return v["simpleText"]
        if isinstance(v.get("content"),str):return v["content"]
        if isinstance(v.get("runs"),list):return "".join(str(x.get("text","")) for x in v["runs"] if isinstance(x,dict))
        if v.get("text"):return txt(v["text"])
        return ""
    root=data.get("contents",{})
    root=root.get("twoColumnSearchResultsRenderer",{}).get("primaryContents") or root.get("singleColumnSearchResultsRenderer",{}).get("contents") or root
    stack=[root];rows=[];count=0
    while stack and len(rows)<22 and count<20000:
        node=stack.pop();count+=1
        if isinstance(node,list):stack.extend(reversed(node));continue
        if not isinstance(node,dict):continue
        vr=node.get("videoRenderer")
        if isinstance(vr,dict):
            rows.append({"id":vr.get("videoId"),"title":txt(vr.get("title")),"channel":txt(vr.get("ownerText") or vr.get("longBylineText"))})
        lock=node.get("lockupViewModel")
        if isinstance(lock,dict) and "VIDEO" in str(lock.get("contentType","")) and "PLAYLIST" not in str(lock.get("contentType","")):
            meta=(lock.get("metadata") or {}).get("lockupMetadataViewModel",{})
            rows.append({"id":lock.get("contentId"),"title":txt(meta.get("title"))})
        stack.extend(reversed(list(node.values())))
    return discovery_rows(rows)


def discovery_http(topic):
    try:
        response=requests.get("https://www.youtube.com/results",
            params={"search_query":"documentaire "+topic+" français","hl":"fr"},
            headers={"User-Agent":"Mozilla/5.0","Accept-Language":"fr-FR,fr;q=0.9"},
            timeout=(4,6))
        response.raise_for_status()
        return discovery_search_html(response.text)
    except (requests.RequestException,ValueError,TypeError,AttributeError):return []


def fill_discovery_cache(previous):
    """Précharge plusieurs thèmes dans un thread, avec Selenium en dernier recours."""
    topics=random.sample(DISCOVERY_TOPICS,min(3,len(DISCOVERY_TOPICS)))
    with ThreadPoolExecutor(max_workers=len(topics)) as pool:
        batches=list(pool.map(discovery_http,topics))
    fresh=[item for batch in batches for item in batch]
    if not fresh:
        try:
            fresh=related_results_worker([{"query":"documentaire "+topics[0]+" français","kind":"sujet"}],timeout=35)
        except (OSError,ValueError,RuntimeError,subprocess.TimeoutExpired):fresh=[]
    combined=discovery_rows(fresh+previous,DISCOVERY_TTL)[:240]
    return combined


@st.cache_resource(show_spinner=False)
def discovery_state():
    return {"lock":threading.Lock(),"pool":ThreadPoolExecutor(max_workers=1,thread_name_prefix="decouverte"),
            "items":[],"future":None,"last_attempt":0.0}


def discovery_snapshot(refresh=False):
    """Ne bloque jamais sur un résultat réseau ; récupère uniquement les futures terminées."""
    state=discovery_state()
    with state["lock"]:
        future=state["future"]
        if future and future.done():
            try:state["items"]=future.result()
            except Exception:pass
            state["future"]=None
        state["items"]=discovery_rows(state["items"],DISCOVERY_TTL)
        now=time.monotonic()
        if refresh and state["future"] is None and (not state["last_attempt"] or now-state["last_attempt"]>=20):
            state["future"]=state["pool"].submit(fill_discovery_cache,list(state["items"]))
            state["last_attempt"]=now
        return list(state["items"]),state["future"] is not None


def choose_discovery(rows,seen=(),current_id="",previous_id="",excluded=()):
    blocked=set(excluded)|{current_id,previous_id}
    available=[v for v in discovery_rows(rows) if v["id"] not in blocked]
    fresh=[v for v in available if v["id"] not in seen]
    return random.choice(fresh or available) if available else None


def rank_related(record, plan, candidates, people):
    main_keys={topic_key(w) for w in plan["anchors"]}
    secondary={topic_key(w) for w in plan["topics"]}
    full_names=[p["name"] for p in people if len(p.get("name","").split())>=2]
    chosen={}
    for candidate in candidates:
        vid=str(candidate.get("id",""))
        title=str(candidate.get("title","")).strip()
        if not ID_PATTERN.fullmatch(vid) or vid==record["id"] or not valid_video_title(title):
            continue
        combined=normalized(title+" "+str(candidate.get("snippet",""))+" "+str(candidate.get("channel","")))
        keys={topic_key(w) for w in related_tokens(combined)}
        matches=[name for name in full_names if name_match(combined,name)]
        topic_hits=len(keys&main_keys)
        extra_hits=len(keys&secondary)
        # Exige un indice vérifiable dans le titre ou le court extrait, pas
        # seulement le fait que YouTube a renvoyé ce résultat.
        if not (matches or topic_hits or extra_hits>=2):
            continue
        score=5*topic_hits+1.4*extra_hits+7*bool(matches)+2/(1+int(candidate.get("rank",0)))
        item={"id":vid,"title":title,"channel":str(candidate.get("channel","")),
              "query":str(candidate.get("query","")),"published_text":str(candidate.get("published_text","")),"score":score,"title_verified":bool(candidate.get("title_verified")),
              "reason":("Nom repéré : "+matches[0] if matches else
                        "Sujet connexe · "+", ".join(w for w in plan["anchors"] if topic_key(w) in keys) if topic_hits else "Thème de la transcription"),
              "kind":"personne" if matches else "sujet"}
        if vid not in chosen or score>chosen[vid]["score"]:
            chosen[vid]=item
    ranked=sorted(chosen.values(),key=lambda x:-x["score"])
    # Diversité : jusqu'à 4 résultats liés aux noms, puis complément par sujet.
    first=[x for x in ranked if x["kind"]=="personne"][:4]
    second=[x for x in ranked if x["kind"]=="sujet"][:8-len(first)]
    included={x["id"] for x in first+second}
    rest=[x for x in ranked if x["id"] not in included]
    return (first+second+rest)[:8]



def precise_upload_date(value):
    """Date de publication YouTube, jamais date de production du documentaire."""
    raw=str(value or "").strip()
    try:
        if re.fullmatch(r"\d{8}",raw):
            d=datetime.strptime(raw,"%Y%m%d").date()
            return d.isoformat() if d<=date.today() else ""
        d=date.fromisoformat(raw[:10])
        return d.isoformat() if d<=date.today() else ""
    except (ValueError,TypeError):
        return ""


def related_upload_date(vid):
    if not ID_PATTERN.fullmatch(str(vid)):return ""
    try:
        r=requests.get(watch_url(vid),params={"hl":"fr"},headers={"User-Agent":"Mozilla/5.0","Accept-Language":"fr-FR,fr;q=0.9,en;q=0.7"},timeout=8)
        r.raise_for_status()
        # Microformat du lecteur et balises meta de la page, pas le texte de la description.
        marker=re.search(r'(?:var\s+)?ytInitialPlayerResponse\s*=\s*',r.text)
        if marker:
            try:
                data,_=json.JSONDecoder().raw_decode(r.text[marker.end():])
                if data.get("videoDetails",{}).get("videoId")==vid:
                    micro=data.get("microformat",{}).get("playerMicroformatRenderer",{})
                    value=precise_upload_date(micro.get("publishDate") or micro.get("uploadDate"))
                    if value:return value
            except (ValueError,TypeError,AttributeError):pass
        for key in ("datePublished","uploadDate"):
            found=re.search(r'<meta\b[^>]*\bitemprop=["\']'+key+r'["\'][^>]*\bcontent=["\'](\d{4}-\d{2}-\d{2})',r.text,re.I)
            if found:
                value=precise_upload_date(found[1])
                if value:return value
    except (requests.RequestException,ValueError,TypeError):pass
    try:
        from yt_dlp import YoutubeDL
        with YoutubeDL({"quiet":True,"no_warnings":True,"skip_download":True,"noplaylist":True,
                        "socket_timeout":8,"retries":0,"extractor_retries":0,"ignore_no_formats_error":True}) as ydl:
            meta=ydl.extract_info(watch_url(vid),download=False) or {}
        return precise_upload_date(meta.get("release_date") or meta.get("upload_date"))
    except Exception:return ""


def estimated_related_date(label,today=None):
    """Les dates relatives de YouTube donnent seulement une estimation."""
    today=today or date.today()
    text=normalized(str(label or ""))
    text=re.sub(r"\b(un|une|a|an)\s+(?=(?:seconde|second|minute|heure|hour|jour|day|semaine|week|mois|month|an|year))","1 ",text)
    m=re.search(r"(?:il y a\s+)?(\d+)\s*(seconde|second|minute|min|heure|hour|jour|day|semaine|week|mois|month|an|year)",text)
    if not m:return "",""
    n=int(m[1]);unit=m[2]
    if n>10000:return "",""
    try:
        if unit in {"mois","month","an","year"}:
            months=n*(12 if unit in {"an","year"} else 1)
            y,month=divmod(today.year*12+today.month-1-months,12)
            day=min(today.day,calendar.monthrange(y,month+1)[1])
            approx=date(y,month+1,day)
            label=str(y) if unit in {"an","year"} else f"{y:04d}-{month+1:02d}"
        else:
            days=n*(7 if unit in {"semaine","week"} else 1) if unit in {"jour","day","semaine","week"} else 0
            approx=today-timedelta(days=days)
            label=approx.isoformat()
        return approx.isoformat(),label
    except (ValueError,OverflowError):return "",""


def enrich_related_dates(items):
    items=[dict(item) for item in items]
    pending=[item["id"] for item in items if not precise_upload_date(item.get("published_date"))]
    fetched={}
    if pending:
        with ThreadPoolExecutor(max_workers=min(4,len(pending))) as pool:
            fetched=dict(zip(pending,pool.map(related_upload_date,pending)))
    for item in items:
        exact=precise_upload_date(item.get("published_date")) or fetched.get(item["id"],"")
        if exact:
            item["published_date"]=exact
            item.pop("published_estimate",None);item.pop("published_approx_label",None)
        elif not item.get("published_estimate"):
            est,label=estimated_related_date(item.get("published_text",""))
            if est:
                item["published_estimate"]=est;item["published_approx_label"]=label
    return sort_related_dates(items)


def sort_related_dates(items):
    return sorted(items,key=lambda item:(precise_upload_date(item.get("published_date")) or item.get("published_estimate",""),float(item.get("score",0))),reverse=True)


def related_date_label(item):
    exact=precise_upload_date(item.get("published_date"))
    if exact:return date_label(exact)
    if item.get("published_approx_label"):return "≈ "+date_label(item["published_approx_label"])
    return "Date inconnue"


def related_signature(record):
    return hashlib.sha256(json.dumps(["related-v4",record.get("title",""),record.get("terms",""),
        record.get("transcript",""),record.get("people_signature",""),record.get("verification_signature",""),
        record.get("manual_people"),record.get("manual_keywords")],ensure_ascii=False).encode("utf-8")).hexdigest()


def ensure_related(record, people, force=False):
    signature=related_signature(record)
    if not force and record.get("related_signature")==signature:
        if record.get("related_dates_version")!=1:
            record["related"]=enrich_related_dates(record.get("related",[]))
            record["related_dates_version"]=1
        return record.get("related",[])
    plan=related_queries(record,people)
    record["related_queries"]=[q["query"] for q in plan["queries"]]
    record["related"]=[]
    try:
        candidates=related_results_worker(plan["queries"])
        candidates=resolve_related_metadata(candidates, record["id"])
        selected=rank_related(record,plan,candidates,people)
        record["related"]=enrich_related_dates(resolve_related_metadata(selected, record["id"], verify_all=True))
        record["related_dates_version"]=1
        record["related_note"]="" if record["related"] else "Aucun résultat suffisamment pertinent."
    except (OSError,ValueError,RuntimeError,subprocess.TimeoutExpired):
        record["related_note"]="Recherche YouTube indisponible."
    record["related_signature"]=signature
    return record["related"]


def date_bounds(value: str) -> tuple[date, date] | None:
    """Intervalle réel d'une date partielle ; ne jamais inventer un jour."""
    try:
        if re.fullmatch(r"\d{4}", value or ""):
            year = int(value)
            return date(year, 1, 1), date(year, 12, 31)
        if re.fullmatch(r"\d{4}-\d{2}", value or ""):
            year, month = map(int, value.split("-"))
            return date(year, month, 1), date(year, month, calendar.monthrange(year, month)[1])
        full = iso_date(value)
        return (full, full) if full else None
    except (ValueError, TypeError):
        return None


def date_precision(value: str) -> str:
    if not date_bounds(value):
        return "Inconnue"
    return {4: "Année seule", 7: "Mois et année", 10: "Date complète"}.get(len(value), "Date complète")


def date_label(value: str) -> str:
    bounds = date_bounds(value)
    if not bounds:
        return "Date à compléter"
    first, _ = bounds
    precision = date_precision(value)
    if precision == "Année seule":
        return str(first.year)
    if precision == "Mois et année":
        return f"{MONTHS_FR[first.month-1]} {first.year}"
    return f"{first.day} {MONTHS_FR[first.month-1]} {first.year}"




# Correspondances lexicales français/anglais pour les sujets scientifiques.
# Ce lexique est général : aucun article ni sujet vidéo n'est préenregistré.
PAPER_CONCEPTS = {
    "archaeology": ("archéologie", "archaeology", "archéologue", "archaeologist", "archeology", "archaeological", "archéologique", "excavation", "fouille", "vestiges"),
    "precolumbian": ("précolombien", "pre-Columbian", "precolumbian", "precolonial", "précolonial"),
    "artifact": ("artefact", "artifact", "céramique", "ceramic", "poterie", "pottery"),
    "ancient_civilization": ("civilisation", "civilization", "civilisations", "civilizations"),
    "settlement": ("peuplement", "settlement", "habitation", "urbanisation", "urbanization", "habitat"),
    "agriculture": ("agriculture", "farming", "agricole", "cultivation", "cultures agricoles", "agroécologie", "agroecology"),
    "forest": ("forêt", "forest", "rainforest", "forestier", "canopée"),
    "soil": ("sols", "soils", "pédologie", "pedology", "soil", "sédiments", "sediment"),
    "indigenous": ("autochtone", "indigenous", "amérindien", "amerindian", "aboriginal"),
    "anthropology": ("anthropologie", "anthropology", "ethnologie", "ethnology", "ethnographique", "ethnography"),
    "ecology": ("écologie", "ecology", "écologue", "ecologist", "écologique", "ecological"),
    "botany": ("botanique", "botany", "ethnobotanique", "ethnobotany", "ethnobotaniste"),
    "biodiversity": ("biodiversité", "biodiversity"),
    "climate": ("climat", "climate", "climatique", "climatic"),
    "geology": ("géologie", "geology", "géophysique", "geophysics", "géochimie", "geochemistry"),
    "medicine": ("médecine", "medicine", "médical", "medical", "clinique", "clinical"),
    "neuroscience": ("neuroscience", "neurologie", "neurology", "neurologique", "neurological"),
    "genetics": ("génétique", "genetics", "génomique", "genomics"),
    "astronomy": ("astronomie", "astronomy", "astrophysique", "astrophysics"),
    "physics": ("physique", "physics"),
    "economics": ("économie", "economics", "économique", "economic"),
    "linguistics": ("linguistique", "linguistics"),
    "psychology": ("psychologie", "psychology", "psychologique", "psychological"),
    "education": ("éducation", "education", "enseignement", "teaching", "pédagogie", "pedagogy"),
}
PAPER_ALIASES = {topic_key(w): k for k, words in PAPER_CONCEPTS.items() for w in words if " " not in w}
PAPER_NOISE = set("""peuple peuples oublié oubliés oubliée oublié histoire monde
documentaire série épisode vidéo exemple partie choses question terrain endroit zone zones
site sites espèce espèces species dire elles elle celui celle ceux laquelle parce pourrait
permet permettrait permettraient permettait aussi assez vraiment beaucoup pareil
bonjour merci grace jusqu aujourd parfois partout suis font soit long haut petit petites
travers question nouvelle nouveau recherche recherches study studies research paper article
scientifique scientifiques science sciences résultat résultats results nouvelles découvertes
découverte découvertes notion méthode méthodes approche approches analyse analyses
important importante intérêt intéressant intéressant faire fait passe passer passage
""".split())
PAPER_NOISE = {normalized(w) for w in PAPER_NOISE}


def paper_tokens(value):
    # Des mots comme « oublié » ou « étude » ne constituent pas une preuve.
    value = re.sub(r"\b(pre|pré)[-– ](colomb|columb|colon)", r"\1\2", str(value or ""), flags=re.I)
    return [w for w in related_tokens(value) if w not in PAPER_NOISE]


def paper_key(word):
    key = topic_key(word)
    # Les préfixes rapprochent les flexions sans inventer des correspondances sémantiques.
    geo={"guyana":"guyane","guiana":"guyane","amazôn":"amazon"}
    return PAPER_ALIASES.get(key, geo.get(key,key))


def paper_keys(value):
    return {paper_key(w) for w in paper_tokens(value)}


def publication_plan(record):
    title = record.get("title", "")
    main_title = re.split(r"\s*[|｜]\s*", title)[0]
    manual = paper_tokens(" ".join(x["term"] for x in record.get("manual_keywords",[]) or [])+" "+record.get("terms", ""))
    main_words = paper_tokens(main_title)
    original = {}
    for w in manual + main_words:
        original.setdefault(paper_key(w), w)
    anchors = list(original)[:5]
    names = {normalized(w) for person in record.get("people", []) for w in str(person).split()}
    counts = Counter()
    seen_words = {}
    # Les occurrences dans des segments distincts sont plus informatives que les répétitions.
    for seg in transcript_segments(record.get("transcript", "")):
        found = set()
        for word in paper_tokens(seg["text"]):
            if word in names or word in FIRST_NAMES:
                continue
            key = paper_key(word)
            seen_words.setdefault(key, word)
            found.add(key)
        counts.update(found)
    context_title = paper_keys(title) - set(anchors)
    description = paper_keys(record.get("description", ""))
    domain = [k for k in PAPER_CONCEPTS if k not in anchors and
              (k in context_title or counts[k] >= 3 or (k in description and counts[k] >= 1))]
    domain.sort(key=lambda k: (k in context_title, counts[k], k in description), reverse=True)
    context = [k for k, n in counts.most_common(45) if n >= 2 and k not in anchors]
    # Les disciplines et notions reconnues passent avant les mots fréquents du récit.
    context = list(dict.fromkeys(domain + sorted(context, key=lambda k: (counts[k]>=3, k in description, counts[k]), reverse=True)))[:12]
    if not anchors:
        anchors = context[:2]
        context = [k for k in context if k not in anchors]
    domain = [k for k in domain if k not in anchors][:5]
    core = [k for k in domain if k in context_title]
    # Sous-thèmes spécialisés, uniquement lorsqu’ils sont réellement présents
    # dans le récit ou la description. Ils peuvent remplacer la discipline explicite.
    supporting = {"archaeology":{"precolumbian","artifact","ancient_civilization"},
                  "medicine":{"genetics","neuroscience"}, "ecology":{"biodiversity","botany"}}
    equivalents = set().union(*(supporting.get(k,set()) for k in core)) & (set(context) | description)
    def label(k, english=False):
        if k in PAPER_CONCEPTS:
            return PAPER_CONCEPTS[k][1 if english else 0]
        if english:
            geographical = {"amazon":"Amazon", "guyane":"Guiana", "europe":"Europe", "afriqu":"Africa", "asiati":"Asia", "medite":"Mediterranean", "arctiq":"Arctic", "antarc":"Antarctic"}
            if k in geographical:
                return geographical[k]
        return original.get(k, seen_words.get(k,k))
    queries = []
    def add(keys, english=False):
        query = " ".join(dict.fromkeys(label(k,english) for k in keys))
        if query and query not in queries:
            queries.append(query)
    if anchors:
        focus = anchors[:3]
        add(focus + domain[:2])
        add(focus + domain[:2], True)
        if domain:
            specialized = sorted(equivalents,key=lambda k:(counts[k],k),reverse=True)[:2] or context[1:3]
            add(focus[:2] + domain[:1] + specialized)
            add(focus[:2] + domain[:1] + specialized,True)
        elif context:
            add(focus + context[:2])
        add(focus)
    return {"anchors":anchors,"domain":domain,"core":core,"equivalents":sorted(equivalents),"context":context,"queries":queries[:5]}


def crossref_papers(terms: str, start: date | None, end: date, rows: int) -> list[dict]:
    filters = [f"until-pub-date:{end.isoformat()}"]
    if start:
        filters.append(f"from-pub-date:{start.isoformat()}")
    params = {"query.bibliographic": terms, "filter": ",".join(filters),
              "rows": rows, "sort": "relevance", "order": "desc"}
    response = requests.get("https://api.crossref.org/works", params=params, timeout=15,
                            headers={"User-Agent": "Eclaireur/1.1 (local research app)"})
    response.raise_for_status()
    papers = []
    seen = set()
    for item in response.json()["message"]["items"]:
        doi = item.get("DOI", "")
        if not doi or doi.lower() in seen:
            continue
        seen.add(doi.lower())
        title = next(iter(item.get("title") or []), "")
        if not title.strip():
            continue
        authors = [" ".join(filter(None, [a.get("given"), a.get("family")]))
                   or a.get("name", "") for a in item.get("author", [])]
        parts = (item.get("published", {}).get("date-parts") or
                 item.get("issued", {}).get("date-parts") or [[]])[0]
        pub_date = "-".join([str(parts[0]), *[f"{x:02d}" for x in parts[1:3]]]) if parts else "Date inconnue"
        abstract = html.unescape(re.sub(r"<[^>]*>", " ", str(item.get("abstract") or "")))
        subtitle = " ".join(item.get("subtitle") or [])
        papers.append(dict(title=title, authors=", ".join(filter(None, authors[:5])) +
                           (" et al." if len(authors) > 5 else ""),
                           journal=next(iter(item.get("container-title") or []), ""),
                           date=pub_date, doi=doi, url="https://doi.org/" + quote(doi, safe="/"),
                           abstract=abstract[:20000], subtitle=subtitle))
    return papers


def paper_relevance(paper, plan):
    title = paper_keys(paper.get("title","") + " " + paper.get("subtitle",""))
    abstract = paper_keys(paper.get("abstract",""))
    all_keys = title | abstract
    anchors = set(plan["anchors"])
    domain = set(plan["domain"])
    context = set(plan["context"])
    a = anchors & all_keys
    d = domain & all_keys
    c = context & all_keys
    core = set(plan.get("core",[]))
    equivalents = set(plan.get("equivalents",[]))
    if not a:
        return None
    # Une mention isolée d'un lieu, d'un mot général ou d'un auteur ne suffit pas.
    if domain and not (d or equivalents & all_keys) and len(a) < 2:
        return None
    # Si le titre désigne une discipline, les résultats doivent s’y rattacher
    # ou réunir plusieurs notions spécialisées présentes dans la transcription.
    if core and not ((core | equivalents) & all_keys) and len(d) < 2 and len(a) < 2:
        return None
    if not domain and context and len(a) < 2 and len(c) < 1:
        return None
    if len(anchors) >= 2 and len(a) < 2 and not d and len(c) < 2:
        return None
    # Deux mots dans un long résumé ne doivent pas battre un titre directement pertinent.
    if not (a & title or d & title or len(a|d|c) >= 3):
        return None
    return (10*len(a & title) + 6*len(d & title) + 2*len(c & title)
            + 4*len(a & abstract) + 3*len(d & abstract) + min(5,len(c & abstract)))


def publication_date_key(paper):
    interval = date_bounds(paper.get("date",""))
    return interval[0] if interval else date.min


def select_publications(candidates, plan, first, last, recent, rows):
    unique = {}
    for p in candidates:
        period = date_bounds(p.get("date",""))
        if not period or (recent and period[0] <= last) or (not recent and period[1] >= first):
            continue
        score = paper_relevance(p,plan)
        if score is None:
            continue
        doi = str(p.get("doi","")).casefold()
        if doi and (doi not in unique or score > unique[doi][0]):
            unique[doi] = (score,p)
    # Sélection par pertinence d'abord ; présentation des retenus par date ensuite.
    ranked = sorted(unique.values(), key=lambda pair:(pair[0],publication_date_key(pair[1])), reverse=True)
    result = [{k:v for k,v in p.items() if k not in ("abstract","subtitle")} for _,p in ranked[:rows]]
    return sorted(result,key=publication_date_key,reverse=True)


def publication_signature(record):
    return hashlib.sha256(json.dumps(["papers-v2",record.get("title",""),record.get("date",""),
        record.get("terms",""),record.get("description",""),record.get("transcript",""),
        record.get("search_rows",8),record.get("manual_keywords")],ensure_ascii=False).encode("utf-8")).hexdigest()


def search_both(record: dict, rows: int = 8, recent_only=False):
    bounds = date_bounds(record.get("date", ""))
    plan = publication_plan(record)
    if not bounds or not plan["queries"]:
        raise ValueError("Précisez au moins l’année et le sujet de la vidéo.")
    first,last = bounds
    today = date.today()
    if not date(1900,1,1) <= first <= today:
        raise ValueError("La période de la vidéo doit être comprise entre 1900 et aujourd’hui.")
    jobs = [] if recent_only else [(q,None,first-timedelta(days=1),False) for q in plan["queries"]]
    if last < today:
        jobs += [(q,last+timedelta(days=1),today,True) for q in plan["queries"]]
    if not jobs:
        record.update(recent=[],search_error="")
        return
    def fetch(job):
        q,start,end,recent=job
        try:
            return recent,crossref_papers(q,start,end,max(50,min(100,rows*6))),True
        except (requests.RequestException,KeyError,TypeError,ValueError):
            return recent,[],False
    older_raw,recent_raw = [],[]
    successes,failures=0,0
    with ThreadPoolExecutor(max_workers=min(4,len(jobs))) as pool:
        for recent,papers,ok in pool.map(fetch,jobs):
            successes += int(ok)
            failures += int(not ok)
            (recent_raw if recent else older_raw).extend(papers)
    if not successes:
        raise RuntimeError("Crossref n’a pas répondu. Veuillez réessayer.")
    recent=select_publications(recent_raw,plan,first,last,True,rows)
    if not recent_only:
        record["older"]=select_publications(older_raw,plan,first,last,False,rows)
    record.update(recent=recent,searched=True,search_rows=rows,
                  publication_queries=plan["queries"],search_error="Certaines requêtes Crossref ont échoué ; les résultats peuvent être incomplets." if failures else "")


def refresh_publications(record, force=False):
    signature=publication_signature(record)
    if not force and record.get("publication_signature")==signature:
        return
    record.update(older=[],recent=[],searched=False,search_error="")
    if date_bounds(record.get("date","")):
        try:
            search_both(record, int(record.get("search_rows",8)))
        except (ValueError,RuntimeError) as exc:
            record["search_error"]=str(exc)
    record["publication_signature"]=signature


# Extraction de thèmes et vérification documentaire des identités.
KEYWORD_NOISE = {normalized(x) for x in """bien sûr vraiment imaginer imaginez plein pleine
autour travers partie passer passé passe place prendre pris première premier
sorte manière manière histoire rapport ensuite ancien ancienne anciens anciennes
humain humaine humaines hommes homme chose choses nouveau nouvelle autant
permettant permettaient permettrait dire dit voir regarder regardez visible
simplement effectivement probable probablement absolument finalement totalement
d'ailleurs aujourd'hui pourquoi puisque parce lorsque pourrait pourrais savaient
quand jamais toujours souvent parfois ailleurs milieu niveau nombre
scientifiques chercheur chercheurs scientifique recherches recherche étudié étudier
intéressant impressionnant incroyable fabuleux gens petites petite petit
découvrir découvertes découvrir découvert découvrir même encore possible
commencer commence commençant commencerai commençait commencerons pouvoir savoir
partir retour revenir retourné arriver arrivé demander donner donnerait
longtemps avant après depuis parmi alors voilà
""".split()}


def description_hashtags(description):
    # Exclut les fragments URL et conserve les hashtags Unicode.
    clean=re.sub(r"https?://\S+","",str(description or ""))
    seen=set()
    out=[]
    for match in re.finditer(r"(?<![\w#])#([\w]+)",clean,re.UNICODE):
        tag=match[1]
        k=normalized(tag)
        if k not in seen and not tag.isdigit():
            seen.add(k);out.append(tag)
    return out


def merge_hashtags(entries,description):
    out=[dict(x) for x in entries]
    known={normalized(str(x["term"])).lstrip("#"):x for x in out}
    for tag in description_hashtags(description):
        k=normalized(tag)
        if k in known:
            known[k]["hashtag"]=True
        else:
            item={"term":tag,"key":paper_key(k),"count":0,"hashtag":True}
            out.append(item);known[k]=item
    return out


def theme_keywords(record):
    """Mots de cinq lettres minimum, comptés à chaque occurrence."""
    counts=Counter()
    forms=Counter()
    stop={normalized(w) for w in STOPWORDS}|set("""alors aussi encore toujours jamais quand quand même comme ainsi avant après depuis pendant
    lorsque puisque parce pourquoi comment vraiment ensuite surtout souvent parfois ailleurs
    beaucoup plusieurs certains certaines quelque quelques aucune aucun chaque toutes
    tous toute celle celui lesquels lesquelles voilà enfin seulement simplement
    effectivement également toutefois néanmoins cependant vraiment absolument
    avoir avait avaient avons était étaient serait seraient être étant faire fait
    faites disait dire pourrait peuvent pouvait doivent devait leurs votre notre
    peut-être aujourd hui about which where there would could should these those
    their other because before after during through really always never
    """.split())
    stop={normalized(w) for w in stop}
    for seg in transcript_segments(record.get("transcript","")):
        for raw in re.findall(r"[^\W\d_]+",seg["text"],re.UNICODE):
            k=normalized(raw)
            if len(raw)<5 or k in stop:continue
            counts[k]+=1
            forms[(k,raw.lower())]+=1
    items=[]
    for k,n in sorted(counts.items(),key=lambda x:(-x[1],x[0]))[:25]:
        form=max(((v,f) for (key,f),v in forms.items() if key==k))[1]
        items.append({"term":form,"count":n,"key":paper_key(k)})
    # Les hashtags déjà vus gardent leur fréquence ; ceux de la description
    # restent disponibles même lorsqu'ils n'ont pas été prononcés.
    for tag in description_hashtags(record.get("description","")):
        k=normalized(tag)
        if not any(normalized(x["term"])==k for x in items):
            items.append({"term":tag,"count":counts[k],"key":paper_key(k),"hashtag":True})
    return sorted(merge_hashtags(items,record.get("description","")),key=lambda x:(-x.get("count",0),normalized(x["term"])))


def keyword_signature(record):
    return hashlib.sha256(json.dumps(["keywords-v3-frequency",record.get("title",""),record.get("description",""),
        record.get("transcript",""),record.get("terms",""),record.get("people_signature","")],
        ensure_ascii=False).encode("utf-8")).hexdigest()


def ensure_keywords(record):
    signature=keyword_signature(record)
    if record.get("keyword_signature")!=signature:
        record["topic_keywords"]=theme_keywords(record)
        record["keyword_signature"]=signature
    return record.get("topic_keywords",[])


def person_search_context(record, person):
    keywords=display_keywords(record)
    # Priorité aux termes du titre, lieux/termes distinctifs de la transcription
    # et à la fonction explicitement attribuée dans la vidéo.
    title_keys=paper_keys(re.split(r"\s*[|｜]\s*",record.get("title",""))[0])
    names={normalized(x) for x in person["name"].split()}
    relevant=[x for x in keywords if not any(w in names for w in normalized(x["term"]).split())]
    relevant.sort(key=lambda x:(x.get("key") not in title_keys, not x["term"][:1].isupper(), -x.get("count",0)))
    role=person.get("role","")
    role=role if role and not role.startswith("Rôle non") else ""
    role_keys=paper_keys(role)
    chosen=[]
    used=set()
    for item in relevant:
        keys=paper_keys(item["term"])
        if not keys or keys & used or keys & role_keys: continue
        chosen.append(item["term"]);used.update(keys)
        if len(chosen)>=2: break
    if person.get("screen_role"):
        chosen.append(person["screen_role"][:120])
    elif role: chosen.append(role)
    return chosen[:3]


GOOGLE_PERSON_JS = r"""() => {
  const clean=s=>String(s||'').replace(/\s+/g,' ').trim();
  const out=[],seen=new Set();
  for(const heading of document.querySelectorAll('#search h3, #rso h3, main h3')){
    if(heading.closest("#tads,#tadsb,[data-text-ad],[data-ta-slot]"))continue;
    const a=heading.closest('a[href]') || heading.parentElement?.closest('a[href]');
    if(!a)continue;
    let u;try{u=new URL(a.href,location.href);if(u.pathname==='/url'&&u.searchParams.get('q'))u=new URL(u.searchParams.get('q'))}catch(_){continue}
    if(!['http:','https:'].includes(u.protocol)||/(^|\.)google\./.test(u.hostname)||seen.has(u.href))continue;
    const block=heading.closest('div.MjjYud, div.g, div[data-snhf], div[data-hveid]') || a.parentElement?.parentElement;
    const snippet=clean(block?.querySelector('.VwiC3b, [data-sncf], .IsZvec, .st')?.innerText || block?.innerText);
    const title=clean(heading.innerText||heading.textContent);
    if(!title)continue;
    seen.add(u.href);out.push({title,url:u.href,snippet:snippet.slice(0,1200),engine:'Google',rank:out.length});
    break;
  }
  return {results:out,blocked:location.pathname.startsWith('/sorry')||!!document.querySelector('form#captcha-form, iframe[src*="recaptcha"]')};
}"""


def google_people_worker(jobs,progress=None):
    from selenium import webdriver
    from selenium.webdriver.chrome.options import Options
    from selenium.common.exceptions import TimeoutException,WebDriverException
    options=Options()
    options.add_argument("--headless=new")
    options.add_argument("--window-size=1440,1000")
    options.add_argument("--lang=fr-FR")
    options.page_load_strategy="eager"
    driver=webdriver.Chrome(options=options)
    output={}
    try:
        driver.set_page_load_timeout(8)
        driver.set_script_timeout(5)
        consent=re.compile(r"^(Tout refuser|Reject all|Refuser tout|I disagree)$",re.I)
        end=time.monotonic()+105
        for i,job in enumerate(jobs):
            if time.monotonic()>end: break
            try:
                try:
                    driver.get("https://www.google.com/search?hl=fr&q="+quote(job["query"]))
                except TimeoutException:
                    pass
                except WebDriverException:
                    continue
                deadline=time.monotonic()+4
                while time.monotonic()<deadline:
                    if click_visible(driver,"button, [role='button']",consent):
                        time.sleep(.4);continue
                    try: result=browser_eval(driver,GOOGLE_PERSON_JS) or {}
                    except WebDriverException: break
                    if result.get("blocked"):
                        return {"results":output,"blocked":True}
                    if result.get("results"):
                        output[job["id"]]=result["results"][:1]
                        break
                    time.sleep(.35)
            finally:
                if progress:progress(i+1,len(jobs))
        return {"results":output,"blocked":False}
    finally:
        driver.quit()


def fetch_google_people(jobs,progress=None,timeout=125):
    if not jobs:return {"results":{}}
    flags=getattr(subprocess,"CREATE_NO_WINDOW",0)
    # Le fichier temporaire ne contient que deux compteurs, jamais les résultats
    # ou noms. Le navigateur Selenium reste isolé dans son processus habituel.
    with tempfile.TemporaryDirectory(prefix="eclaireur_google_") as folder:
        path=Path(folder)/"progress.txt"
        stopped=threading.Event()
        last=-1
        def report():
            nonlocal last
            try:
                done,total=map(int,path.read_text(encoding="ascii").strip().split("/"))
                if total==len(jobs) and 0<=done<=total and done>last:
                    last=done
                    if progress:progress(done,total)
            except (OSError,ValueError):
                pass
        def monitor():
            while not stopped.wait(.25):report()
        thread=None
        if progress:
            progress(0,len(jobs))
            thread=threading.Thread(target=monitor,name="google-progress",daemon=True)
            thread.start()
        try:
            cmd=[sys.executable,str(Path(__file__).resolve()),"--google-people"]
            if progress:cmd.append(str(path))
            result=subprocess.run(cmd,input=json.dumps(jobs,ensure_ascii=True),
                capture_output=True,encoding="utf-8",errors="replace",creationflags=flags,timeout=timeout)
            data=json.loads(result.stdout.strip().splitlines()[-1])
            return data if isinstance(data,dict) else {"results":{}}
        except (OSError,ValueError,IndexError,subprocess.TimeoutExpired):
            return {"results":{},"error":"Google indisponible"}
        finally:
            stopped.set()
            if thread:
                thread.join()
                report()


def source_host(url):
    try:
        u=urlsplit(str(url))
        return (u.hostname or "").lower().removeprefix("www.") if u.scheme in ("https","http") else ""
    except ValueError:
        return ""


class PublicProfileParser(HTMLParser):
    """Lit les noms et le texte des pages publiques sans exécuter leur code."""
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.skip=0
        self.heading=""
        self.headings=[]
        self.title=[]
        self.description=[]
        self.body=[]
        self.person_names=[]
        self.ld=False
        self.ld_parts=[]
    def handle_starttag(self,tag,attrs):
        attrs=dict(attrs)
        if tag in {"script","style","noscript","nav","footer","svg"}:
            self.skip+=1
        if tag=="script" and attrs.get("type","").lower()=="application/ld+json":
            self.ld=True;self.ld_parts=[]
        if tag in {"title","h1","h2"} and not self.skip:
            self.heading=tag
            self.headings.append("")
        if tag=="meta":
            key=(attrs.get("property") or attrs.get("name") or "").lower()
            content=attrs.get("content") or ""
            if key in {"description","og:description","twitter:description"}:
                self.description.append(content)
            if key in {"og:title","twitter:title"}:
                self.title.append(content)
    def handle_endtag(self,tag):
        if tag in {"script","style","noscript","nav","footer","svg"}:
            self.skip=max(0,self.skip-1)
        if tag=="script" and self.ld:
            self.ld=False
            try:
                stack=[json.loads("".join(self.ld_parts))]
                while stack:
                    item=stack.pop()
                    if isinstance(item,dict):
                        types=item.get("@type",[])
                        types=[types] if isinstance(types,str) else types
                        if "Person" in types and isinstance(item.get("name"),str):
                            self.person_names.append(item["name"])
                        stack.extend(item.values())
                    elif isinstance(item,list):
                        stack.extend(item)
            except (ValueError,TypeError):
                pass
        if tag==self.heading:
            self.heading=""
    def handle_data(self,data):
        if self.ld:
            self.ld_parts.append(data)
        if self.skip: return
        text=" ".join(data.split())
        if not text: return
        if self.heading:
            self.headings[-1]+=(" " if self.headings[-1] else "")+text
            if self.heading=="title": self.title.append(text)
        if sum(map(len,self.body))<20000:
            self.body.append(text)


def read_profile_html(content):
    parser=PublicProfileParser()
    parser.feed(content)
    heading=" | ".join(dict.fromkeys(parser.person_names+parser.headings+parser.title))[:2000]
    body=" ".join(parser.description+parser.body)[:16000]
    return {"profile_heading":heading,"profile_text":body}


def public_source_url(url):
    try:
        u=urlsplit(str(url))
        host=(u.hostname or "").lower()
        if u.scheme not in ("http","https") or not host or u.username or u.password or "." not in host:
            return False
        if host=="localhost" or host.endswith((".localhost",".local",".internal",".lan")):
            return False
        try:
            if not ipaddress.ip_address(host).is_global: return False
        except ValueError:
            pass
        if u.port not in (None,80,443): return False
        return True
    except ValueError:
        return False


def fetch_public_profile(result):
    """Ouvre le document source en arrière-plan, avec une taille et un délai bornés."""
    url=result.get("url","")
    if not public_source_url(url): return result
    try:
        for i in range(3):
            if not public_source_url(url): return result
            parsed=urlsplit(url)
            addresses=socket.getaddrinfo(parsed.hostname,parsed.port or (443 if parsed.scheme=="https" else 80),type=socket.SOCK_STREAM)
            if not addresses or any(not ipaddress.ip_address(a[4][0]).is_global for a in addresses):
                return result
            with requests.get(url,headers={"User-Agent":"Eclaireur/1.3 (local research app)","Accept":"text/html,application/xhtml+xml"},
                              timeout=(4,6),stream=True,allow_redirects=False) as response:
                if response.is_redirect:
                    url=urljoin(url,response.headers.get("Location",""))
                    continue
                response.raise_for_status()
                if "html" not in response.headers.get("Content-Type","").lower():
                    return result
                chunks=[]
                size=0
                deadline=time.monotonic()+9
                for chunk in response.iter_content(chunk_size=16384):
                    chunks.append(chunk);size+=len(chunk)
                    if size>=600000 or time.monotonic()>deadline: break
                raw=b"".join(chunks)
                try: content=raw.decode("utf-8")
                except UnicodeDecodeError: content=raw.decode(response.encoding or "utf-8",errors="replace")
            data=read_profile_html(content)
            if not data["profile_text"] and not data["profile_heading"]: return result
            return {**result,**data,"profile_read":True,"url":url}
    except (requests.RequestException,ValueError,TypeError,LookupError,OSError):
        pass
    return result


def enrich_person_results(jobs, fetched, progress=None):
    """Ouvre uniquement le premier résultat organique de chaque recherche."""
    work=[]
    output={}
    for job in jobs:
        rows=[{**r,"rank":0} for r in fetched.get(job["id"],[])[:1]]
        output[job["id"]]=rows
        if rows and public_source_url(rows[0].get("url","")):
            work.append((job["id"],rows[0]))
    if progress:progress(0,len(work))
    if work:
        with ThreadPoolExecutor(max_workers=min(6,len(work))) as pool:
            for i,((ident,_),resolved) in enumerate(zip(work,pool.map(lambda x:fetch_public_profile(x[1]),work)),1):
                output[ident][0]=resolved
                if progress:progress(i,len(work))
    return output


def person_context_excerpt(text,name,radius=180):
    # Le rôle doit être à proximité du nom ou dans le profil qui lui est dédié.
    normalized_text=normalized(text)
    target=normalized(name)
    matches=list(re.finditer(r"(?<!\w)"+re.escape(target)+r"(?!\w)",normalized_text))
    return " ".join(normalized_text[max(0,m.start()-radius):m.end()+radius] for m in matches[:5])


def publisher_person_result(record):
    description=record.get("description","")
    if not description.strip(): return []
    return [{"title":record.get("title",""),"snippet":description[:18000],
             "profile_text":description[:18000],"profile_heading":"",
             "profile_read":True,"publisher_video":True,"rank":0,
             "url":watch_url(record["id"]),"engine":"Description de la vidéo"}]


def normalized_name_parts(value):
    return [w for w in re.findall(r"[^\W\d_]+",normalized(value))
            if w not in {"de","du","des","d","del","da","dos","van","von","la","le","di","of"}]


# Vérification rapide des noms propres dans Wikipédia, sans clé API.
# Ces exemples fournis par l'utilisateur sont des pistes de recherche,
# jamais des substitutions inconditionnelles.
WIKI_SEARCH_HINTS={
    "leonard vin":"Léonard de Vinci",
    "leonard vinci":"Léonard de Vinci",
    "rable":"François Rabelais",
    "francois rable":"François Rabelais",
}
WIKI_WORD_NOISE=set("france francais francaise français française annees annee siecle siècles siècle monde histoire documentaire video youtube personne homme femme naissance mort ne nee premier premiere devenir".split())


def wiki_context_words(text):
    return {w for w in paper_keys(text) if len(w)>=4 and w not in WIKI_WORD_NOISE}


def wiki_phonetic(word):
    word=normalized(word).replace("ph","f").replace("qu","k").replace("ç","s")
    word=re.sub(r"[aeiouy]+","",word)
    return re.sub(r"[stdxz]$","",word)


def wiki_search_people(query, language):
    """Résultats encyclopédiques avec introduction; appel réseau borné."""
    lang="en" if language.startswith("en") else "fr"
    try:
        response=requests.get(f"https://{lang}.wikipedia.org/w/api.php",
            params={"action":"query","generator":"search","gsrsearch":query,
                    "gsrnamespace":0,"gsrlimit":4,"gsrenablerewrites":1,
                    "prop":"extracts|pageprops","exintro":1,"explaintext":1,"exsentences":3,
                    "exlimit":4,"format":"json","formatversion":2},
            headers={"User-Agent":"Eclaireur/1.0 (local educational video research; Wikipedia names)"},
            timeout=(3,6))
        response.raise_for_status()
        payload=response.json()
        if payload.get("error"):return []
        pages=payload.get("query",{}).get("pages",[])
        return [{"title":p.get("title",""),"text":p.get("extract",""),
                 "url":f"https://{lang}.wikipedia.org/wiki/"+quote(p.get("title","").replace(" ","_"),safe=""),
                 "rank":p.get("index",99),"qid":p.get("pageprops",{}).get("wikibase_item","")}
                for p in sorted(pages,key=lambda p:p.get("index",99))
                if "disambiguation" not in p.get("pageprops",{}) and p.get("extract")]
    except (requests.RequestException,ValueError,TypeError):
        return []


def wiki_biography(text):
    n=normalized(text)
    return bool(re.search(r"\b(?:ne(?:e)? le|ne(?:e)? en|ne(?:e)? a|mort(?:e)? le|decede(?:e)?|born|died|was born)\b",n)
                or re.search(rf"\b(?:est|etait|fut|was|is)\s+(?:(?:un|une|le|la|a|an|the|celebre|grand|grande)\s+){{0,3}}(?:{normalized(ROLE_WORDS)}|artiste|peintre|sculpteur|musicien(?:ne)?|auteur(?:e)?|poete|humaniste|inventeur|politicien(?:ne)?|homme politique|femme politique|mathematicien(?:ne)?|architecte|savant|ecrivain(?:e)?|writer|artist|painter|politician)\b",n))


def wiki_choose_name(raw,pages,context,subject,known):
    if regnal_number(raw) and arabic_regnal_token(raw.split()[1]) is not None:return None
    a=normalized_name_parts(raw)
    if not a:return None
    ranked=[]
    for page in pages:
        title=re.sub(r"\s*\([^)]*\)\s*$","",str(page.get("title",""))).strip()
        b=normalized_name_parts(title)
        if not b or len(b)<2 or len(b)>5 or not wiki_biography(page.get("text","")):continue
        if b[0] not in known and b[0]!=a[0]:continue
        if regnal_number(raw)!=regnal_number(title):continue
        if historical_epithet(raw)!=historical_epithet(title):continue
        if normalized(raw)==normalized(title) and raw==title:continue
        intro=wiki_context_words(page.get("text",""))-wiki_context_words(title)
        local_hits=intro&context
        subject_hits=intro&subject
        f=SequenceMatcher(None,a[0],b[0]).ratio()
        last=SequenceMatcher(None,a[-1],b[-1]).ratio()
        phonetic=wiki_phonetic(a[-1]); phonetic_b=wiki_phonetic(b[-1])
        sounds_alike=bool(len(phonetic)>=3 and phonetic==phonetic_b)
        if len(a)==1:
            # Un prénom seul ne doit pas être développé en une identité
            # supposée ; seul un patronyme distinctif peut être complété.
            if a[0] in known or len(a[0])<4:continue
            if last<.76 and not sounds_alike:continue
            if len(local_hits|subject_hits)<2:continue
            score=.78+.12*last+.04*min(3,len(local_hits|subject_hits))
        else:
            if f<.82:continue
            if last<.76 and not sounds_alike and not (len(a[-1])>=3 and b[-1].startswith(a[-1])):continue
            exact_parts=a==b
            if not exact_parts and not (local_hits or subject_hits):continue
            score=.44*f+.42*last+.13*min(1,len(local_hits|subject_hits))
            if exact_parts:score=max(score,.98)
        ranked.append((score,title,page))
    ranked.sort(key=lambda x:-x[0])
    if not ranked:return None
    if len(ranked)>1 and normalized(ranked[0][1])!=normalized(ranked[1][1]) and ranked[0][0]-ranked[1][0]<.07:return None
    score,title,page=ranked[0]
    return {"before":raw,"after":title,"url":page["url"],"score":round(score,3)}


def wiki_candidates(record, people, known):
    transcript=record.get("transcript","")
    segments=transcript_segments(transcript)
    candidates={}
    for person in people:
        for name in [person["name"]]+person.get("aliases",[]):
            key=normalized(name)
            parts=normalized_name_parts(name)
            if not parts or (len(parts)==1 and (parts[0] in known or len(parts[0])<4)):continue
            if isolated_name_article(name) or blocked_name_fragment(name) or unnamed_role_label(name) or contextual_nonperson(name,person.get("context","")):continue
            if not name_match(transcript,name) and len(parts)==1:continue
            candidates.setdefault(key,{"name":name,"role":person.get("role",""),"context":person.get("context",""),"priority":1 if len(parts)>1 else 2})
    # Détecte aussi un patronyme isolé en majuscule, même sans modèle spaCy.
    # Les mots du début de phrase ne sont pas automatiquement des personnes.
    excluded=set().union(*(set(normalized_name_parts(p["name"])) for p in people)) if people else set()
    for seg in segments:
        text=seg["text"]
        for m in re.finditer(NAME_WORD,text):
            word=m.group(); key=normalized(word)
            if key in known or key in excluded or key in LOWER_NAME_BLOCK or key in STOPWORDS or key in WIKI_WORD_NOISE or isolated_name_article(word) or len(key)<5:continue
            prefix=text[:m.start()].rstrip()
            if not prefix or prefix[-1] in ".!?":continue
            if not name_start_allowed(text,m.start()) or contextual_nonperson(word,text,m.start()):continue
            if key not in candidates:candidates[key]={"name":word,"role":"","context":text,"priority":3}
    joined=" ".join(seg["text"] for seg in segments)
    for key in WIKI_SEARCH_HINTS:
        if name_match(joined,key):
            existing=candidates.get(key,{})
            candidates[key]={"name":existing.get("name",key),"role":existing.get("role",""),"context":person_context_excerpt(joined,key,250),"priority":0}
    # Borné pour ne pas allonger démesurément l'analyse.
    return sorted(candidates.values(),key=lambda x:(x["priority"],-len(x["name"])))[:24]


def apply_wiki_corrections(transcript, corrections):
    """Remplace les mots complets, même s'ils chevauchent deux horodatages."""
    segments=transcript_segments(transcript)
    tokens=[]
    for idx,seg in enumerate(segments):
        for m in LOWER_NAME_TOKEN.finditer(seg["text"]):
            tokens.append((idx,m.start(),m.end(),normalized(m.group())))
    known=FIRST_NAME_KEYS
    changes={}
    applied=[]
    used=set()
    for item in sorted(corrections,key=lambda x:-len(x["before"].split())):
        if any(re.search(r"\d",item.get(k,"")) for k in ("before","after")):continue
        wanted=[normalized(m.group()) for m in LOWER_NAME_TOKEN.finditer(item["before"])]
        if not wanted:continue
        count=len(wanted)
        hits=[]
        for i in range(len(tokens)-count+1):
            block=tokens[i:i+count]
            if any(j in used for j in range(i,i+count)) or [x[3] for x in block]!=wanted:continue
            valid=True
            if item.get("engine")=="Google":
                actual=" ".join(segments[j]["text"][start:end] for j,start,end,_ in block)
                if actual==item["after"]:continue
            for left,right in zip(block,block[1:]):
                li,_,le,_=left;ri,rs,_,_=right
                if li==ri:
                    valid=valid and segments[li]["text"][le:rs].isspace()
                else:
                    t,u=segments[li]["time"],segments[ri]["time"]
                    valid=valid and ri==li+1 and not segments[li]["text"][le:].strip() and not segments[ri]["text"][:rs].strip() and (t is None or u is None or 0<=u-t<=30)
            # Évite « François François Rabelais » lorsqu'un prénom précède.
            if count==1 and i and tokens[i-1][0]==block[0][0]:
                previous=tokens[i-1]
                if previous[3] in known and segments[previous[0]]["text"][previous[2]:block[0][1]].isspace():valid=False
            if not valid:continue
            groups=[]
            for token in block:
                if not groups or groups[-1][0][0]!=token[0]:groups.append([token])
                else:groups[-1].append(token)
            words=item["after"].split()
            if len(words)<len(groups):continue
            pos=0
            for j,group in enumerate(groups):
                amount=len(words)-pos if j==len(groups)-1 else min(len(group),len(words)-pos-(len(groups)-j-1))
                replacement=" ".join(words[pos:pos+amount]);pos+=amount
                idx,start,_,_=group[0]
                changes.setdefault(idx,[]).append((start,group[-1][2],replacement))
            used.update(range(i,i+count))
            if segments[block[0][0]]["time"] is not None:hits.append(segments[block[0][0]]["time"])
        if hits:applied.append({**item,"times":sorted(set(hits))})
    if not changes:return transcript,[]
    for idx,items in changes.items():
        value=segments[idx]["text"]
        for start,end,new in sorted(items,reverse=True):value=value[:start]+new+value[end:]
        segments[idx]["text"]=value
    return "\n".join((f'[{clock(seg["time"])}] ' if seg["time"] is not None else "")+seg["text"] for seg in segments),applied


def correct_transcript_wikipedia(record, people):
    original=record.get("transcript","")
    if not original.strip():return
    signature=hashlib.sha256(json.dumps(["wiki-name-v2-chiffres-conserves",original,record.get("title",""),record.get("description","")],ensure_ascii=False).encode()).hexdigest()
    if record.get("wiki_correction_signature")==signature and record.get("transcript_corrected_cache"):
        record["transcript"]=record["transcript_corrected_cache"]
        return
    record["transcript_corrections"]=[]
    known=FIRST_NAME_KEYS
    candidates=wiki_candidates(record,people,known)
    subject=wiki_context_words(record.get("title","")+" "+record.get("description",""))
    subject.update(wiki_context_words(" ".join(x["term"] for x in record.get("topic_keywords",[])[:10])))
    # Regroupe les variantes qui pointent vers la même requête (un seul appel).
    def search_query(candidate):
        name=candidate["name"]; key=normalized(name)
        hinted=WIKI_SEARCH_HINTS.get(key)
        if hinted:return hinted
        if len(normalized_name_parts(name))==1:
            terms=person_search_context(record,candidate)
            if terms:return name+" "+terms[0]
        return name
    pairs=[(candidate,search_query(candidate)) for candidate in candidates]
    queries=list(dict.fromkeys(query for _,query in pairs))
    results={}
    if queries:
        with ThreadPoolExecutor(max_workers=min(6,len(queries))) as pool:
            responses=pool.map(lambda q:wiki_search_people(q,record.get("language","")),queries)
            results=dict(zip(queries,responses))
    matches=[]
    for candidate,query in pairs:
        context=wiki_context_words(candidate["context"])|wiki_context_words(candidate.get("role",""))
        match=wiki_choose_name(candidate["name"],results.get(query,[]),context,subject,known)
        if match:matches.append(match)
    corrected,applied=apply_wiki_corrections(original,matches)
    record["transcript"]=corrected
    record["transcript_corrections"]=applied
    # Une absence de résultat peut être un incident réseau : ne la fige pas.
    if applied:
        record["wiki_correction_signature"]=signature
        record["transcript_corrected_cache"]=corrected
    else:
        record.pop("wiki_correction_signature",None)
        record.pop("transcript_corrected_cache",None)


def names_in_first_source(raw,text):
    """Repère les noms ressemblant à la forme transcrite dans un seul texte."""
    original=normalized_name_parts(raw)
    if not original: return []
    raw=format_regnal_name(raw)
    original=normalized_name_parts(raw)
    raw_number=regnal_number(raw)
    raw_epithet=historical_epithet(raw)
    found={}
    for m in re.finditer(NAME,str(text or "")):
        words=m.group().split()
        for i in range(len(words)):
            for length in range(2,min(5,len(words)-i)+1):
                name=" ".join(words[i:i+length])
                if blocked_name_fragment(name):continue
                candidate_number=regnal_number(name)
                # Un nom complet non royal ne peut pas devenir un souverain
                # simplement parce qu'il partage le même prénom.
                if not raw_number and len(original)>1 and candidate_number:continue
                if raw_number:
                    name=format_regnal_name(name)
                    if len(raw.split())==2 and len(name.split())!=2:continue
                parts=normalized_name_parts(name)
                if raw_epithet and historical_epithet(name)!=raw_epithet:continue
                if raw_number and regnal_number(name)!=raw_number:continue
                if raw_number and len(raw.split())>2 and len(name.split())<len(raw.split()):continue
                if len(parts)<2 or len(parts)>max(3 if raw_number else 2,len(original)): continue
                if words[i+length-1].islower(): continue
                fst=SequenceMatcher(None,original[0],parts[0]).ratio()
                if len(parts[0])<=2 and fst<.82 and parts[0] not in FIRST_NAME_KEYS:continue
                if len(original)==1:
                    if fst<.82: continue
                    similarity=fst
                else:
                    last=SequenceMatcher(None,original[-1],parts[-1]).ratio()
                    whole=SequenceMatcher(None," ".join(original)," ".join(parts)).ratio()
                    if len(original)>1 and any(normalized(w) in {"de","du","des"} for w in raw.split()[1:]) and not raw_number and last<.65:
                        continue
                    # Il suffit qu'une partie du nom soit proche, puisqu'on ne
                    # consulte ici que le premier résultat de la recherche ciblée.
                    if whole<.58 and not (fst>=.86 and last>=.30) and not (last>=.88 and fst>=.35): continue
                    similarity=.4*fst+.5*last+.1*whole
                k=normalized(name)
                if k not in found or found[k][1]<similarity:
                    found[k]=(name,similarity)
    return sorted(found.values(),key=lambda x:-x[1])


def choose_person_identity(person, results, context_terms, description=""):
    """Utilise seulement le premier résultat, priorité au nom du profil/titre."""
    raw=person["name"]
    if not results:
        return {"status":"unconfirmed","sources":[],"reason":"Aucun premier résultat Google accessible.","candidates":[]}
    first=results[0]
    url=first.get("url","")
    if not source_host(url):
        return {"status":"unconfirmed","sources":[],"reason":"Le premier résultat ne fournit pas de source exploitable.","candidates":[]}
    role=person.get("role","")
    role_keys=paper_keys(role) if role and not role.startswith("Rôle non") else set()
    subject=set().union(*(paper_keys(term) for term in context_terms))-role_keys
    evidence=" ".join(str(first.get(k,"")) for k in ("profile_heading","title","snippet","profile_text"))
    evidence_keys=paper_keys(evidence)
    # Le nom indiqué dans la fiche (titre ou en-tête) prime sur un mot trouvé
    # au hasard dans le corps du document. Pas de score de fiabilité multi-sites.
    chosen=None
    for field in ("profile_heading","title","snippet","profile_text"):
        matches=names_in_first_source(raw,first.get(field,""))
        if matches:
            chosen=matches[0]
            break
    if not chosen:
        return {"status":"unconfirmed","sources":[],"reason":"Aucun prénom et nom compatibles dans le premier résultat.","candidates":[]}
    name,similarity=chosen
    source={"url":url,"title":first.get("title",""),"engine":first.get("engine","Google"),
            "page_read":bool(first.get("profile_read"))}
    candidate={"name":name,"similarity":round(similarity,3),"topics":[t for t in context_terms if paper_keys(t)&subject&evidence_keys],
               "role_hit":bool(role_keys&evidence_keys),"eligible":True,"sources":[source]}
    # L'orthographe est celle de la source ; le niveau de ressemblance n'est
    # pas une probabilité ni un recoupement entre plusieurs sites.
    return {"status":"confirmed" if raw.casefold()==name.casefold() else "corrected","name":name,
            "sources":[source],"reason":"Nom extrait du premier résultat Google." if first.get("engine")=="Google" else "Nom explicite dans la description de la vidéo.",
            "candidates":[candidate]}


def google_text_correction(raw, identity, result, record, person):
    """Exige un nom complet proche et des indices indépendants du prénom."""
    target=identity.get("name","")
    a,b=normalized_name_parts(raw),normalized_name_parts(target)
    if len(a)!=2 or len(b)!=2 or raw==target:return None
    if regnal_number(raw) or regnal_number(target) or historical_epithet(raw) or historical_epithet(target):return None
    if re.search(r"\d",raw+target) or min(len(a[-1]),len(b[-1]))<3:return None
    if blocked_name_fragment(target) or ROLE_RE.search(target):return None
    url=result.get("url","")
    if not source_host(url) or source_host(url) in YOUTUBE_HOSTS:return None
    first=SequenceMatcher(None,a[0],b[0]).ratio()
    last=SequenceMatcher(None,a[-1],b[-1]).ratio()
    if first<.80 or last<.59:return None
    heading=" ".join(result.get(k,"") or "" for k in ("title","profile_heading"))
    if not name_match(heading,target):return None
    evidence=" ".join(result.get(k,"") or "" for k in ("snippet","profile_text","title"))
    words=wiki_context_words(evidence)-wiki_context_words(raw+" "+target)
    local=wiki_context_words(" ".join([record.get("title",""),record.get("description","")[:1500],
                                    person.get("context",""),person.get("role","")]))
    matches=words & local
    # Une graphie déjà attestée ailleurs dans le documentaire renforce le choix.
    attested=name_match(record.get("transcript_original",""),target)
    if a!=b and not (matches or attested):return None
    if last<.75 and not (attested or len(matches)>=2):return None
    return {"before":raw,"after":target,"url":url,"engine":"Google"}


def people_verification_signature(record):
    return hashlib.sha256(("verify-v14-google-transcript|"+str(record.get("people_signature",""))+"|"+
                          str(record.get("keyword_signature",""))).encode()).hexdigest()


def verify_people_online(record, entries, force=False, progress=None):
    entries=[p for p in entries if not isolated_name_article(p.get("name")) and not isolated_name_article(p.get("original_name"))
             and not unnamed_role_label(p.get("name")) and not unnamed_role_label(p.get("original_name"))]
    signature=people_verification_signature(record)
    if not force and record.get("verification_signature")==signature:
        return deduplicate_people(record.get("verified_person_details",entries))
    jobs=[]
    for i,person in enumerate(entries):
        terms=person_search_context(record,person)
        query=person["name"] if len(normalized_name_parts(person["name"]))>=2 else " ".join([person["name"]]+terms)
        jobs.append({"id":str(i),"query":query,"context":terms})
    wiki_verified={normalized(x["after"]):x for x in record.get("transcript_corrections",[])
                   if x.get("engine")!="Correction utilisateur"}
    google_jobs=[job for job,person in zip(jobs,entries) if normalized(person["name"]) not in wiki_verified]
    def report(phase,done,total):
        if progress:progress(phase,done,total)
    fetched=fetch_google_people(google_jobs,lambda d,t:report("Recherches Google",d,t)) if google_jobs else {"results":{}}
    google=enrich_person_results(google_jobs,fetched.get("results",{}),
        progress=lambda d,t:report("Lecture des sources",d,t))
    report("Validation des identités",0,len(entries))
    own=publisher_person_result(record)
    revised=[]
    substitutions=[]
    for i,(job,person) in enumerate(zip(jobs,entries),1):
        wiki=wiki_verified.get(normalized(person["name"]))
        if wiki:
            revised.append({**person,"original_name":wiki["before"],"verification":"corrected",
                "verification_sources":[{"url":wiki["url"],"title":wiki["after"],"engine":"Wikipédia","page_read":True}],
                "verification_reason":"Nom rapproché de Wikipédia et du sujet de la vidéo."})
            report("Validation des identités",i,len(entries))
            continue
        first=google.get(job["id"],[])[:1]
        attempts=[{"engine":"Google","query":job["query"],"count":len(first)}]
        if first:
            # La description officielle est déjà disponible si le premier lien
            # est précisément la vidéo analysée ; il n'y a pas de deuxième lien.
            try: same_video=video_id(first[0]["url"])==record["id"]
            except (ValueError,TypeError,KeyError): same_video=False
            if same_video and own:
                first=[{**first[0],"profile_text":record.get("description",""),"profile_read":True}]
            identity=choose_person_identity(person,first,job["context"])
        else:
            if fetched.get("error") or fetched.get("blocked"):
                attempts[0]["note"]="Google indisponible ou bloqué."
            # Conserve le cas utile d'un prénom complété directement par la
            # description de la vidéo, sans autre recherche ni autre lien.
            identity=choose_person_identity(person,own,job["context"]) if own else choose_person_identity(person,[],job["context"])
            if own: attempts.append({"engine":"Description de la vidéo","count":1})
        entry={**person,"original_name":person.get("original_name",person["name"]),"verification":identity["status"],
               "verification_sources":identity.get("sources",[]),"verification_query":job["query"],
               "verification_attempts":attempts,"verification_reason":identity.get("reason",""),
               "verification_candidates":identity.get("candidates",[])}
        if identity["status"] in {"corrected","confirmed"}:
            entry["name"]=identity["name"]
        if first and identity.get("name"):
            if (identity["name"]!=person["name"] and len(normalized_name_parts(person["name"]))==2
                    and not google_text_correction(person["name"],identity,first[0],record,person)):
                entry["name"]=person["name"]
                entry["verification"]="unconfirmed"
            for spelling in [person["name"]]+person.get("aliases",[]):
                change=google_text_correction(spelling,identity,first[0],record,person)
                if change:substitutions.append(change)
        revised.append(entry)
        report("Validation des identités",i,len(entries))
    if substitutions:
        targets={}
        for change in substitutions:
            targets.setdefault(normalized(change["before"]),set()).add(change["after"])
        substitutions=[c for c in substitutions if len(targets[normalized(c["before"])])==1]
        corrected,log=apply_wiki_corrections(record["transcript"],substitutions)
        record["transcript"]=corrected
        record.setdefault("transcript_corrections",[]).extend(log)
        for entry in revised:
            if entry.get("context"):
                entry["context"]=apply_wiki_corrections(entry["context"],log)[0]
            for change in log:
                if entry["name"]==change["after"]:
                    entry["times"]=sorted(set(person_times(entry)+change["times"]))
    for entry,original in zip(revised,entries):
        if original.get("name") in {v for _,v in SPOKEN_IDENTITIES}:
            entry["name"]=original["name"]
    revised=deduplicate_people(merge_leonard_mentions(revised,record.get("id")))
    record["verified_person_details"]=revised
    record["verified_people"]=[p["name"] for p in revised]
    record["verification_signature"]=signature
    record["verification_note"]="Google indisponible ou limité ; description utilisée lorsqu’elle contient le nom." if fetched.get("error") or fetched.get("blocked") or (jobs and not fetched.get("results")) else "Identités extraites du premier résultat Google."
    return revised


def one_letter_apart(a,b):
    if a==b:return True
    if abs(len(a)-len(b))>1:return False
    if len(a)==len(b):return sum(x!=y for x,y in zip(a,b))<=1
    short,long=(a,b) if len(a)<len(b) else (b,a)
    i=next((i for i,(x,y) in enumerate(zip(short,long)) if x!=y),len(short))
    return short[i:]==long[i+1:]


def person_times(person):
    return sorted({int(t) for t in (person.get("times") or person.get("mentions") or [])
                   if isinstance(t,(int,float)) and t>=0})


@lru_cache(maxsize=8192)
def name_identity_key(name):
    parts=normalized(str(name or "")).replace("’","'").split()
    known=FIRST_NAME_KEYS
    expanded=[]
    for part in parts:
        pieces=part.split("-")
        if len(pieces)>1 and (part in known or all(x in known for x in pieces)):expanded.extend(pieces)
        else:expanded.append(part)
    parts=expanded
    number=regnal_number(name)
    if number and len(parts)>1:
        territory=regnal_territory_key(name)
        parts=[parts[0],number.lower()]+([territory] if territory else [])
    return " ".join(parts)


def phonetic_given(value):
    value=normalized(value)
    value=re.sub(r"c(?=[aou])","k",value)
    value=re.sub(r"ph","f",value)
    value=re.sub(r"[sxt]$","",value)
    return value


def compound_short_match(short,full):
    """Rattache une mention partielle à un seul nom composé proche."""
    if regnal_number(short.get("name","")) or regnal_number(full.get("name","")):return False
    if historical_epithet(short["name"]) or historical_epithet(full["name"]):return False
    known=FIRST_NAME_KEYS
    a,b=normalized_name_parts(short["name"]),normalized_name_parts(full["name"])
    if not a or len(b)<=len(a) or not all(x in known for x in b[:-1]):return False
    ta={t for t in person_times(short)+short.get("mentions",[]) if isinstance(t,(int,float))}
    tb={t for t in person_times(full)+full.get("mentions",[]) if isinstance(t,(int,float))}
    if not ta or not tb or min(abs(x-y) for x in ta for y in tb)>90:return False
    ra,rb=normalized(visible_person_role(short.get("role",""))),normalized(visible_person_role(full.get("role","")))
    if ra and rb and ra!=rb:return False
    if short.get("verification") in {"confirmed","corrected"} and full.get("verification") in {"confirmed","corrected"}:
        sa={x.get("url") for x in short.get("verification_sources",[]) if x.get("url")}
        sb={x.get("url") for x in full.get("verification_sources",[]) if x.get("url")}
        if sa and sb and not sa&sb:return False
    given=b if b[-1] in known else b[:-1]
    # Fragment d'une série d'au moins deux prénoms (ex. Diane, Pauline Diane).
    if len(given)>=2 and all(x in known for x in a):
        if any(given[i:i+len(a)]==a for i in range(len(given)-len(a)+1)):return True
    # Prénom + patronyme, avec variantes phonétiques prudentes.
    if len(a)!=2 or len(b)<3 or a[-1]!=b[-1] or a[0] not in known:return False
    return any(a[0]==x or (min(len(a[0]),len(x))>=4 and
               (phonetic_given(a[0])==phonetic_given(x) or one_letter_apart(a[0],x))) for x in b[:-1])


def duplicate_person(a,b):
    na,nb=str(a.get("name","")),str(b.get("name",""))
    if not na or not nb:return False
    if name_identity_key(na)==name_identity_key(nb):return True
    role_a=normalized(visible_person_role(a.get("role","")))
    role_b=normalized(visible_person_role(b.get("role","")))
    if role_a==role_b=="empereur":
        variants_a={normalized(na),normalized(str(a.get("original_name","")))}
        variants_b={normalized(nb),normalized(str(b.get("original_name","")))}
        if any(variants_a&group and variants_b&group for group in HISTORICAL_ALIAS_GROUPS):return True
    if historical_epithet(na)!=historical_epithet(nb) and (historical_epithet(na) or historical_epithet(nb)):return False
    ra,rb=regnal_number(na),regnal_number(nb)
    # Alexandre II n'est jamais Alexandre III, même si les noms se ressemblent.
    if ra or rb:
        if not ra or ra!=rb:return False
        pa,pb=na.split(),nb.split()
        if not one_letter_apart(normalized(pa[0]),normalized(pb[0])):return False
        ta,tb=person_times(a),person_times(b)
        if not ta or not tb or min(abs(x-y) for x in ta for y in tb)>90:return False
        territories_a,territories_b=regnal_territory_key(na),regnal_territory_key(nb)
        # Différer le rapprochement d'une forme sans territoire : il faut
        # connaître tous les souverains de la fiche avant de trancher.
        return territories_a==territories_b
    wa,wb=normalized_name_parts(na),normalized_name_parts(nb)
    if len(wa)<2 or len(wb)<2 or len(wa)!=len(wb):return False
    if min(len(wa[-1]),len(wb[-1]))<5:return False
    # Deux profils confirmés différents ne sont pas assimilés sur une faute possible.
    if a.get("verification") in {"confirmed","corrected"} and b.get("verification") in {"confirmed","corrected"}:
        sa={x.get("url") for x in a.get("verification_sources",[]) if x.get("url")}
        sb={x.get("url") for x in b.get("verification_sources",[]) if x.get("url")}
        if sa and sb and not sa&sb:return False
    ta,tb=person_times(a),person_times(b)
    if not ta or not tb or min(abs(x-y) for x in ta for y in tb)>90:return False
    role_a,role_b=visible_person_role(a.get("role","")),visible_person_role(b.get("role",""))
    if role_a and role_b and normalized(role_a)!=normalized(role_b):return False
    different=sum(x!=y for x,y in zip(wa,wb))
    return different==1 and all(one_letter_apart(x,y) for x,y in zip(wa,wb))


def deduplicate_people(entries):
    """Fusionne les identités identiques et les coquilles plausibles au même passage."""
    result=[]
    def rank(p):
        name=p.get("name","")
        return (bool(regnal_number(name) and len(name.split())>2),
                bool(regnal_number(name) and arabic_regnal_token(name.split()[1]) is not None),p.get("verification") in {"confirmed","corrected"}, bool(visible_person_role(p.get("role",""))),len(normalized_name_parts(name)),
                "-" in name and name_identity_key(name)!=normalized(name),len(name.split()))
    def merge(old,person,prefer_full=False):
        primary,other=(old,person) if prefer_full else ((person,old) if rank(person)>rank(old) else (old,person))
        merged=dict(primary)
        primary_number=regnal_number(primary.get("name",""))
        if primary_number and primary_number==regnal_number(other.get("name","")):
            own,alternate=primary["name"].split(),other["name"].split()
            if arabic_regnal_token(own[1]) is None and arabic_regnal_token(alternate[1]) is not None:
                own[1]=alternate[1];merged["name"]=" ".join(own)
        merged["times"]=sorted(set(person_times(old)+person_times(person)))
        merged["mentions"]=sorted(set(old.get("mentions",[])+person.get("mentions",[])+merged["times"]))
        merged["aliases"]=list(dict.fromkeys(x for x in old.get("aliases",[])+person.get("aliases",[])+[other.get("name","")] if x and x!=primary["name"]))
        if not visible_person_role(merged.get("role","")) and visible_person_role(other.get("role","")):
            merged["role"]=other["role"]
            if other.get("context"):merged["context"]=other["context"]
        if not merged.get("context"):merged["context"]=other.get("context","")
        merged["explicit"]=bool(old.get("explicit") or person.get("explicit"))
        for field in ("screen_times",):
            if old.get(field) or person.get(field):
                merged[field]=sorted(set(old.get(field,[])+person.get(field,[])))
        # Ne pas perdre le bandeau OCR si la forme parlée est la plus complète.
        visual=[p for p in (primary,other) if p.get("source_screen")]
        if visual:
            screen=max(visual,key=lambda p:len(p.get("screen_role") or ""))
            merged["source_screen"]=True
            for field in ("screen_role","screen_text","screen_details"):
                if screen.get(field):merged[field]=screen[field]
            if screen.get("screen_role"):merged["role"]=screen["screen_role"]
        return merged

    for item in normalize_spoken_entries(entries):
        person=dict(item)
        if unnamed_role_label(person.get("name")) or unnamed_role_label(person.get("original_name")):continue
        if blocked_name_fragment(person.get("name")):
            original=person.get("original_name","")
            if not original or blocked_name_fragment(original) or not name_match(person.get("context",""),original):continue
            person["name"]=original
            person["verification"]="unconfirmed"
        if contextual_nonperson(person.get("name"),person.get("context","")) or contextual_nonperson(person.get("original_name"),person.get("context","")):continue
        if isolated_name_article(person.get("name")) or isolated_name_article(person.get("original_name")):
            # Anciennes fiches : récupérer une présentation clairement nommée
            # dans l'extrait, uniquement si son seul horodatage est connu.
            context=str(person.get("context",""))
            hits=list(re.finditer(rf"\b(?P<role>{HISTORICAL_TITLES})\s+(?P<given>{LOWER_NAME_TOKEN.pattern})",context,re.I))
            hits=[h for h in hits if normalized(h["given"]) in FIRST_NAME_KEYS and not isolated_name_article(h["given"])]
            if len(hits)!=1 or len(person_times(person))!=1:continue
            hit=hits[0]
            person={"name":display_name_case(hit["given"]),"role":hit["role"].lower(),"context":context,
                    "times":person_times(person),"mentions":person_times(person),"explicit":True}
        name,title=strip_person_title(person.get("name",""))
        original,_=strip_person_title(person.get("original_name",""))
        if original and len(normalized_name_parts(original))>1 and not regnal_number(original) and regnal_number(name):
            # Ancienne vérification trop permissive : la forme transcrite prime.
            name=original
            person["verification"]="unconfirmed"
        person["name"]=format_regnal_name(name)
        name=person["name"]
        if person.get("context") and len(person_times(person))==1:
            person["context"]=clean_accessibility_prefix(person["context"],person_times(person)[0])
        if title:person["role"]=title
        if not name or isolated_name_article(name) or ROLE_RE.fullmatch(name):continue
        matches=[i for i,old in enumerate(result) if duplicate_person(old,person)]
        if len(matches)!=1:
            result.append(person);continue
        idx=matches[0]
        result[idx]=merge(result[idx],person)

    # Souverain nommé et numéroté : le territoire peut être omis dans
    # les mentions suivantes, même à plusieurs minutes d'intervalle.
    # En cas d'homonymes de même numéro mais de territoires différents,
    # ne jamais choisir arbitrairement l'un d'entre eux.
    for person in list(result):
        if person not in result:continue
        name=person["name"]
        number=regnal_number(name)
        if not number or regnal_territory_key(name):continue
        first=normalized(name.split()[0])
        choices=[p for p in result if p is not person and regnal_number(p["name"])==number
                 and regnal_territory_key(p["name"]) and normalized(p["name"].split()[0])==first]
        if len(choices)==1:
            target=choices[0]
            result[result.index(target)]=merge(target,person,prefer_full=True)
            result.remove(person)

    # Les noms complets servent d'ancrage : on n'absorbe une variante
    # qu'en présence d'une seule identité complète compatible et proche.
    for person in list(result):
        if person not in result:continue
        choices=[p for p in result if p is not person and compound_short_match(person,p)]
        choices=[p for p in choices if not any(q is not p and compound_short_match(p,q) for q in choices)]
        if len(choices)==1:
            target=choices[0]
            result[result.index(target)]=merge(target,person,prefer_full=True)
            result.remove(person)

    # Une mention courte ne doit pas créer un doublon de l'identité complète.
    # En cas d'homonymes, un titre historique compatible permet de trancher
    # seulement s'il désigne une unique personne.
    for person in list(result):
        name=person["name"]
        if len(name.split())!=1:continue
        choices=[p for p in result if p is not person and len(p["name"].split())>1
                 and normalized(p["name"].split()[0])==normalized(name)]
        if len(choices)>1:
            choices=[p for p in choices if royal_role_compatible(person.get("role"),p.get("role"))]
        if len(choices)==1:
            target=choices[0]
            result[result.index(target)]=merge(target,person,prefer_full=True)
            result.remove(person)
    return sorted(result,key=lambda p:min(person_times(p) or [10**9]))


def correct_bramly(record):
    """Correction validée pour le bandeau de François Ier à 1:08:18."""
    if record.get("id")!="QsYOzIgUcSY":return False
    text=record.get("ocr_transcript","")
    fixed=re.sub(r"(?im)^\[1:08:18\]\s*Serge[-–— ]+Braml(?:e)?y[ \t]*$","[1:08:18] Serge Bramly",text)
    if "[1:08:18] Serge Bramly" not in fixed or "[1:08:18] Ecrivain" not in ocr_lines(fixed):return False
    changed=fixed!=text
    record["ocr_transcript"]=fixed
    def matches(name):
        return normalized(str(name)).replace("-"," ") in ("serge bramley","serge bramly")
    for field in ("verified_person_details","person_details","manual_people","ocr_people"):
        for person in record.get(field) or []:
            if not matches(person.get("name")):continue
            updates=dict(name="Serge Bramly",role="Ecrivain",context="")
            if field=="ocr_people":
                updates.update(screen_role="Ecrivain",screen_text="Serge Bramly — Ecrivain")
            if any(person.get(k)!=v for k,v in updates.items()):
                person.update(updates)
                changed=True
    if record.get("people"):
        names=["Serge Bramly" if matches(n) else n for n in record["people"]]
        if names!=record["people"]:
            record["people"]=names
            changed=True
    return changed


def explicit_dictionary_mentions(record):
    return copy.deepcopy(cached_explicit_dictionary_mentions(record.get("transcript",""),DICTIONARY_REVISION))

def explicit_dictionary_variants():
    """Inventaire cumulatif des identités et des prénoms explicitement autorisés seuls."""
    variants={}
    for name in sorted(DICTIONARY_ALL_TIMES):
        for variant in (name,*DICTIONARY_ALIASES.get(name,())):
            if mask_dictionary_exclusions(variant)==variant:
                variants.setdefault(normalized(variant),name)
    for name in FIRST_NAMES:
        key=normalized(name)
        if key in STANDALONE_FIRST_NAMES and key not in variants and mask_dictionary_exclusions(name)==name:
            variants[key]=DICTIONARY_ALIAS_MAP.get(key,name)
    return variants


@lru_cache(maxsize=32)
def cached_explicit_dictionary_mentions(transcript,revision):
    """Mentions littérales contrôlées par le dictionnaire, sans déduire d'identité."""
    variants=explicit_dictionary_variants()
    if not variants:return []
    pattern=re.compile(r"(?<!\w)(?:"+"|".join(dictionary_literal_pattern(v) for v in sorted(variants,key=lambda v:(-len(v),v)))+r")(?!\w)")
    found={}
    for group,body,starts in contiguous_transcript_groups(transcript_segments(transcript)):
        # Les crochets (bruitages, musique...) interrompent une identité.
        cleaned=mask_dictionary_exclusions(re.sub(r"\[[^\]\n]*\]",lambda m:"."*len(m[0]),body))
        # Garder aussi la graphie réellement prononcée (accents, traits d’union).
        normalized_body=[];offsets=[]
        for i,char in enumerate(cleaned):
            for unit in normalized(char):normalized_body.append(unit);offsets.append(i)
        for hit in pattern.finditer("".join(normalized_body)):
            key=normalized(re.sub(r"[\s\-‐‑–—]+"," ",hit.group()))
            canonical=variants.get(hit.group()) or variants.get(key)
            if canonical is None:
                canonical=next((v for k,v in variants.items() if re.fullmatch(dictionary_literal_pattern(k),hit.group())),None)
            if not canonical:continue
            start,end=offsets[hit.start()],offsets[hit.end()-1]+1
            while end<len(body) and unicodedata.combining(body[end]):end+=1
            first=bisect_right(starts,start)-1
            last=bisect_right(starts,end-1)-1
            context=" ".join(seg["text"] for seg in group[first:last+1])
            if contextual_nonperson(canonical,context):continue
            item=found.setdefault(canonical,{"name":canonical,"role":"","context":context,"times":[],"mentions":[],"aliases":[],"dictionary_mentions":[],"explicit":True})
            surface=body[start:end]
            if surface not in item["dictionary_mentions"]:item["dictionary_mentions"].append(surface)
            stamp=group[first]["time"]
            if stamp is not None:item["times"].append(stamp);item["mentions"].append(stamp)
    for item in found.values():
        for field in ("times","mentions"):item[field]=sorted(set(item[field]))
    return list(found.values())


def apply_explicit_dictionary_people(record,entries):
    """Compléter les fiches existantes, même sans réanalyse externe."""
    result=[dict(p) for p in entries if mask_dictionary_exclusions(p["name"])==p["name"]]
    for person in explicit_dictionary_mentions(record):
        key=name_identity_key(person["name"])
        match=next((p for p in result if name_identity_key(p["name"])==key),None)
        if match:
            for field in ("times","mentions"):
                match[field]=sorted(set((match.get(field) or [])+person[field]))
            match["dictionary_mentions"]=list(dict.fromkeys((match.get("dictionary_mentions") or [])+person["dictionary_mentions"]))
        else:
            result.append(person)
    return sorted(result,key=lambda p:min(person_times(p) or [10**9]))


def display_people(record):
    if record.get("manual_people") is not None and record.get("manual_people_exact"):
        manual=[dict(p) for p in record["manual_people"] if isinstance(p,dict) and str(p.get("name") or "").strip()]
        visual={normalized(v["name"]):v for v in recover_screen_people(record)}
        for person in manual:
            match=visual.get(normalized(person["name"]))
            if match:
                for field in ("source_screen","screen_times","screen_role","screen_details","screen_text"):
                    if field in match:person[field]=match[field]
                person["times"]=sorted(set((person.get("times") or [])+match.get("screen_times",[])))
        return apply_explicit_dictionary_people(record,manual)
    if record.get("manual_people") is not None:
        entries=record["manual_people"]
    else:
        entries=record.get("verified_person_details",record.get("person_details",
            [{"name":str(name),"role":"","context":"","times":[]} for name in record.get("people",[])]))
        entries=[p for p in entries if not spoken_interjection(p.get("name"))]
    # Réunir les deux sources avant la fusion finale des répétitions.
    entries=[p for p in entries if isinstance(p,dict) and str(p.get("name") or "").strip()]
    result=merge_leonard_mentions(merge_screen_people(merge_leonard_mentions(entries,record.get("id")),recover_screen_people(record)),record.get("id"))
    result=deduplicate_people(result)
    visible=[]
    for p in result:
        if blocked_name_fragment(p.get("name","")) or mask_dictionary_exclusions(p["name"])!=p["name"]:continue
        # Après fusion des identités, afficher toutes les occurrences déjà
        # reconnues, et non uniquement les repères de présentation.
        # Ne pas modifier les repères internes utilisés pour les rapprochements.
        times=sorted({int(t) for field in ("times","mentions","screen_times")
                      for t in (p.get(field) or []) if isinstance(t,(int,float)) and t>=0})
        visible.append({**p,"times":times})
    return apply_explicit_dictionary_people(record,visible)


def display_keywords(record):
    entries=record["manual_keywords"] if record.get("manual_keywords") is not None else record.get("topic_keywords",[])
    return merge_hashtags(entries,record.get("description",""))


def section(icon: str, title: str, count: int):
    st.markdown(f'<div class="section"><i>{safe(icon)}</i><b>{safe(title)}</b>'
                f'<span class="count">{count}</span></div>', unsafe_allow_html=True)


def show_papers(items: list[dict], record: dict, empty: str):
    with st.container(border=True):
        if not record["searched"]:
            st.caption("La date ou les mots-clés nécessaires à la recherche sont indisponibles.")
        elif not items:
            st.caption(empty)
        for i, paper in enumerate(items):
            if i:
                st.divider()
            title, action = st.columns([5, 1], vertical_alignment="center")
            with title:
                st.markdown(f'<div class="paper-title">{safe(paper["title"])}</div>'
                            f'<div class="paper-meta">{safe(paper["authors"] or "Auteur non renseigné")}'
                            f' · {safe(paper["date"])}<br>{safe(paper["journal"])}'
                            f'<br>DOI : {safe(paper["doi"])}</div>', unsafe_allow_html=True)
            with action:
                st.link_button("DOI ↗", paper["url"], use_container_width=True)


def visible_person_role(value):
    role=str(value or "").strip()
    if normalized(role) in {"role non precise dans la transcription","role non indique a l’ecran","role non indique a l'ecran"}:
        return ""
    return role_initial(role)


def life_name_key(name):
    name=re.sub(r"\s*\([^)]*\)\s*$","",str(name or "")).strip()
    if regnal_number(name):
        return name_identity_key(name)
    return " ".join(re.sub(r"[-‐‑–—'’]"," ",normalized(name)).split())


def life_context_terms(text):
    noise=set("roi reine prince princesse empereur impératrice histoire secrets siècle siecle siècle france femme homme famille fils fille vie mort naissance documentaire vidéo chateau château année annees ans français francaise".split())
    return {w for w in re.findall(r"[^\W\d_]+",normalized(str(text or ""))) if len(w)>=4 and w not in noise and w not in STOPWORDS}


def wikidata_entities(ids):
    """Lire les déclarations structurées par groupes, sans recherche Google."""
    results={}
    for start in range(0,len(ids),30):
        try:
            response=requests.get("https://www.wikidata.org/w/api.php",
                params={"action":"wbgetentities","ids":"|".join(ids[start:start+30]),
                        "props":"claims|labels|aliases|descriptions|sitelinks","sitefilter":"frwiki","languages":"fr|en",
                        "format":"json","formatversion":2},
                headers={"User-Agent":"Eclaireur/1.0 (local educational video research; biographical dates)"},
                timeout=(4,10))
            response.raise_for_status()
            entities=response.json().get("entities",{})
            if isinstance(entities,dict):results.update(entities)
        except (requests.RequestException,ValueError,TypeError):
            continue
    return results


def life_claim_values(entity,prop):
    claims=entity.get("claims",{}).get(prop,[])
    valid=[c for c in claims if c.get("rank")!="deprecated" and c.get("mainsnak",{}).get("snaktype")=="value"]
    preferred=[c for c in valid if c.get("rank")=="preferred"]
    return [c["mainsnak"].get("datavalue",{}).get("value") for c in preferred or valid]


def life_date_claim(entity,prop):
    dates=set()
    for value in life_claim_values(entity,prop):
        if not isinstance(value,dict):continue
        m=re.match(r"^([+-])(\d+)-",str(value.get("time","")))
        precision=value.get("precision",0)
        if not m or not isinstance(precision,int) or precision<7:continue
        year=int(m[2])*(-1 if m[1]=="-" else 1)
        if not -10000<=year<=datetime.now().year:continue
        dates.add((year,min(precision,9)))
    # Ne pas choisir arbitrairement parmi plusieurs années contradictoires.
    if len(dates)!=1:return None
    year,precision=next(iter(dates))
    return {"year":year,"precision":precision}


def life_is_human(entity):
    return any(isinstance(v,dict) and (v.get("id")=="Q5" or v.get("numeric-id")==5)
               for v in life_claim_values(entity,"P31"))


def life_candidate_names(page,entity):
    names=[page.get("title","")]
    for lang in ("fr","en"):
        names.append(entity.get("labels",{}).get(lang,{}).get("value",""))
        names.extend(a.get("value","") for a in entity.get("aliases",{}).get(lang,[]))
    return [n for n in names if n]


def choose_person_life_dates(person,pages,entities,subject):
    """Pas de correction d'identité : attribution prudente à un humain attesté."""
    name=person["name"]
    key=life_name_key(name)
    given=key.split()[0] if key else ""
    if not given:return None
    role=visible_person_role(person.get("screen_role")) or visible_person_role(person.get("role"))
    subject_terms=life_context_terms(subject)-life_context_terms(name)
    local_terms=life_context_terms(person.get("context",""))-life_context_terms(name)
    number=regnal_number(name)
    short=len(name.split())==1
    bare_regnal=bool(number and not regnal_territory_key(name))
    candidates={}
    for page in pages:
        qid=str(page.get("qid",""))
        if not re.fullmatch(r"Q[1-9]\d*",qid):continue
        entity=entities.get(qid,{})
        if not life_is_human(entity):continue
        names=life_candidate_names(page,entity)
        keys={life_name_key(n) for n in names}
        exact=key in keys
        if not exact and not short and not number:
            parts=normalized_name_parts(name)
            exact=len(parts)>=2 and any(normalized_name_parts(n)==parts for n in names)
        if not exact:
            if short:
                if not any(k.startswith(key+" ") for k in keys):continue
            elif bare_regnal:
                if not any(k.startswith(key+" ") for k in keys):continue
            else:continue
        birth=life_date_claim(entity,"P569")
        death=life_date_claim(entity,"P570")
        # Une personne homonyme sans dates doit rester dans l'arbitrage.
        # Sinon, on risquerait de sélectionner le seul homonyme documenté.
        if birth and death and (death["year"]<birth["year"] or
            birth["precision"]>=9 and death["precision"]>=9 and death["year"]-birth["year"]>150):
            birth=death=None
        info=" ".join([page.get("text",""),page.get("title","")]+[v.get("value","") for v in entity.get("descriptions",{}).values()])
        words=life_context_terms(info)-life_context_terms(name)
        title_hits=words&subject_terms
        excerpt_hits=words&local_terms
        role_hit=bool(role and name_match(info,role))
        # Un prénom seul ou un souverain sans territoire exige du contexte.
        if (short or bare_regnal) and not (title_hits and (excerpt_hits or role_hit or len(title_hits)>=2)):
            continue
        score=(10 if exact else 6)+min(4,len(title_hits))*2+min(4,len(excerpt_hits))+int(role_hit)*2
        item={"qid":qid,"name":page.get("title",name),"birth":birth,"death":death,
              "url":"https://www.wikidata.org/wiki/"+qid,
              "wiki_url":("https://fr.wikipedia.org/wiki/"+quote(entity.get("sitelinks",{}).get("frwiki",{}).get("title","").replace(" ","_"),safe="()_-")
                          if entity.get("sitelinks",{}).get("frwiki",{}).get("title") else page.get("url",""))}
        if qid not in candidates or score>candidates[qid][0]:candidates[qid]=(score,item)
    ranked=sorted(candidates.values(),key=lambda x:-x[0])
    if not ranked or len(ranked)>1 and ranked[0][0]-ranked[1][0]<3:return None
    chosen=ranked[0][1]
    return chosen if chosen["birth"] or chosen["death"] else None


def life_subject_title(title):
    parts=re.split(r"\s+[-–—|｜]\s+",str(title or ""))
    # Certains épisodes commencent par le nom de la série, d'autres le
    # terminent par celui-ci. Ne jamais confondre la série et son personnage.
    while len(parts)>1 and normalized(parts[0]).replace("’","'").strip() in {"secrets d'histoire","secrets d histoires","secrets d histoire"}:
        parts.pop(0)
    return parts[0].strip()


def verified_title_period(record):
    """Corrections documentées des homonymes signalés, limitées au sujet exact."""
    subject=life_subject_title(record.get("title",""))
    key=normalized(subject).replace("’","'")
    if name_match(key,"marie de roumanie") and ("reine des carpates" in key or record.get("id")=="1Xy9vCibtpQ"):
        return {"person":"Marie de Roumanie","label":"19e–20e siècles","dates":"1875–1938",
                "birth":{"year":1875,"precision":9},"death":{"year":1938,"precision":9},
                "source":"Marie de Saxe-Cobourg-Gotha, reine de Roumanie · Larousse",
                "url":"https://www.larousse.fr/encyclopedie/personnage/Marie_de_Saxe-Cobourg-Gotha/181168",
                "wiki_url":"https://fr.wikipedia.org/wiki/Marie_de_Saxe-Cobourg-Gotha",
                "subject_key":normalized(subject),"verified":True}
    if name_match(key,"agrippine") and ("tu seras un monstre" in key or name_match(key,"agrippine la jeune") or record.get("id")=="hUryKk-939o"):
        return {"person":"Agrippine la Jeune","label":"1er siècle","dates":"15–59",
                "birth":{"year":15,"precision":9},"death":{"year":59,"precision":9},
                "source":"Agrippine la Jeune, mère de Néron · Larousse",
                "url":"https://www.larousse.fr/encyclopedie/personnage/Agrippine_la_Jeune/104273",
                "wiki_url":"https://fr.wikipedia.org/wiki/Agrippine_la_Jeune",
                "subject_key":normalized(subject),"verified":True}
    if name_match(key,"diane de poitiers") and ("reine des favorites" in key or normalized(subject)=="diane de poitiers"):
        return {"person":"Diane de Poitiers","label":"15e–16e siècles","dates":"1499 ou 1500 – 1566",
                "death":{"year":1566,"precision":9},
                "source":"Naissance discutée : 1499 (BnF) ou 1500 (IRHT-CNRS) ; décès en 1566",
                "url":"https://catalogue.bnf.fr/ark:/12148/cb122465322",
                "wiki_url":"https://fr.wikipedia.org/wiki/Diane_de_Poitiers",
                "subject_key":normalized(subject),"verified":True}
    return {}


def title_name_hint(record,entries):
    """Nom de tête utilisable sans nouvelle analyse et sans appel réseau."""
    subject=life_subject_title(record.get("title",""))
    cached=verified_title_period(record) or (record.get("title_person_period") or {})
    if cached.get("subject_key")==normalized(subject) and cached.get("person"):
        return cached["person"]
    remembered=record.get("title_wikipedia_subject") or ""
    if remembered and name_match(subject,remembered):return remembered
    # Le titre est généralement plus fiable que les noms transcrits par YouTube.
    lead=re.split(r"[,!:?]|\s+et\s+(?:le|la|les|l['’])\s*|\s+ou\s+",subject,maxsplit=1,flags=re.I)[0].strip()
    if lead and len(lead.split())<=6:
        first=normalized(lead.split()[0])
        if first in FIRST_NAME_KEYS or first in HISTORICAL_MONONYMS or regnal_number(lead):
            if not blocked_name_fragment(lead) and mask_dictionary_exclusions(lead)==lead:return lead
    hits=[]
    for person in entries:
        name=person.get("name","") if isinstance(person,dict) else str(person)
        if not name or blocked_name_fragment(name):continue
        hit=re.search(r"(?<!\w)"+re.escape(normalized(name))+r"(?!\w)",normalized(subject))
        if hit:hits.append((hit.start(),-len(hit.group()),name))
    if hits:return min(hits)[2]
    # Un mononyme capitalisé en tête d'un titre suivi de deux-points peut
    # désigner un personnage ancien absent du dictionnaire.
    if re.fullmatch(NAME_WORD,lead) and ":" in subject:return lead
    return ""


def title_wikipedia_url(record,entries):
    period=verified_title_period(record) or (record.get("title_person_period") or {})
    if period.get("subject_key")==normalized(life_subject_title(record.get("title",""))):
        for url in (period.get("wiki_url",""),period.get("url","")):
            if url.startswith("https://fr.wikipedia.org/wiki/"):return url
    name=title_name_hint(record,entries)
    if not name:return ""
    return "https://fr.wikipedia.org/wiki/"+quote(name.replace(" ","_"),safe="()_-")


def historical_century_text(n):
    return "1er" if n==1 else f"{n}e"


def life_cache_key(person,record):
    # La clé est liée à l'identité et au sujet, pas aux horodatages.
    return hashlib.sha256(json.dumps([life_name_key(person.get("name","")),normalized(life_subject_title(record.get("title","")))],ensure_ascii=False).encode()).hexdigest()


def person_life_data(record,person):
    # La correction du sujet doit aussi primer sur une ancienne date
    # homonyme dans les colonnes d'export Excel.
    corrected=verified_title_period(record)
    if corrected and life_name_key(person.get("name",""))==life_name_key(corrected["person"]):
        return corrected
    value=(record.get("person_life_dates") or {}).get(life_cache_key(person,record),{})
    if isinstance(value,dict) and re.fullmatch(r"Q[1-9]\d*",str(value.get("qid",""))):return value
    return {}


def life_century(year):
    return (abs(year)-1)//100+1 if year else 1


def life_century_label(first,last=None):
    if last is None:last=first
    a,b=life_century(first),life_century(last)
    if first<0 and last>=0:return f"{historical_century_text(a)} s. av. J.-C. – {historical_century_text(b)} s."
    if a==b:return historical_century_text(a)+" siècle"+(" av. J.-C." if first<0 else "")
    return historical_century_text(a)+"–"+historical_century_text(b)+" siècles"+(" av. J.-C." if last<0 else "")


def life_date_label(value):
    if not isinstance(value,dict):return ""
    year=value.get("year");precision=value.get("precision",0)
    if not isinstance(year,int):return ""
    if precision>=9:return str(abs(year))+(" av. J.-C." if year<0 else "")
    if precision==8:return "années "+str(abs(year))+(" av. J.-C." if year<0 else "")
    if precision==7:return life_century_label(year if year<0 else year+1)
    return ""


def person_life_label(data):
    birth,death=data.get("birth"),data.get("death")
    b,d=life_date_label(birth),life_date_label(death)
    if b and d:return b+("–" if birth["precision"]>=9 and death["precision"]>=9 else " – ")+d
    return "Naissance : "+b if b else "Décès : "+d if d else ""


def title_historical_period(title):
    # Seul le sujet historique, jamais la date de publication YouTube.
    title=normalized(life_subject_title(title))
    m=re.search(r"\b([1-9]|[12][0-9])(?:er|e|eme)?\s*(?:[-–—à]|et)\s*([1-9]|[12][0-9])(?:er|e|eme)?\s*siecles?\b",title)
    if m and int(m[1])<=int(m[2]):return historical_century_text(int(m[1]))+"–"+historical_century_text(int(m[2]))+" siècles"
    m=re.search(r"\b([1-9]|[12][0-9])(?:er|e|eme)?\s*(?:siecle|siecles)\b",title)
    if m:return historical_century_text(int(m[1]))+" siècle"
    m=re.search(r"\b([IVXLCDM]+)(?:er|e|eme)?\s*(?:siecle|siecles)\b",title,re.I)
    if m:
        roman=m[1].upper()
        for n in range(1,31):
            token="X"*(n//10)+("","I","II","III","IV","V","VI","VII","VIII","IX")[n%10]
            if token==roman:return historical_century_text(n)+" siècle"
    m=re.search(r"(?<!\d)([1-9]\d{3})\s*[-–—]\s*([1-9]\d{3})(?!\d)",title)
    if m and int(m[1])<=int(m[2]):return life_century_label(int(m[1]),int(m[2]))
    return ""


def historical_period_data(record,entries):
    if record.get("manual_period"):
        return {"label":record["manual_period"],"source":"Période saisie manuellement"}
    corrected=verified_title_period(record)
    if corrected:return corrected
    subject=life_subject_title(record.get("title",""))
    dedicated=record.get("title_person_period") or {}
    if dedicated.get("subject_key")==normalized(subject) and dedicated.get("label"):
        return dedicated
    # Compatibilité avec les dates déjà obtenues en V64 : ne reprendre que
    # le premier personnage nommé dans le titre, jamais les intervenants.
    candidates=[]
    for person in entries:
        name=person.get("name","")
        if not name:continue
        hit=re.search(r"(?<!\w)"+re.escape(normalized(name))+r"(?!\w)",normalized(subject))
        if not hit:continue
        if len(name.split())<2 and normalized(subject)!=normalized(name) and normalized(name) in FIRST_NAME_KEYS:continue
        candidates.append((hit.start(),-len(hit.group()),person))
    if candidates:
        person=min(candidates,key=lambda x:(x[0],x[1]))[2]
        data=person_life_data(record,person)
        label=title_period_from_dates(data)
        if label:
            return {"label":label,"dates":person_life_label(data),"source":"Dates biographiques : "+person["name"],"url":data.get("url","")}
    explicit=title_historical_period(subject)
    if explicit:return {"label":explicit,"source":"Période indiquée dans le titre"}
    return {}


def title_person_candidate(record,entries):
    """Le sujet est identifié dans le titre, indépendamment de la transcription."""
    subject=life_subject_title(record.get("title",""))
    if not subject:return None
    # Détection sur le titre lui-même, complétée par les identités déjà connues.
    title_entries=person_context({"transcript":subject,"language":record.get("language","")})
    hint=title_name_hint(record,entries)
    if hint:title_entries.append({"name":hint,"context":subject})
    matches=[]
    for person in list(entries)+title_entries:
        name=person.get("name","")
        if not name or blocked_name_fragment(name):continue
        hit=re.search(r"(?<!\w)"+re.escape(normalized(name))+r"(?!\w)",normalized(subject))
        if not hit:continue
        if len(name.split())==1 and normalized(name) in FIRST_NAME_KEYS and normalized(subject)!=normalized(name) and name!=hint:
            # Un prénom seul est trop ambigu si le titre donne un nom plus long.
            continue
        matches.append((hit.start(),-len(hit.group()),person))
    return min(matches,key=lambda x:(x[0],x[1]))[2] if matches else None


def direct_wikipedia_person(name,language):
    """Résoudre directement une page Wikipédia et ses redirections."""
    lang="en" if (language or "").startswith("en") else "fr"
    try:
        response=requests.get(f"https://{lang}.wikipedia.org/w/api.php",
            params={"action":"query","titles":name,"redirects":1,"prop":"extracts|pageprops",
                    "exintro":1,"explaintext":1,"format":"json","formatversion":2},
            headers={"User-Agent":"Eclaireur/1.0 (local educational video research; historical subject)"},
            timeout=(3,6))
        response.raise_for_status()
        result=[]
        for page in response.json().get("query",{}).get("pages",[]):
            if "missing" in page or "disambiguation" in page.get("pageprops",{}):continue
            title=page.get("title","")
            if not title:continue
            result.append({"title":title,"text":page.get("extract",""),
                           "qid":page.get("pageprops",{}).get("wikibase_item",""),
                           "url":f"https://{lang}.wikipedia.org/wiki/"+quote(title.replace(" ","_"),safe="")})
        return result
    except (requests.RequestException,ValueError,TypeError):
        return []


def title_life_years(name,text):
    """Secours : années de naissance/décès explicitement liées au nom."""
    value=normalized(str(text or ""))
    hits=list(re.finditer(r"(?<!\w)"+re.escape(normalized(name))+r"(?!\w)",value))[:5]
    for hit in hits:
        tail=value[hit.end():hit.end()+420]
        # Ne pas prendre les dates d'une seconde biographie dans le texte.
        tail=re.split(r"[.!?;…]",tail,maxsplit=1)[0]
        months=r"(?:janvier|fevrier|mars|avril|mai|juin|juillet|aout|septembre|octobre|novembre|decembre)"
        date_part=rf"[^;.!?\d]{{0,40}}(?:\d{{1,2}}(?:er)?\s+{months}\s+)?(\d{{1,4}})(?!\d)"
        born=re.search(r"\b(?:ne(?:e)?|born)\b"+date_part,tail)
        died=re.search(r"\b(?:mort(?:e)?|decede(?:e)?|died)\b"+date_part,tail)
        if born and died:
            # L'ère av. J.-C. exige une source structurée ; ne pas en
            # interpréter les années comme des dates positives.
            era_context=value[hit.end():hit.end()+420]
            if re.search(r"\b(?:av(?:ant)?\.?\s+j|avant notre ere)",era_context):continue
            years=[int(born[1]),int(died[1])]
        else:
            # Dates entre parenthèses, parfois accompagnées des lieux de vie.
            pair=re.search(r"^\s*[, ]*\([^)]{0,55}?(?<!\d)(\d{3,4})\s*[-–—]\s*[^)\d]{0,40}(\d{3,4})(?!\d)[^)]{0,50}\)",tail)
            if not pair:continue
            years=[int(pair[1]),int(pair[2])]
        if not 1<=years[0]<=years[1]<=datetime.now().year or years[1]-years[0]>150:continue
        return years
    return []

def title_period_from_dates(data):
    years=[]
    for field in ("birth","death"):
        value=data.get(field)
        if value and isinstance(value.get("year"),int):
            year=value["year"]
            if value.get("precision")==7 and year>=0:year+=1
            years.append(year)
    return life_century_label(min(years),max(years)) if years else ""


def title_period_from_transcript(record,name):
    """Dernier secours : un siècle explicitement associé au sujet, non une supposition."""
    matches={}
    segments=transcript_segments(record.get("transcript",""))
    for seg,window in zip(segments,person_analysis_windows(segments)):
        if not name_match(window,name):continue
        for sentence in re.split(r"[.!?;…]+",window):
            if not name_match(sentence,name):continue
            if not re.search(r"\b(?:personnage|reine|roi|prince|princesse|regne|vivait|vecut|cour|epoque)\b",normalized(sentence)):continue
            key=normalized(sentence)
            for hit in re.finditer(r"\b(?:[1-9]|[12][0-9]|[ivxlcdm]{1,8})(?:er|e|eme)?\s*siecles?\b",key):
                label=title_historical_period(hit.group())
                if label:matches.setdefault(label,seg.get("time"))
    if len(matches)==1:
        label,sec=next(iter(matches.items()))
        url=watch_url(record["id"])+(f"&t={sec}s" if isinstance(sec,int) else "")
        return {"label":label,"source":"Période indiquée dans la transcription : "+name,"url":url}
    return {}


def enrich_person_dates(record,status):
    """Rechercher uniquement le siècle du personnage nommé dans le titre."""
    corrected=verified_title_period(record)
    if corrected:
        # Remplacer également les anciennes dates mises en cache par erreur.
        record["title_person_period"]=corrected
        return
    subject=life_subject_title(record.get("title",""))
    subject_key=normalized(subject)
    previous=record.get("title_person_period") or {}
    # Dès que la période ou les dates ont été enregistrées pour ce titre,
    # ne plus relancer la recherche, même si seul le siècle a été trouvé.
    if previous.get("subject_key")==subject_key and str(previous.get("label") or "").strip():
        return
    entries=display_people(record)
    person=title_person_candidate(record,entries)
    if not person:return
    name=person["name"]
    record["title_wikipedia_subject"]=name
    with status["lock"]:
        status.update(text="Recherche du siècle de "+name+"…",progress_detail="Personnage du titre",
                      progress_done=0,progress_total=1)
    def remember(label,source,url="",verified=False,dates=""):
        if label:
            record["title_person_period"]={"label":label,"dates":dates,"source":source,"url":url,"subject_key":subject_key,
                                           "person":name,"verified":verified,"wiki_url":title_wikipedia_url(record,entries)}
        with status["lock"]:
            status.update(progress_done=1,progress_total=1)
    known=person_life_data(record,person)
    label=title_period_from_dates(known)
    if label:
        remember(label,"Dates biographiques : "+name,known.get("url",""),True,person_life_label(known))
        return
    # Réussir même si la recherche générale de noms n'a rien renvoyé :
    # résoudre en priorité le titre de la page, puis la recherche textuelle.
    language="fr"
    direct=direct_wikipedia_person(name,language)
    pages=direct
    # En cas d'homonymie ou de redirection, chercher aussi le contexte du titre.
    if not any(p.get("qid") for p in direct) or len(name.split())==1 or any(life_name_key(p.get("title",""))!=life_name_key(name) for p in direct):
        context_query=subject if subject!=name else name
        pages=direct+wiki_search_people(context_query,language)
        if not pages and context_query!=name:pages=wiki_search_people(name,language)
    ids=list(dict.fromkeys(str(p.get("qid","")) for p in pages if re.fullmatch(r"Q[1-9]\d*",str(p.get("qid","")))))
    entities=wikidata_entities(ids)
    data=choose_person_life_dates(person,pages,entities,subject)
    if data:
        label=title_period_from_dates(data)
        if label:
            cache=record.setdefault("person_life_dates",{})
            if not isinstance(cache,dict):cache=record["person_life_dates"]={}
            cache[life_cache_key(person,record)]=data
            remember(label,"Dates biographiques : "+name,data.get("url",""),True,person_life_label(data))
            if str(data.get("wiki_url","")).startswith("https://fr.wikipedia.org/wiki/"):
                record["title_person_period"]["wiki_url"]=data["wiki_url"]
            return
    # En cas d'échec de Wikidata, exploiter la biographie explicitement
    # nommée dans Wikipédia, mais pas une page d'homonymie ni une ville.
    for page in pages:
        if life_name_key(page.get("title",""))!=life_name_key(name):continue
        entity=entities.get(page.get("qid",""))
        if entity and not life_is_human(entity):continue
        years=title_life_years(name,page.get("text",""))
        if years:
            remember(life_century_label(*years),"Biographie Wikipédia : "+name,page.get("url",""),True,f"{years[0]}–{years[1]}")
            return
    # Une seule recherche Google en arrière-plan, si les deux sources
    # Wikimedia n'ont pas fourni de dates. Aucun contrôle des autres personnes.
    try:
        fetched=fetch_google_people([{"id":"title","query":name+" naissance décès"}],timeout=20)
        hits=fetched.get("results",{}).get("title",[])
        for hit in hits[:1]:
            if not name_match(hit.get("title",""),name):continue
            profile=fetch_public_profile(hit)
            if not profile.get("profile_read"):continue
            if not name_match(profile.get("profile_heading",""),name):continue
            years=title_life_years(name,profile.get("profile_heading","")+" "+profile.get("profile_text",""))
            if not years:years=title_life_years(name,profile.get("profile_text",""))
            if years:
                remember(life_century_label(*years),"Biographie du personnage : "+name,profile.get("url",""),True,f"{years[0]}–{years[1]}")
                return
    except (OSError,ValueError,TypeError,RuntimeError,ImportError):
        pass
    fallback=title_period_from_transcript(record,name)
    remember(fallback.get("label",""),fallback.get("source",""),fallback.get("url",""))


def person_google_query(person):
    """Préciser les prénoms seuls par leur fonction, sans modifier l'identité."""
    name=str(person.get("name") or "").strip()
    role=visible_person_role(person.get("screen_role")) or visible_person_role(person.get("role"))
    # Un prénom composé avec un trait d'union reste un prénom seul.
    if role and re.fullmatch(r"[^\W\d_]+(?:[-‐‑–—'’][^\W\d_]+)*",name):
        return role+" "+name
    return name


def person_google_url(person):
    return "https://www.google.com/search?q="+quote(person_google_query(person),safe="")


def analysis_completion_label(record):
    value=record.get("analysis_finished_at")
    if not value:return ""
    try:completed=datetime.fromisoformat(value)
    except (ValueError,TypeError):return ""
    if completed.tzinfo is not None:completed=completed.astimezone()
    return completed.strftime("Analyse terminée le %d/%m/%Y à %H:%M")


def parse_user_date(value):
    value=value.strip()
    if not value:return ""
    m=re.fullmatch(r"(\d{1,2})[./-](\d{1,2})[./-](\d{4})",value)
    if m:value=f"{m[3]}-{int(m[2]):02d}-{int(m[1]):02d}"
    if not re.fullmatch(r"\d{4}(?:-\d\d-\d\d)?",value) or not date_bounds(value):
        raise ValueError("Saisissez une année ou une date valide au format JJ/MM/AAAA.")
    if not date(1900,1,1)<=date_bounds(value)[0]<=date.today():
        raise ValueError("La date doit être comprise entre 1900 et aujourd’hui.")
    return value


def library_dates(record):
    """Séparer les dates réelles de la date de référence utilisée pour Crossref."""
    source=record.get("date_source")
    ref=record.get("date") or ""
    upload=record.get("upload_date") or (ref if source=="upload" else "")
    video=ref if source in ("manual","production") else record.get("production_date") or ""
    if not source and not video and ref!=upload:
        # Les premières versions ne conservaient que la mise en ligne au jour près.
        if not upload and len(ref)==10:upload=ref
        else:video=ref
    return tuple(value if date_bounds(value) else "" for value in (video,upload))


def library_date_label(value):
    return date_label(value) if value else "Non renseignée"


def duration_seconds(value):
    try:
        return max(0,int(float(value or 0)))
    except (TypeError,ValueError,OverflowError):
        return 0


def library_dates_html(record):
    video,upload=library_dates(record)
    seconds=duration_seconds(record.get("duration"))
    duration=clock(seconds) if seconds else "Non renseignée"
    return ('<div class="library-dates">'
            f'<span>Date de la vidéo</span><strong class="value">{safe(library_date_label(video))}</strong>'
            f'<span>Mise en ligne YouTube</span><span class="value">{safe(library_date_label(upload))}</span>'
            f'<span>Durée</span><span class="value">{duration}</span></div>')


def metadata_form(record,period):
    def field(name,label,value,hint,limit):
        return (f'<label>{label}<input name="{name}" type="text" maxlength="{limit}" '
                f'value="{safe(value)}" placeholder="{safe(hint)}"></label>')
    def formatted(value):
        return "/".join(reversed(value.split("-"))) if len(value)==10 else value
    manual=record.get("date_source")=="manual"
    reference,upload=library_dates(record)
    return (' <button type="button" class="edit-meta">Modifier les dates et la période</button>'
            f'<form id="video-meta" data-saved="{safe(record.get("metadata_nonce",""))}" hidden>'
            +field("period","Période historique",record.get("manual_period",""),period.get("label") or "Ex. XVIIe siècle",140)
            +field("reference","Date de la vidéo",formatted(reference) if manual else "",formatted(reference) or "AAAA ou JJ/MM/AAAA",10)
            +field("upload","Mise en ligne YouTube",formatted(upload),"AAAA ou JJ/MM/AAAA",10)
            +'<small>Année ou JJ/MM/AAAA. La date de la vidéo sert aux références. Laissez-la vide pour le choix automatique.</small>'
            '<div><button class="transcript-btn transcript-primary" type="submit">Enregistrer</button> '
            '<button type="button" class="transcript-btn close-meta">Annuler</button> '
            '<span role="status"></span></div></form>')


def edit_video_metadata(existing,payload):
    record=copy.deepcopy(existing)
    period=" ".join(payload["period"].split())
    if len(period)>140 or period.startswith("="):raise ValueError("Période invalide.")
    if period:record["manual_period"]=period
    else:record.pop("manual_period",None)
    upload=parse_user_date(payload["upload"])
    reference=parse_user_date(payload["reference"])
    previous=existing.get("date","")
    previous_upload=library_dates(existing)[1]
    if upload!=previous_upload or reference!=(previous if existing.get("date_source")=="manual" else ""):
        record["upload_date"]=upload
        if reference:
            record.update(date=reference,date_source="manual")
        else:
            record.update(date="",date_source="")
            resolve_video_date(record)
            if not record["date"] and record.get("production_date"):
                record.update(date=record["production_date"],date_source="production")
    record["metadata_nonce"]=payload["nonce"]
    return record


def metadata_worker(record,previous,status):
    if record.get("date","")!=previous or record.get("search_error"):
        with status["lock"]:status["text"]="Actualisation des références antérieures et des publications récentes…"
        cached=record.get("older",[])+record.get("recent",[])
        bounds=date_bounds(record.get("date",""))
        refresh_publications(record,force=True)
        if bounds and record.get("search_error"):
            first,last=bounds
            for field in ("older","recent"):
                if record[field]:continue
                for paper in cached:
                    interval=date_bounds(paper.get("date",""))
                    if interval and (interval[1]<first if field=="older" else interval[0]>last):
                        record[field].append(paper)
            record["searched"]=bool(record["older"] or record["recent"] or record["searched"])
    with status["lock"]:status["text"]="Enregistrement des dates et de la période…"
    autosave_analysis(record,status)
    return record


def submit_metadata():
    state=st.session_state
    try:
        payload=json.loads(state.get("metadata_signal",""))
        state["metadata_signal"]=""
        existing=state.get("current")
        vid=video_id(state.get("video_url",""))
        if writes_blocked() or not existing or existing["id"]!=vid or payload["id"]!=vid:
            raise ValueError("Attendez la fin de l’analyse et vérifiez la vidéo.")
        if not payload["nonce"].isdigit():raise ValueError("Enregistrement invalide.")
        record=edit_video_metadata(existing,payload)
    except (ValueError,TypeError,KeyError,AttributeError) as exc:
        state["analysis_error"]=str(exc)
        return
    state["analysis_error"]=""
    status={"lock":threading.Lock(),"text":"Mise à jour de la fiche…"}
    future=analysis_pool().submit(metadata_worker,record,existing.get("date",""),status)
    state["analysis_job"]={"id":vid,"status":status,"future":future,"kind":"metadata"}


def video_metadata_line(record):
    parts=[record.get("channel") or "Chaîne inconnue"]
    video,upload=library_dates(record)
    parts.append("Date de la vidéo : "+library_date_label(video))
    parts.append("Mise en ligne YouTube : "+library_date_label(upload))
    completed=analysis_completion_label(record)
    if completed:parts.append(completed)
    return " · ".join(parts)


def transcript_identity_pattern(entries):
    """Les identités affichées et leurs variantes avérées, pas tous les prénoms du dictionnaire."""
    names=set()
    for person in entries:
        variants=[person.get("name",""),person.get("original_name","")]
        canonical=DICTIONARY_ALIAS_MAP.get(normalized(person.get("name","")),person.get("name",""))
        variants.extend(DICTIONARY_ALIASES.get(canonical,()))
        variants.extend(person.get("dictionary_mentions") or [])
        if not person.get("possible_aliases"):
            variants.extend(person.get("aliases") or [])
        for name in variants:
            name=str(name or "").strip()
            if name and not blocked_name_fragment(name) and mask_dictionary_exclusions(name)==name and any(c.isalpha() for c in name):
                names.add(name)
    patterns=[]
    # Priorité aux identités longues : « Louis Comfort Tiffany » avant « Louis ».
    for name in sorted(names,key=lambda n:(-len(n),n.casefold(),n)):
        parts=re.split(r"([\s\-‐‑–]+|['’]\s*)",name)
        pattern="".join(
            r"[\s\-‐‑–]+" if re.fullmatch(r"[\s\-‐‑–]+",p) else
            r"['’]\s*" if re.fullmatch(r"['’]\s*",p) else
            re.sub(r"([\\^$.*+?()\[\]{}|])",r"\\\1",p)
            for p in parts)
        # Même si le prénom figure ailleurs, ne pas mettre l'adjectif en gras.
        adjective_nouns=adjective_name_context(name)
        if adjective_nouns:
            exclusion="".join(r"(?<!\b"+re.escape(noun)+r"\s{"+str(spaces)+r"})" for noun in adjective_nouns for spaces in (1,2,3))
            pattern=exclusion+pattern
        patterns.append(pattern)
    return "|".join(dict.fromkeys(patterns))


def transcript_identity_markup(value,pieces):
    """Le texte original, avec une seule identité éventuellement répartie sur plusieurs passages."""
    out=[];pos=0
    for start,end,name,occurrence in pieces:
        out.append(safe(value[pos:start]))
        out.append(f'<strong class="transcript-identity" data-identity-name="{safe(name)}" data-identity-occurrence="{occurrence}">{safe(value[start:end])}</strong>')
        pos=end
    out.append(safe(value[pos:]))
    return "".join(out)


def timed_transcript_markup(transcript,identity_pattern=""):
    """Garder intégralement le texte et les horodatages ; détecter les noms à travers les lignes."""
    parts=[];current=[];stamp=None;prefix=0
    def flush():
        if not current:return
        raw="\n".join(current)
        parts.append({"time":stamp,"raw":raw,"prefix":prefix,"text":raw[prefix:],"pieces":[]})
    for line in transcript.split("\n"):
        hit=re.match(r"^\s*\[?(\d{1,3}:\d{2}(?::\d{2})?)\]?(?:[ \t]+.*)?$",line)
        if hit:
            flush();current=[]
            stamp=timestamp_seconds(hit[1])
            prefix=re.match(r"^\s*\[?\d{1,3}:\d{2}(?::\d{2})?\]?[ \t]*",line).end()
        current.append(line)
    flush()
    if identity_pattern:
        matcher=re.compile(r"(?<!\w)(?:"+identity_pattern+r")(?!\w)",re.I)
        occurrence=0
        for group,body,starts in contiguous_transcript_groups(parts):
            masked=mask_dictionary_exclusions(re.sub(r"\[[^\]\n]*\]",lambda m:"."*len(m[0]),body))
            for hit in matcher.finditer(body):
                start,end=hit.span()
                if masked[start:end]!=hit.group():continue
                name=" ".join(hit.group().split())
                occurrence+=1
                first=bisect_right(starts,start)-1
                last=bisect_right(starts,end-1)-1
                for i in range(first,last+1):
                    part=group[i]
                    lo=max(0,start-starts[i]);hi=min(len(part["text"]),end-starts[i])
                    while lo<hi and part["text"][lo].isspace():lo+=1
                    while hi>lo and part["text"][hi-1].isspace():hi-=1
                    if lo<hi:part["pieces"].append((lo+part["prefix"],hi+part["prefix"],name,occurrence))
    rendered=[]
    for part in parts:
        text=transcript_identity_markup(part["raw"],part["pieces"])
        stamp=part["time"]
        rendered.append(text if stamp is None else f'<span class="transcript-passage" data-transcript-time="{stamp}">{text}</span>')
    return "\n".join(rendered)


# Liste figée du classeur initial, indépendante du tri et des nouveaux imports.
INITIAL_VIDEO_IDS = frozenset(('5PExmYEWPf8', 'hUryKk-939o', 'QsYOzIgUcSY', 'OXljY-MSxIE', '1Xy9vCibtpQ', 'J5ws1hWyFpI', '4r6vzcWrH_k', 'd4CsBF_D9Os', 'T9jPRHc51OA', 'io_pLfWCIks', 'CbjymrHDNuo', 'pv2QcFldeJY', 'Im2G3FCk-fk'))

def can_punctuate(record):
    return record.get("id") in INITIAL_VIDEO_IDS and not record.get("punctuation_done")

ALREADY_SEEN = frozenset({
    "OXljY-MSxIE",  # Diane de Poitiers
    "1Xy9vCibtpQ",  # Marie de Roumanie
    "4r6vzcWrH_k",  # Catherine de Médicis
    "pv2QcFldeJY",  # Amazonie, ARTE
    "QsYOzIgUcSY",  # François Ier
})
WATCH_JS = "const alreadySeen=new Set("+json.dumps(sorted(ALREADY_SEEN))+");\n"+r"""function watchKey(id){return 'eclaireur.watched.v1.'+id}
function watchRead(id){
  try{
    const s=JSON.parse(window.parent.localStorage.getItem(watchKey(id)));
    if(s && Array.isArray(s.ranges))return s;
  }catch(_){}
  return {ranges:[],duration:0};
}
function watchMerge(ranges,a,b){
  const merged=[];
  for(const [x,y] of [...ranges,[a,b]].sort((a,b)=>a[0]-b[0])){
    const last=merged[merged.length-1];
    if(last && x<=last[1])last[1]=Math.max(last[1],y);
    else merged.push([x,y]);
  }
  return merged;
}
function watchClock(n){
  n=Math.floor(n);
  return (n>=3600?Math.floor(n/3600)+':':'')+String(Math.floor(n/60)%60).padStart(2,'0')+':'+String(n%60).padStart(2,'0');
}
function manualSeen(id){
  try{
    const flag=window.parent.localStorage.getItem('eclaireur.done.v1.'+id);
    if(flag!==null)return flag==='1';
  }catch(_){}
  return alreadySeen.has(id);
}
function watchStats(id,s,duration=0){
  const total=s.duration||duration;
  // Les plages sont déjà fusionnées par watchMerge.
  const seen=s.ranges.reduce((n,[x,y])=>n+Math.max(0,Math.min(y,total||y)-x),0);
  return {total,seen,done:manualSeen(id)};
}
function watchPaint(el,id,s,duration=0){
  if(!el)return;
  const {total,seen,done}=watchStats(id,s,duration);
  const percent=total?Math.min(100,Math.floor(100*seen/total)):0;
  let label='';
  if(seen>=1){
    label='Vu '+watchClock(seen)+(total?' sur '+watchClock(total)+' · '+percent+' %':'');
  }else if(id){
    try{
      const pos=Number(window.parent.localStorage.getItem('eclaireur.playback.v1.'+id));
      label=pos>0?'Reprise à '+watchClock(pos):'Aucune lecture enregistrée ici';
    }catch(_){label='Suivi indisponible';}
  }

  if(done){
    if(seen<1)label='';
    label='✓ Déjà vu'+(label?' · '+label:'');
  }
  if(!el.hasAttribute('data-watch-id')){el.textContent=label;return;}
  if(el.dataset.status===label)return;
  el.dataset.status=label;
  el.setAttribute('aria-label',label);
  el.style.setProperty('--watched',percent+'%');
  el.dataset.bar=(seen>=1&&total>0)?'yes':'no';
}
"""


def render_watch_progress():
    import streamlit.components.v1 as components
    components.html("<script>"+WATCH_JS+"""
    function renderCards(){
      try{
        window.parent.document.querySelectorAll('.watch-line[data-watch-id]').forEach(el=>{
          const id=el.dataset.watchId;
          watchPaint(el,id,watchRead(id),Number(el.dataset.seconds));
        });
      }catch(_){}
    }
    renderCards();
    const timer=setInterval(renderCards,1200);
    window.addEventListener('pagehide',()=>clearInterval(timer),{once:true});
    </script>""",height=0)


def compact_dashboard_html(record: dict, entries: list[dict], preview=False) -> str:
    """Tableau de bord client autonome : les liens changent l'heure du même
    lecteur intégré sans relancer Python ni ouvrir un autre onglet."""
    vid = record["id"]
    if not ID_PATTERN.fullmatch(vid) and not (preview and not vid):
        raise ValueError("Identifiant vidéo invalide.")
    iframe_src = f"https://www.youtube.com/embed/{vid}?rel=0&enablejsapi=1" if vid else "about:blank"
    person_rows = []
    entries=sorted(entries,key=lambda p:min(person_times(p) or [10**9]))
    for appearance,person in enumerate(entries,1):
        name = person["name"]
        context = person.get("context", "")
        aliases = person.get("aliases", [])
        times = person.get("times") or person.get("mentions", [])[:4]
        screen_times=set(person.get("screen_times",[]))
        links = ", ".join(
            f'<a class="timestamp" href="{safe(watch_url(vid) + "&t=" + str(int(sec)) + "s")}" '
            f'data-seconds="{int(sec)}" title="{safe("Bandeau à l’écran, vers " if sec in screen_times else "Lire à ")}{safe(clock(int(sec)))}">{safe(clock(int(sec)))}</a>'
            for sec in times if isinstance(sec, (int, float)) and sec >= 0
        )
        name_title = f' title="{safe("Variantes possibles : " + " / ".join(aliases) if person.get("possible_aliases") else "Mentions abrégées : " + " / ".join(aliases))}"' if aliases else ""
        stamp_text = f' <span class="times">({links})</span>' if links else ""
        role=visible_person_role(person.get("screen_role")) or visible_person_role(person.get("role"))
        if (not person.get("screen_role") and life_name_key(name)=="auguste felix charles de beaupoil"
                and re.search(r"\bcomte de saint[\s‐‑–-]+aulaire\b",context or "",re.I)):
            role="comte"
        details=list(person.get("screen_details") or []) if person.get("source_screen") else []
        if details and normalized(details[0])==normalized(role):
            role=details.pop(0)
        role=role_initial(role)
        description=f' — <span class="person-role">{safe(role)}</span>' if role else ""
        if details:
            description+=(", " if role else " — ")+safe(", ".join(details))
        if person.get("source_screen"):
            description+=f' <span class="screen-origin" title="{safe(person.get("screen_text","Nom lu sur le bandeau de la vidéo"))}">à l’écran</span>'
        if context:
            visible_context = context if len(context) <= 165 else context[:162].rsplit(" ", 1)[0] + "…"
            description += (' ' if role or details else ' — ') + f'<span title="{safe(context)}">« {safe(visible_context)} »</span>'
        google_name_url=person_google_url(person)
        name_html=f'<a class="verified-name" href="{safe(google_name_url)}" target="_blank" rel="noopener noreferrer" title="{safe("Rechercher "+person_google_query(person)+" sur Google")}"><strong>{safe(name)}</strong></a>'
        person_rows.append(f'<li value="{appearance}" data-appearance="{appearance}" data-name="{safe(name)}">{name_html}{description}{stamp_text}</li>')
    people_html = ('<div class="people-toolbar"><label for="people-sort">Trier par</label>'
                   '<select id="people-sort"><option value="appearance">Ordre d’apparition</option>'
                   '<option value="alphabetical">Ordre alphabétique</option></select></div>'
                   '<ol class="people-list">'+ "".join(person_rows) + '</ol>') if person_rows else '<p class="empty">Aucune personne identifiée.</p>'

    period=historical_period_data(record,entries) if not preview else {}
    period_html=""
    if period.get("label"):
        label=safe(period["label"]+(" · "+period["dates"] if period.get("dates") else ""));hint=safe(period.get("source",""))
        period_html=f'<span title="{hint}">{label}</span>'
        if period.get("url"):period_html=f'<a href="{safe(period["url"])}" target="_blank" rel="noopener noreferrer" title="{hint}">{label}</a>'
    elif not preview:period_html='<span class="muted">Période non déterminée</span>'
    wiki_url=title_wikipedia_url(record,entries) if not preview else ""
    wiki_button=(f'<a class="transcript-btn wiki-button" href="{safe(wiki_url)}" target="_blank" rel="noopener noreferrer" title="Wikipédia en français">Wikipédia</a>' if wiki_url else "")

    transcript = strip_ocr_diagnostics(clean_transcript_text(record.get("transcript", "")))
    identity_pattern=transcript_identity_pattern(entries)
    segments = len(transcript.splitlines()) if transcript else 0
    status = f'<span class="status muted">{safe(video_metadata_line(record))}</span>' if not preview else ""

    if not preview:
        status+=metadata_form(record,period)
        period_html=(period_html+' <button type="button" class="edit-meta" aria-label="Modifier la période">✎</button>'
                     if period.get("label") else '<button type="button" class="edit-meta">Période non déterminée ✎</button>')

    def papers_html(items, empty):
        if not record.get("searched"):
            return '<p class="empty">La date ou les mots-clés nécessaires à la recherche sont indisponibles.</p>'
        if not items:
            return f'<p class="empty">{safe(empty)}</p>'
        out = []
        for paper in sorted(items,key=publication_date_key,reverse=True):
            title = paper.get("title") or "Sans titre"
            doi = str(paper.get("doi") or "")
            url = "https://doi.org/" + quote(doi, safe="/") if doi else ""
            meta = " · ".join(str(x) for x in (paper.get("authors"), paper.get("date"), paper.get("journal")) if x)
            title_html = (f'<a href="{safe(url)}" target="_blank" rel="noopener noreferrer" title="{safe(title)}">{safe(title)}</a>'
                          if url else f'<strong title="{safe(title)}">{safe(title)}</strong>')
            out.append(f'<li><div class="paper-name">{title_html}</div>'
                       f'<div class="paper-info" title="{safe(meta)}">{safe(meta)}</div></li>')
        return '<ul class="paper-grid">' + "".join(out) + '</ul>'

    recent = papers_html(record.get("recent", []), "Aucune publication suffisamment liée au sujet après cette date.")
    older = papers_html(record.get("older", []), "Aucune référence antérieure suffisamment liée au sujet.")
    if record.get("search_error") and not record["search_error"].startswith("Certaines requêtes Crossref"):
        notice=f'<p class="warning">{safe(record["search_error"].split(" Les résultats disponibles ont été filtrés.")[0])}</p>'
        older=notice+(older if record.get("older") else "")
        recent=notice+(recent if record.get("recent") else "")
    encoded=base64.b64encode(transcript.encode("utf-8")).decode("ascii")
    download=(f'<a class="download-txt" href="data:text/plain;charset=utf-8;base64,{encoded}" '
              f'download="transcription_{safe(vid)}.txt">↓ Télécharger (.txt)</a>') if transcript else ""
    punct_button = ('<button type="button" class="transcript-btn" data-transcript-action="punctuate">Ponctuer le texte</button>'
                    if not preview and can_punctuate(record) else "")
    controls="" if preview else (
        f'<button type="button" class="transcript-btn transcript-primary" data-transcript-action="save" disabled>Sauvegarder</button>'
        f'{punct_button}'
        '<button type="button" id="transcript-find-toggle" class="transcript-btn" aria-expanded="false" aria-controls="transcript-find-panel">Rechercher / remplacer</button>')
    if vid and not preview and not transcript.strip():
        controls+=f'<button type="button" class="transcript-btn" id="caption-import" data-video="{safe(vid)}">Importer depuis YouTube</button>'
    stale=not preview and people_need_refresh(record)
    edit_status=("Texte enregistré dans Excel · Personnes à actualiser dans leur onglet." if stale else "Transcription sauvegardée.") if record.get("transcript_edit_nonce") else ""
    toolbar=(f'<div class="transcript-toolbar">{controls}{download}'
             f'<span id="transcript-status" role="status">{safe(edit_status)}</span></div>')
    find_panel="" if preview else (
        '<div id="transcript-find-panel" class="transcript-find-panel" hidden>'
        '<input id="transcript-find-query" type="text" placeholder="Rechercher…" aria-label="Mot ou texte à rechercher" autocomplete="off">'
        '<input id="transcript-find-replacement" type="text" placeholder="Remplacer par…" aria-label="Texte de remplacement" autocomplete="off">'
        '<button type="button" class="transcript-btn" data-find-action="previous" title="Occurrence précédente" disabled>↑</button>'
        '<button type="button" class="transcript-btn" data-find-action="next" title="Occurrence suivante" disabled>↓ Suivant</button>'
        '<button type="button" class="transcript-btn transcript-primary" data-find-action="replace" disabled>Remplacer</button>'
        '<button type="button" class="transcript-btn" data-find-action="replace-all" disabled>Remplacer tout</button>'
        '<span id="transcript-find-status" role="status" aria-live="polite"></span>'
        '<button type="button" class="transcript-btn find-close" data-find-action="close" title="Fermer la recherche" aria-label="Fermer la recherche">×</button></div>')
    corrections=record.get("transcript_corrections",[])
    correction_info=""
    if corrections and record.get("transcript_manual") is None:
        raw_text=record.get("transcript_original","")
        raw_encoded=base64.b64encode(raw_text.encode("utf-8")).decode("ascii")
        details="".join(f'<li>{safe(c.get("engine","Wikipédia"))} · {safe(c["before"])} → <a href="{safe(c["url"])}" target="_blank" rel="noopener noreferrer">{safe(c["after"])}</a></li>' for c in corrections)
        summary=f"Corrections des noms · {len(corrections)}" if corrections else "Transcription originale"
        correction_info=(f'<details class="related-note"><summary>{safe(summary)}</summary>'
                         f'<ul>{details}</ul><a href="data:text/plain;charset=utf-8;base64,{raw_encoded}" download="transcription_originale_{safe(vid)}.txt">Télécharger la transcription originale (.txt)</a></details>')
    identity_panel="" if preview else (
        '<aside id="transcript-identities" class="identity-panel" aria-label="Gestion des personnes">'
        '<h3>Personnes dans la transcription</h3>'
        '<form id="identity-form">'
        '<label for="identity-name">Prénom ou identité</label>'
        '<input id="identity-name" required maxlength="85" placeholder="Ex. Ramsès II" autocomplete="off">'
        '<div class="identity-actions"><select id="identity-kind" aria-label="Type de personne"><option value="prenom">Prénom</option><option value="identite" selected>Identité</option></select>'
        '<button type="submit" class="transcript-btn transcript-primary">Ajouter</button></div>'
        '<button type="button" class="transcript-btn" id="identity-exclude">Exclure ce texte du dictionnaire</button>'
        '</form><p class="identity-note">Les corrections s’appliquent à toutes les vidéos. Le dictionnaire Excel est enregistré localement, puis synchronisé sur GitHub.</p>'
        '<div class="identity-list-head"><span id="identity-count">Mentions en gras</span><input id="identity-filter" placeholder="Filtrer les noms…" aria-label="Filtrer les personnes"></div>'
        '<div id="identity-list" class="identity-list" aria-live="polite"></div>'
        '<p class="identity-note" id="identity-status" role="status">Cliquez sur un nom pour le retrouver ou sur × pour l’exclure.</p></aside>')
    transcript_html=(toolbar+find_panel+f'<div class="transcript-split"><div id="transcript-reading" class="transcript-body">{correction_info}' 
                     f'<pre id="transcript-editable" class="transcript" contenteditable="{ "false" if preview else "plaintext-only" }" '
                     f'role="textbox" aria-label="Transcription modifiable" aria-multiline="true" spellcheck="false" '
                     f'data-identity-pattern="{safe(identity_pattern)}" data-identity-dictionary="{safe(json.dumps(sorted(explicit_dictionary_variants()),ensure_ascii=False))}" data-identity-exclusions="{safe(json.dumps(DICTIONARY_EXCLUSIONS,ensure_ascii=False))}" data-placeholder="Transcription non disponible.">{timed_transcript_markup(transcript,identity_pattern)}</pre>')
    transcript_html+='</div>'+identity_panel+'</div>'
    transcript_html+=(f'<textarea id="transcript-editor" class="transcript-editor" aria-label="Modifier la transcription" '
                      f'data-people-stale="{1 if stale else 0}" data-edit-nonce="{safe(record.get("transcript_edit_nonce",""))}" data-identity-error="{safe(record.get("transcript_identity_error",""))}" data-save-error="{safe(record.get("transcript_save_error",""))}" spellcheck="false" hidden>{safe(transcript)}</textarea>')
    if punct_button:
        prepared=punctuate_transcript(transcript,record.get("language",""))
        transcript_html+=f'<textarea hidden id="punctuation-base">{safe(prepared)}</textarea>'
    ocr_text=ocr_record_text(record)
    ocr_encoded=base64.b64encode(ocr_text.encode("utf-8")).decode("ascii")
    ocr_download=(f'<a class="download-txt" href="data:text/plain;charset=utf-8;base64,{ocr_encoded}" download="{safe(vid)}_ocr.txt">↓ Télécharger (.txt)</a>') if ocr_text else ""
    ocr_controls="" if preview else (
        '<button type="button" class="transcript-btn transcript-primary" data-ocr-action="save" disabled>Sauvegarder</button>')
    ocr_status="Transcription OCR sauvegardée · Personnes actualisées." if record.get("ocr_edit_nonce") else ""
    ocr_html=(f'<div class="transcript-toolbar">{ocr_controls}{ocr_download}<span id="ocr-status" role="status">{safe(ocr_status)}</span></div>'
              f'<div id="ocr-reading" class="transcript-body"><pre id="ocr-editable" class="transcript" contenteditable="{ "false" if preview else "plaintext-only" }" '
              f'role="textbox" aria-label="Transcription OCR modifiable" aria-multiline="true" spellcheck="false" '
              f'data-placeholder="Aucun texte OCR.">{timed_transcript_markup(ocr_text)}</pre></div>'
              f'<textarea id="ocr-editor" class="transcript-editor" aria-label="Transcription OCR" data-edit-nonce="{safe(record.get("ocr_edit_nonce",""))}" data-save-error="{safe(record.get("ocr_save_error",""))}" hidden>{safe(ocr_text)}</textarea>')
    related = sort_related_dates([item for item in record.get("related", []) if ID_PATTERN.fullmatch(str(item.get("id", "")))])[:8]
    video_rows = []
    for item in related:
        rid = item["id"]
        title = item.get("title", "Vidéo YouTube")
        meta = " · ".join(filter(None, [related_date_label(item),item.get("channel"),item.get("reason")]))
        video_rows.append(f'<li><a href="{safe(watch_url(rid))}" target="_blank" rel="noopener noreferrer">'
                          f'<img src="https://i.ytimg.com/vi/{safe(rid)}/mqdefault.jpg" alt="" loading="lazy">'
                          f'<div class="related-copy"><strong title="{safe(title)}">{safe(title)}</strong>'
                          f'<span title="{safe(meta)}">{safe(meta)}</span></div></a></li>')
    related_html = ('<ul class="related-grid">'+ "".join(video_rows) +'</ul>'
                    if video_rows else f'<p class="empty">{safe(str(record.get("related_note") or "Aucune autre vidéo disponible.").replace(" Vous pouvez relancer la recherche dans Ajuster.","").replace(" Réessayez via Ajuster.",""))}</p>')
    if related:
        related_html += '<p class="related-note">Vidéos pertinentes, de la plus récente à la plus ancienne. ≈ date estimée ; dates inconnues en dernier.</p>'
    keyword_rows=[]
    for item in display_keywords(record):
        term=str(item["term"])
        occurrences=int(item.get("count",0))
        url="https://www.google.com/search?q="+quote(term)
        hint="Hashtag de la description" if item.get("hashtag") else ("Saisi manuellement" if item.get("manual") else (f"{occurrences} occurrence(s) dans la transcription" if occurrences else "Titre ou description"))
        keyword_rows.append(f'<a class="keyword" href="{safe(url)}" target="_blank" rel="noopener noreferrer" title="{safe(hint)}">{safe(term)} <small>· {occurrences}</small></a>')
    keywords_html=('<div class="keyword-list">'+"".join(keyword_rows)+'</div><p class="related-note">Mots de 5 lettres minimum, par fréquence réelle ; hashtags de la description inclus.</p>' if keyword_rows else '<p class="empty">Aucun mot-clé suffisamment précis.</p>')
    description = f'<pre class="transcript">{safe(record.get("description") or "Description non disponible.")}</pre>'
    template = r"""<!doctype html>
<html lang="fr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<style>
*{box-sizing:border-box}
:root{color-scheme:dark;font:14px/1.4 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;color:#e7edf5;background:#0d121b}
html,body{margin:0;height:100%;overflow:hidden}
body{display:grid;grid-template-rows:minmax(0,1fr);gap:10px;padding:0 1px 2px}
.top{display:grid;grid-template-columns:minmax(0,55%) minmax(0,1fr);gap:10px;min-height:0}
.panel{min-width:0;min-height:0;background:#151c28;border:1px solid #2b384a;border-radius:12px;overflow:hidden;padding:13px 15px}
h2{font-size:17px;line-height:1.25;margin:0;font-weight:680;letter-spacing:-.02em;color:#e7edf5}
.head{display:flex;align-items:center;justify-content:space-between;gap:12px;margin:0 0 7px;min-height:20px}
.badge{font-size:11px;color:#c3cbff;background:#242d44;padding:1px 6px;border-radius:10px;margin-left:5px;font-weight:600}
.muted,.alias{color:#a2afc3;font-size:.92em}
.role{color:#aebcff;font-weight:540}
.player .head{margin:0;flex-wrap:wrap;gap:3px 10px}
.player #now:empty,.player #watch-time:empty{display:none}
.player{display:flex;padding:9px 14px;flex-direction:column;gap:5px;min-height:0;align-self:start;max-height:100%}
.personal-subtitles{flex:0 0 auto;height:58px;display:grid;align-content:safe center;overflow:auto;scrollbar-width:thin;background:#080b10;color:#fff;border-radius:6px;padding:5px 14px;text-align:center;white-space:pre-wrap;overflow-wrap:anywhere;font-size:16px;line-height:1.45}
.player-actions{display:flex;gap:8px;align-items:center;flex-wrap:wrap;flex:0 0 auto}
#historical-period{margin-left:auto;text-align:right;font-size:14px;font-weight:650;color:#dce1ff;max-width:100%}
#historical-period a,.life-dates{color:#aebcff;text-decoration:none}
#historical-period a:hover,.life-dates:hover{text-decoration:underline}
#historical-period:empty,body.is-preview #historical-period,
#wiki-subject:empty,body.is-preview #wiki-subject{display:none}
.wiki-button{display:inline-flex;align-items:center;text-decoration:none;min-height:32px}
.life-dates{font-weight:500;white-space:normal}
#personal-subtitles-toggle[aria-pressed="true"]{background:#9daaff;color:#111726;border-color:#9daaff}
#personal-subtitles-toggle:disabled{opacity:.5;cursor:default}
body.is-preview #personal-subtitles-toggle,body.is-preview #personal-subtitles{display:none!important}
.video-wrap{flex:0 1 auto;min-height:0;min-width:0;width:100%;aspect-ratio:16/9;display:grid;place-items:center;background:transparent;border-radius:8px;overflow:hidden}
iframe{display:block;max-width:100%;max-height:100%;width:100%;height:auto;aspect-ratio:16/9;border:0;border-radius:8px}
.preview-message,.video-placeholder{display:none}
#playback-unavailable:not([hidden]){display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px;width:100%;height:100%;text-align:center;background:#101723;color:#c3cbdf;border-radius:8px}
body.playback-failed #youtube-player,body.playback-failed #personal-subtitles,body.playback-failed #personal-subtitles-toggle,body.playback-failed #manual-ocr{display:none!important}
body.is-preview .preview-message{display:block;color:#a2afc3;font-size:13px;margin:9px 0}
body.is-preview .analysis-content,body.is-preview .badge,body.is-preview .tab-count,body.is-preview .footer,body.is-preview .tabpanel{display:none!important}
body.is-preview .tab{cursor:default}
body.no-video .video-placeholder{display:flex;align-items:center;justify-content:center;text-align:center;color:#a2afc3;font-size:14px;border:1px dashed #35445a;background:#101723;width:100%;height:100%;border-radius:8px;padding:12px}
body.no-video #youtube-player,body.no-video #open-video{display:none}
.edit-meta{background:transparent;color:#b7c1ff;border:0;cursor:pointer;padding:2px 4px;font:inherit;font-size:13px;text-decoration:underline;text-underline-offset:3px}
.analysis-content{flex:0 0 auto;max-height:42%;overflow:auto}
#video-meta:not([hidden]){display:flex;flex-wrap:wrap;gap:7px;margin-top:6px;padding:9px;background:#101722;border:1px solid #37465f;border-radius:8px;font-size:13px}
#video-meta label{flex:1 1 144px;min-width:0}
#video-meta input{display:block;width:100%;margin-top:4px;padding:7px;border-radius:6px;border:1px solid #495a78;color:#fff;background:#1a2535;font:inherit}
#video-meta small,#video-meta div{flex-basis:100%;color:#c3cbdf}
.status{font-size:12px;line-height:1.3;white-space:normal}
.success{color:#7ed7ac}.warning{color:#f3bf80}.note{font-size:10px;max-height:27px;overflow:auto}
.people-panel{display:flex;flex-direction:column}
.people-content{overflow:auto;min-height:0;flex:1;padding-right:2px;scrollbar-width:thin}
 .people-toolbar{display:flex;align-items:center;justify-content:flex-end;gap:8px;margin:2px 0 9px;color:#a2afc3;font-size:12px}
.people-toolbar select{max-width:100%;border:1px solid #39465f;border-radius:6px;background:#202b3d;color:#eef3ff;padding:5px 8px;font:inherit;cursor:pointer}
.people-toolbar select:focus-visible{outline:2px solid #9daaff;outline-offset:2px}
ol.people-list{margin:0;padding:0 0 0 27px;list-style-type:decimal;list-style-position:outside;display:grid;gap:6px;font-size:14px;line-height:1.4}
.people-list li::marker{color:#9daaff;font-size:12px;font-weight:650;font-variant-numeric:tabular-nums}
.people-list strong{font-weight:680;color:#f2f5fa}
.people-list li.is-current{background:#34456b;color:#fff;border-radius:4px;box-shadow:0 0 0 3px #34456b}
.people-list a.timestamp.is-current{background:#c3cbff;color:#111726;border-radius:3px;text-decoration:none}
#people{overflow-anchor:none}
.timestamp,.person-role{color:#b7c1ff;font-weight:620}
.timestamp{text-decoration:underline;text-underline-offset:2px;white-space:nowrap;cursor:pointer}
.timestamp:hover,.timestamp:focus-visible{color:#fff}
.people-list li{min-width:0;overflow-wrap:anywhere;display:list-item}.times{white-space:normal}.times a{white-space:nowrap}
.screen-origin{font-size:11px;color:#a2afc3;font-weight:400}.verified-name{text-decoration:none}.verified-name:hover{text-decoration:underline}
.keyword-list{display:flex;flex-wrap:wrap;gap:8px;padding:7px 0}.keyword{border:1px solid #39465f;border-radius:20px;padding:6px 12px;background:#202b3d;color:#dce1ff;font-size:13px;text-decoration:none}.keyword:hover{border-color:#9daaff;color:white}
a{color:#b4bdff}
.bottom{display:flex;flex-direction:column;padding:8px 12px}
.seen-toggle{display:inline-flex;margin-left:auto;align-items:center;gap:8px;white-space:nowrap;cursor:pointer;font:600 13px system-ui;color:#bac6ff;min-height:32px;padding:3px 4px}
.seen-toggle input{width:18px;height:18px;margin:0;accent-color:#9daaff;cursor:pointer}
body.is-preview .seen-toggle{display:none}
.tabs{display:flex;flex-wrap:wrap;gap:2px 4px;overflow:visible;border-bottom:1px solid #2b384a;flex-shrink:0}
.tab{border:0;background:transparent;color:#a2afc3;white-space:nowrap;padding:8px 9px;font-size:13px;font-weight:600;cursor:pointer;border-bottom:2px solid transparent}
.tab[aria-selected="true"]{color:#c3cbff;border-color:#9daaff}
.tab:hover{color:#e7edf5}
.tab:focus-visible,a:focus-visible{outline:2px solid #9daaff;outline-offset:2px}
.tabpanel{overflow:auto;min-height:0;flex:1;padding:6px 0;scrollbar-width:thin}
#transcript,#ocr{display:flex;flex-direction:column;overflow:hidden;gap:5px}
.transcript-toolbar{position:static;flex:0 0 auto;display:flex;flex-wrap:wrap;gap:6px;align-items:center;padding:3px 0 7px;border-bottom:1px solid #2b384a}
.transcript-toolbar .download-txt{margin-left:auto}
.transcript-btn{display:inline-flex;align-items:center;justify-content:center;min-height:30px;padding:5px 10px;border:1px solid #39465f;border-radius:8px;background:#202b3d;color:#eef3ff;font-size:12px;font-weight:650;cursor:pointer}
.transcript-btn:hover{border-color:#9daaff}.transcript-primary{background:#9daaff;color:#111726;border-color:#9daaff}
#transcript-status,#ocr-status{color:#a2afc3;font-size:11px;flex-shrink:0}
.transcript-find-panel{display:flex;align-items:center;flex-wrap:wrap;gap:6px;flex:0 0 auto;padding:2px 0 7px;border-bottom:1px solid #2b384a}
.transcript-find-panel input{background:#101721;color:#eef3ff;border:1px solid #39465f;border-radius:7px;min-width:110px;width:145px;flex:1 1 125px;height:30px;padding:5px 8px;font:inherit;font-size:12px}
.transcript-find-panel input:focus{outline:1px solid #9daaff;border-color:#9daaff}
.transcript-find-panel input::placeholder{color:#a2afc3}
#transcript-find-status{color:#c3cbdf;font-size:11px;white-space:nowrap}
.find-close{margin-left:auto}
#transcript-find-toggle[aria-expanded="true"]{border-color:#9daaff;color:#dce1ff}
#transcript-editable mark.transcript-find-hit{background:#f9d66b;color:#171c25;border-radius:2px;padding:0;box-decoration-break:clone;-webkit-box-decoration-break:clone}
.transcript-split{display:flex;flex:1;min-height:0;gap:12px;overflow:hidden}
.transcript-split .transcript-body{min-width:0;padding-right:6px}
.identity-panel{display:flex;flex-direction:column;flex:0 0 39%;min-width:0;min-height:0;border-left:1px solid #39465f;padding:5px 0 0 12px;gap:9px;overflow:auto;scrollbar-width:thin}
.identity-panel h3{margin:0;color:#e7edf5;font-size:13px;font-weight:650}
#identity-form{display:grid;gap:6px;flex-shrink:0}
#identity-form label,.identity-list-head{font-size:12px;color:#c3cbdf;font-weight:600}
.identity-panel input,.identity-panel select{min-width:0;width:100%;background:#101721;color:#eef3ff;border:1px solid #39465f;border-radius:7px;padding:7px 8px;font:inherit;font-size:12px}
.identity-actions{display:flex;gap:6px}.identity-actions select{flex:1}
.identity-note{font-size:11px;color:#a2afc3;line-height:1.35;margin:0}
.identity-list-head{display:grid;gap:6px}
.identity-list{flex:1 0 90px;min-height:90px;overflow:auto;scrollbar-width:thin}
.identity-row{display:flex;align-items:center;gap:7px;border-bottom:1px solid #293445;padding:3px 0}
.identity-name-button{flex:1;min-width:0;text-align:left;background:none;border:0;color:#e7edf5;cursor:pointer;font:inherit;font-size:12px;font-weight:650;overflow-wrap:anywhere;padding:5px 2px}
.identity-name-button:hover{color:#bac6ff}
.identity-row small{color:#a2afc3;font-size:11px}
.identity-remove{color:#ffb5ad;min-height:24px;padding:2px 7px;font-size:15px}
@media(max-width:550px){.identity-panel{flex-basis:45%;padding-left:6px}.transcript-split{gap:6px}.identity-actions{flex-wrap:wrap}}
.transcript-body{flex:1;min-height:0;overflow:auto;scrollbar-width:thin;overflow-anchor:none}
.transcript-passage.is-current{background:#34456b;color:#fff;border-radius:3px;box-decoration-break:clone;-webkit-box-decoration-break:clone}
#transcript-editable .transcript-identity{font-weight:750;color:inherit}
.transcript-editor{display:none!important}
#transcript-editable,#ocr-editable{min-height:100%;outline:none;cursor:text;caret-color:#fff}
#transcript-editable:empty::before,#ocr-editable:empty::before{content:attr(data-placeholder);color:#a2afc3;pointer-events:none}
#transcript-editable:focus-visible,#ocr-editable:focus-visible{outline:1px solid #465477;outline-offset:-1px}
.transcript-btn:disabled{opacity:.5;cursor:default}
.transcript-btn[data-transcript-action="save"]:disabled{background:#343e4c;color:#abb4c1;border-color:#485361;opacity:1;cursor:not-allowed}
.download-txt{display:inline-flex;align-items:center;justify-content:center;min-height:32px;padding:5px 13px;background:#9daaff;color:#111726;border-radius:8px;font-size:12px;font-weight:650;text-decoration:none}
.download-txt:hover{background:#bac4ff;color:#111726}
[hidden]{display:none!important}
.paper-grid{list-style:none;padding:0;margin:0;display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:0 18px}
.related-grid{list-style:none;padding:0;margin:0;display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:4px 16px}
.related-grid li{min-width:0;border-bottom:1px solid #293445;padding:3px 0}
.related-grid a{display:flex;align-items:center;gap:10px;text-decoration:none;color:#dce1ff;min-width:0}
.related-grid img{width:88px;height:49.5px;object-fit:cover;border-radius:6px;flex-shrink:0;background:#0d121b}
.related-copy{display:grid;min-width:0;gap:3px}.related-copy strong,.related-copy span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.related-copy strong{font-size:13px;font-weight:650}.related-copy span{font-size:11px;color:#a2afc3}
.related-grid a:hover strong{text-decoration:underline;color:white}.related-note{margin:5px 0 0;font-size:10px;color:#a2afc3}
@media(max-width:570px){.related-grid{grid-template-columns:1fr}}
.paper-grid li{padding:8px 0;border-bottom:1px solid #293445;min-width:0}
.paper-name{font-size:14px;font-weight:610;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.paper-name a{text-decoration:none;color:#dce1ff}
.paper-name a:hover{text-decoration:underline;color:white}
.paper-info{font-size:12px;color:#a2afc3;white-space:nowrap;text-overflow:ellipsis;overflow:hidden}
.empty{font-size:12px;color:#a2afc3;margin:8px 0}
.transcript{white-space:pre-wrap;overflow-wrap:anywhere;font:14px/1.5 system-ui,sans-serif;color:#d6deed;margin:0}
.footer{font-size:11px;color:#8391a7;padding-top:5px;border-top:1px solid #293445;flex-shrink:0}
@media(max-width:850px){.top{grid-template-columns:minmax(0,48%) minmax(0,1fr)}.panel{padding:9px}.people-list{font-size:12px!important}.paper-grid{grid-template-columns:1fr;gap:0 10px}.related-grid{grid-template-columns:1fr}}
@media(max-width:570px){body{display:block;overflow:auto;padding-right:2px}.top{grid-template-columns:1fr;gap:8px}.player{max-height:none}.bottom{height:clamp(360px,65vh,680px)}.paper-grid{grid-template-columns:1fr}.tab{padding:6px 8px}}
</style></head>
<body class="__PREVIEW_CLASS__" data-video="__VIDEO_ID__" data-analyzed="__ANALYZED_ID__">
<div class="top">
  <section class="panel player">
    <div class="head"><h2>Vidéo</h2><span class="muted" id="watch-time"></span><span id="now" class="muted" aria-live="polite"></span><a id="open-video" href="__WATCH__" target="_blank" rel="noopener noreferrer" class="muted">Ouvrir sur YouTube ↗</a></div>
    <div class="video-wrap"><div id="playback-unavailable" hidden><strong>Lecture YouTube indisponible</strong><span>La fiche enregistrée reste consultable.</span><button type="button" class="transcript-btn" id="retry-video">Réessayer la lecture</button></div><div class="video-placeholder">Collez un lien YouTube pour afficher la vidéo.</div><iframe id="youtube-player" src="__EMBED__" title="Lecteur YouTube" allow="accelerometer; autoplay; clipboard-write; encrypted-media; gyroscope; picture-in-picture; web-share; fullscreen" referrerpolicy="strict-origin-when-cross-origin" allowfullscreen></iframe></div>
    <div id="personal-subtitles" class="personal-subtitles" aria-label="Sous-titres personnels" hidden></div>
    <div class="player-actions"><button id="manual-ocr" class="download-txt" type="button" style="border:0;cursor:pointer">OCR à la position actuelle</button><button id="personal-subtitles-toggle" class="transcript-btn" type="button" aria-pressed="false" aria-controls="personal-subtitles" disabled>Mes sous-titres</button><span id="wiki-subject">__WIKI_SUBJECT__</span><span id="manual-ocr-status" class="muted"></span><div id="historical-period">__HISTORICAL_PERIOD__</div></div>
    <div class="analysis-content">__STATUS__</div>
    <div id="preview-status" class="preview-message">__PREVIEW_STATUS__</div>
  </section>
  <section class="panel bottom">
  <div class="tabs" role="tablist" aria-label="Personnes, sources et transcription">
    <button class="tab" id="tab-people" role="tab" aria-selected="true" aria-controls="people" data-panel="people">Personnes mentionnées<span class="tab-count"> · __PEOPLE_COUNT__</span></button>
    <button class="tab" id="tab-related" role="tab" aria-selected="false" aria-controls="related" data-panel="related">Autres vidéos<span class="tab-count"> · __RELATED_COUNT__</span></button>
    <button class="tab" id="tab-recent" role="tab" aria-selected="false" aria-controls="recent" data-panel="recent">Publications récentes<span class="tab-count"> · __RECENT_COUNT__</span></button>
    <button class="tab" id="tab-older" role="tab" aria-selected="false" aria-controls="older" data-panel="older">Références antérieures<span class="tab-count"> · __OLDER_COUNT__</span></button>
    <button class="tab" id="tab-keywords" role="tab" aria-selected="false" aria-controls="keywords" data-panel="keywords">Mots-clés<span class="tab-count"> · __KEYWORD_COUNT__</span></button>
    <button class="tab" id="tab-transcript" role="tab" aria-selected="false" aria-controls="transcript" data-panel="transcript">Transcription<span class="tab-count"> · __SEGMENTS__</span></button>
    <button class="tab" id="tab-ocr" role="tab" aria-selected="false" aria-controls="ocr" data-panel="ocr">Transcription OCR<span class="tab-count"> · __OCR_COUNT__</span></button>
    <button class="tab" id="tab-description" role="tab" aria-selected="false" aria-controls="description" data-panel="description">Description</button>
    <label class="seen-toggle">Déjà vu<input type="checkbox" id="mark-seen"></label>
  </div>
  <div class="preview-message">Cliquez sur Analyser pour récupérer les informations de cette vidéo.</div>
  <div id="people" role="tabpanel" aria-labelledby="tab-people" class="tabpanel">__PEOPLE__</div>
  <div id="recent" role="tabpanel" aria-labelledby="tab-recent" class="tabpanel" hidden>__RECENT__</div>
  <div id="older" role="tabpanel" aria-labelledby="tab-older" class="tabpanel" hidden>__OLDER__</div>
  <div id="related" role="tabpanel" aria-labelledby="tab-related" class="tabpanel" hidden>__RELATED__</div>
  <div id="keywords" role="tabpanel" aria-labelledby="tab-keywords" class="tabpanel" hidden>__KEYWORDS__</div>
  <div id="transcript" role="tabpanel" aria-labelledby="tab-transcript" class="tabpanel" hidden>__TRANSCRIPT__</div>
  <div id="ocr" role="tabpanel" aria-labelledby="tab-ocr" class="tabpanel" hidden>__OCR__</div>
  <div id="description" role="tabpanel" aria-labelledby="tab-description" class="tabpanel" hidden>__DESCRIPTION__</div>
  <div class="footer">YouTube · Crossref — Publications filtrées par sujet et transcription · du plus récent au plus ancien · pas des citations vérifiées.</div>
  </section>
</div>
<script>
// Le composant srcdoc et la page Streamlit ont normalement la même origine.
 // À défaut, le dimensionnement CSS sur le conteneur reste disponible.
function fitDashboard(){
  try {
    const frame=window.frameElement;
    if(!frame)return;
    const container=frame.closest('[data-testid="stElementContainer"]');
    const top=Math.max(0,frame.getBoundingClientRect().top);
    const height=Math.max(440,Math.floor(window.parent.innerHeight-top-10));
    for(const element of [container,frame]){
      if(element)element.style.setProperty('--dashboard-height',height+'px');
    }
  } catch(_) {}
}
try {
  fitDashboard();
  window.parent.addEventListener('resize',fitDashboard);
  window.addEventListener('pagehide',()=>window.parent.removeEventListener('resize',fitDashboard),{once:true});
} catch(_) {}
const player=document.getElementById('youtube-player');
let pausedAtSample=false;
let currentVideoTime=null, lastTimeUpdate=0, sampledPlayerState=null;
// Une position par vidéo, conservée dans ce navigateur (pas dans le classeur).
let playbackSampleId='', playbackLoadedAt=0, playbackRequestedStart=0;
let savedPlaybackId='', savedPlaybackSecond=null;
__WATCH_JS__
let watchPrev=null,watchRate=1;
function watchReset(){
  watchPrev=null;watchRate=1;
  watchPaint(document.getElementById('watch-time'),displayedId,watchRead(displayedId));
}
function watchSample(info,state){
  const id=displayedId;
  if(!id||playbackSampleId!==id||info?.videoData?.video_id && info.videoData.video_id!==id){
    watchPrev=null;return;
  }
  if(Number.isFinite(info?.playbackRate))watchRate=info.playbackRate;
  const t=info?.currentTime, now=performance.now();
  if(!Number.isFinite(t)||t<0){
    if(state!==1)watchPrev=null;
    return;
  }
  const last=watchPrev;
  watchPrev=state===1?{id,t,now}:null;
  const s=watchRead(id);
  let changed=false;
  if(Number.isFinite(info.duration)&&info.duration>0&&s.duration!==info.duration){
    s.duration=info.duration;changed=true;
  }
  if(last && last.id===id && [0,1,2].includes(state)){
    const dt=(now-last.now)/1000,delta=t-last.t;
    if(dt<=5 && delta>0 && delta<=dt*watchRate+0.65){
      s.ranges=watchMerge(s.ranges,last.t,t);
      changed=true;
    }
  }
  if(changed){
    try{window.parent.localStorage.setItem(watchKey(id),JSON.stringify(s));}
    catch(_){document.getElementById('watch-time').textContent='Suivi indisponible';return;}
    watchPaint(document.getElementById('watch-time'),id,s);
  }
}
function playbackStorage(){
  try{return window.parent.localStorage;}catch(_){}
  try{return window.localStorage;}catch(_){return null;}
}
function playbackKey(id){return 'eclaireur.playback.v1.'+id;}
function getSavedPlayback(id){
  if(!/^[A-Za-z0-9_-]{11}$/.test(id))return 0;
  try{
    const raw=playbackStorage()?.getItem(playbackKey(id));
    const time=Number(raw);
    return Number.isFinite(time)&&time>=0&&time<=1e8?Math.floor(time):0;
  }catch(_){return 0;}
}
function savePlayback(id,time){
  if(!/^[A-Za-z0-9_-]{11}$/.test(id)||!Number.isFinite(time)||time<0||time>1e8)return;
  const second=Math.floor(time);
  if(savedPlaybackId===id&&savedPlaybackSecond===second)return;
  try{
    const storage=playbackStorage();
    if(!storage)return;
    storage.setItem(playbackKey(id),String(second));
    savedPlaybackId=id;savedPlaybackSecond=second;
  }catch(_){}
}
function rememberPlayback(){
  if(!playbackSampleId||playbackSampleId!==displayedId||currentVideoTime===null)return;
  // YouTube envoie parfois 0 pendant le chargement d'une reprise.
  // Ne pas effacer le repère mémorisé par cette valeur transitoire.
  if(playbackRequestedStart>0){
    if(currentVideoTime>0&&Math.abs(currentVideoTime-playbackRequestedStart)<=8)playbackRequestedStart=0;
    else if(Date.now()-playbackLoadedAt<8000||![1,2].includes(sampledPlayerState))return;
    else playbackRequestedStart=0;
  }
  savePlayback(displayedId,currentVideoTime);
}
function resumeEmbed(id){
  if(!/^[A-Za-z0-9_-]{11}$/.test(id))return 'about:blank';
  const url=new URL('https://www.youtube.com/embed/'+id+'?rel=0&enablejsapi=1');
  const start=getSavedPlayback(id);
  if(start>0)url.searchParams.set('start',String(start));
  return url.toString();
}
function resumeTimeLabel(seconds){
  const n=Math.floor(seconds),s=String(n%60).padStart(2,'0'),m=Math.floor(n/60)%60,h=Math.floor(n/3600);
  return h?h+':'+String(m).padStart(2,'0')+':'+s:m+':'+s;
}
window.addEventListener('pagehide',rememberPlayback);
document.addEventListener('visibilitychange',()=>{if(document.hidden)rememberPlayback();});
let personalSubtitlesEnabled=true, personalSubtitleSource='', personalSubtitleCues=[], lastSubtitleSubscribe=0;
const subtitleToggle=document.getElementById('personal-subtitles-toggle');
const subtitlePanel=document.getElementById('personal-subtitles');
// Même format que le .txt exporté : [minutes:secondes] ou [heures:minutes:secondes].
// Les lignes de continuation restent attachées au dernier horodatage.
function parsePersonalSubtitles(text){
  const cues=[];
  let cue=null;
  for(const line of String(text||'').split(/\r?\n/)){
    const match=line.match(/^\s*\[?(\d{1,3}:\d{2}(?::\d{2})?)\]?(?:[ \t]+(.*))?\s*$/);
    if(match){
      const parts=match[1].split(':').map(Number);
      const time=parts.reduce((sum,n)=>sum*60+n,0);
      cue={time,text:(match[2]||'').trim()};
      cues.push(cue);
    }else if(cue&&line.trim()){
      cue.text+=(cue.text?' ':'')+line.trim();
    }
  }
  cues.sort((a,b)=>a.time-b.time);
  const merged=[];
  for(const item of cues){
    const previous=merged[merged.length-1];
    if(previous&&previous.time===item.time){
      if(item.text&&previous.text!==item.text)previous.text+=(previous.text?' ':'')+item.text;
    }else merged.push(item);
  }
  return merged.map((item,i)=>({...item,
    end:i+1<merged.length?merged[i+1].time:item.time+Math.min(15,Math.max(3,item.text.split(/\s+/).length/2.5))}));
}
function personalSubtitleAt(cues,time){
  if(!Number.isFinite(time)||time<0)return '';
  let lo=0,hi=cues.length;
  while(lo<hi){
    const mid=(lo+hi)>>1;
    if(cues[mid].time<=time)lo=mid+1;else hi=mid;
  }
  const cue=cues[lo-1];
  return cue&&time<cue.end?cue.text:'';
}
function renderPersonalSubtitles(){
  if(!personalSubtitlesEnabled||subtitlePanel.hidden)return;
  let text='';
  if(currentVideoTime===null||(Date.now()-lastTimeUpdate>3500&&!pausedAtSample&&sampledPlayerState!==0)){
    text='En attente de la position de lecture…';
  }else if(sampledPlayerState!==0){
    text=personalSubtitleAt(personalSubtitleCues,currentVideoTime);
  }
  if(subtitlePanel.textContent!==text)subtitlePanel.textContent=text;
}
function refreshPersonalSubtitleSource(){
  const editor=document.getElementById('transcript-editor');
  const same=!!displayedId&&displayedId===analyzedId;
  // La valeur de l'éditeur est exactement la transcription utilisée pour
  // l'export .txt, y compris les corrections en cours de sauvegarde.
  const text=same&&editor?editor.value:'';
  if(text!==personalSubtitleSource){
    personalSubtitleSource=text;
    personalSubtitleCues=parsePersonalSubtitles(text);
  }
  const available=same&&personalSubtitleCues.some(c=>c.text);
  subtitleToggle.disabled=!available;
  subtitleToggle.title=available?'Afficher la transcription personnelle synchronisée':'Aucune transcription horodatée disponible.';
  subtitleToggle.setAttribute('aria-pressed',String(available&&personalSubtitlesEnabled));
  subtitlePanel.hidden=!(available&&personalSubtitlesEnabled);
  if(subtitlePanel.hidden)subtitlePanel.textContent='';
  else renderPersonalSubtitles();
}
subtitleToggle.addEventListener('click',()=>{
  personalSubtitlesEnabled=!personalSubtitlesEnabled;
  refreshPersonalSubtitleSource();
  if(personalSubtitlesEnabled&&currentVideoTime===null)subscribeTime();
  fitVideo();
});
// Le flux temporel du lecteur est déjà utilisé par l'OCR. Réessayer
// la connexion si le lecteur n'envoie plus sa position en lecture.
const personalSubtitleTimer=setInterval(()=>{
  if(!personalSubtitlesEnabled||subtitlePanel.hidden)return;
  const now=Date.now();
  if((currentVideoTime===null||(!pausedAtSample&&sampledPlayerState!==0&&now-lastTimeUpdate>3500))&&now-lastSubtitleSubscribe>2000){
    lastSubtitleSubscribe=now;
    subscribeTime();
  }
  renderPersonalSubtitles();
},250);
window.addEventListener('pagehide',()=>clearInterval(personalSubtitleTimer),{once:true});
function ytCommand(func,args=[]){
  player.contentWindow?.postMessage(JSON.stringify({event:'command',func,args}), 'https://www.youtube.com');
}
function subscribeTime(){
  player.contentWindow?.postMessage(JSON.stringify({event:'listening',id:'youtube-player'}),'https://www.youtube.com');
}
function playbackUnavailable(failed){
  document.body.classList.toggle('playback-failed',failed);
  document.getElementById('playback-unavailable').hidden=!failed;
  if(failed){
    clearTimeout(retryTime);
    document.getElementById('now').textContent='';
    document.getElementById('manual-ocr-status').textContent='';
  }
}
document.getElementById('retry-video').addEventListener('click',()=>{
  playbackUnavailable(false);
  player.src=resumeEmbed(displayedId);
});
let retryTime;
player.addEventListener('load',()=>{
  clearTimeout(retryTime);
  currentVideoTime=null;lastTimeUpdate=0;pausedAtSample=false;sampledPlayerState=null;
  renderPersonalSubtitles();
  playbackSampleId='';playbackRequestedStart=0;watchReset();
  if(!player.src.startsWith('https://www.youtube.com/'))return;
  try{
    const loaded=new URL(player.src);
    playbackSampleId=loaded.pathname.split('/').pop();
    playbackRequestedStart=Number(loaded.searchParams.get('start'))||0;
    playbackLoadedAt=Date.now();
  }catch(_){}
  let attempts=0;
  function connect(){
    if(currentVideoTime!==null||attempts++>=4)return;
    subscribeTime();
    if(attempts===1)ytCommand('addEventListener',['onError']);
    retryTime=setTimeout(connect,1000);
  }
  connect();
});
window.addEventListener('pagehide',()=>clearTimeout(retryTime),{once:true});
window.addEventListener('message',e=>{
  if(e.source!==player.contentWindow||e.origin!=='https://www.youtube.com')return;
  try{const data=typeof e.data==='string'?JSON.parse(e.data):e.data;
    if(data?.event==='onReady')ytCommand('addEventListener',['onError']);
    if(displayedId&&displayedId===analyzedId&&(data?.event==='onError'||Number(data?.info?.errorCode)>0)){
      playbackUnavailable(true);return;
    }
    const previousState=sampledPlayerState;
    if(data?.info?.playerState!==undefined){sampledPlayerState=data.info.playerState;pausedAtSample=sampledPlayerState===2;}
    if(data?.event==='onStateChange'&&Number.isFinite(data.info)){sampledPlayerState=data.info;pausedAtSample=sampledPlayerState===2;}
    watchSample(data?.info,sampledPlayerState);
    if(Number.isFinite(data?.info?.currentTime)&&data.info.currentTime>=0){
      currentVideoTime=data.info.currentTime;lastTimeUpdate=Date.now();rememberPlayback();
    }
    renderPersonalSubtitles();
    const resumed=sampledPlayerState===1&&previousState!==1;
    syncTranscriptPosition(resumed);
    syncOcrPosition(resumed);
    syncPeoplePosition(resumed);
  }catch(_){}
});
document.getElementById('manual-ocr').addEventListener('click',()=>{
  const status=document.getElementById('manual-ocr-status');
  if(!displayedId||displayedId!==analyzedId){status.textContent='Analysez d’abord la vidéo.';return;}
  if(currentVideoTime===null||(Date.now()-lastTimeUpdate>3000&& !pausedAtSample)){status.textContent='Position indisponible : relancez la lecture puis mettez en pause.';return;}
  ytCommand('pauseVideo');
  const sec=Math.floor(currentVideoTime);
  try{
    const input=window.parent.document.querySelector('.st-key-ocr_signal input');
    if(!input||input.disabled)throw Error();
    const setter=Object.getOwnPropertyDescriptor(window.parent.HTMLInputElement.prototype,'value').set;
    input.focus();setter.call(input,[displayedId,sec,Date.now()].join("|"));
    input.dispatchEvent(new window.parent.Event('input',{bubbles:true}));
    input.blur();
    status.textContent='Capture demandée à '+sec+' s.';
    selectTab(document.getElementById('tab-ocr'));
  }catch(_){status.textContent='Capture indisponible. Réessayez dans quelques secondes.';}
});

// La colonne vidéo suit la largeur réelle de l'image 16:9, et non une
// fraction arbitraire de l'écran. Les bandes noires créées par un iframe
// trop large disparaissent ; la colonne de droite prend l'espace libéré.
const topRow=document.querySelector('.top');
const videoCard=document.querySelector('.player');
const videoWrap=document.querySelector('.video-wrap');
function fitVideo(){
  if(!topRow||!videoCard||!videoWrap||!player)return;
  const ratio=16/9;
  const fittedWidth=Math.min(videoWrap.clientWidth,videoWrap.clientHeight*ratio);
  if(fittedWidth>0){
    player.style.width=fittedWidth+'px';
    player.style.height=(fittedWidth/ratio)+'px';
  }
}
fitVideo();
if(typeof ResizeObserver!=='undefined'){
  let pending=false;
  const videoObserver=new ResizeObserver(()=>{
    if(!pending){
      pending=true;
      requestAnimationFrame(()=>{pending=false;fitVideo();});
    }
  });
  videoObserver.observe(topRow);
  videoObserver.observe(videoWrap);
  window.addEventListener('pagehide',()=>videoObserver.disconnect(),{once:true});
}else{
  window.addEventListener('resize',fitVideo);
}
document.addEventListener('click', event=>{
    const link=event.target.closest('a.timestamp');
    if(!link||!displayedId||displayedId!==analyzedId)return;
    event.preventDefault();
    const seconds=Number(link.dataset.seconds);
    if(!Number.isFinite(seconds)||seconds<0)return;
    const url=new URL('https://www.youtube.com/embed/'+displayedId+'?rel=0&enablejsapi=1');
    url.searchParams.set('start',String(Math.floor(seconds)));
    url.searchParams.set('autoplay','1');
    // Le même iframe est repositionné, sans navigation hors de cette page.
    rememberPlayback();
    savePlayback(displayedId,seconds);
    playbackSampleId='';
    currentVideoTime=null;lastTimeUpdate=0;pausedAtSample=false;sampledPlayerState=null;
    renderPersonalSubtitles();
    playbackUnavailable(false);
    player.src=url.toString();
    document.getElementById('now').textContent='Lecture à '+link.textContent;
    playbackRequestedStart=Math.floor(seconds);
    syncTranscriptPosition(true);
    syncOcrPosition(true);
    syncPeoplePosition(true);
});
const tabs=[...document.querySelectorAll('.tab')];
let transcriptReadingNode=null, transcriptPassages=[], activeTranscriptPassage=null;
function transcriptTabKey(id){return 'eclaireur.transcript.open.v1.'+id;}
function wasTranscriptOpen(id){
  try{return playbackStorage()?.getItem(transcriptTabKey(id))==='1';}catch(_){return false;}
}
function wasOcrOpen(id){
  try{return playbackStorage()?.getItem(transcriptTabKey(id))==='ocr';}catch(_){return false;}
}
function rememberTranscriptTab(id,open){
  if(!/^[A-Za-z0-9_-]{11}$/.test(id))return;
  try{playbackStorage()?.setItem(transcriptTabKey(id),open==='ocr'?'ocr':open?'1':'0');}catch(_){}
}
function transcriptPosition(){
  // L'horodatage mémorisé permet de se placer avant même que YouTube
  // ait envoyé sa première position après le rechargement.
  if(playbackRequestedStart>0)return playbackRequestedStart;
  if(playbackSampleId===displayedId&&Number.isFinite(currentVideoTime))return currentVideoTime;
  return getSavedPlayback(displayedId);
}
function transcriptPassageAt(passages,time){
  if(!passages.length)return null;
  let lo=0,hi=passages.length;
  while(lo<hi){
    const mid=(lo+hi)>>1;
    if(passages[mid].time<=time)lo=mid+1;else hi=mid;
  }
  return passages[Math.max(0,lo-1)].node;
}
function syncTranscriptPosition(force=false){
  const reading=document.getElementById('transcript-reading');
  const panel=document.getElementById('transcript');
  if(!reading||!panel)return;
  if(reading!==transcriptReadingNode){
    transcriptReadingNode=reading;
    transcriptPassages=[...reading.querySelectorAll('[data-transcript-time]')]
      .map(node=>({time:Number(node.dataset.transcriptTime),node}))
      .filter(item=>Number.isFinite(item.time)).sort((a,b)=>a.time-b.time);
    activeTranscriptPassage=null;
    force=true;
  }
  const available=!!displayedId&&displayedId===analyzedId&&transcriptPassages.length>0;
  // Ne jamais déplacer le texte quand le panneau est masqué ou en édition.
  if(!available||panel.hidden||reading.hidden)return;
  const next=transcriptPassageAt(transcriptPassages,transcriptPosition());
  if(!next)return;
  const changed=next!==activeTranscriptPassage;
  if(changed){
    if(activeTranscriptPassage)activeTranscriptPassage.classList.remove('is-current');
    next.classList.add('is-current');
    activeTranscriptPassage=next;
  }
  if((changed||force)&&!identityPanelActive()&&document.activeElement?.id!=='transcript-editable'&&!transcriptFindOpen()){
    const rect=next.getBoundingClientRect(), viewport=reading.getBoundingClientRect();
    reading.scrollTop=Math.max(0,reading.scrollTop+rect.top-viewport.top-Math.min(64,reading.clientHeight*.15));
  }
}
let ocrReadingNode=null, ocrPassages=[], activeOcrPassage=null;
function syncOcrPosition(force=false){
  const reading=document.getElementById('ocr-reading');
  const panel=document.getElementById('ocr');
  if(!reading||!panel)return;
  if(reading!==ocrReadingNode){
    ocrReadingNode=reading;
    ocrPassages=[...reading.querySelectorAll('[data-transcript-time]')]
      .map(node=>({time:Number(node.dataset.transcriptTime),node}))
      .filter(item=>Number.isFinite(item.time)).sort((a,b)=>a.time-b.time);
    activeOcrPassage=null;
    force=true;
  }
  const available=!!displayedId&&displayedId===analyzedId&&ocrPassages.length>0;
  // Ne jamais déplacer le texte quand le panneau est masqué ou en édition.
  if(!available||panel.hidden||reading.hidden)return;
  const next=transcriptPassageAt(ocrPassages,transcriptPosition());
  if(!next)return;
  const changed=next!==activeOcrPassage;
  if(changed){
    if(activeOcrPassage)activeOcrPassage.classList.remove('is-current');
    next.classList.add('is-current');
    activeOcrPassage=next;
  }
  if((changed||force)&&document.activeElement?.id!=='ocr-editable'){
    const rect=next.getBoundingClientRect(), viewport=reading.getBoundingClientRect();
    reading.scrollTop=Math.max(0,reading.scrollTop+rect.top-viewport.top-Math.min(64,reading.clientHeight*.15));
  }
}
// Les repères cliquables de chaque personne servent à construire un index
// chronologique indépendant du classement visuel (apparition/alphabétique).
let peopleTimelineList=null, peopleTimeline=[], activePeopleMoment=null;
function nearestPeopleMoment(moments,time){
  if(!moments.length||!Number.isFinite(time))return null;
  let lo=0,hi=moments.length;
  while(lo<hi){
    const mid=(lo+hi)>>1;
    if(moments[mid].time<time)lo=mid+1;else hi=mid;
  }
  const after=moments[lo],before=moments[lo-1];
  if(!before)return after;
  if(!after)return before;
  return time-before.time<=after.time-time?before:after;
}
function syncPeoplePosition(force=false){
  const panel=document.getElementById('people');
  if(!panel||panel.hidden||!displayedId||displayedId!==analyzedId)return;
  const list=panel.querySelector('ol.people-list');
  if(list!==peopleTimelineList){
    peopleTimelineList=list;
    const groups=new Map();
    if(list)for(const link of list.querySelectorAll('a.timestamp[data-seconds]')){
      const time=Number(link.dataset.seconds),row=link.closest('li');
      if(!row||!Number.isFinite(time)||time<0)continue;
      if(!groups.has(time))groups.set(time,{time,rows:new Set(),links:[]});
      const group=groups.get(time);group.rows.add(row);group.links.push(link);
    }
    peopleTimeline=[...groups.values()].sort((a,b)=>a.time-b.time);
    activePeopleMoment=null;force=true;
  }
  const next=nearestPeopleMoment(peopleTimeline,transcriptPosition());
  if(!next)return;
  const changed=next!==activePeopleMoment;
  if(changed){
    if(activePeopleMoment){
      for(const row of activePeopleMoment.rows)row.classList.remove('is-current');
      for(const link of activePeopleMoment.links)link.classList.remove('is-current');
    }
    for(const row of next.rows)row.classList.add('is-current');
    for(const link of next.links)link.classList.add('is-current');
    activePeopleMoment=next;
  }
  if(changed||force){
    // Plusieurs noms au même instant : surligner tous les noms et
    // se positionner sur le premier dans l'ordre actuellement choisi.
    const row=[...list.children].find(item=>next.rows.has(item));
    if(row){
      const rect=row.getBoundingClientRect(), viewport=panel.getBoundingClientRect();
      if(force||rect.top<viewport.top||rect.bottom>viewport.bottom){
        panel.scrollTop=Math.max(0,panel.scrollTop+rect.top-viewport.top-Math.min(64,panel.clientHeight*.15));
      }
    }
  }
}
function selectTab(tab,remember=true){
  tabs.forEach(t=>{const active=t===tab;t.setAttribute('aria-selected',String(active));document.getElementById(t.dataset.panel).hidden=!active;});
  if(remember&&displayedId===analyzedId)rememberTranscriptTab(displayedId,tab.id==='tab-ocr'?'ocr':tab.id==='tab-transcript');
  if(tab.id==='tab-transcript'){syncTranscriptPosition(true);renderIdentityList();}
  if(tab.id==='tab-ocr')syncOcrPosition(true);
  if(tab.id==='tab-people')syncPeoplePosition(true);
}
// L'édition interrompt la lecture, sans masquer le passage en cours.
let lastTranscriptPause=0;
function pauseVideoForTranscript(){
  if(!displayedId||displayedId!==analyzedId||sampledPlayerState===2||sampledPlayerState===0)return;
  const now=Date.now();
  if(now-lastTranscriptPause<250)return;
  lastTranscriptPause=now;
  ytCommand('pauseVideo');
}
document.addEventListener('focusin',event=>{
  if(['transcript-editable','ocr-editable'].includes(event.target.id))pauseVideoForTranscript();
});
document.addEventListener('pointerdown',event=>{
  if(event.target.closest?.('#transcript-editable,#ocr-editable'))pauseVideoForTranscript();
});
tabs.forEach((tab,i)=>{tab.addEventListener('click',()=>selectTab(tab));tab.addEventListener('keydown',e=>{if(e.key==='ArrowRight'||e.key==='ArrowLeft'){e.preventDefault();const step=e.key==='ArrowRight'?1:-1;const next=tabs[(i+step+tabs.length)%tabs.length];selectTab(next);next.focus();}});});
let peopleSortOrder='appearance';
const peopleCollator=new Intl.Collator('fr',{sensitivity:'base',numeric:true});
function applyPeopleSort(){
  const control=document.getElementById('people-sort');
  const body=document.querySelector('#people ol.people-list');
  if(!control||!body)return;
  control.value=peopleSortOrder;
  const rows=[...body.children];
  rows.sort((a,b)=>{
    const appearance=Number(a.dataset.appearance)-Number(b.dataset.appearance);
    return peopleSortOrder==='alphabetical'
      ? peopleCollator.compare(a.dataset.name,b.dataset.name)||appearance
      : appearance;
  });
  rows.forEach(row=>body.appendChild(row));
}
document.addEventListener('change',event=>{
  if(event.target.id==='people-sort'){
    peopleSortOrder=event.target.value==='alphabetical'?'alphabetical':'appearance';
    applyPeopleSort();
    syncPeoplePosition(true);
  }
});
let pendingTranscriptNonce='', pendingTranscriptMode='', pendingTranscriptText='';
let pendingIdentityName='',pendingIdentityKind='',pendingIdentityBefore=null;
function previewIdentityCorrection(kind,name){
  const area=document.getElementById('transcript-editable'),editor=document.getElementById('transcript-editor'),pane=document.getElementById('transcript-reading');
  if(!area||!editor)return;
  pendingIdentityBefore={pattern:area.dataset.identityPattern||'',dictionary:area.dataset.identityDictionary||'[]',exclusions:area.dataset.identityExclusions||'[]'};
  let exclusions=[],dictionary=[];
  try{exclusions=JSON.parse(pendingIdentityBefore.exclusions);dictionary=JSON.parse(pendingIdentityBefore.dictionary);}catch(_){}
  const key=identityKey(name);
  if(kind==='exclusion')exclusions=[...new Set([...exclusions,key])];
  else{
    exclusions=exclusions.filter(term=>identityKey(term)!==key);
    dictionary=[...new Set([...dictionary,key])];
  }
  area.dataset.identityDictionary=JSON.stringify(dictionary);
  area.dataset.identityExclusions=JSON.stringify(exclusions);
  const top=pane?.scrollTop||0;
  rebuildEditableTranscript(editor.value);
  if(transcriptFindOpen())renderTranscriptFind(false);
  if(pane)pane.scrollTop=top;
}
function rollbackIdentityPreview(){
  if(!pendingIdentityBefore)return;
  const area=document.getElementById('transcript-editable'),editor=document.getElementById('transcript-editor'),pane=document.getElementById('transcript-reading');
  if(area&&editor){
    const top=pane?.scrollTop||0;
    area.dataset.identityPattern=pendingIdentityBefore.pattern;
    area.dataset.identityDictionary=pendingIdentityBefore.dictionary;
    area.dataset.identityExclusions=pendingIdentityBefore.exclusions;
    rebuildEditableTranscript(editor.value);
    if(transcriptFindOpen())renderTranscriptFind(false);
    if(pane)pane.scrollTop=top;
  }
  pendingIdentityBefore=null;
}
function renderIdentityList(){
  const list=document.getElementById('identity-list'),area=document.getElementById('transcript-editable');
  if(!list||!area)return;
  const filter=identityKey(document.getElementById('identity-filter')?.value);
  const items=new Map(),top=list.scrollTop;
  let fragmentIndex=0;
  for(const el of area.querySelectorAll('strong.transcript-identity')){
    const name=el.dataset.identityName||el.textContent.trim(),key=identityKey(name);
    if(!name)continue;
    const occurrence=el.dataset.identityOccurrence||('fragment-'+(++fragmentIndex));
    const existing=items.get(key);
    if(existing){
      if(!existing.occurrences.has(occurrence)){existing.occurrences.add(occurrence);existing.count++;}
    }else items.set(key,{name,count:1,el,occurrences:new Set([occurrence])});
  }
  const count=document.getElementById('identity-count');
  if(count)count.textContent=items.size+' forme(s) en gras';
  list.replaceChildren();
  for(const [key,item] of [...items].sort((a,b)=>a[1].name.localeCompare(b[1].name,'fr',{sensitivity:'base',numeric:true}))){
    if(filter&&!key.includes(filter))continue;
    const row=document.createElement('div');row.className='identity-row';
    const name=document.createElement('button');name.type='button';name.className='identity-name-button';name.textContent=item.name;
    name.addEventListener('click',()=>{
      pauseVideoForTranscript();
      const pane=document.getElementById('transcript-reading');
      if(!pane)return;
      pane.scrollTop=Math.max(0,pane.scrollTop+item.el.getBoundingClientRect().top-pane.getBoundingClientRect().top-50);
      const selection=window.getSelection(),range=document.createRange();range.selectNodeContents(item.el);selection?.removeAllRanges();selection?.addRange(range);
      const field=document.getElementById('identity-name');if(field)field.value=item.name;
    });
    const quantity=document.createElement('small');quantity.textContent=String(item.count);
    const remove=document.createElement('button');remove.type='button';remove.className='transcript-btn identity-remove';remove.textContent='×';remove.title='Exclure '+item.name;remove.setAttribute('aria-label',remove.title);
    remove.disabled=!!pendingTranscriptNonce||!!pendingOcrNonce;
    remove.addEventListener('click',()=>sendIdentityCorrection('exclusion',item.name));
    row.append(name,quantity,remove);list.append(row);
  }
  if(!list.children.length){const empty=document.createElement('p');empty.className='identity-note';empty.textContent=filter?'Aucun résultat.':'Aucune personne en gras.';list.append(empty);}
  list.scrollTop=top;
}
function updateIdentityControls(message=''){
  const panel=document.getElementById('transcript-identities');
  if(!panel)return;
  const pending=!!pendingTranscriptNonce||!!pendingOcrNonce;
  for(const control of panel.querySelectorAll('#identity-form input,#identity-form select,#identity-form button,.identity-remove'))control.disabled=pending;
  const status=document.getElementById('identity-status');
  if(status&&message)status.textContent=message;
}
function sendIdentityCorrection(kind,name){
  name=String(name||'').trim();
  if(!name||name.length>85){updateIdentityControls('Saisissez un nom valide (85 caractères maximum).');return;}
  if(!displayedId||displayedId!==analyzedId||pendingTranscriptNonce||pendingOcrNonce)return;
  const editor=document.getElementById('transcript-editor');
  if(!editor)return;
  try{
    const input=window.parent.document.querySelector('.st-key-identity_signal input');
    if(!input||input.disabled){updateIdentityControls('Une tâche est en cours. Réessayez ensuite.');return;}
    const nonce=String(Date.now()),setter=Object.getOwnPropertyDescriptor(window.parent.HTMLInputElement.prototype,'value').set;
    pendingTranscriptNonce=nonce;pendingTranscriptMode='identity';pendingTranscriptText=editor.defaultValue;pendingIdentityName=name;pendingIdentityKind=kind;
    previewIdentityCorrection(kind,name);
    updateTranscriptControls();updateOcrControls();updateIdentityControls('« '+name+' » · Enregistrement Excel en cours…');
    // La transcription (parfois plusieurs milliers de lignes) ne transite plus par Streamlit.
    input.focus();setter.call(input,JSON.stringify({id:displayedId,nonce,kind,name}));
    input.dispatchEvent(new window.parent.Event('input',{bubbles:true}));input.blur();
  }catch(_){
    rollbackIdentityPreview();
    pendingTranscriptNonce='';pendingTranscriptMode='';pendingTranscriptText='';pendingIdentityName='';pendingIdentityKind='';
    updateTranscriptControls();updateIdentityControls('Action indisponible. Réessayez.');
  }
}
document.addEventListener('submit',event=>{
  if(event.target.id!=='identity-form')return;
  event.preventDefault();
  sendIdentityCorrection(document.getElementById('identity-kind').value,document.getElementById('identity-name').value);
});
document.addEventListener('click',event=>{
  if(event.target.id==='identity-exclude')sendIdentityCorrection('exclusion',document.getElementById('identity-name').value);
});
document.addEventListener('input',event=>{if(event.target.id==='identity-filter')renderIdentityList();});

function transcriptDirty(){
  const editor=document.getElementById('transcript-editor');
  return !!editor&&editor.value!==editor.defaultValue;
}
function updateTranscriptControls(message=''){
  const editor=document.getElementById('transcript-editor');
  const status=document.getElementById('transcript-status');
  const dirty=transcriptDirty(),pending=!!pendingTranscriptNonce;
  const save=document.querySelector('[data-transcript-action="save"]');
  if(save)save.disabled=pending||!!pendingOcrNonce||!dirty||!editor?.value.trim();
  const punct=document.querySelector('[data-transcript-action="punctuate"]');
  if(punct){
    punct.disabled=pending||!!pendingOcrNonce||!editor?.value.trim();
    punct.title='Corriger la ponctuation, certains accords et mots manquants, et convertir les chiffres romains';
  }
  updateIdentityControls();
  if(status){
    if(message)status.textContent=message;
    else if(pending)status.textContent=pendingTranscriptMode==='identity'?'Enregistrement dans le dictionnaire…':pendingTranscriptMode==='regenerate'?'Actualisation des personnes…':'Sauvegarde du texte dans Excel…';
    else if(dirty)status.textContent='Modifications non sauvegardées.';
    else status.textContent='';
  }
}
// Recréer les passages et les identités sans interpréter le texte saisi en HTML.
function identityPanelActive(){
  return !!document.activeElement?.closest?.('#transcript-identities')||pendingTranscriptMode==='identity';
}
function identityKey(value){return String(value||'').normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase().trim();}
function identityLiteral(value){
  return value.split(/([\s\-‐‑–—]+|['’]\s*)/u).map(part=>
    /^[\s\-‐‑–—]+$/u.test(part)?'[\\s\\-‐‑–—]+':/^['’]\s*$/u.test(part)?"['’]\\s*":part.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')).join('');
}
function normalizedIdentityText(value){
  let normalized='',offsets=[],index=0;
  for(const char of value){
    const part=char.normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase();
    normalized+=part;
    for(let i=0;i<part.length;i++)offsets.push([index,index+char.length]);
    // Les accents décomposés appartiennent à la dernière lettre.
    if(!part&&offsets.length)offsets[offsets.length-1][1]=index+char.length;
    index+=char.length;
  }
  return {normalized,offsets};
}
function normalizedIdentityRanges(regex,folded){
  if(!regex)return [];
  regex.lastIndex=0;
  const ranges=[];
  for(const m of folded.normalized.matchAll(regex)){
    const last=m.index+m[0].length-1;
    if(folded.offsets[m.index]&&folded.offsets[last])ranges.push([folded.offsets[m.index][0],folded.offsets[last][1]]);
  }
  return ranges;
}
function identityDictionaryMatcher(area){
  try{
    const names=[...new Set(JSON.parse(area.dataset.identityDictionary||'[]'))].filter(Boolean).sort((a,b)=>b.length-a.length||a.localeCompare(b));
    if(names.length)return new RegExp('(?<![\\p{L}\\p{N}_])(?:'+names.map(identityLiteral).join('|')+')(?![\\p{L}\\p{N}_])','gu');
  }catch(_){}
  return null;
}
function identityExcludedRanges(value,folded){
  const ranges=[...value.matchAll(/\[[^\]\n]*\]/gu)].map(m=>[m.index,m.index+m[0].length]);
  let exclusions=[];
  try{exclusions=JSON.parse(document.getElementById('transcript-editable')?.dataset.identityExclusions||'[]');}catch(_){}
  if(!exclusions.length)return ranges;
  folded=folded||normalizedIdentityText(value);
  for(const term of exclusions){
    try{
      const regex=new RegExp('(?<![\\p{L}\\p{N}_])'+identityLiteral(term)+'(?![\\p{L}\\p{N}_])','gu');
      ranges.push(...normalizedIdentityRanges(regex,folded));
    }catch(_){}
  }
  return ranges;
}
function identityBoldRanges(value,matcher,dictionaryMatcher=null){
  if(!matcher&&!dictionaryMatcher)return [];
  const folded=dictionaryMatcher?normalizedIdentityText(value):null;
  const excluded=identityExcludedRanges(value,folded);
  const hits=[];
  if(matcher){matcher.lastIndex=0;for(const m of value.matchAll(matcher))hits.push([m.index,m.index+m[0].length]);}
  if(dictionaryMatcher)hits.push(...normalizedIdentityRanges(dictionaryMatcher,folded));
  // Prioriser le nom complet et ne jamais oublier les règles des ajouts précédents.
  hits.sort((a,b)=>a[0]-b[0]||b[1]-a[1]);
  const result=[];let end=0;
  for(const hit of hits){
    if(hit[0]<end||excluded.some(([a,b])=>hit[0]<b&&hit[1]>a))continue;
    result.push(hit);end=hit[1];
  }
  return result;
}
function transcriptDisplayParts(text){
  const parts=[];let stamp=null,prefix=0,lines=[];
  function flush(){
    if(!lines.length)return;
    const raw=lines.join('\n');
    parts.push({stamp,prefix,raw,text:raw.slice(prefix),pieces:[]});
    lines=[];
  }
  for(const line of String(text||'').split('\n')){
    const match=line.match(/^\s*\[?(\d{1,3}:\d{2}(?::\d{2})?)\]?(?:[ \t]+.*)?$/);
    if(match){
      flush();
      stamp=match[1].split(':').map(Number).reduce((sum,n)=>sum*60+n,0);
      prefix=line.match(/^\s*\[?\d{1,3}:\d{2}(?::\d{2})?\]?[ \t]*/)[0].length;
    }
    lines.push(line);
  }
  flush();return parts;
}
function assignTranscriptIdentityPieces(parts,matcher,dictionaryMatcher){
  if(!matcher&&!dictionaryMatcher)return;
  let occurrence=0,start=0;
  while(start<parts.length){
    let end=start+1;
    while(end<parts.length){
      const a=parts[end-1].stamp,b=parts[end].stamp;
      if(a!==null&&b!==null&&(b<a||b-a>30))break;
      end++;
    }
    const group=parts.slice(start,end),starts=[];let pos=0;
    for(const part of group){starts.push(pos);pos+=part.text.length+1;}
    const body=group.map(part=>part.text).join(' ');
    let first=0;
    for(const [a,b] of identityBoldRanges(body,matcher,dictionaryMatcher)){
      const name=body.slice(a,b).trim().replace(/\s+/gu,' '),id=String(++occurrence);
      while(first+1<group.length&&starts[first+1]<=a)first++;
      for(let i=first;i<group.length&&starts[i]<b;i++){
        const part=group[i];
        let lo=Math.max(0,a-starts[i]),hi=Math.min(part.text.length,b-starts[i]);
        while(lo<hi&&/\s/u.test(part.text[lo]))lo++;
        while(hi>lo&&/\s/u.test(part.text[hi-1]))hi--;
        if(lo<hi)part.pieces.push({start:lo+part.prefix,end:hi+part.prefix,name,id});
      }
    }
    start=end;
  }
}
function appendTranscriptIdentities(node,value,pieces){
  let pos=0;
  for(const {start,end,name,id} of pieces){
    node.append(document.createTextNode(value.slice(pos,start)));
    const strong=document.createElement('strong');
    strong.className='transcript-identity';strong.textContent=value.slice(start,end);
    strong.dataset.identityName=name;strong.dataset.identityOccurrence=id;node.append(strong);
    pos=end;
  }
  node.append(document.createTextNode(value.slice(pos)));
}
function rebuildEditableTranscript(text,kind='transcript'){
  const area=document.getElementById(kind==='ocr'?'ocr-editable':'transcript-editable');
  if(!area)return;
  const frag=document.createDocumentFragment();
  let matcher=null,dictionaryMatcher=null;
  if(kind==='transcript'){
    const editor=document.getElementById('transcript-editor');
    // La liste complète est nécessaire pour un brouillon ; une transcription
    // enregistrée utilise normalement la liste de personnes calculée par Python.
    if(editor)dictionaryMatcher=identityDictionaryMatcher(area);
  }
  if(kind==='transcript'&&area.dataset.identityPattern){
    try{matcher=new RegExp('(?<![\\p{L}\\p{N}_])(?:'+area.dataset.identityPattern+')(?![\\p{L}\\p{N}_])','giu');}catch(_){}
  }
  const parts=transcriptDisplayParts(text);
  assignTranscriptIdentityPieces(parts,matcher,dictionaryMatcher);
  for(const [i,part] of parts.entries()){
    if(i)frag.append(document.createTextNode('\n'));
    if(part.stamp===null)appendTranscriptIdentities(frag,part.raw,part.pieces);
    else{
      const span=document.createElement('span');
      span.className='transcript-passage';span.dataset.transcriptTime=String(part.stamp);
      appendTranscriptIdentities(span,part.raw,part.pieces);frag.append(span);
    }
  }
  area.replaceChildren(frag);
  delete area.dataset.identityRefresh;
  if(kind==='ocr'){ocrReadingNode=null;syncOcrPosition();}
  else {transcriptReadingNode=null;syncTranscriptPosition();renderIdentityList();}
}
function readEditableTranscript(){
  const area=document.getElementById('transcript-editable');
  const editor=document.getElementById('transcript-editor');
  if(!area||!editor)return;
  // innerText conserve les retours saisis, y compris les blocs/br ajoutés par le navigateur.
  editor.value=area.innerText.replace(/\r\n?/g,'\n');
  refreshPersonalSubtitleSource();
  updateTranscriptControls();updateOcrControls();
}
// Recherche littérale, insensible à la casse ; chaque remplacement est individuel.
let transcriptFindIndex=-1;
function transcriptFindOpen(){
  const panel=document.getElementById('transcript-find-panel');
  return !!panel&&!panel.hidden;
}
function findTranscriptOccurrences(text,query){
  if(!query)return [];
  const literal=query.replace(/[.*+?^${}()|[\]\\]/g,'\\$&');
  return Array.from(text.matchAll(new RegExp(literal,'giu')),m=>({start:m.index,end:m.index+m[0].length}));
}
function transcriptFindData(){
  const editor=document.getElementById('transcript-editor');
  const query=document.getElementById('transcript-find-query')?.value||'';
  const text=editor?.value||'';
  return {editor,query,text,matches:findTranscriptOccurrences(text,query)};
}
function removeTranscriptFindMark(){
  const area=document.getElementById('transcript-editable');
  if(!area)return;
  for(const mark of area.querySelectorAll('mark.transcript-find-hit')){
    const parent=mark.parentNode;
    mark.replaceWith(document.createTextNode(mark.textContent));
    parent?.normalize();
  }
}
function markTranscriptFindMatch(match,text,scroll){
  const area=document.getElementById('transcript-editable');
  const reading=document.getElementById('transcript-reading');
  if(!area||!reading)return;
  removeTranscriptFindMark();
  if(!match)return;
  // La transcription éditable peut contenir des retours créés par le navigateur.
  // Réindexer avant d'utiliser les positions du texte brut, jamais pendant la saisie.
  if(area.textContent!==text)rebuildEditableTranscript(text);
  const walker=document.createTreeWalker(area,NodeFilter.SHOW_TEXT);
  const pieces=[];let offset=0,node;
  while((node=walker.nextNode())){
    const end=offset+node.length;
    const a=Math.max(0,match.start-offset),b=Math.min(node.length,match.end-offset);
    if(a<b)pieces.push({node,a,b});
    offset=end;
    if(offset>=match.end)break;
  }
  let first=null;
  for(const piece of pieces){
    const original=piece.node;
    if(piece.b<original.length)original.splitText(piece.b);
    const target=piece.a?original.splitText(piece.a):original;
    const mark=document.createElement('mark');
    mark.className='transcript-find-hit';
    target.parentNode.insertBefore(mark,target);
    mark.append(target);
    if(!first)first=mark;
  }
  if(first&&scroll){
    const rect=first.getBoundingClientRect(),viewport=reading.getBoundingClientRect();
    reading.scrollTop=Math.max(0,reading.scrollTop+rect.top-viewport.top-reading.clientHeight*.3);
  }
}
function renderTranscriptFind(scroll=true,mark=true){
  if(!transcriptFindOpen())return;
  const {query,text,matches}=transcriptFindData();
  if(transcriptFindIndex>=matches.length)transcriptFindIndex=-1;
  const match=matches[transcriptFindIndex];
  const status=document.getElementById('transcript-find-status');
  if(status)status.textContent=!query?'':!matches.length?'Aucun résultat':match?
    (transcriptFindIndex+1)+' / '+matches.length:matches.length+' occurrence(s)';
  for(const button of document.querySelectorAll('#transcript-find-panel [data-find-action]')){
    const action=button.dataset.findAction;
    if(action==='replace')button.disabled=!match;
    else if(action==='previous'||action==='next'||action==='replace-all')button.disabled=!matches.length;
  }
  if(mark)markTranscriptFindMatch(match,text,scroll);
}
function openTranscriptFind(){
  const panel=document.getElementById('transcript-find-panel');
  if(!panel)return;
  pauseVideoForTranscript();
  panel.hidden=false;
  document.getElementById('transcript-find-toggle')?.setAttribute('aria-expanded','true');
  const {matches}=transcriptFindData();
  if(matches.length&&transcriptFindIndex<0)transcriptFindIndex=0;
  renderTranscriptFind();
  document.getElementById('transcript-find-query')?.focus();
}
function closeTranscriptFind(){
  const panel=document.getElementById('transcript-find-panel');
  if(!panel)return;
  panel.hidden=true;
  document.getElementById('transcript-find-toggle')?.setAttribute('aria-expanded','false');
  removeTranscriptFindMark();
  transcriptFindIndex=-1;
}
function navigateTranscriptFind(direction){
  const {matches}=transcriptFindData();
  if(!matches.length)return;
  pauseVideoForTranscript();
  transcriptFindIndex=transcriptFindIndex<0?(direction>0?0:matches.length-1):
    (transcriptFindIndex+direction+matches.length)%matches.length;
  renderTranscriptFind();
}
function replaceTranscriptFind(){
  const {editor,query,text,matches}=transcriptFindData();
  const match=matches[transcriptFindIndex];
  if(!editor||!match||!query)return;
  pauseVideoForTranscript();
  const replacement=document.getElementById('transcript-find-replacement')?.value||'';
  // La chaîne de remplacement est littérale, y compris les dollars et antislashs.
  editor.value=text.slice(0,match.start)+replacement+text.slice(match.end);
  rebuildEditableTranscript(editor.value);
  refreshPersonalSubtitleSource();
  updateTranscriptControls();updateOcrControls();
  // Continuer après le texte inséré, sans remplacer cette occurrence une deuxième fois.
  transcriptFindIndex=findTranscriptOccurrences(editor.value,query).findIndex(m=>m.start>=match.start+replacement.length);
  renderTranscriptFind();
}
function replaceAllTranscriptFind(){
  const {editor,text,matches}=transcriptFindData();
  if(!editor||!matches.length)return;
  pauseVideoForTranscript();
  const replacement=document.getElementById('transcript-find-replacement')?.value||'';
  // Travailler sur les occurrences d'origine : ne pas rechercher dans le texte inséré.
  const chunks=[];let pos=0;
  for(const match of matches){
    chunks.push(text.slice(pos,match.start),replacement);
    pos=match.end;
  }
  chunks.push(text.slice(pos));
  editor.value=chunks.join('');
  rebuildEditableTranscript(editor.value);
  refreshPersonalSubtitleSource();
  updateTranscriptControls();updateOcrControls();
  transcriptFindIndex=-1;
  renderTranscriptFind(false);
  const status=document.getElementById('transcript-find-status');
  if(status)status.textContent=matches.length+' remplacement'+(matches.length===1?'':'s')+' effectué'+(matches.length===1?'':'s')+'. '+status.textContent;
}
function snapshotTranscriptFind(){
  if(!transcriptFindOpen())return null;
  return {query:document.getElementById('transcript-find-query')?.value||'',
    replacement:document.getElementById('transcript-find-replacement')?.value||'',
    index:transcriptFindIndex,focus:document.activeElement?.id};
}
function restoreTranscriptFind(state){
  if(!state)return;
  const panel=document.getElementById('transcript-find-panel');
  if(!panel)return;
  panel.hidden=false;
  document.getElementById('transcript-find-toggle')?.setAttribute('aria-expanded','true');
  document.getElementById('transcript-find-query').value=state.query;
  document.getElementById('transcript-find-replacement').value=state.replacement;
  transcriptFindIndex=state.index;
  renderTranscriptFind(false);
  if(['transcript-find-query','transcript-find-replacement'].includes(state.focus))document.getElementById(state.focus)?.focus();
}
document.addEventListener('click',event=>{
  if(event.target.closest('#transcript-find-toggle')){
    if(transcriptFindOpen())closeTranscriptFind();else openTranscriptFind();
    return;
  }
  const action=event.target.closest('#transcript-find-panel [data-find-action]')?.dataset.findAction;
  if(action==='close')closeTranscriptFind();
  if(action==='next')navigateTranscriptFind(1);
  if(action==='previous')navigateTranscriptFind(-1);
  if(action==='replace')replaceTranscriptFind();
  if(action==='replace-all')replaceAllTranscriptFind();
});
document.addEventListener('input',event=>{
  if(event.target.id==='transcript-find-query'){
    pauseVideoForTranscript();
    transcriptFindIndex=transcriptFindData().matches.length?0:-1;
    renderTranscriptFind();
  }
});
document.addEventListener('keydown',event=>{
  if(!event.target.closest?.('#transcript-find-panel'))return;
  if(event.key==='Escape'){event.preventDefault();closeTranscriptFind();document.getElementById('transcript-find-toggle')?.focus();}
  if(event.key==='Enter'&&event.target.id==='transcript-find-query'){
    event.preventDefault();navigateTranscriptFind(event.shiftKey?-1:1);
  }
  if(event.key==='Enter'&&event.target.id==='transcript-find-replacement'){
    event.preventDefault();replaceTranscriptFind();
  }
});
document.addEventListener('click',event=>{
  const button=event.target.closest?.('#caption-import');
  if(!button || button.dataset.video!==displayedId || pendingTranscriptNonce)return;
  const trigger=window.parent.document.querySelector('.st-key-caption_import_trigger button');
  if(trigger && !trigger.disabled)trigger.click();
  else updateTranscriptControls("Import indisponible pendant l’analyse.");
});
function sendTranscript(mode){
  const editor=document.getElementById('transcript-editor');
  const status=document.getElementById('transcript-status');
  if(!editor||!status||!displayedId||displayedId!==analyzedId||pendingTranscriptNonce)return;
  if(mode!=='save'&&mode!=='punctuate')return;
  if(mode==='save'&&!transcriptDirty())return;
  if(!editor.value.trim()){updateTranscriptControls('La transcription ne peut pas être vide.');return;}
  try{
    const input=window.parent.document.querySelector('.st-key-transcript_signal input');
    if(!input||input.disabled){updateTranscriptControls('Une tâche est en cours. Réessayez après sa fin.');return;}
    const nonce=String(Date.now());
    const setter=Object.getOwnPropertyDescriptor(window.parent.HTMLInputElement.prototype,'value').set;
    const text=editor.value;
    pendingTranscriptNonce=nonce;pendingTranscriptMode=mode;pendingTranscriptText=text;
    input.focus();setter.call(input,JSON.stringify({id:displayedId,text,nonce,mode}));
    input.dispatchEvent(new window.parent.Event('input',{bubbles:true}));
    input.blur();
    updateTranscriptControls();
  }catch(_){
    pendingTranscriptNonce='';pendingTranscriptMode='';pendingTranscriptText='';
    updateTranscriptControls('Action indisponible. Réessayez.');
  }
}
document.addEventListener('input',event=>{
  if(event.target.id!=='transcript-editable')return;
  pauseVideoForTranscript();
  readEditableTranscript();
  if(transcriptFindOpen()){
    transcriptFindIndex=-1;renderTranscriptFind(false,false);
  }
});
function copyIdentitySelection(){
  const area=document.getElementById('transcript-editable'),field=document.getElementById('identity-name'),sel=window.getSelection();
  if(!area||!field||!sel||sel.isCollapsed||!area.contains(sel.anchorNode)||!area.contains(sel.focusNode))return;
  const value=sel.toString().trim();
  if(value&&value.length<=85&&!/[\n\r]/.test(value))field.value=value;
}
document.addEventListener('pointerup',event=>{if(event.target.closest?.('#transcript-editable'))copyIdentitySelection();});
document.addEventListener('keyup',event=>{if(event.target.id==='transcript-editable')copyIdentitySelection();});
// Ctrl+A (Cmd+A sur Mac) est limité au texte de la transcription.
document.addEventListener('keydown',event=>{
  if(!(event.ctrlKey||event.metaKey)||event.altKey||event.key.toLowerCase()!=='a')return;
  const area=['transcript-editable','ocr-editable'].map(id=>document.getElementById(id))
    .find(el=>el?.isContentEditable&&(el.contains(event.target)||el.contains(document.activeElement)));
  if(!area)return;
  event.preventDefault();
  event.stopPropagation();
  const range=document.createRange();
  range.selectNodeContents(area);
  const selection=window.getSelection();
  if(selection){selection.removeAllRanges();selection.addRange(range);}
});
document.addEventListener('focusout',event=>{
  if(event.target.id!=='transcript-editable')return;
  // Ne pas sauvegarder au blur. Réindexer les horodatages modifiés si nécessaire.
  if(transcriptDirty()||event.target.dataset.identityRefresh==='1'){
    const reading=document.getElementById('transcript-reading'),top=reading?.scrollTop||0;
    rebuildEditableTranscript(document.getElementById('transcript-editor').value);
    if(reading)reading.scrollTop=top;
  }
  if(transcriptFindOpen())renderTranscriptFind(false);
});
document.addEventListener('click',event=>{
  const action=event.target.closest('button[data-transcript-action]');
  if(!action||action.disabled)return;
  const editor=document.getElementById('transcript-editor');
  if(!editor)return;
  const mode=action.dataset.transcriptAction;
  if(mode==='punctuate')punctuateEditor();
  else if(mode==='save')sendTranscript(mode);

});
let pendingOcrNonce='', pendingOcrMode='', pendingOcrText='';
function ocrDirty(){
  const editor=document.getElementById('ocr-editor');
  return !!editor&&editor.value!==editor.defaultValue;
}
function updateOcrControls(message=''){
  const status=document.getElementById('ocr-status'),dirty=ocrDirty(),pending=!!pendingOcrNonce;
  const save=document.querySelector('[data-ocr-action="save"]');
  if(save)save.disabled=pending||!!pendingTranscriptNonce||!dirty;
  if(status){
    if(message)status.textContent=message;
    else if(pending)status.textContent='Sauvegarde et actualisation des personnes…';
    else if(dirty)status.textContent='Modifications non sauvegardées.';
    else status.textContent='';
  }
}
function sendOcr(mode){
  const editor=document.getElementById('ocr-editor');
  if(!editor||!displayedId||displayedId!==analyzedId||pendingOcrNonce||pendingTranscriptNonce)return;
  if(mode!=='save'||!ocrDirty())return;
  try{
    const input=window.parent.document.querySelector('.st-key-transcript_signal input');
    if(!input||input.disabled){updateOcrControls('Une tâche est en cours. Réessayez après sa fin.');return;}
    const nonce=String(Date.now()),setter=Object.getOwnPropertyDescriptor(window.parent.HTMLInputElement.prototype,'value').set;
    const text=mode==='save'?editor.value:editor.defaultValue;
    pendingOcrNonce=nonce;pendingOcrMode=mode;pendingOcrText=text;
    input.focus();setter.call(input,JSON.stringify({id:displayedId,text,nonce,mode:'ocr_'+mode}));
    input.dispatchEvent(new window.parent.Event('input',{bubbles:true}));input.blur();
    updateOcrControls();updateTranscriptControls();
  }catch(_){
    pendingOcrNonce='';pendingOcrMode='';pendingOcrText='';
    updateOcrControls('Sauvegarde indisponible. Réessayez.');
  }
}
document.addEventListener('input',event=>{
  if(event.target.id!=='ocr-editable')return;
  pauseVideoForTranscript();
  const editor=document.getElementById('ocr-editor');
  if(editor)editor.value=event.target.innerText.replace(/\r\n?/g,'\n');
  updateOcrControls();updateTranscriptControls();
});
document.addEventListener('focusout',event=>{
  if(event.target.id!=='ocr-editable'||!ocrDirty())return;
  const reading=document.getElementById('ocr-reading'),top=reading?.scrollTop||0;
  rebuildEditableTranscript(document.getElementById('ocr-editor').value,'ocr');
  if(reading)reading.scrollTop=top;
});
document.addEventListener('click',event=>{
  const action=event.target.closest('button[data-ocr-action]');
  if(!action||action.disabled)return;
  const mode=action.dataset.ocrAction;
  if(mode==='save')sendOcr(mode);
});
function warnUnsavedTranscript(event){
  // Une correction du dictionnaire n'est pas un brouillon de transcription.
  // Le serveur finit l'écriture même si le composant est rafraîchi.
  const textPending=!!pendingTranscriptNonce&&pendingTranscriptMode!=='identity';
  if(transcriptDirty()||textPending||ocrDirty()||pendingOcrNonce){event.preventDefault();event.returnValue='';}
}
// Ne pas bloquer le remplacement interne de l'iframe lors d'un rerender.
try{
  if(window.parent!==window)window.parent.addEventListener('beforeunload',warnUnsavedTranscript);
  else window.addEventListener('beforeunload',warnUnsavedTranscript);
}catch(_){window.addEventListener('beforeunload',warnUnsavedTranscript);}
// Prévisualisation immédiate au collage, même avant que Streamlit ne
// transmette la nouvelle valeur du champ (qui arrive normalement au blur).
// Aucun accès réseau Python : seul le lecteur intégré est chargé.
let analyzedId=document.body.dataset.analyzed;
let displayedId=document.body.dataset.video;
const seenBox=document.getElementById('mark-seen');
function syncSeenBox(){
  seenBox.disabled=!displayedId||displayedId!==analyzedId;
  seenBox.checked=!seenBox.disabled&&manualSeen(displayedId);
}
seenBox.addEventListener('change',()=>{
  if(!displayedId||displayedId!==analyzedId)return;
  try{
    window.parent.localStorage.setItem('eclaireur.done.v1.'+displayedId,seenBox.checked?'1':'0');
    watchPaint(document.getElementById('watch-time'),displayedId,watchRead(displayedId));
  }catch(_){
    syncSeenBox();
    document.getElementById('now').textContent='Enregistrement indisponible';
  }
});
syncSeenBox();
watchReset();
if(displayedId&&getSavedPlayback(displayedId)>0){
  player.src=resumeEmbed(displayedId);

}
refreshPersonalSubtitleSource();
syncPeoplePosition(true);
if(displayedId&&displayedId===analyzedId&&(wasTranscriptOpen(displayedId)||wasOcrOpen(displayedId))){
  selectTab(document.getElementById(wasOcrOpen(displayedId)?'tab-ocr':'tab-transcript'),false);
}
function parseVideoId(value){
  const text=String(value||'').trim().replace(/\\&/g,'&');
  if(/^[A-Za-z0-9_-]{11}$/.test(text))return text;
  try{
    const url=new URL(text.includes('://')?text:'https://'+text);
    if(!['http:','https:'].includes(url.protocol))return '';
    const hosts=['youtube.com','www.youtube.com','m.youtube.com','music.youtube.com','youtu.be','www.youtu.be','youtube-nocookie.com','www.youtube-nocookie.com'];
    if(!hosts.includes(url.hostname))return '';
    const parts=url.pathname.replace(/^\/+|\/+$/g,'').split('/');
    const id=['youtu.be','www.youtu.be'].includes(url.hostname)?parts[0]:
      parts[0]==='watch'?url.searchParams.get('v'):
      ['shorts','embed','live','v'].includes(parts[0])?parts[1]:'';
    return typeof id==='string'&&/^[A-Za-z0-9_-]{11}$/.test(id)?id:'';
  }catch(_){return '';}
}
function setPreview(id){
  const waiting=!id||id!==analyzedId;
  document.body.classList.toggle('is-preview',waiting);
  document.body.classList.toggle('no-video',!id);
  tabs.forEach(tab=>tab.disabled=waiting);
  document.getElementById('preview-status').textContent=id?'Vidéo prête à être analysée.':'';
  document.getElementById('open-video').href=id?'https://www.youtube.com/watch?v='+id:'#';
  if(displayedId!==id){
    if(transcriptFindOpen())closeTranscriptFind();
    rememberPlayback();
    playbackSampleId='';
    displayedId=id;
    watchReset();
    playbackRequestedStart=getSavedPlayback(id);
    currentVideoTime=null;lastTimeUpdate=0;pausedAtSample=false;sampledPlayerState=null;
    playbackUnavailable(false);
    player.src=resumeEmbed(id);
    document.getElementById('now').textContent='';
    fitVideo();
  }
  syncSeenBox();
  refreshPersonalSubtitleSource();
  syncTranscriptPosition();
  syncOcrPosition();
  syncPeoplePosition();
  try{
    // Évite d'afficher le titre d'une ancienne vidéo
    // pendant le court intervalle avant la synchronisation du champ.
    const title=window.parent.document.querySelector('.st-key-analysis_title');
    if(title)title.style.visibility=waiting?'hidden':'';
  }catch(_){}
}
try{
  const owner=window.parent.document;
  const selector='input[aria-label="Lien YouTube"], .st-key-video_url input';
  const handleInput=event=>{
    if(event.target instanceof window.parent.HTMLInputElement&&event.target.matches(selector)){
      const id=parseVideoId(event.target.value);
      if(id!==analyzedId&&(transcriptDirty()||pendingTranscriptNonce||ocrDirty()||pendingOcrNonce)){
        const original='https://www.youtube.com/watch?v='+analyzedId;
        if(event.target.value!==original){
          const setter=Object.getOwnPropertyDescriptor(window.parent.HTMLInputElement.prototype,'value').set;
          setter.call(event.target,original);
          event.target.dispatchEvent(new window.parent.Event('input',{bubbles:true}));
        }
        if(ocrDirty()||pendingOcrNonce){selectTab(document.getElementById('tab-ocr'));updateOcrControls('Sauvegardez vos modifications avant de changer de vidéo.');}
        else {selectTab(document.getElementById('tab-transcript'));updateTranscriptControls('Sauvegardez vos modifications avant de changer de vidéo.');}
        return;
      }
      setPreview(id);
    }
  };
  const protectDraft=event=>{
    const button=event.target.closest('button');
    if(!button||! /^(Analyser|Accueil|Explorer|Bibliothèque(?: ·.*)?)$/.test(button.textContent.trim()))return;
    if(!transcriptDirty()&&!pendingTranscriptNonce&&!ocrDirty()&&!pendingOcrNonce)return;
    event.preventDefault();event.stopImmediatePropagation();
    if(ocrDirty()||pendingOcrNonce){selectTab(document.getElementById('tab-ocr'));updateOcrControls('Sauvegardez vos modifications avant de continuer.');}
    else {selectTab(document.getElementById('tab-transcript'));updateTranscriptControls('Sauvegardez vos modifications avant de continuer.');}
  };
  owner.addEventListener('click',protectDraft,true);
  owner.addEventListener('input',handleInput,true);
  owner.addEventListener('change',handleInput,true);
  const handlePaste=event=>{
    const input=event.target;
    if(input instanceof window.parent.HTMLInputElement&&input.matches(selector)){
      setTimeout(()=>{if(parseVideoId(input.value))input.blur();},0);
    }
  };
  owner.addEventListener('paste',handlePaste,true);
  const input=owner.querySelector(selector);
  if(input)setPreview(parseVideoId(input.value));
  window.addEventListener('pagehide',()=>{
    window.parent.removeEventListener('beforeunload',warnUnsavedTranscript);
    owner.removeEventListener('click',protectDraft,true);
    owner.removeEventListener('input',handleInput,true);
    owner.removeEventListener('change',handleInput,true);
    owner.removeEventListener('paste',handlePaste,true);
    const title=owner.querySelector('.st-key-analysis_title');
    if(title)title.style.visibility='';
  },{once:true});
}catch(_){
  tabs.forEach(tab=>tab.disabled=!analyzedId);
}

// Le lecteur reste dans CE document et n'est jamais remplacé. Seuls les
// textes, compteurs et panneaux de résultats sont synchronisés.
// Le texte visible est la source, y compris les saisies non enregistrées.
function punctuateVisibleText(text){
  const masked=text.replace(/\[\d{1,3}:\d\d(?::\d\d)?\]|^\d{1,3}:\d\d(?::\d\d)?(?=\s)/gm,t=>' '.repeat(t.length));
  const matches=Array.from(masked.matchAll(/\S+/gu));
  const words=matches.map(m=>m[0]);
  const clean=w=>w.replace(/^[«"“*(]+|[»"”)*.,;:!?…]+$/gu,'');
  const keys=words.map(w=>clean(w).toLowerCase().replace(/’/g,"'"));
  const stops=new Set(),commas=new Set();
  const spelling=new Map(Object.entries({coeur:'cœur',coeurs:'cœurs',soeur:'sœur',soeurs:'sœurs',oeuvre:'œuvre',oeuvres:'œuvres',oeil:'œil',voeu:'vœu'}));
  const decimal={I:1,V:5,X:10,L:50,C:100,D:500,M:1000};
  for(let i=0;i<words.length;i++){
    const k=keys[i],prev=keys[i-1]||'',next=keys[i+1]||'',token=clean(words[i]);
    const roman=token.match(/^([IVXLCDM]+)(er|re|e|ème|ᵉ)?$/);
    if(roman&&/^M{0,3}(CM|CD|D?C{0,3})(XC|XL|L?X{0,3})(IX|IV|V?I{0,3})$/.test(roman[1])){
      const v=[...roman[1]].map(c=>decimal[c]),num=v.reduce((s,n,j)=>s+(n<v[j+1]?-n:n),0);
      const century=/^si[èe]cles?$/.test(next);
      if(century||/^(chapitre|volume|tome|acte|partie|livre|article)$/.test(prev)||
          num<40&&(roman[1].length>1||/^(louis|henri|françois|charles|philippe|napoléon|jean|paul|élisabeth|catherine|richard|pierre|george|jacques|guillaume)$/.test(prev))){
        const suffix=(roman[2]||(century?(num===1?'er':'e'):'')).replace(/ème|ᵉ/,'e');
        words[i]=words[i].replace(token,String(num)+suffix);
      }
    }
    if(spelling.has(k))words[i]=words[i].replace(token,spelling.get(k));
    if(k==='royal'&&/^(favorite|famille|cour|maison|résidence)$/.test(prev))words[i]=words[i].replace(token,'royale');
    if(k==='eu'&&/^(a|ont|avait|avaient)$/.test(prev)&&/^qu'(il|elle)s?$/.test(keys[i-2])&&keys[i-3]==='celles'&&next!=='à')
      words[i]=words[i].replace(token,'eues');
    if(k==='plus'&&prev==='ressemble'&&keys[i-2]==='lui'&&keys[i-3]==='qui'&&keys.slice(Math.max(0,i-18),i).some(w=>/^(celle|celles|celui|ceux)$/.test(w))&&next!=='que'){
      words[i]='le '+words[i];
      if(/^(le|la|les)$/.test(next))stops.add(i);
    }
    if(k==='de'&&next==='toutes'&&keys[i+2]==='celles'&&keys[i-2]==='la'){
      const j=keys.slice(i+3,i+12).indexOf('qui');
      if(j>0){commas.add(i-1);commas.add(i+2+j);}
    }
    if(k==='sur'&&next==='le'&&keys[i+2]==='plan'&&keys.slice(Math.max(0,i-12),i).join(' ').includes('sur le plan'))commas.add(i-1);
    if(next==='donc'&&keys[i+2]&&/^(prouesse|une|un|la|le)$/.test(keys[i+2]))commas.add(i);
    if(/^(un|une|deux|trois|quatre|cinq|six|sept|huit|neuf|dix|[0-9]+)$/.test(next)&&keys[i+2]==='seulement'&&k.endsWith('s'))stops.add(i);
    if(next==='nous'&&keys[i+2]==='allons'&&/^(voir|découvrir|retrouver)$/.test(keys[i+3])&&i>1&&!/^(que|et|où|si|car|quand|dont|alors|comme)$/.test(k))stops.add(i);
    if(k==='voir'&&keys.slice(Math.max(0,i-4),i).join(' ')==='comme vous pouvez le')commas.add(i);
    if(k==='sa'&&next==='première'&&/^\p{Lu}/u.test(clean(words[i-1]||'')))commas.add(i-1);
  }
  let start=0,out=[],pos=0;
  for(let i=0;i<words.length;i++){
    const k=keys[i],next=keys[i+1]||'',second=keys[i+2]||'',n=i-start+1;
    let w=words[i];
    if(/^\[.+\]$/.test(w)){start=i+1;continue;}
    if(i===start)w=w.replace(/^([«“"*(]*)(\p{L})/u,(_,a,b)=>a+b.toUpperCase());
    if(/[.!?…][»”")*]*$/.test(w)&&!/^([A-Z]|M|Mme|Dr|Pr)\.$/.test(w))start=i+1;
    else if(/[\p{L}\p{N}»”)]\**$/u.test(w)&&!/^https?:/.test(w)){
      const closed=!/^(et|ou|de|du|des|pour|que|qui|dont|quand|si|car|avec|sans|dans|sur|par|comme|à|mais|le|la|les|est|sont|alors|donc|parce|où|lorsque|puisque)$/.test(k);
      const restart=/^(il|elle|ils|elles|nous|vous|on|je|cela|ça|c'est)$/.test(next);
      const repeated=n>=3&&next===keys[start]&&second===keys[start+1];
      const stop=stops.has(i)||i===words.length-1||/^\[/.test(words[i+1]||'')||
        (closed&&!commas.has(i)&&((restart&&(n>=5||repeated))||
        (n>=4&&next==='le'&&keys[i+3]==='et'&&keys[i+4]==='elle')||
        (n>=8&&next==='et'&&second==='elle'&&keys.slice(i-5,i).join(' ').includes('sur le plan'))||
        (n>=7&&/^(ensuite|cependant|puis|enfin)$/.test(next))));
      if(stop){
        w+=i===words.length-1&&!closed||i===words.length-1&&/^(son|sa|ses|leur|leurs)$/.test(k)?'…':
          /^(pourquoi|comment|est-ce|qu'est-ce|avez-vous|où)$/.test(keys[start])?' ?':'.';
        start=i+1;
      }else if(commas.has(i)||n>=3&&/^(mais|car)$/.test(next)||n===1&&/^(oui|non|ensuite|cependant|enfin)$/.test(k))w+=',';
    }
    words[i]=w;
  }
  matches.forEach((m,i)=>{out.push(text.slice(pos,m.index),words[i]);pos=m.index+m[0].length;});
  return out.join('')+text.slice(pos);
}
function punctuateEditor(){
  const area=document.getElementById('transcript-editable'),editor=document.getElementById('transcript-editor');
  if(!area||!editor||pendingTranscriptNonce)return;
  const before=(area.querySelector('br,div,p')?area.innerText:area.textContent).replace(/\r\n?/g,'\n');
  if(!before.trim())return;
  const prepared=document.getElementById('punctuation-base');
  const source=editor.defaultValue.split('\n'),base=prepared?.value.split('\n');
  const current=before.split('\n');
  // Réutiliser les accords calculés en Python uniquement sur les lignes intactes.
  const input=current.map((line,i)=>base?.length===current.length&&line===source[i]?base[i]:line).join('\n');
  const after=punctuateVisibleText(input);
  const stamps=t=>JSON.stringify(t.match(/\[\d{1,3}:\d\d(?::\d\d)?\]/g)||[]);
  if(current.length!==after.split('\n').length||stamps(before)!==stamps(after)){
    updateTranscriptControls('Horodatages différents. Texte conservé.');return;
  }
  const reading=document.getElementById('transcript-reading'),top=reading?.scrollTop||0;
  const passageList=Array.from(area.querySelectorAll('[data-transcript-time]'));
  const edge=reading?.getBoundingClientRect().top||0;
  const idx=passageList.findIndex(el=>el.getBoundingClientRect().bottom>edge);
  const anchor=passageList[idx]?.getBoundingClientRect().top;
  editor.value=after;
  rebuildEditableTranscript(after);
  if(area.textContent!==after)area.textContent=after;
  refreshPersonalSubtitleSource();
  if(transcriptFindOpen())renderTranscriptFind(false);
  if(reading){
    const target=area.querySelectorAll('[data-transcript-time]')[idx];
    reading.scrollTop=target?reading.scrollTop+target.getBoundingClientRect().top-anchor:top;
  }
  sendTranscript('punctuate');
}
document.addEventListener('click',event=>{
  const link=event.target.closest?.('#transcript a.download-txt');
  const editor=document.getElementById('transcript-editor');
  if(!link||!editor)return;
  const url=URL.createObjectURL(new Blob([editor.value],{type:'text/plain;charset=utf-8'}));
  link.href=url;
  setTimeout(()=>URL.revokeObjectURL(url),60000);
},true);
document.addEventListener('click',event=>{
  const form=document.getElementById('video-meta');
  if(!form)return;
  if(event.target.closest('.edit-meta')){
    form.hidden=false;
    form.elements.namedItem(event.target.closest('#historical-period')?'period':'reference').focus();
  }else if(event.target.closest('.close-meta')){
    form.reset();form.hidden=true;form.querySelector('[role=status]').textContent='';
  }
});
document.addEventListener('submit',event=>{
  const form=event.target;
  if(form.id!=='video-meta')return;
  event.preventDefault();
  const note=form.querySelector('[role=status]');
  const fields=Object.fromEntries(new FormData(form));
  for(const key of ['reference','upload']){
    const value=fields[key].trim();
    if(!value)continue;
    const m=value.match(/^(?:(\d{1,2})[.\/-](\d{1,2})[.\/-])?(\d{4})$/);
    const iso=value.match(/^(\d{4})-(\d\d)-(\d\d)$/);
    const y=Number(m?.[3]||iso?.[1]),mo=Number(m?.[2]||iso?.[2]||1),d=Number(m?.[1]||iso?.[3]||1);
    const date=new Date(y,mo-1,d);
    if(!(m||iso)||y<1900||date>new Date()||date.getFullYear()!==y||date.getMonth()!==mo-1||date.getDate()!==d){
      note.textContent='Date invalide. Exemple : 2023 ou 25/01/2023.';form.elements.namedItem(key).focus();return;
    }
  }
  if(fields.period.trim().startsWith('=')){note.textContent='Période invalide.';return;}
  try{
    const input=window.parent.document.querySelector('.st-key-metadata_signal input');
    if(!input||input.disabled||displayedId!==analyzedId){note.textContent='Attendez la fin de l’analyse.';return;}
    const nonce=String(Date.now());
    form.dataset.pending=nonce;
    form.dataset.sent=JSON.stringify(fields);
    const setter=Object.getOwnPropertyDescriptor(window.parent.HTMLInputElement.prototype,'value').set;
    input.focus();setter.call(input,JSON.stringify({...fields,id:analyzedId,nonce}));
    input.dispatchEvent(new window.parent.Event('input',{bubbles:true}));input.blur();
    note.textContent='Enregistrement en cours…';
  }catch(_){note.textContent='Enregistrement indisponible. Réessayez.';}
});
let appliedRevision='';
window.eclaireurIdentityUpdate=function(payload,nonce){
  if(pendingTranscriptMode!=='identity'||pendingTranscriptNonce!==nonce)return true;
  return window.eclaireurUpdate(payload);
};
window.eclaireurTextUpdate=function(payload,nonce,mode){
  const pending=mode.startsWith('ocr_')?pendingOcrNonce:pendingTranscriptNonce;
  if(pending!==nonce)return true;
  return window.eclaireurUpdate(payload);
};
window.eclaireurUpdate=function(payload){
  if(!payload||typeof payload.html!=='string')return false;
  if(payload.revision===appliedRevision)return true;
  const incoming=new DOMParser().parseFromString(payload.html,'text/html');
  const incomingId=incoming.body.dataset.video||'';
  const analyzed=incoming.body.dataset.analyzed||'';
  let live=incomingId;
  try{
    const input=window.parent.document.querySelector('input[aria-label="Lien YouTube"], .st-key-video_url input');
    if(input)live=parseVideoId(input.value);
  }catch(_){}
  if(live!==incomingId){
    setPreview(live);
    return false;
  }
  const oldEditor=document.getElementById('transcript-editor');
  const nextEditor=incoming.getElementById('transcript-editor');
  const sameVideo=analyzedId===analyzed&&!!analyzed;
  const oldOcr=document.getElementById('ocr-editor'),nextOcr=incoming.getElementById('ocr-editor');
  const ocrAcknowledged=!!pendingOcrNonce&&nextOcr?.dataset.editNonce===pendingOcrNonce;
  const ocrSaveError=ocrAcknowledged&&nextOcr?.dataset.saveError;
  const newerOcrDraft=ocrAcknowledged&&oldOcr&&(oldOcr.value!==pendingOcrText||!!ocrSaveError);
  const ocrFocused=document.activeElement?.id==='ocr-editable';
  const keepOcr=sameVideo&&oldOcr&&nextOcr&&((!ocrAcknowledged&&(ocrDirty()||!!pendingOcrNonce||ocrFocused))||(ocrAcknowledged&&newerOcrDraft));
  const ocrReading=document.getElementById('ocr-reading'),ocrReadingTop=sameVideo&&ocrReading?ocrReading.scrollTop:0;
  const acknowledged=!!pendingTranscriptNonce&&nextEditor?.dataset.editNonce===pendingTranscriptNonce;
  const identityAck=acknowledged&&pendingTranscriptMode==='identity';
  const identityError=identityAck&&nextEditor?.dataset.identityError;
  const textSaveError=acknowledged&&!identityAck&&nextEditor?.dataset.saveError;
  const newerDraft=acknowledged&&oldEditor&&(oldEditor.value!==pendingTranscriptText||!!textSaveError);
  const identityListTop=sameVideo?document.getElementById('identity-list')?.scrollTop||0:0;
  const identityFilter=sameVideo?document.getElementById('identity-filter')?.value||'':'';
  const identityField=sameVideo?document.getElementById('identity-name')?.value||'':'';
  const identityType=sameVideo?document.getElementById('identity-kind')?.value||'identite':'identite';
  const focused=document.activeElement?.id==='transcript-editable';
  // Garder le vrai nœud éditable pendant une mise à jour asynchrone :
  // pas de remplacement du caret, ni de perte des modifications en mémoire.
  const keepDraft=sameVideo&&oldEditor&&nextEditor&&
    ((!acknowledged&&(transcriptDirty()||!!pendingTranscriptNonce||focused))||(acknowledged&&newerDraft));
  const reading=document.getElementById('transcript-reading');
  const readingTop=sameVideo&&reading?reading.scrollTop:0;
  const findState=sameVideo?snapshotTranscriptFind():null;
  const editingMeta=document.getElementById('video-meta');
  const keepMeta=sameVideo&&editingMeta&&!editingMeta.hidden&&
    (!editingMeta.dataset.pending||editingMeta.dataset.pending!==incoming.getElementById('video-meta')?.dataset.saved||
     editingMeta.dataset.sent!==JSON.stringify(Object.fromEntries(new FormData(editingMeta))));
  if(keepMeta&&editingMeta.dataset.pending===incoming.getElementById('video-meta')?.dataset.saved){
    editingMeta.querySelector('[role=status]').textContent='Modifications plus récentes à enregistrer.';
  }
  const selectors=['.player .analysis-content','#historical-period','#wiki-subject','#people',
                   '#recent','#older','#related','#keywords','#transcript','#ocr','#description','.bottom .footer'];
  selectors.forEach(sel=>{
    if(sel==='.player .analysis-content'&&keepMeta)return;
    if(sel==='#transcript'&&keepDraft||sel==='#ocr'&&keepOcr)return;
    const from=incoming.querySelector(sel),to=document.querySelector(sel);
    if(from&&to)to.innerHTML=from.innerHTML;
  });
  if(!keepDraft){transcriptFindIndex=-1;restoreTranscriptFind(findState);}
  applyPeopleSort();
  tabs.forEach(tab=>{
    const from=incoming.getElementById(tab.id);
    if(from)tab.innerHTML=from.innerHTML;
  });
  if(keepDraft){
    const area=document.getElementById('transcript-editable'),nextArea=incoming.getElementById('transcript-editable');
    const incomingPattern=nextArea?.dataset.identityPattern||'',incomingDictionary=nextArea?.dataset.identityDictionary||'[]';
    // Toujours recharger le dictionnaire COMPLET. Si une réponse intermédiaire
    // arrive avant l'accusé de réception, conserver l'aperçu de l'opération en cours.
    if(area&&nextArea&&(!pendingTranscriptNonce||pendingTranscriptMode!=='identity'||identityAck)&&(area.dataset.identityPattern!==incomingPattern||area.dataset.identityDictionary!==incomingDictionary||area.dataset.identityExclusions!==nextArea.dataset.identityExclusions||identityAck)){
      area.dataset.identityPattern=incomingPattern;
      area.dataset.identityDictionary=incomingDictionary;
      area.dataset.identityExclusions=nextArea.dataset.identityExclusions||'[]';
      if(focused)area.dataset.identityRefresh='1';
      else {rebuildEditableTranscript(oldEditor.value);if(transcriptFindOpen())renderTranscriptFind(false);}
    }
  }
  if(keepDraft&&acknowledged){
    if(!incoming.querySelector('[data-transcript-action="punctuate"]'))
      document.querySelector('[data-transcript-action="punctuate"]')?.remove();
    const draft=oldEditor.value;
    oldEditor.defaultValue=nextEditor.value;oldEditor.value=draft;
    oldEditor.dataset.editNonce=nextEditor.dataset.editNonce;
    const from=incoming.querySelector('#transcript .download-txt'),to=document.querySelector('#transcript .download-txt');
    if(from&&to)to.href=from.href;
  }else if(sameVideo&&!keepDraft){
    const currentReading=document.getElementById('transcript-reading');
    if(currentReading)currentReading.scrollTop=readingTop;
  }
  if(keepOcr&&ocrAcknowledged){
    const draft=oldOcr.value;
    oldOcr.defaultValue=nextOcr.value;oldOcr.value=draft;
    oldOcr.dataset.editNonce=nextOcr.dataset.editNonce;
    const from=incoming.querySelector('#ocr .download-txt'),to=document.querySelector('#ocr .download-txt');
    if(from&&to)to.href=from.href;
  }else if(sameVideo&&!keepOcr){
    const reading=document.getElementById('ocr-reading');if(reading)reading.scrollTop=ocrReadingTop;
  }
  if(ocrAcknowledged||!sameVideo){pendingOcrNonce='';pendingOcrMode='';pendingOcrText='';}
  if(acknowledged||!sameVideo){
    pendingTranscriptNonce='';pendingTranscriptMode='';pendingTranscriptText='';
  }
  if(keepDraft||acknowledged)updateTranscriptControls(textSaveError||(identityAck?(identityError|| (newerDraft?'Dictionnaire actualisé · Texte non sauvegardé.':'Dictionnaire et personnes actualisés.')):acknowledged&&!newerDraft?(nextEditor?.dataset.peopleStale==='1'?'Texte enregistré · Personnes à actualiser.':'Personnes actualisées.') :''));
  analyzedId=analyzed;
  document.body.dataset.analyzed=analyzedId;
  // setPreview ne touche à src que si l'identifiant de la vidéo change.
  setPreview(live);
  if(analyzed&&!sameVideo){
    selectTab(document.getElementById(wasOcrOpen(analyzed)?'tab-ocr':wasTranscriptOpen(analyzed)?'tab-transcript':'tab-people'),false);
  }else {syncTranscriptPosition(!identityAck);syncOcrPosition(true);syncPeoplePosition(true);}
  if(!acknowledged&&!keepDraft)updateTranscriptControls();
  if(sameVideo){
    const field=document.getElementById('identity-name'),type=document.getElementById('identity-kind'),filter=document.getElementById('identity-filter');
    if(field)field.value=identityAck&&!identityError?'':identityField;
    if(type)type.value=identityType;
    if(filter)filter.value=identityFilter;
  }
  renderIdentityList();
  const list=document.getElementById('identity-list');if(list)list.scrollTop=identityListTop;
  if(identityAck){
    const pane=document.getElementById('transcript-reading');if(pane)pane.scrollTop=readingTop;
    updateIdentityControls(identityError||('« '+pendingIdentityName+' » : enregistré dans Excel. GitHub en arrière-plan.'));
    pendingIdentityName='';pendingIdentityKind='';pendingIdentityBefore=null;
  }else if(!sameVideo){pendingIdentityName='';pendingIdentityKind='';pendingIdentityBefore=null;}
  updateOcrControls(ocrSaveError||(ocrAcknowledged&&!newerOcrDraft?'Transcription OCR sauvegardée · Personnes actualisées.':''));
  appliedRevision=payload.revision;
  fitDashboard();fitVideo();
  return true;
};
function installDynamicEditing(){
  if(window.eclaireurDynamicVersion==='dynamic-20270102-1')return;
  window.eclaireurDynamicVersion='dynamic-20270102-1';
  let timer=0, requested=false, blocked=false, autoSending=false;
  const editorNode=()=>document.getElementById('transcript-editor');
  const stale=()=>editorNode()?.dataset.peopleStale==='1'||transcriptDirty();
  function peopleNotice(message=''){
    const panel=document.getElementById('people');if(!panel)return;
    let note=document.getElementById('people-refresh-note');
    if(!note){note=document.createElement('div');note.id='people-refresh-note';note.className='identity-note';panel.prepend(note);}
    note.textContent=message||(stale()?'Personnes à actualiser · Les résultats précédents restent disponibles.':'');
    note.hidden=!note.textContent;
  }
  function queueSave(delay=1200){
    clearTimeout(timer);
    if(blocked||!transcriptDirty()||!editorNode()?.value.trim())return;
    timer=setTimeout(()=>{
      if(blocked||!transcriptDirty())return;
      if(pendingTranscriptNonce||pendingOcrNonce){queueSave(750);return;}
      let input;try{input=window.parent.document.querySelector('.st-key-transcript_signal input');}catch(_){}
      if(!input||input.disabled){queueSave(750);return;}
      autoSending=true;
      try{sendTranscript('save');}finally{autoSending=false;}
    },delay);
  }
  function maybeRefresh(){
    if(!requested)return;
    if(blocked){peopleNotice('Sauvegardez le texte avant de recalculer les personnes.');return;}
    if(transcriptDirty()){queueSave(0);return;}
    if(pendingTranscriptNonce||pendingOcrNonce){setTimeout(maybeRefresh,750);return;}
    if(!stale()){requested=false;peopleNotice();return;}
    let input;try{input=window.parent.document.querySelector('.st-key-transcript_signal input');}catch(_){}
    if(!input||input.disabled){setTimeout(maybeRefresh,750);return;}
    requested=false;sendTranscript('regenerate');
  }
  function changed(){
    blocked=false;
    const editor=editorNode();if(editor&&transcriptDirty()){editor.dataset.peopleStale='1';peopleNotice();queueSave();}
  }
  const oldRead=readEditableTranscript;
  readEditableTranscript=function(){oldRead();changed();};
  const oldReplace=replaceTranscriptFind,oldAll=replaceAllTranscriptFind;
  replaceTranscriptFind=function(){oldReplace();changed();};
  replaceAllTranscriptFind=function(){oldAll();changed();};
  const oldTab=selectTab;
  selectTab=function(tab,remember=true){
    oldTab(tab,remember);
    if(remember&&tab?.id==='tab-people'&&displayedId===analyzedId&&stale()){
      requested=true;peopleNotice('Actualisation demandée… Les résultats actuels restent affichés.');maybeRefresh();
    }
  };
  const oldControls=updateTranscriptControls;
  updateTranscriptControls=function(message=''){
    oldControls(message);
    const status=document.getElementById('transcript-status');
    if(status&&!message&&pendingTranscriptNonce&&pendingTranscriptMode!=='identity'){
      status.textContent=pendingTranscriptMode==='regenerate'?'Actualisation des personnes…':'Enregistrement du texte dans Excel…';
    }else if(status&&!message&&!pendingTranscriptNonce&&transcriptDirty()&&!blocked){
      status.textContent='Sauvegarde automatique en attente…';
    }
    if(pendingTranscriptMode==='regenerate')peopleNotice('Actualisation des personnes… Les résultats précédents restent affichés.');
  };
  function selectionBackup(area){
    if(document.activeElement!==area)return null;
    const selection=window.getSelection();
    if(!selection?.rangeCount||!area.contains(selection.anchorNode)||!area.contains(selection.focusNode))return null;
    const offset=(node,pos)=>{const r=document.createRange();r.selectNodeContents(area);r.setEnd(node,pos);return r.toString().length;};
    return [offset(selection.anchorNode,selection.anchorOffset),offset(selection.focusNode,selection.focusOffset)];
  }
  function restoreSelection(area,snapshot){
    if(!snapshot||!area?.isConnected)return;
    area.focus({preventScroll:true});
    const point=offset=>{
      const walker=document.createTreeWalker(area,NodeFilter.SHOW_TEXT);let node,last=null;
      while((node=walker.nextNode())){last=node;if(offset<=node.length)return [node,offset];offset-=node.length;}
      return last?[last,last.length]:[area,0];
    };
    const [a,ap]=point(snapshot[0]),[b,bp]=point(snapshot[1]);window.getSelection()?.setBaseAndExtent(a,ap,b,bp);
  }
  // Même signal Streamlit que le bouton Sauvegarder. Saisie et sélection sont conservées.
  sendTranscript=function(mode){
    const editor=editorNode(),status=document.getElementById('transcript-status');
    if(!editor||!status||!displayedId||displayedId!==analyzedId||pendingTranscriptNonce||pendingOcrNonce)return;
    if(!['save','punctuate','regenerate'].includes(mode))return;
    if(mode==='save'&&!transcriptDirty())return;
    if(mode==='regenerate'&&transcriptDirty()){requested=true;queueSave(0);return;}
    if(!editor.value.trim()){updateTranscriptControls('La transcription ne peut pas être vide.');return;}
    if(!autoSending)blocked=false;
    try{
      const input=window.parent.document.querySelector('.st-key-transcript_signal input');
      if(!input||input.disabled){if(mode==='regenerate'){requested=true;setTimeout(maybeRefresh,750);}else queueSave(750);return;}
      const area=document.getElementById('transcript-editable'),snapshot=selectionBackup(area);
      const pane=document.getElementById('transcript-reading'),top=pane?.scrollTop||0;
      const nonce=String(Date.now()),setter=Object.getOwnPropertyDescriptor(window.parent.HTMLInputElement.prototype,'value').set;
      const text=mode==='regenerate'?editor.defaultValue:editor.value;
      pendingTranscriptNonce=nonce;pendingTranscriptMode=mode;pendingTranscriptText=text;
      if(mode==='save'||mode==='punctuate')editor.dataset.peopleStale='1';
      input.focus();setter.call(input,JSON.stringify({id:displayedId,text,nonce,mode}));
      input.dispatchEvent(new window.parent.Event('input',{bubbles:true}));input.blur();
      restoreSelection(area,snapshot);if(pane)pane.scrollTop=top;
      updateTranscriptControls();
    }catch(_){
      pendingTranscriptNonce='';pendingTranscriptMode='';pendingTranscriptText='';blocked=true;
      updateTranscriptControls('Sauvegarde indisponible. Le brouillon est conservé.');
    }
  };
  const oldUpdate=window.eclaireurUpdate;
  window.eclaireurUpdate=function(payload){
    const previousId=analyzedId,previousNonce=pendingTranscriptNonce,previousMode=pendingTranscriptMode;
    let incoming;
    try{incoming=new DOMParser().parseFromString(payload.html,'text/html').getElementById('transcript-editor');}catch(_){}
    const ack=!!previousNonce&&incoming?.dataset.editNonce===previousNonce;
    const result=oldUpdate(payload);
    if(!result)return result;
    if(previousId!==analyzedId){clearTimeout(timer);requested=false;blocked=false;}
    const current=editorNode();
    if(current&&incoming?.dataset.peopleStale!==undefined)current.dataset.peopleStale=incoming.dataset.peopleStale;
    if(ack&&previousMode!=='identity'){
      const error=incoming.dataset.saveError||'';
      if(error){blocked=true;updateTranscriptControls(error);peopleNotice();}
      else{
        blocked=false;
        if(previousMode==='regenerate'){peopleNotice();updateTranscriptControls('Personnes actualisées et enregistrées.');}
        else {if(current)current.dataset.peopleStale='1';updateTranscriptControls(transcriptDirty()?'Sauvegarde automatique en attente…':'Texte enregistré dans Excel. Personnes à actualiser dans leur onglet.');}
        if(transcriptDirty())queueSave();
      }
    }
    peopleNotice(pendingTranscriptMode==='regenerate'?'Actualisation des personnes… Les résultats précédents restent affichés.':'');
    if(requested)maybeRefresh();
    return result;
  };
  // Un ancien iframe peut contenir un brouillon et les anciennes fonctions
  // de mise en gras. On recompose ses identités sans modifier le texte source.
  const current=editorNode(),area=document.getElementById('transcript-editable');
  if(current&&area){
    const pane=document.getElementById('transcript-reading'),top=pane?.scrollTop||0;
    if(document.activeElement===area)area.dataset.identityRefresh='1';
    else{rebuildEditableTranscript(current.value);if(transcriptFindOpen())renderTranscriptFind(false);if(pane)pane.scrollTop=top;}
  }
  peopleNotice();
  // Un brouillon antérieur à la mise à jour reste visible. Il est sauvegardé
  // uniquement via le même processus local que toute modification.
  if(transcriptDirty())queueSave();
}
installDynamicEditing();

</script></body></html>"""
    values = {"WATCH": safe(watch_url(vid)) if vid else "#", "EMBED": safe(iframe_src), "STATUS": status,
              "VIDEO_ID": safe(vid), "ANALYZED_ID": safe(vid) if not preview else "", "HISTORICAL_PERIOD":period_html,"WIKI_SUBJECT":wiki_button,
              "PREVIEW_CLASS": ("is-preview" + ("" if vid else " no-video")) if preview else "",
              "PREVIEW_STATUS": "Vidéo prête à être analysée." if vid else "",
              "PEOPLE_COUNT": str(len(entries)), "PEOPLE": people_html,
              "RECENT_COUNT": str(len(record.get("recent", []))), "OLDER_COUNT": str(len(record.get("older", []))),
              "SEGMENTS": str(segments), "RECENT": recent, "OLDER": older, "RELATED": related_html,
              "RELATED_COUNT": str(len(related)), "KEYWORD_COUNT":str(len(keyword_rows)), "KEYWORDS":keywords_html,
              "OCR_COUNT": str(sum(1 for line in ocr_text.splitlines() if line.strip())), "OCR": ocr_html, "TRANSCRIPT": transcript_html, "DESCRIPTION": description}
    values["WATCH_JS"]=WATCH_JS
    # Remplacement en une passe : le texte externe ne peut pas devenir un marqueur.
    return re.sub(r"__([A-Z_]+)__", lambda m: values[m.group(1)], template)


def pending_record_for(vid):
    pending=st.session_state.get("excel_pending")
    return pending if isinstance(pending,dict) and pending.get("id")==vid else None


def writes_blocked():
    """Une seule fiche non confirmée à la fois, sans bloquer la consultation."""
    state=st.session_state
    return bool(state.get("excel_pending") or state.get("excel_read_error") or state.get("analysis_job") or state.get("identity_job"))


def set_current(record: dict, restore=False):
    st.session_state.current = pending_record_for(record.get("id")) or record
    st.session_state.restored_snapshot = bool(restore)
    st.session_state.video_seek = None
    st.session_state.video_seek_name = ""
    st.session_state.video_scroll_pending = False
    st.session_state.revision += 1
    st.session_state.page = "Explorer"


def split_names(value: str) -> list[str]:
    return list(dict.fromkeys(name.strip() for name in re.split(r"[,;\n]+", value) if name.strip()))[:50]


def excel_save_error(exc):
    if isinstance(exc,PermissionError):
        detail="Accès refusé au fichier ou au dossier. Vérifiez les permissions et, si nécessaire, fermez Excel."
    else:
        detail=" ".join(str(exc).split())[:300] or "Aucun détail fourni."
    # Identifier la véritable erreur dans le journal Streamlit et dans l'interface.
    print(f"Éclaireur : sauvegarde Excel échouée ({type(exc).__name__}) : {detail}",file=sys.stderr,flush=True)
    return f"Sauvegarde Excel non confirmée ({type(exc).__name__}) : {detail}"


def autosave_analysis(record,status,incremental=None):
    """Persiste le résultat complet dans le worker, même si la page change."""
    error=""
    saved=False
    try:
        if incremental is None:save_record(record)
        else:save_edited_record(record,status,kind=incremental)
        saved=True
    except Exception as exc:
        error=excel_save_error(exc)
    with status["lock"]:
        status["saved"]=saved
        status["save_error"]=error


def retry_pending_record(pending,status):
    """Réessayer l'écriture seule : ne pas relancer l'analyse ni remplacer une version plus récente."""
    record=copy.deepcopy(pending)
    try:
        with LIBRARY_EXPORT_LOCK:
            stored=next((x for x in load_library() if x["id"]==record["id"]),None)
            if stored is not None and stored.get("saved_at","")!=record.get("saved_at",""):
                raise ValueError("Cette fiche a été modifiée dans Excel depuis l'analyse. La copie en attente est conservée pour éviter un écrasement.")
            autosave_analysis(record,status)
    except Exception as exc:
        with status["lock"]:status.update(saved=False,save_error=excel_save_error(exc))
    return record


def start_pending_retry():
    state=st.session_state
    pending=state.get("excel_pending")
    if not pending or state.get("excel_read_error") or state.get("analysis_job") or state.get("identity_job"):return
    status={"lock":threading.Lock(),"text":"Nouvelle tentative d'enregistrement Excel…"}
    future=analysis_pool().submit(retry_pending_record,copy.deepcopy(pending),status)
    state["analysis_job"]={"id":pending["id"],"status":status,"future":future,"kind":"excel_retry"}


def open_pending_record():
    pending=st.session_state.get("excel_pending")
    if pending:
        set_current(pending,restore=True)
        st.session_state["video_url"]=watch_url(pending["id"])


def render_pending_save():
    state=st.session_state
    pending=state.get("excel_pending")
    if not pending:return
    retrying=(state.get("analysis_job") or {}).get("kind")=="excel_retry"
    title=pending.get("title") or pending["id"]
    st.warning(f"Fiche en attente d'enregistrement : {title}. Les onglets et la bibliothèque restent consultables. Les nouvelles écritures sont temporairement suspendues pour protéger cette fiche.")
    detail=state.get("excel_pending_error") or state.get("library_save_notice")
    if detail:st.caption(detail)
    a,b,c=st.columns([1,1,1.3])
    with a:st.button("Enregistrement en cours…" if retrying else "Réessayer la sauvegarde",key="retry_excel_pending",on_click=start_pending_retry,disabled=retrying or bool(state.get("excel_read_error") or state.get("analysis_job") or state.get("identity_job")),use_container_width=True)
    with b:st.button("Ouvrir la fiche en attente",key="open_excel_pending",on_click=open_pending_record,use_container_width=True)
    with c:
        st.download_button("Télécharger une copie de secours",data=json.dumps(pending,ensure_ascii=False,indent=2),file_name=f"eclaireur_fiche_{pending['id']}.json",mime="application/json",key="download_excel_pending",use_container_width=True)


@st.cache_resource(show_spinner=False)
def analysis_pool():
    return ThreadPoolExecutor(max_workers=2,thread_name_prefix="eclaireur")

def analysis_worker(vid,existing,status):
    refresh_dictionary()
    def stage(label):
        with status["lock"]:
            status.update(text=label,progress_detail="",progress_done=None,progress_total=None)
    if existing is None or existing.get("discovery_pending_analysis"):
        stage("Métadonnées et transcription YouTube…")
        record,notes=metadata(vid)
        if existing:
            fresh=record
            record=copy.deepcopy(existing)
            record.pop("discovery_pending_analysis",None)
            for key,value in fresh.items():
                if value and (not record.get(key) or (key=="title" and fresh.get("source"))):
                    record[key]=value
        record["metadata_note"]=" ".join(notes)
        if not (record.get("transcript") or record.get("transcript_manual")):
            enrich_transcript(record)
    else:
        # La dernière transcription enregistrée reste la source de vérité.
        # Réappliquer les règles locales aux deux transcriptions, sans
        # télécharger de texte ni refaire les vérifications en ligne.
        record=copy.deepcopy(existing)
        if not any((record.get(k) or "").strip() for k in ("transcript","transcript_manual","transcript_original")):
            stage("Lecture de la transcription YouTube et vérification des horaires…")
            enrich_transcript(record)
            if record.get("transcript"):
                record["transcript_original"]=clean_transcript_text(record["transcript"])
                record["transcript"]=punctuate_transcript(record["transcript_original"],record.get("language",""))
                ensure_keywords(record)
        stage("Actualisation des personnes mentionnées…")
        for field in ("people_signature","verified_person_details","verified_people","verification_signature","verification_note"):
            record.pop(field,None)
        if record.get("manual_people") is not None:
            record["archived_manual_people"]=record.pop("manual_people")
        ensure_people(record)
        record["ocr_people"]=recover_screen_people(record)
        enrich_person_dates(record,status)
        stage("Actualisation des publications récentes…")
        try:
            search_both(record,int(record.get("search_rows",8)),recent_only=True)
        except (ValueError,RuntimeError) as exc:
            record["search_error"]=str(exc)
        stage("Actualisation des autres vidéos…")
        previous=copy.deepcopy(record)
        ensure_related(record,display_people(record),force=True)
        if record.get("related_note")=="Recherche YouTube indisponible.":
            for field in ("related","related_dates_version","related_queries","related_signature"):
                if field in previous:record[field]=previous[field]
                else:record.pop(field,None)
        record["analysis_finished_at"]=datetime.now().astimezone().isoformat(timespec="seconds")
        stage("Enregistrement dans la bibliothèque…")
        record["people_analysis_stale"]=False
        autosave_analysis(record,status)
        return record
    # Repart toujours du texte YouTube, jamais de corrections successives.
    record["transcript_original"]=clean_transcript_text(record.get("transcript_original") or record.get("transcript",""))
    manual_text=record.get("transcript_manual")
    manual= isinstance(manual_text,str) and bool(manual_text.strip())
    record["transcript"]=manual_text if manual else punctuate_transcript(record["transcript_original"],record.get("language",""))
    user_log=[]
    if not manual:
        # Correction précise signalée par l'utilisateur, jamais du mot « clone » seul.
        record["transcript"],user_log=apply_wiki_corrections(record["transcript"],[
            {"before":"clone nikola ledoux","after":"Claude Nicolas Ledoux",
             "url":"https://www.youtube.com/watch?v=J5ws1hWyFpI&t=5909s","engine":"Correction utilisateur"}])
    stage("Personnes et mots-clés de la transcription…")
    raw=ensure_people(record)
    ensure_keywords(record)
    if not manual:
        stage("Vérification de la transcription dans Wikipédia…")
        # Les corrections Google ne doivent pas contaminer le cache Wikipédia.
        record["transcript_corrections"]=list(record.get("wiki_only_log",[]))
        if not record.get("wiki_only_log"):record.pop("wiki_correction_signature",None)
        correct_transcript_wikipedia(record,raw)
        record["wiki_only_log"]=list(record.get("transcript_corrections",[]))
        record["transcript_corrections"]=user_log+record["wiki_only_log"]
    raw=ensure_people(record)
    ensure_keywords(record)
    if record.get("manual_people") is not None:
        record["archived_manual_people"]=record.pop("manual_people")
    if record.get("manual_keywords") is not None:
        record["archived_manual_keywords"]=record.pop("manual_keywords")
    # L'étape Google est désactivée. Les personnes proviennent du texte
    # corrigé par Wikipédia ; une ancienne vérification ne doit pas les masquer.
    for field in ("verified_person_details","verified_people","verification_signature","verification_note"):
        record.pop(field,None)
    entries=raw
    enrich_person_dates(record,status)
    stage("Publications scientifiques…")
    refresh_publications(record)
    stage("Vidéos associées…")
    ensure_related(record,entries)
    # Fin effective des recherches, horodatée selon l'heure locale du PC.
    record["analysis_finished_at"]=datetime.now().astimezone().isoformat(timespec="seconds")
    stage("Enregistrement dans la bibliothèque…")
    record["people_analysis_stale"]=False
    autosave_analysis(record,status)
    return record

def discard_original_transcript(record):
    """Une transcription corrigée manuellement remplace intégralement l'ancienne."""
    if record.get("transcript_manual") is None:return False
    changed=False
    for field in ("transcript_original","wiki_only_log","wiki_correction_signature","transcript_corrected_cache"):
        if field in record:
            record.pop(field)
            changed=True
    if record.get("transcript_corrections"):
        record["transcript_corrections"]=[]
        changed=True
    return changed


def corrected_dictionary_rows(rows,kind,name):
    name=" ".join(name.strip().split())
    key=normalized(name)
    if kind not in {"prenom","identite","exclusion"} or not 1<=len(name)<=85 or not any(c.isalpha() for c in name) or re.search(r"[\[\]{}<>;=\r\n]",name) or name[0] in "+-@":
        raise ValueError("Saisissez un prénom, une identité ou un texte à exclure valide.")
    rows=list(rows)
    config=parse_dictionary_rows(rows)
    if kind=="exclusion":
        if key not in config[8]:rows.append(("Exclusion",name,"","","",""))
    else:
        # Réajouter une expression annule son exclusion explicite.
        rows=[row for row in rows if not(normalized(row[0])=="exclusion" and normalized(row[1])==key)]
        config=parse_dictionary_rows(rows)
        if kind=="prenom":
            index=next((i for i,row in enumerate(rows) if normalized(row[0])=="prenom" and normalized(row[1])==key),None)
            if index is None:rows.append(("Prénom",name,"","Oui","",""))
            else:rows[index]=(*rows[index][:3],"Oui",*rows[index][4:])
        else:
            canonical=config[5].get(key)
            if canonical:
                for i,row in enumerate(rows):
                    if normalized(row[0])=="identite" and normalized(row[1])==normalized(canonical):
                        rows[i]=(*row[:4],"Oui",row[5])
            else:rows.append(("Identité",name,"","","Oui",""))
    parse_dictionary_rows(rows)
    return tuple(rows)


def patch_dictionary_xml(raw,rows):
    """Ne toucher qu'aux cellules A:F ; en-têtes, commentaires, validations et H conservés."""
    from xml.dom import minidom,Node
    doc=minidom.parseString(raw)
    root=doc.documentElement
    ns=root.namespaceURI
    prefix=root.prefix
    def element(tag):
        return doc.createElementNS(ns,(prefix+":" if prefix else "")+tag)
    def children(node,tag):
        return [c for c in node.childNodes if c.nodeType==Node.ELEMENT_NODE and c.localName==tag]
    sheet=children(root,"sheetData")[0]
    by_row={int(row.getAttribute("r")):row for row in children(sheet,"row")}
    styles={}
    for index,row in sorted(by_row.items()):
        if index<=1:continue
        for cell in children(row,"c"):
            col=re.sub(r"\d+$","",cell.getAttribute("r"))
            if col in {"A","B","C","D","E","F"} and cell.hasAttribute("s"):styles.setdefault(col,cell.getAttribute("s"))
    for index,values in enumerate(rows,2):
        row=by_row.get(index)
        if row is None:
            row=element("row");row.setAttribute("r",str(index));by_row[index]=row
            sheet.appendChild(row)
        old={re.sub(r"\d+$","",c.getAttribute("r")):c for c in children(row,"c")}
        if row.hasAttribute("spans"):row.removeAttribute("spans")
        for col,value in zip("ABCDEF",values):
            cell=old.get(col)
            if cell is None:
                cell=element("c");cell.setAttribute("r",col+str(index))
                if col in styles:cell.setAttribute("s",styles[col])
                row.appendChild(cell)
            # Une chaîne explicite, jamais une formule Excel.
            cell.setAttribute("t","inlineStr")
            for child in list(cell.childNodes):cell.removeChild(child)
            if value:
                inline=element("is");text=element("t")
                text.setAttributeNS("http://www.w3.org/XML/1998/namespace","xml:space","preserve")
                text.appendChild(doc.createTextNode(str(value)));inline.appendChild(text);cell.appendChild(inline)
    last=len(rows)+1
    for index,row in list(by_row.items()):
        if index>last:
            for cell in children(row,"c"):
                if re.sub(r"\d+$","",cell.getAttribute("r")) in {"A","B","C","D","E","F"}:row.removeChild(cell)
            if not children(row,"c"):
                sheet.removeChild(row);del by_row[index]
                continue
        # OOXML exige l'ordre numérique des colonnes et des lignes.
        def col_number(cell):
            value=0
            for char in re.sub(r"\d+$","",cell.getAttribute("r")):value=value*26+ord(char)-64
            return value
        for cell in sorted(children(row,"c"),key=col_number):row.appendChild(cell)
    for index,row in sorted(by_row.items()):sheet.appendChild(row)
    max_row=max(by_row,default=1)
    dims=children(root,"dimension")
    if dims:
        end_col=re.sub(r"\d+$","",dims[0].getAttribute("ref").split(":")[-1]) or "H"
        dims[0].setAttribute("ref","A1:"+end_col+str(max_row))
    filters=children(root,"autoFilter")
    if filters:filters[0].setAttribute("ref",f"A1:F{max(last,1)}")
    return doc.toxml(encoding="UTF-8")


def persist_dictionary_only(path,rows,expected_stamp):
    """Copie ZIP atomique : une seule feuille est modifiée, aucune vidéo recalculée."""
    from zipfile import ZipFile
    path=Path(path)
    fd,tmp=tempfile.mkstemp(prefix=".eclaireur_dictionary_",suffix=".xlsx",dir=str(path.parent))
    os.close(fd)
    try:
        with ZipFile(path,"r") as source,ZipFile(tmp,"w",allowZip64=True) as target:
            member=excel_sheet_member(source,DICTIONARY_SHEET)
            target.comment=source.comment
            original={info.filename:(info.CRC,info.file_size) for info in source.infolist()}
            if len(original)!=len(source.infolist()):raise ValueError("Classeur comportant des entrées ZIP dupliquées.")
            for info in source.infolist():
                new_info=copy.copy(info)
                if info.filename==member:
                    target.writestr(new_info,patch_dictionary_xml(source.read(info),rows))
                else:
                    # Copie par blocs (mémoire bornée) ; compression rapide si disponible.
                    if hasattr(new_info,"compress_level"):new_info.compress_level=1
                    elif hasattr(new_info,"_compresslevel"):new_info._compresslevel=1
                    with source.open(info) as inp,target.open(new_info,"w",force_zip64=info.file_size>=2**31) as out:
                        shutil.copyfileobj(inp,out,1024*1024)
        with ZipFile(tmp,"r") as check:
            other={info.filename:(info.CRC,info.file_size) for info in check.infolist()}
            if set(other)!=set(original) or any(other[k]!=v for k,v in original.items() if k!=member):
                raise ValueError("Une autre feuille a changé ; sauvegarde annulée.")
        if read_dictionary_rows(tmp)!=tuple(rows):
            raise ValueError("Contrôle du dictionnaire après sauvegarde en échec.")
        if workbook_file_stamp(path)!=expected_stamp:
            raise ValueError("Le classeur a changé. Réessayez.")
        os.replace(tmp,path)
    finally:
        Path(tmp).unlink(missing_ok=True)


def identity_edit_worker(vid,existing,status,nonce,kind,name):
    """Persister le dictionnaire rapidement, sans NER, sans export complet, sans réseau."""
    record=copy.deepcopy(existing)
    record["transcript_edit_nonce"]=nonce
    record["transcript_edit_action"]="identity"
    record.pop("transcript_identity_error",None)
    try:
        with LIBRARY_EXPORT_LOCK:
            stamp=workbook_file_stamp(LIBRARY_XLSX)
            original=read_dictionary_rows(LIBRARY_XLSX)
            professions=read_professions(LIBRARY_XLSX)
            rows=corrected_dictionary_rows(original,kind,name)
            with status["lock"]:status["text"]="Enregistrement local du dictionnaire…"
            if rows!=original:persist_dictionary_only(LIBRARY_XLSX,rows,stamp)
            apply_dictionary_rows(rows,professions)
        # Information confirmée seulement après la relecture et le remplacement atomique.
        with status["lock"]:status["saved"]=True
    except Exception as exc:
        record["transcript_identity_error"]="Correction non enregistrée : "+("fermez Excel puis réessayez." if isinstance(exc,PermissionError) else str(exc)[:160])
        return record
    if rows!=original:
        try:schedule_excel_backup()
        except Exception as exc:GH_STATE["error"]=f"Excel enregistré, GitHub non lancé ({type(exc).__name__})."
    return record


def transcript_edit_worker(vid,existing,status,text,nonce,mode="regenerate"):
    refresh_dictionary()
    record=copy.deepcopy(existing)
    previous=record.get("transcript","")
    # Régénérer n'autorise jamais l'enregistrement d'une nouvelle transcription.
    if mode=="punctuate":
        if not can_punctuate(record):
            raise ValueError("Ponctuation déjà effectuée ou vidéo non concernée.")
        record["punctuation_done"]=True
    edited=clean_transcript_text(text) if mode in ("save","punctuate") else previous
    if not edited.strip():raise ValueError("La transcription ne peut pas être vide.")
    if edited!=previous:
        record["transcript_manual"]=edited
        record["transcript"]=edited
        record["transcript_edited_at"]=datetime.now().astimezone().isoformat(timespec="seconds")
        # Ne conserve pas de journal de corrections qui ne décrit plus le texte.
        for key in ("wiki_only_log","wiki_correction_signature","transcript_corrected_cache"):
            record.pop(key,None)
        record["transcript_corrections"]=[]
    if record.get("transcript_manual") is not None:
        discard_original_transcript(record)
    record.pop("transcript_identity_error",None)
    record.pop("transcript_save_error",None)
    record["transcript_edit_nonce"]=nonce
    record["transcript_edit_action"]=mode
    if mode in ("save","punctuate"):
        record["people_analysis_stale"]=True
        with status["lock"]:status["text"]="Sauvegarde du texte dans Excel…"
        autosave_analysis(record,status,incremental="transcript_only")
        return record
    # Actualisation demandée en ouvrant l'onglet Personnes mentionnées.
    if people_need_refresh(record):
        for field in ("manual_people_exact","people_signature","verified_person_details","verified_people","verification_signature","verification_note"):
            record.pop(field,None)
        if record.get("manual_people") is not None:
            record["archived_manual_people"]=record.pop("manual_people")
        with status["lock"]:status["text"]="Actualisation des personnes mentionnées…"
        ensure_people(record)
        record["ocr_people"]=recover_screen_people(record)
        ensure_keywords(record)
    record["people_analysis_stale"]=False
    with status["lock"]:status["text"]="Enregistrement des personnes dans Excel…"
    autosave_analysis(record,status,incremental="people")
    return record


def ocr_edit_worker(vid,existing,status,text,nonce,mode="ocr_save"):
    refresh_dictionary()
    record=copy.deepcopy(existing)
    if mode=="ocr_save":
        record["ocr_transcript"]=normalize_manual_ocr(text)
        record["ocr_text_manually_edited"]=True
        record["ocr_people"]=[]
        record["ocr_state"]="manual"
        record.pop("ocr_note",None)
    # Le clic Sauvegarder recalcule immédiatement les personnes à partir des
    # deux transcriptions enregistrées, sans lancer les recherches externes.
    if record.get("manual_people") is not None:
        record["archived_manual_people"]=record.pop("manual_people")
    for field in ("manual_people_exact","people_signature","verified_person_details","verified_people","verification_signature","verification_note"):
        record.pop(field,None)
    with status["lock"]:status["text"]="Actualisation des personnes mentionnées…"
    ensure_people(record)
    record["people_analysis_stale"]=False
    record["ocr_people"]=recover_screen_people(record)
    with status["lock"]:status["text"]="Enregistrement de la transcription OCR et des personnes…"
    record.pop("ocr_save_error",None)
    record["ocr_edit_nonce"]=nonce
    record["ocr_edit_action"]="save" if mode=="ocr_save" else "regenerate"
    autosave_analysis(record,status,incremental="ocr")
    return record


def submit_identity_edit():
    try:
        payload=json.loads(st.session_state.get("identity_signal",""))
        st.session_state["identity_signal"]=""
        existing=st.session_state.get("current")
        vid=video_id(st.session_state.get("video_url",""))
        nonce=payload.get("nonce");kind=payload.get("kind");name=payload.get("name")
        if payload.get("id")!=vid or not existing or existing.get("id")!=vid or not isinstance(nonce,str) or not nonce.isdigit():
            raise ValueError("Vidéo non analysée ou demande invalide.")
        if writes_blocked():
            raise ValueError("Une tâche est déjà en cours. Réessayez.")
        if kind not in {"prenom","identite","exclusion"} or not isinstance(name,str) or not 1<=len(name)<=85:
            raise ValueError("Nom invalide.")
        status={"lock":threading.Lock(),"text":"Enregistrement local du dictionnaire…"}
        future=analysis_pool().submit(identity_edit_worker,vid,existing,status,nonce,kind,name)
        st.session_state["identity_job"]={"id":vid,"status":status,"future":future}
        st.session_state.pop("identity_bridge",None)
        st.session_state.pop("text_edit_bridge",None)
    except (ValueError,TypeError,AttributeError,UnicodeError) as exc:
        # Accuser réception même en cas de refus pour ne pas laisser le panneau bloqué.
        if isinstance(locals().get("nonce"),str) and isinstance(locals().get("existing"),dict):
            record=copy.deepcopy(existing)
            record["transcript_edit_nonce"]=nonce
            record["transcript_edit_action"]="identity"
            record["transcript_identity_error"]=str(exc)
            st.session_state.current=record
            st.session_state["identity_bridge"]={"html":result_bridge_html(record,display_people(record),preview=False,identity_nonce=record["transcript_edit_nonce"]),"until":time.monotonic()+6}


def finish_text_edit_job(job):
    """Publier un résultat ciblé ; sur erreur garder le fichier et le brouillon."""
    st.session_state.pop("analysis_job",None)
    mode=job["mode"];nonce=job["nonce"]
    current=st.session_state.get("current")
    if not current or current.get("id")!=job["id"]:return
    try:
        record=job["future"].result()
        if not job["status"].get("saved"):
            raise RuntimeError(job["status"].get("save_error") or "Écriture Excel non confirmée.")
    except Exception as exc:
        record=copy.deepcopy(current)
        error="Sauvegarde non confirmée : "+str(exc)[:180]+" · Brouillon conservé, réessayez."
        if mode.startswith("ocr_"):
            record["ocr_edit_nonce"]=nonce
            record["ocr_save_error"]=error
        else:
            record["transcript_edit_nonce"]=nonce
            record["transcript_edit_action"]=mode
            record["transcript_save_error"]=error
    else:
        st.session_state["library_save_notice"]=""
        st.session_state.restored_snapshot=True
    refresh_dictionary()
    st.session_state.current=record
    st.session_state.revision+=1
    st.session_state["text_edit_bridge"]={"html":result_bridge_html(record,display_people(record),preview=False,text_nonce=nonce,text_mode=mode),"until":time.monotonic()+10}


@st.fragment(run_every=0.75)
def identity_signal_panel():
    # Le widget et son accusé de réception résident dans un fragment indépendant.
    # L'iframe contenant le lecteur, la transcription et le texte reste disponible.
    text_job=st.session_state.get("analysis_job")
    if text_job and text_job.get("kind")=="transcript_edit" and text_job["future"].done():
        finish_text_edit_job(text_job)
        text_job=None
    busy=writes_blocked()
    st.text_input("Correction du dictionnaire",key="identity_signal",
                  on_change=submit_identity_edit,label_visibility="collapsed",disabled=busy)
    st.text_input("Signal de transcription",key="transcript_signal",
                  on_change=submit_transcript_edit,label_visibility="collapsed",disabled=busy)
    if text_job and text_job.get("kind")=="transcript_edit":
        with text_job["status"]["lock"]:label=text_job["status"]["text"]
        st.caption("⏳ "+label+" · Les onglets restent consultables.")
    job=st.session_state.get("identity_job")
    if job is not None and job["future"].done():
        st.session_state.pop("identity_job",None)
        record=job["future"].result()
        current=st.session_state.get("current")
        if current and current.get("id")==record["id"]:
            refresh_dictionary()
            st.session_state.current=record
            st.session_state.revision+=1
            st.session_state["identity_bridge"]={"html":result_bridge_html(record,display_people(record),preview=False,identity_nonce=record["transcript_edit_nonce"]),"until":time.monotonic()+6}
        # Le widget vient d'être rendu désactivé : le prochain tick le réactive.
    response=st.session_state.get("identity_bridge")
    if response and time.monotonic()>response["until"]:
        st.session_state.pop("identity_bridge",None)
        response=None
    current=st.session_state.get("current") or {}
    if response and not job and current.get("transcript_edit_action")=="identity" and current.get("id")==video_id(st.session_state.get("video_url","")):
        import streamlit.components.v1 as components
        components.html(response["html"],height=0,scrolling=False)
    text_response=st.session_state.get("text_edit_bridge")
    if text_response:
        if time.monotonic()>text_response["until"]:st.session_state.pop("text_edit_bridge",None)
        elif not busy:
            import streamlit.components.v1 as components
            components.html(text_response["html"],height=0,scrolling=False)


def submit_transcript_edit():
    if writes_blocked():
        # L'interface attend que le signal redevienne disponible avant d'émettre.
        st.session_state["transcript_signal"]=""
        return
    try:
        payload=json.loads(st.session_state.get("transcript_signal",""))
        st.session_state["transcript_signal"]=""
        vid=video_id(st.session_state.get("video_url",""))
        existing=st.session_state.get("current")
        text=payload.get("text");nonce=payload.get("nonce");mode=payload.get("mode","regenerate")
        if (payload.get("id")!=vid or not existing or existing.get("id")!=vid
            or not isinstance(text,str) or len(text)>4000000 or (mode in ("save","punctuate","regenerate") and not text.strip())
            or not isinstance(nonce,str) or not nonce.isdigit() or mode not in ("save","punctuate","regenerate","ocr_save","ocr_regenerate","identity")):raise ValueError()
        if mode=="identity" and (payload.get("kind") not in {"prenom","identite","exclusion"} or not isinstance(payload.get("name"),str) or not 1<=len(payload["name"])<=85):raise ValueError()
    except (ValueError,TypeError,AttributeError,UnicodeError):
        st.session_state["analysis_error"]="Transcription : ouvrez une vidéo analysée et saisissez un texte valide."
        return
    st.session_state["analysis_error"]=""
    status={"lock":threading.Lock(),"text":"Sauvegarde de la transcription OCR…" if mode=="ocr_save" else "Sauvegarde de la transcription…" if mode in ("save","punctuate") else "Régénération des personnes mentionnées…"}
    if mode=="identity":
        future=analysis_pool().submit(identity_edit_worker,vid,existing,status,nonce,payload["kind"],payload["name"])
        st.session_state["identity_job"]={"id":vid,"status":status,"future":future}
        st.session_state.pop("identity_bridge",None)
        return
    else:
        worker=ocr_edit_worker if mode.startswith("ocr_") else transcript_edit_worker
        future=analysis_pool().submit(worker,vid,existing,status,text,nonce,mode)
    st.session_state["analysis_job"]={"id":vid,"status":status,"future":future,"kind":"transcript_edit","nonce":nonce,"mode":mode}
    st.session_state.pop("text_edit_bridge",None)


def start_analysis(vid,existing):
    status={"lock":threading.Lock(),"text":"Analyse en arrière-plan…"}
    future=analysis_pool().submit(analysis_worker,vid,existing,status)
    st.session_state["analysis_job"]={"id":vid,"status":status,"future":future}

def enrich_saved_related(record):
    updated=copy.deepcopy(record)
    updated["related"]=enrich_related_dates(updated.get("related",[]))
    updated["related_dates_version"]=1
    # Une mise à jour des dates d'une ancienne fiche ne doit ni la recréer
    # après suppression ni écraser une analyse plus récente.
    if record.get("saved_at"):
        with LIBRARY_EXPORT_LOCK:
            records=load_library()
            for stored in records:
                if stored["id"]==record["id"] and stored.get("saved_at")==record["saved_at"]:
                    stored.update(related=updated["related"],related_dates_version=1)
                    export_library_excel(records)
                    break
    return updated

def start_saved_date_update(record):
    status={"lock":threading.Lock(),"text":"Dates de publication des autres vidéos…"}
    future=analysis_pool().submit(enrich_saved_related,record)
    st.session_state["analysis_job"]={"id":record["id"],"status":status,"future":future,"kind":"dates"}

def analysis_progress_html(label,detail="",done=None,total=None):
    measured=isinstance(done,(int,float)) and isinstance(total,(int,float)) and total>0
    if measured:
        percent=max(0,min(100,100*done/total))
        inner=(f'<div class="ecl-task-fill" style="width:{percent:.2f}%"></div>'
               if percent>0 else '<div class="ecl-task-motion"></div>')
        bar=f'<div class="ecl-task-track" role="progressbar" aria-label="{safe(detail or label)}" aria-valuemin="0" aria-valuemax="{int(total)}" aria-valuenow="{int(done)}">{inner}</div>'
        counter=f' · {safe(detail)} : {int(done)}/{int(total)}' if detail else ''
    else:
        bar='<div class="ecl-task-track" role="progressbar" aria-label="Traitement en cours"><div class="ecl-task-motion"></div></div>'
        counter=f' · {safe(detail)}' if detail else ''
    return f"""<style>
    .ecl-task-status{{color:#fff!important;font-size:.88rem;font-weight:600;line-height:1.45;margin:0 0 5px}}
    .ecl-task-track{{height:8px;width:100%;background:#243c34;border-radius:20px;overflow:hidden;position:relative;margin:0 0 5px}}
    .ecl-task-fill{{height:100%;border-radius:20px;background:repeating-linear-gradient(120deg,#19b86a 0 12px,#54e397 12px 24px);background-size:70px 100%;animation:ecl-task-flow 1.4s linear infinite;transition:width .25s ease}}
    .ecl-task-motion{{position:absolute;height:100%;width:32%;border-radius:20px;background:linear-gradient(90deg,#159b54,#6cf0a5,#159b54);animation:ecl-task-slide 1.6s ease-in-out infinite}}
    @keyframes ecl-task-flow{{to{{background-position:70px 0}}}}
    @keyframes ecl-task-slide{{from{{transform:translateX(-100%)}}to{{transform:translateX(420%)}}}}
    </style><div class="ecl-task-status">⏳ {safe(label)}{counter} · Vous pouvez regarder la vidéo.</div>{bar}"""


def update_analysis_job():
    job=st.session_state.get("analysis_job")
    if not job:return False
    future=job["future"]
    if not future.done():
        with job["status"]["lock"]:
            label=job["status"]["text"]
            detail=job["status"].get("progress_detail","")
            done=job["status"].get("progress_done")
            total=job["status"].get("progress_total")
        if st.session_state.get("page")=="Bibliothèque":
            st.caption("⏳ "+label+" · Vous pouvez regarder la vidéo.")
        else:
            st.markdown(analysis_progress_html(label,detail,done,total),unsafe_allow_html=True)
        return False
    st.session_state.pop("analysis_job",None)
    retry=job.get("kind")=="excel_retry"
    try:record=future.result()
    except Exception as exc:
        if retry:
            st.session_state["excel_pending_error"]=excel_save_error(exc)
        else:
            st.session_state["analysis_error"]="Analyse interrompue : "+str(exc)[:180]
    else:
        save_error=job["status"].get("save_error","")
        saved=bool(job["status"].get("saved"))
        if retry and not saved:
            st.session_state["excel_pending_error"]=save_error or "Écriture Excel non confirmée."
            return True
        if save_error and not saved:
            st.session_state["excel_pending"]=copy.deepcopy(record)
            st.session_state["excel_pending_error"]=save_error
            st.session_state["discovery_waiting"]=False
            st.session_state.pop("discovery_pending",None)
        elif retry and saved:
            st.session_state.pop("excel_pending",None)
            st.session_state.pop("excel_pending_error",None)
            st.session_state.pop("library_snapshot",None)
        if job.get("kind")!="dates":
            st.session_state["library_save_notice"]=save_error
        try: live_id=video_id(st.session_state.get("video_url",""))
        except (ValueError,UnicodeError):live_id=""
        if live_id==record["id"]:
            st.session_state.current=record
            st.session_state.restored_snapshot=True
            st.session_state.revision+=1
        st.session_state["analysis_error"]=""
    return True


def result_bridge_html(record,entries,preview,identity_nonce=None,text_nonce=None,text_mode=None):
    markup=compact_dashboard_html(record,entries,preview=preview)
    encoded=base64.b64encode(markup.encode("utf-8")).decode("ascii")
    revision=hashlib.sha256(markup.encode("utf-8")).hexdigest()
    script=markup.rsplit("<script>",1)[-1].split("</script>",1)[0]
    # Les fonctions redéfinies sont des fonctions globales ; aucun état JS
    # existant (lecture, brouillon, opérations en cours) n'est réinitialisé.
    identity_js=script[script.index("function identityKey("):script.index("function readEditableTranscript(")]
    list_js=script[script.index("function renderIdentityList("):script.index("function updateIdentityControls(")]
    dynamic_js=script[script.index("function installDynamicEditing("):]
    patch=base64.b64encode((identity_js+"\n"+list_js+"\n"+dynamic_js).encode("utf-8")).decode("ascii")
    return f"""<!doctype html><html><body><script>
    const payload={{revision:{json.dumps(revision)},html:new TextDecoder().decode(Uint8Array.from(atob({json.dumps(encoded)}),c=>c.charCodeAt(0)))}};
    const identityNonce={json.dumps(identity_nonce)},textNonce={json.dumps(text_nonce)},textMode={json.dumps(text_mode)};
    function deliver(){{
      try{{
        const shell=window.parent.document.querySelector('.st-key-dashboard_full iframe');
        if(shell&&shell.contentWindow){{
          if(shell.contentWindow.eclaireurDynamicVersion!=='dynamic-20270102-1'){{
            const doc=shell.contentDocument;
            if(doc&&doc.getElementById('transcript-editor')&&typeof shell.contentWindow.eclaireurUpdate==='function'){{
              const patch=doc.createElement('script');
              patch.textContent=new TextDecoder().decode(Uint8Array.from(atob({json.dumps(patch)}),c=>c.charCodeAt(0)));
              doc.head.appendChild(patch);patch.remove();
            }}
          }}

          if(identityNonce!==null&&typeof shell.contentWindow.eclaireurIdentityUpdate==='function')
            return shell.contentWindow.eclaireurIdentityUpdate(payload,identityNonce);
          if(textNonce!==null&&typeof shell.contentWindow.eclaireurTextUpdate==='function')
            return shell.contentWindow.eclaireurTextUpdate(payload,textNonce,textMode);
          if(identityNonce===null&&textNonce===null&&typeof shell.contentWindow.eclaireurUpdate==='function')
            return shell.contentWindow.eclaireurUpdate(payload);
        }}
      }}catch(_){{}}
      return false;
    }}
    let tries=0;
    function retry(){{if(!deliver()&&++tries<100)setTimeout(retry,150);}}
    retry();
    // Un rerender complet peut avoir remplacé le srcdoc juste après le premier
    // accusé de réception. Le même résultat est alors redistribué sans effet double.
    if(identityNonce===null&&textNonce===null){{setTimeout(deliver,500);setTimeout(deliver,1500);}}
    </script></body></html>"""


def ocr_text_hint(frame):
    """Préfiltre CPU : recherche de petits contours alignés horizontalement."""
    import cv2
    import numpy as np
    gray = cv2.cvtColor(frame, cv2.COLOR_BGR2GRAY)
    kernel = cv2.getStructuringElement(cv2.MORPH_RECT, (13, 5))
    light = cv2.morphologyEx(gray, cv2.MORPH_TOPHAT, kernel)
    dark = cv2.morphologyEx(gray, cv2.MORPH_BLACKHAT, kernel)
    contrast = cv2.max(light, dark)
    _, mask = cv2.threshold(contrast, 32, 255, cv2.THRESH_BINARY)
    n, _, boxes, _ = cv2.connectedComponentsWithStats(mask, 8)
    letters = np.zeros_like(mask)
    for x, y, w, h, area in boxes[1:]:
        if 2 <= w <= 45 and 5 <= h <= 55 and 8 <= area <= 900:
            letters[y:y+h, x:x+w] = 255
    joined = cv2.dilate(letters, cv2.getStructuringElement(cv2.MORPH_RECT, (19, 3)))
    contours, _ = cv2.findContours(joined, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    return any(w >= 48 and 7 <= h <= 65 and w/h >= 2.2
               for x,y,w,h in map(cv2.boundingRect, contours))


def ocr_plain(text):
    return "".join(c for c in unicodedata.normalize("NFD",text) if not unicodedata.combining(c))


def screen_first_name(token, known):
    key=normalized(token)
    parts=key.split("-")
    return key in known or (2<=len(parts)<=3 and all(p and p in known for p in parts))


def strip_ocr_diagnostics(text):
    # Les anciens classeurs peuvent encore contenir ces messages techniques.
    text=re.sub(r"OCR facultatif\s*:\s*Tesseract OCR absent\.\s*La transcription reste analysée\.?", "",str(text or ""),flags=re.I)
    text=re.sub(r"(?m)^[ 	]*(?:\[\d+(?::\d{2}){1,2}\]\s*)?OCR manuel à [^\n]*?Résultats cumulés\.[ 	]*(?:\n|$)", "",text,flags=re.I)
    return text.strip()


def screen_name_case(text,first_names=None):
    """Casse des noms lus à l'écran, sans transformer tous les textes en noms."""
    if first_names is None:first_names=FIRST_NAME_KEYS
    value=ocr_plain(" ".join(str(text).split()))
    honor=re.fullmatch(r"(?:s\.\s*m\.|sa majeste)\s+(.+)",value,re.I)
    if honor and screen_first_name(honor[1].split()[0],first_names):
        return "S. M. "+display_name_case(honor[1].lower())
    words=value.split()
    if len(words)<2 or not screen_first_name(words[0],first_names):return value
    def title_word(word):
        if word.upper()==word and re.fullmatch(r"[IVX]+",word):return word
        if word.lower() in LOWER_NAME_PARTICLES:return word.lower()
        # Un prénom composé demeure un seul bloc (Pierre-Andre).
        return re.sub(r"[A-Z]{2,}",lambda m:m.group(0).capitalize(),word)
    candidate=" ".join(title_word(w) for w in words)
    return candidate if re.fullmatch(NAME,candidate) else value


def ocr_spacing(line):
    text=screen_name_case(ocr_plain(line))
    candidate=re.sub(r"(?<=[a-z])(?=[A-Z])"," ",text)
    if candidate!=text and re.fullmatch(NAME,candidate) and screen_first_name(candidate.split()[0],FIRST_NAME_KEYS):
        return candidate
    return text


def ocr_display_case(text):
    value=ocr_spacing(text)
    # Une ligne en capitales n'est pas forcément un nom : sentence case
    # pour le texte courant, casse des noms déjà traitée par screen_name_case.
    if value.isupper() and any(ch.isalpha() for ch in value):
        value=display_name_case(value.lower()) if screen_affiliation(value) else value.lower().capitalize()
    return value


def normalize_manual_ocr(text):
    """Conserver les corrections saisies, y compris les accents et la ponctuation."""
    lines=[]
    for line in strip_ocr_diagnostics(text).splitlines():
        stamp,sep,body=line.partition("] ")
        if not sep:body=line
        if body.isupper() and any(ch.isalpha() for ch in body):
            # Garder les accents saisis à la main et appliquer une casse lisible.
            if re.match(r"^s\.\s*m\.\s+",body,re.I):
                body="S. M. "+display_name_case(re.sub(r"^s\.\s*m\.\s+","",body,flags=re.I).lower())
            elif body.split() and (screen_first_name(body.split()[0],FIRST_NAME_KEYS) or screen_affiliation(body)):
                body=display_name_case(body.lower())
            else:body=body.lower().capitalize()
        lines.append(stamp+sep+body if sep else body)
    return "\n".join(lines)


def ocr_record_text(record):
    text=record.get("ocr_transcript") or ""
    return normalize_manual_ocr(text) if record.get("ocr_text_manually_edited") else ocr_lines(text)


def ocr_lines(text):
    lines={}
    for line in strip_ocr_diagnostics(text).splitlines():
        stamp,sep,body=line.partition("] ")
        if sep and not body.strip():continue
        corrected=stamp+sep+ocr_display_case(body) if sep else ocr_display_case(line)
        lines.setdefault(corrected,None)
    # Rattacher le complément au métier sans traverser un changement de capture.
    joined=[]
    for line in lines:
        stamp,sep,body=line.partition("] ")
        if sep and joined and joined[-1].startswith(stamp+sep) and re.match(
                r"^(?:a (?:la |l['’]|[A-Z])|au |aux |chez |aupres (?:de |du |des ))",body):
            title=joined[-1].partition("] ")[2]
            if screen_job(title) or (len(joined)>=2 and joined[-2].startswith(stamp+sep)
                    and re.fullmatch(NAME,joined[-2].partition("] ")[2])
                    and len(title.split())>=2):
                if not normalized(title).endswith(" "+normalized(body)):
                    joined[-1]+=" "+body
                continue
        joined.append(line)
    lines=dict.fromkeys(joined)
    # Le zoom peut redonner la fonction sous forme de petits morceaux.
    # Filtrer uniquement les fragments qui suivent cette fonction au même instant.
    kept=[]
    active=None
    for line in lines:
        stamp,sep,body=line.partition("] ")
        words=re.findall(r"[a-z0-9]+",normalized(body))
        if sep and active and active[0]==stamp and words:
            full=active[1]
            exact=len(words)<len(full) and any(full[i:i+len(words)]==words for i in range(len(full)))
            partial=(len(words)==1 and len(words[0])>=4 and
                     any(w.startswith(words[0]) and len(w)>len(words[0]) for w in full))
            if exact or partial:continue
        kept.append(line)
        active=(stamp,words) if sep and len(words)>=3 and screen_job(body) else None
    return "\n".join(kept)


def screen_job(text):
    text=ocr_plain(text.strip(" .–—-:"))
    if re.match(r"^conservat(?:eur|rice)\b",text,re.I):
        return re.sub(r"\s*[-–—]\s*(?=(?:Chateau|Musee|Archives|Bibliotheque|Institut|Universite)\b)"," - ",text,flags=re.I)
    return text if re.match(r"^(?:maitre(?:sse)? de conferences?|responsable|auteur(?:e)?|autrice|passionne(?:e)?|"+ocr_plain(ROLE_WORDS)+r")\b",text,re.I) else ""


SCREEN_INSTITUTION = r"(?:musees?|universites?|instituts?|bibliotheques?|chateaux?|academies?|archives|ecoles?|hopitaux?|centres?|conservatoires?|fondations?|laboratoires?|associations?|observatoires?)"


def screen_affiliation(text):
    """Institution identifiable sur une ligne voisine du même bandeau."""
    value=ocr_plain(" ".join(str(text).split())).strip(" .–—-:")
    return value if re.match(r"^"+SCREEN_INSTITUTION+r"\b",value,re.I) and len(value)<=160 else ""


def split_screen_role(text):
    # La fonction et son institution restent une seule donnée de bandeau,
    # mais l'affiliation est affichée séparément de la fonction.
    value=str(text or "").strip()
    match=re.search(r"\s+(?:[-–—,]\s*)?("+SCREEN_INSTITUTION+r"\b.*)$",value,re.I)
    if match:
        function=value[:match.start()].rstrip(" ,–—-")
        if screen_job(function) and function:
            return function,match.group(1)
    return value,""


def caption_role(text,first_names,known):
    """Sous un nom, conserver aussi les intitulés absents du lexique."""
    title=ocr_plain(" ".join(text.split())).strip(" .–—-:")
    if not title:return ""
    key=normalized(title)
    if key in known:return ""
    possible_name=screen_name_case(title,first_names)
    if (len(possible_name.split())>=2 and re.fullmatch(NAME,possible_name)
        and screen_first_name(possible_name.split()[0],first_names)):return ""
    explicit=screen_job(title)
    if explicit:return explicit
    if key in {"secrets","secrets d'histoire","secrets d’histoire","histoire","youtube",
               "direct","replay","france televisions","chateau","visites","des visites"}:return ""
    if re.match(r"^(?:https?://|www\.|@|#)",key) or not re.search(r"[a-z]{4}",key):return ""
    if re.match(r"^(?:de|des|du|au|aux|dans|et|le|la|les)\s",key):return ""
    if re.fullmatch(r"[A-Z][a-z]+(?: [A-Z][a-z]+)+",title):return ""
    return title


def recover_screen_people(record):
    # Les détails sont reconstruits depuis les lignes du bandeau, sans
    # confondre titres d'ouvrages et professions dans les autres traitements.
    index={}
    for stored in record.get("ocr_people",[]):
        p=dict(stored)
        name=screen_name_case(p["name"])
        if name!=p["name"]:
            p["name"]=name
            p["screen_text"]=name+(" — "+p["screen_role"] if p.get("screen_role") else "")
        key=normalized(name)
        old=index.get(key,{})
        merged={**old,**p}
        if old.get("screen_role") and not p.get("screen_role"):
            for field in ("role","screen_role","screen_text"):merged[field]=old.get(field,"")
        for field in ("times","mentions","screen_times"):
            merged[field]=sorted(set(old.get(field,[])+p.get(field,[])))
        index[key]=merged
    groups={}
    sec=None
    for line in strip_ocr_diagnostics(record.get("ocr_transcript","")).splitlines():
        match=re.fullmatch(r"\s*\[?(\d+(?::\d{2}){1,2})\]?\s*(.*)",line)
        if match:
            sec=timestamp_seconds(match[1])
            line=match[2]
        body=" ".join(line.split())
        if sec is not None and body:
            groups.setdefault(sec,[]).append((body,1,None))
    if DICTIONARY_EXCLUSIONS:
        raw_by_time={sec:" ".join(r[0] for r in rows) for sec,rows in groups.items()}
        masked_by_time={sec:mask_dictionary_exclusions(raw) for sec,raw in raw_by_time.items()}
        for key,p in list(index.items()):
            name=p["name"]
            if mask_dictionary_exclusions(name)!=name:
                del index[key];continue
            forbidden={sec for sec,raw in raw_by_time.items()
                       if name_match(raw,name) and not name_match(masked_by_time[sec],name)}
            if forbidden:
                for field in ("times","mentions","screen_times"):
                    p[field]=[t for t in p.get(field,[]) if t not in forbidden]
                if not any(p.get(field) for field in ("times","mentions","screen_times")):del index[key]
    if groups:
        first=FIRST_NAME_KEYS
        rebuilt=set()
        for sec,rows in sorted(groups.items()):
            texts=[r[0] for r in rows]
            masked=mask_dictionary_exclusions(" ".join(texts))
            pos=0;excluded_rows=set()
            for i,row in enumerate(rows):
                length=len(row[0]);part=masked[pos:pos+length];pos+=length+1
                if part!=row[0]:excluded_rows.add(i)
            # Chaque nouveau nom clôt le bandeau précédent, même à la même seconde.
            starts=[]
            for i,body in enumerate(texts):
                candidate=screen_name_case(ocr_spacing(body),first)
                candidate=re.sub(r"^S\. M\. ","",candidate)
                key=normalized(candidate)
                if i in excluded_rows or mask_dictionary_exclusions(candidate)!=candidate:
                    starts.append((i,None))
                    continue
                if re.search(r"\b(?:ed\.|editions?\b|editeur\b)",key) or screen_affiliation(body):
                    continue
                valid=re.fullmatch(NAME,re.sub(r"\b(?:da|dos|di)\b","de",candidate))
                if key in index or (valid and len(candidate.split())>=2 and screen_first_name(candidate.split()[0],first)):
                    starts.append((i,candidate))
            for j,(i,name) in enumerate(starts):
                if not name:continue
                end=starts[j+1][0] if j+1<len(starts) else len(texts)
                extra=texts[i+1:end]
                if j==0 and i and all(screen_job(t) or screen_affiliation(t) for t in texts[:i]):
                    extra=texts[:i]+extra
                if re.match(r"^S\. M\. ",texts[i]):extra=["Sa Majesté"]+extra
                key=normalized(name)
                p=index.setdefault(key,dict(name=name,context="",aliases=[],explicit=True,role="",screen_role=""))
                p["source_screen"]=True
                if key not in rebuilt:
                    p["screen_details"]=[]
                    rebuilt.add(key)
                details=p["screen_details"]
                seen={normalized(t) for t in details}
                for detail in extra:
                    detail=detail.strip(" ,")
                    label=normalized(detail)
                    if detail and label!=key and label not in seen:
                        details.append(detail)
                        seen.add(label)
                job=next((x for x in details if screen_job(x)),None)
                if job:
                    details.remove(job)
                    details.insert(0,job)
                role=job or (caption_role(details[0],first,index) if details else "")
                if role and (job or not p.get("screen_role")):
                    p.update(role=role,screen_role=role)
                p.setdefault("role",p.get("screen_role",""))
                p["screen_text"]=name+(" — "+", ".join(details) if details else "")
                for field in ("times","mentions","screen_times"):
                    p[field]=sorted(set(p.get(field,[])+[sec]))
    return list(index.values())


def screen_candidates(rows, first_names, retry=None, known=None, excluded_rows=None):
    known=known or {}
    for i,(name,score,box) in enumerate(rows):
        if i in (excluded_rows or ()) or mask_dictionary_exclusions(name)!=name:continue
        name=screen_name_case(ocr_spacing(name),first_names)
        if mask_dictionary_exclusions(name)!=name:continue
        honor=re.fullmatch(r"S\. M\. (.+)",name)
        if score>=.50 and honor and screen_first_name(honor[1].split()[0],first_names):
            yield honor[1],"Sa Majesté"
            continue
        if score<.50 or len(name.split())<2 or not re.fullmatch(NAME,name):continue
        if normalized(name) not in known and not screen_first_name(name.split()[0],first_names):continue
        role=""
        if i+1<len(rows):
            text,confidence,other=rows[i+1]
            if confidence>=.50:role=caption_role(text,first_names,known)
            # Une institution peut figurer sur sa propre ligne sous la fonction.
            # Il s'agit du même bandeau, jamais d'une nouvelle personne.
            if role and screen_job(role) and i+2<len(rows):
                institution,quality,_=rows[i+2]
                affiliation=screen_affiliation(institution)
                if quality>=.50 and affiliation and normalized(affiliation) not in normalized(role):
                    role=role.rstrip(" ,")+" "+affiliation
            # Une ligne courte après une institution peut préciser sa ville.
            if role and i+2<len(rows) and not screen_affiliation(rows[i+2][0]) and normalized(rows[i+2][0]) not in known and re.search(
                r"\b(?:musee|universite|institut|bibliotheque|chateau|academie|archives|ecole|hopital|centre|conservatoire)\b",normalized(role)):
                location,quality,_=rows[i+2]
                city=ocr_plain(location.strip(" .,"))
                if (quality>=.55 and re.fullmatch(r"[A-Z][a-z]{2,}(?:[- ’'](?:de|du|la|le|les|en|sur|aux|[A-Z][a-z]+)){0,5}",city)
                    and normalized(city.split()[0]) not in first_names - {"florence","milan"}
                    and normalized(city) not in {"secrets","histoire","youtube","france","direct","replay"}
                    and not screen_job(city) and normalized(city) not in normalized(role)):
                    role=role.rstrip(" ,")+", "+city
        if not role and retry is not None and box is not None:
            role=retry(box)
        if role or (retry is not None and score>=.65):
            yield name,role


def zoom_job(engine,frame,box,save_text):
    import cv2
    xs,ys=zip(*box)
    h,w=frame.shape[:2]
    height=max(8,int(max(ys)-min(ys)))
    left=max(0,int(min(xs))-height)
    right=min(w,int(max(xs))+max(4*height,int(max(xs)-min(xs))))
    top=max(0,int(max(ys))-height//4)
    patch=frame[top:min(h,top+height*2),left:right]
    if not patch.size:return ""
    zoom=cv2.resize(patch,None,fx=3,fy=3,interpolation=cv2.INTER_CUBIC)
    result=engine(zoom,use_det=True,use_cls=False,use_rec=True)
    if getattr(result,"txts",None) is not None and result.scores is not None:
        for text,score in zip(result.txts,result.scores):
            if float(score)>=.5:save_text(text)
        for text,score in zip(result.txts,result.scores):
            role=screen_job(text)
            if role and float(score)>=.5:return role
    # Deuxième essai sur les petits caractères clairs, sans la ligne du nom.
    band=frame[max(0,int(max(ys))-2):min(h,int(max(ys))+height*3//2),left:right]
    if band.size:
        gray=cv2.cvtColor(band,cv2.COLOR_BGR2GRAY)
        gray=cv2.resize(gray,None,fx=4,fy=4,interpolation=cv2.INTER_CUBIC)
        _,binary=cv2.threshold(gray,0,255,cv2.THRESH_BINARY_INV|cv2.THRESH_OTSU)
        padded=cv2.copyMakeBorder(binary,20,20,20,20,cv2.BORDER_CONSTANT,value=255)
        alternative=engine(cv2.cvtColor(padded,cv2.COLOR_GRAY2BGR),use_det=True,use_cls=False,use_rec=True)
        if getattr(alternative,"txts",None) is not None and alternative.scores is not None:
            for text,score in zip(alternative.txts,alternative.scores):
                role=screen_job(text)
                if role and float(score)>=.55:
                    save_text(text)
                    return role
    return ""


def manual_ocr_frame(engine,frame,first_names):
    """Lire le cadre demandé à sa résolution d'origine, puis les bandeaux en zoom."""
    import cv2
    import numpy as np
    h,w=frame.shape[:2]
    all_text={}
    candidates={}
    scans=0
    def scan(image):
        nonlocal scans
        if not image.size:return
        scans+=1
        result=engine(image,use_det=True,use_cls=False,use_rec=True)
        rows=[]
        boxes=getattr(result,"boxes",None)
        texts=getattr(result,"txts",None)
        scores=getattr(result,"scores",None)
        def save(raw):
            for part in str(raw).splitlines():
                text=ocr_spacing(part.strip())
                if text:all_text.setdefault(text,None)
        for i,(raw,score) in enumerate(zip(texts if texts is not None else (),scores if scores is not None else ())):
            score=float(score)
            if score<.50:continue
            save(raw)
            box=boxes[i] if boxes is not None and i<len(boxes) else None
            rows.append((str(raw),score,box))
        def retry(box):
            try:return zoom_job(engine,image,np.asarray(box),save)
            except Exception:return ""
        for name,role in screen_candidates(rows,first_names,retry):
            key=name_identity_key(name)
            old=candidates.get(key)
            if old is None or (role and len(role)>len(old[1])):
                candidates[key]=(name,role)
    # Une capture manuelle ne doit pas supprimer le bas de l'image ni
    # réduire systématiquement le texte à 960 pixels.
    scan(frame)
    if not any(role for _,role in candidates.values()):
        # Deux régions inférieures qui se chevauchent pour les petits bandeaux
        # à droite ou à gauche, avec le nom et sa fonction.
        for region in (frame[int(h*.38):,int(w*.40):],frame[int(h*.38):,:int(w*.60)]):
            if not region.size:continue
            scale=max(1.0,min(2.0,1200/region.shape[1]))
            if scale>1:
                region=cv2.resize(region,None,fx=scale,fy=scale,interpolation=cv2.INTER_CUBIC)
            scan(region)
            if any(role for _,role in candidates.values()):break
    return list(all_text),list(candidates.values()),scans


def manual_ocr_at_position(cap,engine,sec,duration,offset,first_names,progress):
    import cv2
    read_count=0; scans=0
    best_text=[]; best_people=[]; best_sec=sec
    # La seconde entière du lecteur peut précéder l'apparition du bandeau.
    # Les autres images ne sont examinées que si aucun nom n'est reconnu.
    for position in (sec,sec+1,sec-1,sec+2):
        if not 0<=position<duration:continue
        if not cap.set(cv2.CAP_PROP_POS_MSEC,position*1000):continue
        ok,frame=cap.read()
        if not ok:continue
        read_count+=1
        progress(0.25,text=f"OCR : lecture à {clock(position)}")
        texts,names,count=manual_ocr_frame(engine,frame,first_names)
        scans+=count
        if position==sec or (not best_text and texts) or names:
            best_text,best_people,best_sec=texts,names,position
        if names:break
    if not read_count:raise RuntimeError("Aucune image lue à cette position.")
    stamp=best_sec+offset
    people=[dict(name=name,role=role,screen_role=role,screen_text=name+(" — "+role if role else ""),
                 source_screen=True,times=[stamp],mentions=[stamp],screen_times=[stamp],context="",aliases=[],explicit=True)
            for name,role in best_people]
    # Préserver le nom et la fonction lus au zoom même s'ils ne figuraient
    # pas côte à côte dans le résultat OCR initial.
    for name,role in best_people:
        if name not in best_text:best_text.append(name)
        if role and role not in best_text and not all(part in " ".join(best_text) for part in [role]):
            best_text.append(role)
    progress(1.0,text="OCR : analyse terminée")
    return "\n".join(f"[{clock(stamp)}] {text}" for text in best_text),people,read_count,scans


def run_visual_ocr(record, local_path, offset, progress, start=0, end=None, stats=None):
    refresh_dictionary()
    import cv2
    from rapidocr import RapidOCR
    def clean(t):
        return re.sub(r"(?<=[a-zà-ÿ])(?=[A-ZÀ-Þ])", " ", t).strip()
    source=local_path.strip()
    headers={}
    if not source:
        from yt_dlp import YoutubeDL
        with YoutubeDL({"quiet":True,"noplaylist":True,"format":"bestvideo[height<=1080]/best[height<=1080]/best","socket_timeout":15}) as ydl:
            info=ydl.extract_info(watch_url(record["id"]),download=False)
        source=info["url"]
        headers=info.get("http_headers",{})
    previous=os.environ.get("OPENCV_FFMPEG_CAPTURE_OPTIONS")
    if headers:
        os.environ["OPENCV_FFMPEG_CAPTURE_OPTIONS"]="headers;"+"".join(f"{k}: {v}\r\n" for k,v in headers.items())
    try:
        cap=cv2.VideoCapture(source,cv2.CAP_FFMPEG)
    finally:
        if headers:
            if previous is None:os.environ.pop("OPENCV_FFMPEG_CAPTURE_OPTIONS",None)
            else:os.environ["OPENCV_FFMPEG_CAPTURE_OPTIONS"]=previous
    unique={}; candidates={}; read_count=0
    started=time.monotonic(); ocr_count=0; skipped=0; previous_thumb=None; last_ocr=-100; filtered=0; step=3
    import numpy as np
    try:
        if not cap.isOpened():raise RuntimeError("Flux vidéo inaccessible. Essayez un MP4 local.")
        fps=cap.get(cv2.CAP_PROP_FPS); count=cap.get(cv2.CAP_PROP_FRAME_COUNT)
        if not fps or fps<=0 or count<=0:raise RuntimeError("Durée vidéo inconnue ; utilisez un MP4 local.")
        duration=count/fps
        engine=RapidOCR()
        first_names = FIRST_NAME_KEYS
        stop = min(int(duration), end) if end is not None else int(duration)
        if start >= duration or stop < start:raise ValueError("Plage OCR hors de la vidéo.")
        if start==end:
            txt,people,read_count,ocr_count=manual_ocr_at_position(cap,engine,start,duration,offset,first_names,progress)
            if stats is not None:stats.update(seconds=time.monotonic()-started,frames=read_count,ocr=ocr_count,skipped=0,filtered=0)
            return txt,people
        sec = start
        last_progress = 0.0
        if not cap.set(cv2.CAP_PROP_POS_MSEC,start*1000):raise RuntimeError("Recherche temporelle impossible dans le flux.")
        previous_sec = None
        while sec <= stop and sec < duration:
            if previous_sec is not None:
                for _ in range(max(0,round((sec-start)*fps)-round((previous_sec-start)*fps)-1)):
                    if not cap.grab():raise RuntimeError(f"Lecture interrompue à {clock(sec)}.")
            ok,frame=cap.read()
            if not ok:
                if sec>=duration-1:break
                raise RuntimeError(f"Lecture interrompue à {clock(sec)}.")
            previous_sec=sec
            read_count+=1
            manual=start==end
            # Masquer le bandeau de l’émission avant les deux lectures OCR.
            frame=frame[:max(1,int(frame.shape[0]*.76)),:]
            original=frame
            if frame.shape[1]>960:
                frame=cv2.resize(frame,(960,round(frame.shape[0]*960/frame.shape[1])),interpolation=cv2.INTER_AREA)
            thumb=cv2.resize(cv2.cvtColor(frame,cv2.COLOR_BGR2GRAY),(160,90),interpolation=cv2.INTER_AREA)
            # Comparaison par zones pour conserver les petits bandeaux nouveaux.
            similar=False
            if previous_thumb is not None:
                diff=cv2.absdiff(thumb,previous_thumb).astype(np.float32)
                similar=max(diff[y:y+15,x:x+20].mean() for y in range(0,90,15) for x in range(0,160,20))<3
            # Contrôle périodique même si le préfiltre ne voit pas de texte.
            if sec-last_ocr<12 and (similar or not ocr_text_hint(frame)):
                skipped+=1
                if not similar:filtered+=1
                now=time.monotonic()
                if now-last_progress>=1:
                    progress(min(1,(sec-start+1)/max(1,stop-start+1)),text=f"OCR CPU : {clock(sec)} / {clock(stop)}")
                    last_progress=now
                sec+=step
                continue
            previous_thumb=thumb; last_ocr=sec; ocr_count+=1
            result=engine(frame,use_det=True,use_cls=False,use_rec=True)
            rows=[]
            boxes=getattr(result,"boxes",None)
            texts=getattr(result,"txts",None)
            scores=getattr(result,"scores",None)
            # La transcription brute conserve chaque texte à chaque instant.
            def save_text(raw):
                for part in raw.splitlines():
                    text=ocr_spacing(part.strip())
                    if text:unique.setdefault((sec+offset,text),None)
            for i,(raw,score) in enumerate(zip(texts if texts is not None else (),scores if scores is not None else ())):
                score=float(score)
                if score>=.5:save_text(raw)
                if score<.50:continue
                box=boxes[i] if boxes is not None and i<len(boxes) else None
                rows.append((clean(raw),score,box))
            def retry(box):
                try:
                    scale=original.shape[1]/frame.shape[1]
                    return zoom_job(engine,original,np.asarray(box)*scale,save_text)
                except Exception:
                    return ""
            for name,role in screen_candidates(rows,first_names,retry if manual else None):
                k=normalized(name); item=candidates.setdefault(k,{"name":name,"role":role,"screen_role":role,"screen_text":name+(" — "+role if role else ""),"source_screen":True,"times":[],"mentions":[],"screen_times":[],"context":"","aliases":[],"explicit":True,"_last":-100,"_count":0})
                stamp=sec+offset
                if stamp>item["_last"]+1:item["times"].append(stamp)
                item["_last"]=stamp;item["_count"]+=1
            now = time.monotonic()
            if now-last_progress >= 1:
                progress(min(1,(sec-start+1)/max(1,stop-start+1)),text=f"OCR : {clock(sec)} / {clock(stop)}")
                last_progress = now
            sec += step
        progress(1.0,text="OCR : analyse terminée")
    finally:cap.release()
    if stats is not None:stats.update(seconds=time.monotonic()-started,frames=read_count,ocr=ocr_count,skipped=skipped,filtered=filtered)
    if not read_count:raise RuntimeError("Aucune image lue.")
    people=[]
    for item in candidates.values():
        if item.pop("_count")<1:continue
        item.pop("_last");item["mentions"]=item["times"][:];item["screen_times"]=item["times"][:];people.append(item)
    return "\n".join(f"[{clock(t)}] {v}" for t,v in unique),people


def confirmed_caption(record):
    # Correction fournie par la capture utilisateur, limitée à cette vidéo et à ce bandeau.
    if record.get("id")!="QsYOzIgUcSY":return None
    lines=ocr_lines(record.get("ocr_transcript","")).splitlines()
    if "[14:40] Monique Chatenet" not in lines or "[14:40] 人" not in lines:return None
    lines.remove("[14:40] 人")
    if "[14:40] Historienne" in lines:lines.remove("[14:40] Historienne")
    lines.insert(lines.index("[14:40] Monique Chatenet")+1,"[14:40] Historienne")
    fixed=copy.deepcopy(record)
    fixed["ocr_transcript"]="\n".join(lines)
    fixed["ocr_people"]=recover_screen_people(fixed)
    fixed["ocr_note"]="Correction manuelle à 14:40 · Monique Chatenet — Historienne"
    return fixed


def analysis_result_panel():
    # Cette fonction n'est appelée que si les données changent ou lors d'une
    # interaction normale. Le HTML lourd ne transite plus toutes les secondes.
    if st.session_state.get("analysis_error"):
        st.caption(st.session_state["analysis_error"])
    if st.session_state.get("library_save_notice") and not st.session_state.get("excel_pending"):
        st.warning(st.session_state["library_save_notice"])
    try:preview_id=video_id(st.session_state.get("video_url",""))
    except (ValueError,UnicodeError):preview_id=""
    record=st.session_state.current
    active=bool(record and record["id"]==preview_id)
    if active:
        if (not st.session_state.get("restored_snapshot") and record.get("related") and record.get("related_dates_version")!=1 and
            not writes_blocked()):
            start_saved_date_update(record)
        if "topic_keywords" not in record and record.get("manual_keywords") is None:ensure_keywords(record)
        fixed=confirmed_caption(record)
        if fixed is not None and st.button("Corriger à 14:40 · Monique Chatenet — Historienne",
                                           disabled=writes_blocked()):
            status={"lock":threading.Lock()}
            autosave_analysis(fixed,status)
            if status["saved"]:
                st.session_state.current=fixed
                st.session_state.revision+=1
                st.session_state["library_save_notice"]=status.get("save_error","")
                st.rerun()
            else:st.error(status["save_error"])
        entries=display_people(record)
        with st.container(key="analysis_title"):
            st.markdown(f'<div class="video-title">{safe(record["title"])}</div>', unsafe_allow_html=True)
    else:
        record=new_record(preview_id);entries=[]
    import streamlit.components.v1 as components
    with st.container(key="result_bridge"):
        components.html(result_bridge_html(record,entries,preview=not active),height=0,scrolling=False)


@st.fragment(run_every=2.0)
def analysis_light_poll():
    if (st.session_state.get("analysis_job") or {}).get("kind")=="transcript_edit":return
    if update_analysis_job():
        # Le srcdoc du lecteur est invariant et son conteneur conserve le
        # même emplacement. Seul le bridge de résultats reçoit un nouveau HTML.
        st.rerun()


def cancel_discovery_wait():
    st.session_state["discovery_waiting"]=False
    st.session_state.pop("discovery_pending",None)
    st.session_state["discovery_error"]=""


def submit_analysis():
    """Callback exécuté avant le rendu du bouton : il est grisé dès le clic."""
    if writes_blocked():
        return
    cancel_discovery_wait()
    try:
        vid=video_id(st.session_state.get("video_url",""))
    except (ValueError,UnicodeError):
        st.session_state["analysis_input_error"]="Collez un lien YouTube valide."
        return
    st.session_state["analysis_input_error"]=""
    try:
        existing=next((x for x in load_library() if x["id"]==vid),None)
    except Exception:
        st.session_state["analysis_error"]="Bibliothèque indisponible : analyse annulée pour protéger les fiches enregistrées."
        return
    st.session_state["analysis_error"]=""
    st.session_state["library_save_notice"]=""
    start_analysis(vid,existing)


def add_ocr(record,txt,people):
    lines=record.get("ocr_transcript", "").splitlines()
    # Le même texte à deux horaires différents correspond à deux captures.
    if record.get("ocr_text_manually_edited"):
        lines=list(dict.fromkeys(lines+ocr_lines(txt).splitlines()))
        lines.sort(key=lambda line:timestamp_seconds(line.split("]",1)[0].lstrip("[")))
        record["ocr_transcript"]=normalize_manual_ocr("\n".join(lines))
    else:
        lines=ocr_lines("\n".join(line.strip() for line in lines+txt.splitlines() if line.strip())).splitlines()
        lines.sort(key=lambda line:timestamp_seconds(line.split("]",1)[0].lstrip("[")))
        record["ocr_transcript"]=ocr_lines("\n".join(lines))
    index={normalized(x["name"]):x for x in record.get("ocr_people",[])}
    for person in people:
        key=normalized(person["name"])
        old=index.get(key,{})
        merged={**old,**person}
        if old.get("screen_role") and (not person.get("screen_role") or normalized(old["screen_role"]).startswith((normalized(person["screen_role"])+", ",normalized(person["screen_role"])+" "))):
            for field in ("screen_role","screen_text","role"):
                if field in old:merged[field]=old[field]
        for field in ("times","mentions","screen_times"):
            merged[field]=sorted(set(old.get(field,[])+person.get(field,[])))
        index[key]=merged
    record["ocr_people"]=list(index.values())
    correct_bramly(record)
    record["ocr_people"]=recover_screen_people(record)
    if record.get("manual_people_exact") and record.get("manual_people") is not None:
        manual=[dict(p) for p in record["manual_people"]]
        for visual in record["ocr_people"]:
            key=normalized(visual.get("name",""))
            if not key:continue
            match=next((p for p in manual if normalized(p["name"])==key),None)
            if match:
                for field in ("times","mentions","screen_times"):
                    match[field]=sorted(set((match.get(field) or [])+(visual.get(field) or [])))
                if not match.get("role"):match["role"]=visual.get("role","")
            else:manual.append(dict(visual))
        record["manual_people"]=manual


def ocr_video_worker(vid, existing, status, full):
    refresh_dictionary()
    record = copy.deepcopy(existing) if existing else new_record(vid)
    if not record.get("title"):record["title"]="YouTube · "+vid
    def progress(value, text=""):
        with status["lock"]:
            status.update(text=text,progress_detail="OCR",progress_done=int(value*100),progress_total=100)
    stats = {}
    start,end=(0,None) if full else (5340,5375)
    label="OCR intégral" if full else "Test OCR 1:29:00–1:29:35"
    txt, people = run_visual_ocr(record, "", 0, progress, start=start, end=end, stats=stats)
    add_ocr(record,txt,people)
    record["ocr_note"] = f"{label} : {len(people)} personnes candidates. {stats['seconds']:.1f} s de traitement (hors ouverture du flux), {stats['frames']} captures, {stats['ocr']} OCR, {stats['skipped']} ignorées (dont {stats['filtered']} par préfiltre). CPU."
    autosave_analysis(record,status)
    return record


def manual_ocr_worker(vid, existing, status, sec):
    refresh_dictionary()
    record=copy.deepcopy(existing)
    # Le décodage et les bibliothèques natives restent hors du serveur Streamlit.
    try:
        job=subprocess.run([sys.executable,"-X","faulthandler",str(Path(__file__).resolve()),
                            "--capture-ocr",vid,str(sec)],capture_output=True,timeout=120)
    except subprocess.TimeoutExpired:
        raise RuntimeError("Capture interrompue après 120 s. Réessayez à une autre position.") from None
    if job.returncode:
        print("Éclaireur OCR",job.returncode,job.stderr.decode("utf8","replace")[-1800:],file=sys.stderr)
        raise RuntimeError(f"Le processus OCR s’est arrêté (code {job.returncode}). Consultez le terminal.")
    payload=json.loads(job.stdout.rsplit(b"OCR_RESULT=",1)[-1].splitlines()[0])
    if "error" in payload:raise RuntimeError(payload["error"])
    txt,people,stats=payload["result"]
    if not txt.strip() and not people:
        raise RuntimeError(f"Aucun texte lu à {clock(sec)}. Essayez lorsque le bandeau est entièrement visible.")
    add_ocr(record,txt,people)
    record.pop("ocr_note",None)
    autosave_analysis(record,status)
    return record


def submit_manual_ocr(from_player=False):
    if writes_blocked():return
    try:
        vid=video_id(st.session_state.get("video_url",""))
        raw=st.session_state.get("manual_ocr_time", "").strip()
        if from_player:
            requested,raw,nonce=st.session_state["ocr_signal"].split("|")
            if requested!=vid or not nonce.isdigit():raise ValueError()
        if not re.fullmatch(r"(?:\d+|\d{1,3}:\d{2}(?::\d{2})?)",raw):raise ValueError()
        if any(int(v)>=60 for v in raw.split(":")[1:]):raise ValueError()
        sec=timestamp_seconds(raw)
        existing=st.session_state.get("current")
        if not existing or existing.get("id")!=vid:raise ValueError()
    except (ValueError,UnicodeError):
        st.session_state["analysis_error"]="OCR manuel : ouvrez une fiche analysée et indiquez un horaire valide."
        return
    st.session_state["analysis_error"]=""
    status={"lock":threading.Lock(),"text":"OCR manuel : ouverture du flux…"}
    future=analysis_pool().submit(manual_ocr_worker,vid,existing,status,sec)
    st.session_state["analysis_job"]={"id":vid,"status":status,"future":future,"kind":"ocr_manual"}


def submit_video_ocr(full=False):
    if writes_blocked():return
    cancel_discovery_wait()
    try: vid = video_id(st.session_state.get("video_url", ""))
    except (ValueError, UnicodeError):
        st.session_state["analysis_input_error"] = "Collez un lien YouTube valide."
        return
    existing = st.session_state.get("current")
    if not existing or existing.get("id") != vid:
        existing=next((r for r in load_library() if r["id"]==vid),None)
    st.session_state["analysis_error"] = ""
    st.session_state["analysis_input_error"] = ""
    status = {"lock": threading.Lock(), "text": "Ouverture du flux vidéo pour l’OCR…"}
    future = analysis_pool().submit(ocr_video_worker, vid, existing, status, full)
    st.session_state["analysis_job"] = {"id": vid, "status": status, "future": future, "kind": "ocr_full" if full else "ocr_test"}


def save_discovery(item):
    """Version site : conserver la découverte avant toute analyse."""
    with LIBRARY_EXPORT_LOCK:
        if any(row["id"] == item["id"] for row in load_library()):
            return
        record = new_record(item["id"])
        record.update(title=item.get("title") or record["title"],
                      channel=item.get("channel") or "", discovery_pending_analysis=True)
        save_record(record)


def apply_discovered_video(item):
    st.session_state["page"]="Explorer"
    st.session_state["video_url"]=watch_url(item["id"])
    st.session_state["discovery_last"]=item["id"]
    st.session_state["discovery_seen"]=(st.session_state.get("discovery_seen",[])+[item["id"]])[-240:]
    st.session_state["discovery_waiting"]=False
    st.session_state["discovery_error"]=""
    try:
        save_discovery(item)
    except Exception as exc:
        st.session_state["discovery_error"]=f"Vidéo non enregistrée dans Excel ({type(exc).__name__}). Cliquez sur Analyser pour tenter de la sauvegarder."


def discovery_choice(library,rows):
    try:current=video_id(st.session_state.get("video_url",""))
    except (ValueError,UnicodeError):current=(st.session_state.get("current") or {}).get("id","")
    seen=st.session_state.get("discovery_seen",[])
    previous=st.session_state.get("discovery_last","")
    excluded={x["id"] for x in library}
    # Si le cache est encore vide, les vidéos associées des analyses existantes
    # donnent immédiatement une proposition réelle et déjà trouvée sur YouTube.
    related=[row for item in library for row in item.get("related",[])]
    option=choose_discovery(rows,seen,current,previous,excluded)
    if option and option["id"] not in seen:return option
    return choose_discovery(related,seen,current,previous,excluded) or option


def request_discovery():
    st.session_state["page"]="Explorer"
    if st.session_state.get("excel_pending"):
        open_pending_record()
        return
    if st.session_state.get("excel_read_error"):return
    st.session_state["discovery_error"]=""
    try:library=load_library()
    except (OSError,sqlite3.Error):library=[]
    rows,running=discovery_snapshot(refresh=True)
    item=discovery_choice(library,rows)
    if item:apply_discovered_video(item)
    else:
        st.session_state["discovery_waiting"]=running
        if not running:st.session_state["discovery_error"]="Aucune vidéo disponible pour le moment. Réessayez dans quelques secondes."


@st.fragment(run_every=1.0)
def discovery_light_poll():
    if st.session_state.get("excel_pending") or st.session_state.get("excel_read_error") or not st.session_state.get("discovery_waiting"):return
    rows,running=discovery_snapshot()
    try:library=load_library()
    except (OSError,sqlite3.Error):library=[]
    item=discovery_choice(library,rows)
    if item:
        st.session_state["discovery_pending"]=item
        st.session_state["discovery_waiting"]=False
        st.rerun()
    if not running:
        st.session_state["discovery_waiting"]=False
        st.session_state["discovery_error"]="Aucune vidéo disponible pour le moment. Réessayez dans quelques secondes."
        st.rerun()
    st.caption("Recherche d’une nouvelle vidéo en arrière-plan…")


def go_home():
    """Retour à l'état initial, sans modifier la bibliothèque ni annuler une analyse."""
    st.session_state["page"]="Explorer"
    st.session_state["discovery_waiting"]=False
    st.session_state.pop("discovery_pending",None)
    st.session_state["discovery_error"]=""
    st.session_state["current"]=None
    st.session_state["video_url"]=""
    st.session_state["last_preview_id"]=""
    st.session_state["restored_snapshot"]=False
    st.session_state["video_seek"]=None
    st.session_state["video_seek_name"]=""
    st.session_state["video_scroll_pending"]=False
    st.session_state["analysis_error"]=""
    st.session_state["analysis_input_error"]=""
    st.session_state["library_save_notice"]=""
    st.session_state["revision"]=st.session_state.get("revision",0)+1


def refresh_saved_ocr():
    with LIBRARY_EXPORT_LOCK:
        records,changed=read_excel_records(LIBRARY_XLSX,import_edits=True)
        for record in records:
            if discard_original_transcript(record):changed.add(record["id"])
            if correct_bramly(record):changed.add(record["id"])
            if clean_saved_speech(record):changed.add(record["id"])
            if not record.get("ocr_transcript"):continue
            cleaned=ocr_record_text(record)
            if cleaned!=record["ocr_transcript"]:
                record["ocr_transcript"]=cleaned
                changed.add(record["id"])
            people=recover_screen_people(record)
            if people!=record.get("ocr_people",[]):
                record["ocr_people"]=people
                changed.add(record["id"])
        if changed:export_library_excel(records)
        return len(changed)


def go_library():
    clear_dice()
    st.session_state["page"]="Bibliothèque"
    st.session_state["discovery_waiting"]=False
    st.session_state.pop("discovery_pending",None)


@st.cache_data(show_spinner=False,max_entries=256)
def library_saved_people_count(fields,dictionary_revision=None):
    """Nombre de noms issus des données déjà sauvegardées, sans relire l'OCR."""
    return len(display_people(fields))


@lru_cache(maxsize=256)
def library_transcript_count(text):
    return len(strip_ocr_diagnostics(clean_transcript_text(text)).splitlines())


def library_card_caption(record):
    # Le texte OCR n'est pas nécessaire : ses personnes ont déjà été importées
    # au moment de la sauvegarde et du rafraîchissement du classeur.
    fields={key:record[key] for key in ("id","manual_people","manual_people_exact","verified_person_details",
        "person_details","people","ocr_people","transcript") if key in record and record[key] is not None}
    try:
        count=library_saved_people_count(fields,DICTIONARY_REVISION)
        people_label=f"{count} nom(s)"
    except Exception:
        # Une ancienne fiche atypique ne doit pas interrompre la liste entière.
        people_label="Noms disponibles dans la fiche"
    publications=sum(len(record.get(key) or []) if isinstance(record.get(key),list) else 0
                     for key in ("recent","older"))
    keywords=len(display_keywords(record))
    segments=library_transcript_count(record.get("transcript") or "")
    ocr=sum(1 for line in ocr_record_text(record).splitlines() if line.strip())
    return (f"{people_label} · {publications} publication(s)  \n"
            f"Mots-clés • {keywords}　 Transcription • {segments}　 OCR • {ocr}")


def library_period_data(record):
    entries=record.get("manual_people") or record.get("verified_person_details") or record.get("person_details") or []
    return historical_period_data(record,[p for p in entries if isinstance(p,dict)])


def library_century_key(period):
    label=normalized(str(period.get("label","")))
    m=re.search(r"\b(\d{1,3})(?:er|e)\b",label)
    if not m:return None
    century=int(m[1])
    return -century if "av. j.-c." in label or "avant j" in label else century


LIBRARY_DATE_SORTS={
    "Date de la vidéo croissante":(0,False),
    "Date de la vidéo décroissante":(0,True),
    "Mise en ligne croissante":(1,False),
    "Mise en ligne décroissante":(1,True),
}


WATCH_SORTS=("Aucune lecture enregistrée en premier","Reprise croissante • vidéos commencées en premier")

def library_positions(library):
    import streamlit.components.v1 as components
    ids=sorted({str(item["id"]) for item in library})
    durations={str(x["id"]):duration_seconds(x.get("duration")) for x in library}
    lengths=json.dumps([durations[k] for k in ids])
    encoded=json.dumps(ids,ensure_ascii=True).replace("<",r"\u003c")
    key="watch_signal_"+hashlib.sha256(encoded.encode()).hexdigest()[:16]
    st.markdown(f"<style>.st-key-{key}{{position:absolute!important;width:1px!important;height:1px!important;opacity:0;pointer-events:none;overflow:hidden}}</style>",unsafe_allow_html=True)
    raw=st.text_input("Positions de lecture locales",key=key,label_visibility="collapsed")
    components.html("<script>"+WATCH_JS+"\nconst ids="+encoded+";const lengths="+lengths+";const key="+json.dumps(key)+""";
    function syncPositions(){
      const host=window.parent;
      const input=host.document.querySelector('.st-key-'+key+' input');
      if(!input)return;
      let value;
      try{
        value=JSON.stringify(ids.map((id,index)=>{
          const {seen,done}=watchStats(id,watchRead(id),lengths[index]);
          if(done)return -1;
          const resume=Math.floor(Number(host.localStorage.getItem('eclaireur.playback.v1.'+id)));
          if(Number.isFinite(resume)&&resume>0)return resume;

          return Math.floor(seen);
        }));
      }catch(_){value='unavailable';}
      if(input.value===value)return;
      const setter=Object.getOwnPropertyDescriptor(host.HTMLInputElement.prototype,'value').set;
      input.focus({preventScroll:true});
      setter.call(input,value);
      input.dispatchEvent(new host.Event('input',{bubbles:true}));
      input.blur();
    }
    syncPositions();
    const timer=setInterval(syncPositions,1500);
    window.addEventListener('pagehide',()=>clearInterval(timer),{once:true});
    </script>""",height=0)
    if not raw:return None
    try:
        values=json.loads(raw)
        if isinstance(values,list) and len(values)==len(ids) and all(type(v) is int and v>=-1 for v in values):
            return dict(zip(ids,values))
    except ValueError:
        pass
    st.warning("Suivi de lecture indisponible dans ce navigateur. Tri par dernière modification.")
    return {}


def is_seen(vid,positions):
    if positions is not None and vid in positions:
        return positions[vid]==-1
    return vid in ALREADY_SEEN


def sorted_library_items(library,mode,positions=None):
    # La date saved_at est celle de modification réelle de la fiche.
    items=sorted(library,key=lambda r:str(r.get("saved_at") or r.get("analysis_finished_at") or ""),reverse=True)
    if mode in WATCH_SORTS and positions is not None:
        def playback_order(row):
            if is_seen(row["id"],positions):return (2,0)
            seconds=positions.get(str(row["id"]),0)
            return (seconds>0,seconds) if mode==WATCH_SORTS[0] else (seconds==0,seconds)
        return sorted(items,key=playback_order)
    if mode in WATCH_SORTS or mode=="Dernière modification":return items
    if mode=="Transcription • 0 en premier":
        return sorted(items,key=lambda row:library_transcript_count(row.get("transcript") or "")>0)
    if mode=="Première modification":
        def oldest_first(row):
            stamp=row.get("saved_at") or row.get("analysis_finished_at") or ""
            return (not stamp,str(stamp))
        return sorted(library,key=oldest_first)
    known=[];unknown=[]
    if mode in LIBRARY_DATE_SORTS:
        column,descending=LIBRARY_DATE_SORTS[mode]
        for item in items:
            value=library_dates(item)[column]
            if value:known.append((date_bounds(value)[0],item))
            else:unknown.append(item)
        known.sort(key=lambda pair:pair[0],reverse=descending)
        return [item for _,item in known]+unknown
    for item in items:
        century=library_century_key(library_period_data(item))
        if century is None:unknown.append(item)
        else:known.append((century,item))
    known.sort(key=lambda pair:pair[0],reverse=mode=="Siècles décroissants")
    return [item for _,item in known]+unknown


CHANNEL_ID_RE = re.compile(r"UC[\w-]{22}", re.ASCII)


def find_youtube_channels(query):
    from yt_dlp import YoutubeDL
    query = query.strip()
    if not query:
        return {}
    options = dict(quiet=True, extract_flat=True, skip_download=True,
                   socket_timeout=12, retries=1, extractor_retries=1, lazy_playlist=True)
    found = {}
    def add(cid, name, handle=""):
        if CHANNEL_ID_RE.fullmatch(cid or "") and name:
            found.setdefault(cid,(name.strip(),handle or ""))
    if query.startswith(("https://","http://","www.youtube.com/","youtube.com/","m.youtube.com/")):
        url = urlsplit(query if "://" in query else "https://"+query)
        if url.hostname not in ("www.youtube.com","youtube.com","m.youtube.com"):
            return {}
        from urllib.parse import unquote
        parts = unquote(url.path).strip("/").split("/")
        if parts[0].startswith("@"):
            query = parts[0]
        elif parts[0]=="channel" and len(parts)>1 and CHANNEL_ID_RE.fullmatch(parts[1]):
            query = parts[1]
        else:
            return {}
    if query.startswith("@") or CHANNEL_ID_RE.fullmatch(query):
        if query.startswith("@") and not re.fullmatch(r"@[\w.\-·]{1,100}",query):
            return {}
        path = quote(query,safe="@") if query.startswith("@") else "channel/"+query
        with YoutubeDL(dict(options,playlistend=1)) as ydl:
            info=ydl.extract_info("https://www.youtube.com/"+path+"/videos",download=False)
            add(info.get("channel_id") or info.get("id"),info.get("channel") or info.get("uploader") or info.get("title"),info.get("uploader_id"))
        return found
    # Recherche dédiée aux chaînes. En secours, proposer les auteurs de vidéos.
    try:
        response=requests.get("https://www.youtube.com/results",
            params={"search_query":query,"sp":"EgIQAg==","hl":"fr"},
            headers={"User-Agent":"Mozilla/5.0"},timeout=(4,9))
        response.raise_for_status()
        match=re.search(r'\bytInitialData\s*=\s*',response.text)
        if match:
            data,_=json.JSONDecoder().raw_decode(response.text[match.end():].lstrip())
            stack=[data.get("contents",{})]
            while stack and len(found)<12:
                node=stack.pop()
                if isinstance(node,list):
                    stack.extend(reversed(node))
                elif isinstance(node,dict):
                    ch=node.get("channelRenderer") or {}
                    if ch:
                        title=ch.get("title") or {}
                        name=title.get("simpleText") or "".join(x.get("text","") for x in title.get("runs",[]))
                        handle=ch.get("navigationEndpoint",{}).get("browseEndpoint",{}).get("canonicalBaseUrl","").strip("/")
                        add(ch.get("channelId"),name,handle)
                    stack.extend(reversed(list(node.values())))
    except (requests.RequestException,ValueError,TypeError,AttributeError):
        pass
    if not found:
        with YoutubeDL(options) as ydl:
            results=ydl.extract_info("ytsearch20:"+query,download=False)
            for item in results.get("entries",[]):
                if item:
                    add(item.get("channel_id"),item.get("channel") or item.get("uploader"),item.get("uploader_id"))
    return found


def channel_video_allowed(row):
    for key in ("url","webpage_url","original_url"):
        if "/shorts/" in str(row.get(key) or "").lower():
            return False
    title=unicodedata.normalize("NFKD",row.get("title") or "").casefold()
    title="".join(ch for ch in title if not unicodedata.combining(ch)).replace("_"," ")
    if re.search(r"\b(?:shorts?|youtubeshorts|extraits?|excerpts?|teasers?|trailers?|bandes?[\s–—-]+annonces?|best[ -]+of|highlights?|sneak[ -]+peek)\b|(?:^|[#|:(\[–—-])\s*(?:official\s+)?clips?\b|\bclips?\s*$",title):
        return False
    return duration_seconds(row.get("duration")) > 15 * 60


def channel_catalog(channel_id):
    from yt_dlp import YoutubeDL
    if not CHANNEL_ID_RE.fullmatch(channel_id):
        raise ValueError("Identifiant de chaîne invalide.")
    url = f"https://www.youtube.com/channel/{channel_id}/videos"
    opts = dict(extract_flat=True, skip_download=True, quiet=True,
                socket_timeout=20, retries=2, extractor_retries=2,
                ignoreerrors=False, lazy_playlist=True)
    videos = {}
    with YoutubeDL(opts) as ydl:
        data = ydl.extract_info(url, download=False)
        if (data.get("channel_id") or data.get("id")) != channel_id:
            raise ValueError("La chaîne ne correspond pas.")
        for row in data["entries"]:
            if not row or row.get("channel_id") not in (None,"",channel_id):
                continue
            vid = row.get("id") or ""
            title = (row.get("title") or "").strip()
            if not ID_PATTERN.fullmatch(vid) or not title or title.lower() in ("[private video]","[deleted video]"):
                continue
            if row.get("availability") in ("private","premium_only","subscriber_only","needs_auth"):
                continue
            if channel_video_allowed(row):
                videos[vid] = (title,duration_seconds(row.get("duration")))
    return videos


def merge_channel(videos,channel_name):
    with LIBRARY_EXPORT_LOCK:
        library = load_library()
        known = {r["id"]:r for r in library}
        updated = False
        added = []
        stamp = datetime.now().isoformat(timespec="microseconds")
        for vid,(title,duration) in videos.items():
            if vid in known:
                if duration and not duration_seconds(known[vid].get("duration")):
                    known[vid]["duration"]=duration
                    updated=True
                continue
            record = new_record(vid)
            record.update(title=title,channel=channel_name,duration=duration,
                          discovery_pending_analysis=True,saved_at=stamp)
            added.append(record)
        if added or updated:
            export_library_excel(added + library)
        return len(added)


def channel_controls():
    state=st.session_state
    with st.container(border=True):
        query=st.text_input("Rechercher une chaîne YouTube", placeholder="Nom de chaîne, @identifiant ou lien YouTube",key="channel_query",max_chars=200).strip()
        if query!=state.get("channel_last_query"):
            state.pop("channel_choices",None)
            state.pop("channel_notice",None)
            state["channel_last_query"]=query
        if st.button("Rechercher",key="channel_lookup",disabled=not query):
            state.pop("channel_choices",None)
            state.pop("channel_notice",None)
            try:
                with st.spinner("Recherche sur YouTube…"):
                    state["channel_choices"]=find_youtube_channels(query)
            except Exception:
                st.error("Recherche YouTube indisponible. Réessayez avec le lien de la chaîne ou son @identifiant.")
        choices=state.get("channel_choices")
        if choices=={}:
            st.info("Aucune chaîne trouvée. Essayez son @identifiant ou son lien YouTube.")
        if choices:
            cid=st.selectbox("Chaîne à importer",list(choices),
                format_func=lambda k:choices[k][0]+" · "+(choices[k][1] or k))
            name=choices[cid][0]
            st.markdown(f"[Vérifier la chaîne sur YouTube](https://www.youtube.com/channel/{cid})")
            st.caption("Import des vidéos de plus de 15 minutes, hors Shorts et extraits repérés dans les titres. Seules les durées manquantes sont complétées sur les fiches existantes.")
            if st.button("Récupérer tout",type="primary",disabled=writes_blocked()):
                state.pop("channel_notice",None)
                try:
                    with st.spinner("Lecture du catalogue YouTube…"):
                        videos=channel_catalog(cid)
                except Exception as exc:
                    st.error(f"Catalogue indisponible ou vide ({type(exc).__name__}). Aucun ajout.")
                else:
                    try:
                        with st.spinner("Enregistrement dans Excel…"):
                            count=merge_channel(videos,name) if videos else 0
                    except Exception as exc:
                        st.error(f"Enregistrement impossible ({type(exc).__name__}). Réessayez après avoir vérifié le classeur.")
                    else:
                        state["channel_notice"]=(cid,f"{name} · {len(videos)} vidéos retenues · {count} ajoutées · {len(videos)-count} déjà présentes.")
                        st.rerun()
            notice=state.get("channel_notice")
            if notice and notice[0]==cid:
                st.success(notice[1])


@lru_cache(maxsize=384)
def library_search_text(text):
    text=re.sub(r"\[\d{1,3}:\d\d(?::\d\d)?\]", " ", text)
    text=normalized(text).replace("œ","oe").replace("æ","ae")
    return re.sub(r"[\W_]+"," ",text).strip()


@lru_cache(maxsize=2048)
def searchable_dates(value):
    if not value:
        return ()
    variants=[date_label(value),value]
    parts=value.split("-")
    if len(parts)>=2:
        variants.append(parts[1]+"/"+parts[0])
    if len(parts)==3:
        variants.extend(("/".join(reversed(parts)),str(int(parts[2]))+"/"+str(int(parts[1]))+"/"+parts[0],
                         parts[2]+" "+date_label(value).split(" ",1)[1]))
    return tuple(library_search_text(v) for v in variants)


def library_query_terms(query):
    # Une date complète doit correspondre à un même champ.
    months="|".join(normalized(m) for m in MONTHS_FR)
    date_pattern=re.compile(rf"(?<!\w)(?:\d{{4}}[-/.]\d{{1,2}}[-/.]\d{{1,2}}|\d{{1,2}}[-/.]\d{{1,2}}[-/.]\d{{4}}|(?:\d{{1,2}}\s+)?(?:{months})\s+\d{{4}})(?!\w)")
    terms=[]
    for i,piece in enumerate(query.split('"') if query.count('"')%2==0 else [query]):
        if i%2:
            terms.append(library_search_text(piece))
            continue
        piece=normalized(piece)
        start=0
        for match in date_pattern.finditer(piece):
            terms.extend(library_search_text(piece[start:match.start()]).split())
            term=match.group()
            if re.fullmatch(r"[0-9./-]+",term):
                a,b,c=re.split(r"[./-]",term)
                if len(a)==4:
                    a,c=c,a
                term=f"{int(a):02d}/{int(b):02d}/{c}"
            terms.append(library_search_text(term))
            start=match.end()
        terms.extend(library_search_text(piece[start:]).split())
    return sorted(set(terms)-{""})


def library_matches(record,needle,whole=False):
    def contains(text):
        return (" "+needle+" ") in (" "+text+" ") if whole else needle in text
    people=record.get("manual_people")
    if people is None:
        people=record.get("verified_person_details")
        if people is None:
            people=record.get("person_details") or record.get("people") or []
    names=list(people)
    if not record.get("manual_people_exact"):
        names.extend(record.get("ocr_people") or [])
    def name(p):
        return str((p.get("name") if isinstance(p,dict) else p) or "")
    hits=[]
    if contains(library_search_text(record.get("channel") or "")):
        hits.append("Chaîne")
    for label,value in zip(("Date de la vidéo","Mise en ligne YouTube"),library_dates(record)):
        if any(contains(v) for v in searchable_dates(value)):
            hits.append(label)
    if contains(library_search_text(record.get("title") or "")):
        hits.append("Titre")
    if any(contains(part) for part in
           library_search_text_names(tuple(name(p) for p in names))):
        hits.append("Personnes mentionnées")
    for label,field in (("Transcription","transcript"),("Transcription OCR","ocr_transcript")):
        if contains(library_search_text(record.get(field) or "")):
            hits.append(label)
    return hits


@lru_cache(maxsize=384)
def library_search_text_names(names):
    return tuple(library_search_text(n) for n in names)


seen_pattern=r'(?<!\w)[dD][eé]j[aà]\s+vu(?!\w)'

def filter_library(library,query,positions=None):
    query=query.translate(str.maketrans('«»“”','""""'))
    if re.search(seen_pattern,query,re.I):
        library=[r for r in library if is_seen(r["id"],positions)]
        query=re.sub(seen_pattern," ",query,flags=re.I).replace('" "',' ')
    if '"' not in query and library_search_text(query) in {"secret d histoire","secrets d histoire"}:
        query='secrets d histoire'
    if re.match(r"^\s*cha[iî]ne\s*:",query,re.I):
        channel=library_search_text(query.split(":",1)[1])
        if channel=="secret d histoire":channel="secrets d histoire"
        records=[item for item in library if channel in library_search_text(item.get("channel") or "")]
        return records,{item["id"]:["Chaîne"] for item in records}
    terms=library_query_terms(query)
    if not terms:
        return library,{}
    matches={}
    for record in library:
        hits=[]
        for needle in terms:
            fields=library_matches(record,needle,True)
            if not fields:
                break
            hits.extend(fields)
        else:
            matches[record["id"]]=list(dict.fromkeys(hits))
    return [r for r in library if r["id"] in matches],matches


def open_library_item(item):
    clear_dice()
    # L'ouverture repose uniquement sur la fiche locale.
    cancel_discovery_wait()
    st.session_state["analysis_error"]=""
    st.session_state["analysis_input_error"]=""
    set_current(item,restore=True)
    st.session_state["video_url"]=watch_url(item["id"])
    st.rerun()


def clear_dice():
    for key in ("dice_pending","dice_id"):
        st.session_state.pop(key,None)


def pick_unseen(library,positions,previous=None):
    if not positions:
        return None
    pool=[row for row in library if row["id"] in positions and not is_seen(row["id"],positions)]
    if not pool:
        return None
    return random.choice([row for row in pool if row["id"]!=previous] or pool)


def render_library_details(item, matches=None):
    st.markdown(f'<div class="paper-title">{safe(item.get("title") or "Vidéo YouTube")}</div>'
                f'<div class="paper-meta">{safe(item.get("channel") or "Chaîne inconnue")}</div>'+library_dates_html(item),
                unsafe_allow_html=True)
    if matches and item["id"] in matches:
        st.caption("Trouvé dans " + " · ".join(matches[item["id"]]))
    period=library_period_data(item)
    if period.get("label"):
        label=period["label"]+(" · "+period["dates"] if period.get("dates") else "")
        st.markdown(f'<div class="paper-meta" title="{safe(period.get("source",""))}"><strong>{safe(label)}</strong></div>',unsafe_allow_html=True)
    st.markdown(f'<div class="watch-line" role="status" data-watch-id="{safe(item["id"])}" data-seconds="{duration_seconds(item.get("duration"))}" style="color:#bac6ff;font-size:.86rem"></div>',unsafe_allow_html=True)
    st.caption(library_card_caption(item))
    completed=analysis_completion_label(item)
    if completed:st.caption(completed)


def show_dice(library,positions):
    if not positions:
        clear_dice()
        st.info("Impossible de vérifier les vidéos déjà vues dans ce navigateur.")
        return
    previous=st.session_state.get("dice_id")
    if st.session_state.pop("dice_pending",False):
        item=pick_unseen(library,positions,previous)
        if not item:
            clear_dice()
            st.info("Toutes les vidéos de cette sélection sont déjà marquées « Déjà vu ».")
            return
        st.session_state["dice_id"]=item["id"]
    else:
        item=next((x for x in library if x["id"]==previous and not is_seen(previous,positions)),None)
        if not item:
            clear_dice()
            return
    with st.container(border=True):
        image,description,actions=st.columns([1.3,3,1.4],vertical_alignment="center")
        with image:
            st.image(f'https://i.ytimg.com/vi/{item["id"]}/mqdefault.jpg',use_container_width=True)
        with description:
            st.caption("🎲 Suggestion de la bibliothèque")
            render_library_details(item)
        with actions:
            if st.button("Ouvrir",key="dice_open_"+item["id"],type="primary",use_container_width=True):
                open_library_item(item)
            st.button("Fermer",key="dice_close",on_click=clear_dice,use_container_width=True)


def render_library(library):
    if "video_url" in st.session_state:
        st.session_state["video_url"]=st.session_state["video_url"]
    header,dice,sorting=st.columns([3.74,.26,1.6],vertical_alignment="center")
    with header:st.title("Ma bibliothèque")
    with dice:
        if st.button("🎲",key="library_dice",help="Proposer une vidéo non marquée « Déjà vu »",disabled=not library,use_container_width=True):
            st.session_state["dice_pending"]=True
    if not library:
        clear_dice()
    with sorting:
        mode=st.selectbox("Trier la bibliothèque",["Dernière modification","Première modification","Transcription • 0 en premier",*WATCH_SORTS,*LIBRARY_DATE_SORTS,"Siècles croissants","Siècles décroissants"],
                          key="library_sort_mode",label_visibility="collapsed")
    if st.session_state.get("library_save_notice") and not st.session_state.get("excel_pending"):
        st.warning(st.session_state["library_save_notice"])
    if st.session_state.get("analysis_job"):
        analysis_light_poll()
    if not library:
        st.info("Aucune vidéo enregistrée pour le moment.")
    query=st.text_input("Rechercher dans ma bibliothèque",
        placeholder="Titre, chaîne, date, personne, transcription ou « déjà vu »…",key="library_query",
        help="Pour limiter la recherche à une chaîne, tapez chaîne: Secrets d’Histoire. Combinez une chaîne, une date et des mots, par exemple Free Documentary 2025. Les dates de la vidéo et de mise en ligne sont recherchées (12 janvier 2025 ou 12/01/2025). Utilisez « Louis XIV » pour une expression exacte. Accents et majuscules ignorés.")
    positions=None
    drawing=st.session_state.get("dice_pending") or st.session_state.get("dice_id")
    if library and (drawing or mode in WATCH_SORTS or re.search(seen_pattern,query,re.I)):
        positions=library_positions(library)
        if positions is None:
            st.caption("Chargement des positions de lecture de ce navigateur…")
            return
    filtered,matches=filter_library(library,query,positions)
    if drawing:
        if filtered:
            show_dice(filtered,positions)
        else:
            clear_dice()
    if library_search_text(query):
        if filtered:
            st.caption(f"{len(filtered)} résultat(s) sur {len(library)} vidéos")
        else:
            st.info("Aucune vidéo trouvée. Essayez un autre nom ou effacez la recherche.")
    with st.expander("Importer les vidéos d’une chaîne YouTube"):
        channel_controls()
    ordered=sorted_library_items(filtered,mode,positions)
    total=len(ordered)
    page=1
    if total>30:
        pages=(len(ordered)+29)//30
        page=st.number_input(f"Page sur {pages} · 30 vidéos par page",1,pages,1,step=1,
                             key="library_page_"+hashlib.sha256((mode+query+str(pages)).encode()).hexdigest())
    start=(page-1)*30
    ordered=ordered[start:start+30]
    if total and library_search_text(query):
        st.caption(f"Résultats {start+1} à {start+len(ordered)} sur {total} · Page {page} sur {(total+29)//30}")
    for item in ordered:
        with st.container(border=True):
            pic, info, actions = st.columns([1.3, 3, 1.4], vertical_alignment="center")
            with pic:
                st.image(f'https://i.ytimg.com/vi/{item["id"]}/mqdefault.jpg', use_container_width=True)
            with info:
                render_library_details(item, matches)
            with actions:
                if st.button("Ouvrir", key=f'open_{item["id"]}', use_container_width=True):
                    open_library_item(item)
                if st.button("Supprimer", key=f'delete_{item["id"]}', use_container_width=True,
                             disabled=writes_blocked()):
                    try:remove_record(item["id"])
                    except Exception as exc:
                        st.error(f"Suppression impossible. Fermez Excel. {exc}")
                        continue
                    if (st.session_state.current or {}).get("id") == item["id"]:
                        st.session_state.current["saved_at"] = ""
                    st.rerun()


    render_watch_progress()

def restore_playback_video():
    """Un rafraîchissement du navigateur crée parfois une nouvelle session Streamlit."""
    if "video_url" not in st.session_state:
        vid=str(st.query_params.get("video",""))
        if ID_PATTERN.fullmatch(vid):
            st.session_state["video_url"]=watch_url(vid)


def sync_playback_video(vid):
    """L'URL de l'application identifie la vidéo ouverte, sans aucune réécriture Excel."""
    vid=vid if ID_PATTERN.fullmatch(str(vid or "")) else ""
    if vid:
        if st.query_params.get("video")!=vid:st.query_params["video"]=vid
    elif "video" in st.query_params:
        del st.query_params["video"]


def main():
    if "library_query" in st.session_state:
        st.session_state["library_query"]=st.session_state["library_query"]
    configure_excel_backup()
    if GH_STATE["base"] is None:
        github_indicator()
        if GH_STATE.get("error"):
            st.info("Aucune bibliothèque vide ne sera créée à partir d'un fichier invalide. Si GitHub est également endommagé, restaurez une version antérieure du fichier eclaireur_bibliotheque.xlsx avant de réessayer.")
        return
    if GH_STATE.get("recovered_notice"):
        st.success(GH_STATE.pop("recovered_notice"))
    restore_playback_video()
    st.session_state.setdefault("current", None)
    st.session_state.setdefault("revision", 0)
    st.session_state.setdefault("page", "Explorer")
    st.session_state.setdefault("restored_snapshot",False)
    pending_save=st.session_state.get("excel_pending")
    version=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    busy=bool(st.session_state.get("analysis_job") or st.session_state.get("identity_job"))
    refresh=st.session_state.get("ocr_refresh_version")!=version and not busy and not pending_save
    try:
        # Le dernier instantané vérifié reste lisible pendant une écriture longue.
        if busy and "library_snapshot" in st.session_state:
            library=st.session_state["library_snapshot"]
        else:
            if not LIBRARY_XLSX.exists() and GH_STATE.get("count",0)>0:
                raise FileNotFoundError("Classeur local absent : récupérez la copie GitHub vérifiée, sans créer de classeur vide.")
            if refresh:
                migrated=migrate_library()
                if migrated is not None:
                    st.success(f"{migrated} fiche(s) transférée(s) et vérifiée(s) dans eclaireur_bibliotheque.xlsx. La base SQLite originale est intacte.")
                ensure_dictionary_sheet()
                refresh_dictionary()
                refresh_saved_ocr()
                st.session_state["ocr_refresh_version"]=version
            elif not pending_save:
                refresh_dictionary()
            library=load_library()
            st.session_state["library_snapshot"]=library
            st.session_state.pop("excel_read_error",None)
    except ImportError:
        st.error("Installez openpyxl avec python -m pip install openpyxl.")
        return
    except Exception as exc:
        st.session_state["excel_read_error"]=str(exc)[:250]
        st.error("Bibliothèque Excel illisible : "+str(exc)[:250]+". Aucun écrasement.")
        if st.button("Vérifier et récupérer la copie GitHub",key="recover_excel_file",disabled=bool(busy)):
            with LIBRARY_EXPORT_LOCK:sync_excel_backup(startup=True)
            if not GH_STATE.get("error"):
                st.session_state.pop("excel_read_error",None)
                st.session_state.pop("ocr_refresh_version",None)
                st.rerun()
            else:st.warning(GH_STATE["error"])
        if not pending_save and "library_snapshot" not in st.session_state:
            st.info("Conservez le fichier existant. Si la copie GitHub est invalide elle aussi, restaurez un ancien commit contenant un classeur valide.")
            return
        library=st.session_state.get("library_snapshot",[])
        st.warning("Le dernier instantané reste consultable. Les sauvegardes sont suspendues jusqu'à récupération du classeur.")
    if not busy and not st.session_state.get("excel_read_error") and not GH_STATE.get("error") and not GH_STATE.get("backup_running"):
        try:
            if GH_STATE.get("verified")!=git_excel_id(LIBRARY_XLSX.read_bytes()):schedule_excel_backup()
        except OSError:pass
    if pending_save:
        # Compatibilité avec une fiche en attente créée avant cette version.
        st.session_state.setdefault("excel_pending_error",st.session_state.get("library_save_notice",""))
        try:live_id=video_id(st.session_state.get("video_url",""))
        except (ValueError,UnicodeError):live_id=""
        if live_id==pending_save["id"]:
            st.session_state.current=pending_save
            st.session_state.restored_snapshot=True
    if refresh and st.session_state.current:
        current=st.session_state.current
        st.session_state.current=next((x for x in library if x["id"]==current["id"]),current)
        st.session_state.revision+=1
    if not st.session_state.get("discovery_warmed"):
        discovery_snapshot(refresh=True)
        st.session_state["discovery_warmed"]=True
    pending=st.session_state.pop("discovery_pending",None)
    if pending and not pending_save and not st.session_state.get("excel_read_error") and st.session_state.page=="Explorer":
        apply_discovered_video(pending)
        library=load_library()
    brand, nav = st.columns([3, 2], vertical_alignment="center")
    with brand:
        github_indicator(show_brand=True)
    with nav:
        home, a, b = st.columns([1,1,1.35])
        is_home=st.session_state.page=="Explorer" and not st.session_state.get("video_url","").strip()
        home.button("Accueil",use_container_width=True,
                    type="primary" if is_home else "secondary",on_click=go_home)
        a.button("Explorer",use_container_width=True,
                 type="primary" if st.session_state.page=="Explorer" and not is_home else "secondary",
                 disabled=bool(st.session_state.get("discovery_waiting")),on_click=request_discovery)
        b.button(f"Bibliothèque · {len(library)}",use_container_width=True,
                 type="primary" if st.session_state.page == "Bibliothèque" else "secondary",
                 on_click=go_library)

    render_pending_save()
    if st.session_state.page == "Bibliothèque":
        sync_playback_video("")
        render_library(library)
        return

    left, right = st.columns([6, 1], vertical_alignment="bottom")
    with left:
        link = st.text_input("Lien YouTube", placeholder="https://www.youtube.com/watch?v=…",
                             label_visibility="collapsed", key="video_url",on_change=cancel_discovery_wait)
    with right:
        st.button("Analyser", use_container_width=True, type="primary",
                  disabled=writes_blocked(), on_click=submit_analysis)
    st.markdown("<style>.st-key-metadata_signal,.st-key-ocr_signal,.st-key-transcript_signal,.st-key-identity_signal{position:absolute!important;width:1px!important;height:1px!important;overflow:hidden!important;opacity:0;pointer-events:none}</style>",unsafe_allow_html=True)
    st.text_input("Signal du lecteur",key="ocr_signal",on_change=submit_manual_ocr,args=(True,),disabled=writes_blocked(),label_visibility="collapsed")
    st.text_input("Dates de la fiche",key="metadata_signal",on_change=submit_metadata,disabled=writes_blocked(),label_visibility="collapsed")
    identity_signal_panel()
    try:
        preview_id=video_id(link)
    except (ValueError,UnicodeError):
        preview_id=""
    sync_playback_video(preview_id)
    if preview_id!=st.session_state.get("last_preview_id"):
        st.session_state["last_preview_id"]=preview_id
        saved=pending_record_for(preview_id) or next((x for x in library if x["id"]==preview_id),None)
        if saved is not None:
            set_current(saved,restore=True)
    if st.session_state.get("discovery_waiting"):
        discovery_light_poll()
    if st.session_state.get("discovery_error"):
        st.caption(st.session_state["discovery_error"])
    if st.session_state.get("analysis_input_error") and not preview_id:
        st.error(st.session_state["analysis_input_error"])
    st.markdown("<style>.st-key-caption_import_trigger{display:none!important}</style>",unsafe_allow_html=True)
    if st.button("Ouvrir la fenêtre d’import",key="caption_import_trigger",disabled=writes_blocked()):
        caption_rescue(preview_id)
    # Le lecteur est un composant invariant, hors du fragment de résultats.
    # Son srcdoc ne change pas lorsque l'analyse se termine.
    progress_slot=st.container(key="analysis_progress_slot")
    result_panel_slot=st.container(key="result_panel_slot")
    import streamlit.components.v1 as components
    with st.container(key="dashboard_full"):
        # Ce srcdoc reste invariant, les modifications ne font que mettre à jour
        # ses nœuds. Sur le premier rendu d'une fiche connue, fournir les données
        # existantes au lieu d'un écran « Cliquez sur Analyser ».
        if "dashboard_bootstrap" not in st.session_state:
            current=st.session_state.get("current")
            if current and current.get("id")==preview_id:
                st.session_state["dashboard_bootstrap"]=compact_dashboard_html(current,display_people(current),preview=False)
            else:
                st.session_state["dashboard_bootstrap"]=compact_dashboard_html(new_record(""),[],preview=True)
        components.html(st.session_state["dashboard_bootstrap"],height=700,scrolling=False)
    with result_panel_slot:
        result_slot=st.empty()
        with result_slot.container():
            analysis_result_panel()
    if st.session_state.get("analysis_job") and st.session_state["analysis_job"].get("kind")!="transcript_edit":
        with progress_slot:
            analysis_light_poll()


if __name__ == "__main__":
    if len(sys.argv)==4 and sys.argv[1]=="--capture-ocr":
        try:
            vid,sec=sys.argv[2],int(sys.argv[3])
            if not ID_PATTERN.fullmatch(vid) or sec<0:raise ValueError("Position ou vidéo invalide.")
            stats={}
            txt,people=run_visual_ocr({"id":vid},"",0,lambda *a,**kw:None,start=sec,end=sec,stats=stats)
            payload={"result":[txt,people,stats]}
        except Exception as exc:
            payload={"error":type(exc).__name__+" — "+str(exc)[:160]}
        print("OCR_RESULT="+json.dumps(payload,ensure_ascii=True),flush=True)
    elif len(sys.argv) == 2 and sys.argv[1] == "--ner-worker":
        try:print(json.dumps(nlp_entities_worker(json.load(sys.stdin)),ensure_ascii=True))
        except Exception:print("[]")
    elif len(sys.argv) in (2,3) and sys.argv[1] == "--google-people":
        def report_google_progress(done,total):
            if len(sys.argv)!=3:return
            try:Path(sys.argv[2]).write_text(f"{done}/{total}",encoding="ascii")
            except OSError:pass
        try:
            print(json.dumps(google_people_worker(json.load(sys.stdin),report_google_progress),ensure_ascii=True))
        except Exception as exc:
            print(json.dumps({"results":{},"error":f"Google/Selenium indisponible ({type(exc).__name__})"},ensure_ascii=True))
    elif len(sys.argv) == 2 and sys.argv[1] == "--youtube-related":
        try:
            print(json.dumps(related_browser_worker(json.load(sys.stdin)), ensure_ascii=True))
        except Exception as exc:
            print(json.dumps({"error": f"Recherche Selenium indisponible ({type(exc).__name__})."}, ensure_ascii=True))
    elif len(sys.argv) == 3 and sys.argv[1] == "--youtube-browser":
        try:
            print(json.dumps(browser_worker(sys.argv[2]), ensure_ascii=True))
        except ModuleNotFoundError as exc:
            print(json.dumps({"note": f"Module manquant : {exc.name}. Installez Selenium avec python -m pip install -U selenium."}, ensure_ascii=True))
        except Exception as exc:
            kind = type(exc).__name__
            detail = str(exc).split("Stacktrace:")[0].strip()[:350]
            if kind in {"NoSuchDriverException", "SessionNotCreatedException"}:
                note = "Chrome ou ChromeDriver indisponible. Installez/actualisez Google Chrome et Selenium ; Selenium Manager gère le pilote."
            else:
                note = f"Selenium : {kind}. Vérifiez la connexion et les sous-titres."
            print(json.dumps({"note": f"{note} ({detail})"}, ensure_ascii=True))
    else:
        main()
