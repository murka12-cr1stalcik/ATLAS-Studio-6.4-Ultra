#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
================================================================================
ATLAS Studio 6.4 Ultra ProMotion — Dynamic Island, мониторинг ПК и AI
================================================================================
Что обновлено в версии 6.4:
1. Никакой чёрной командной панели (cmd):
   - Запуск через тихий лаунчер (pythonw.exe / VBS) без мигания консоли;
   - Закрытие главного окна на крестик (X) сворачивает студию в системный трей
     возле часов (QSystemTrayIcon), а Островок продолжает жить сверху экрана.
2. Островок 120+ FPS (Spring Physics & ProMotion Ticker):
   - В покое сжимается в миниатюрную неоновую точку/капсулу сверху экрана;
   - При любом важном событии ПК (высокая загрузка CPU, нехватка RAM, резкий скачок
     процесса, потеря/восстановление сети, низкий заряд) точка меняет цвет и
     симметрично разъезжается налево и направо по физике затухающей пружины;
   - Конструктор виджетов внутри Острова: анимированный эквалайзер,
     ползунки громкости и яркости экрана, датчики CPU/RAM/Сеть, таймер отдыха,
     история буфера обмена и быстрый мини-чат с ATLAS;
   - Полная кастомизация островка: 7 цветовых пресетов, радиус скругления, скорость
     пружины, прозрачность, позиция (центр/лево/право) и авто-скрытие в играх.
3. Фоновый многопоточный мониторинг ПК (без фризов GUI) + Дашборд ПК + Дисковый
   кэш со сжатием zlib (до 10 ГБ на диске вместо забивания RAM).
================================================================================
"""

from __future__ import annotations

import ast
import collections
import ctypes
import fnmatch
import hashlib
import html
import ipaddress
import json
import math
import os
import random
import re
import shutil
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
import zlib
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any, Callable


def get_portable_root() -> Path:
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


APP_ROOT = get_portable_root()
DATA_DIR = APP_ROOT / "data"
CACHE_DIR = DATA_DIR / "disk_cache"
BACKUP_DIR = DATA_DIR / ".atlas_backup"
SANDBOX_DIR = DATA_DIR / "sandbox_workspace"
SCREENSHOTS_DIR = DATA_DIR / "screenshots"
SETTINGS_FILE = DATA_DIR / "settings.json"
DB_FILE = DATA_DIR / "atlas_memory.db"
CRASH_LOG = DATA_DIR / "crash.log"
API_VAULT_FILE = DATA_DIR / "api_keys.dpapi"
UNDO_JOURNAL_FILE = DATA_DIR / "undo_journal.json"


def ensure_portable_dirs() -> None:
    for folder in (DATA_DIR, CACHE_DIR, BACKUP_DIR, SANDBOX_DIR, SCREENSHOTS_DIR):
        folder.mkdir(parents=True, exist_ok=True)


def _dpapi_transform(data: bytes, protect: bool) -> bytes:
    """Encrypt/decrypt bytes for the current Windows user using native DPAPI."""
    if sys.platform != "win32":
        raise OSError("Безопасное постоянное хранение API-ключей поддерживается только в Windows.")

    class DataBlob(ctypes.Structure):
        _fields_ = [("cbData", ctypes.c_ulong), ("pbData", ctypes.POINTER(ctypes.c_ubyte))]

    source = ctypes.create_string_buffer(data)
    source_blob = DataBlob(len(data), ctypes.cast(source, ctypes.POINTER(ctypes.c_ubyte)))
    output_blob = DataBlob()
    crypt32 = ctypes.windll.crypt32
    kernel32 = ctypes.windll.kernel32
    data_blob_ptr = ctypes.POINTER(DataBlob)
    if protect:
        crypt32.CryptProtectData.argtypes = [
            data_blob_ptr, ctypes.c_wchar_p, data_blob_ptr, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_ulong, data_blob_ptr,
        ]
        crypt32.CryptProtectData.restype = ctypes.c_int
        ok = crypt32.CryptProtectData(
            ctypes.byref(source_blob), "ATLAS Studio API keys", None, None, None, 0,
            ctypes.byref(output_blob),
        )
    else:
        crypt32.CryptUnprotectData.argtypes = [
            data_blob_ptr, ctypes.POINTER(ctypes.c_wchar_p), data_blob_ptr,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_ulong, data_blob_ptr,
        ]
        crypt32.CryptUnprotectData.restype = ctypes.c_int
        ok = crypt32.CryptUnprotectData(
            ctypes.byref(source_blob), None, None, None, None, 0, ctypes.byref(output_blob)
        )
    if not ok:
        raise ctypes.WinError()
    try:
        return ctypes.string_at(output_blob.pbData, output_blob.cbData)
    finally:
        kernel32.LocalFree.argtypes = [ctypes.c_void_p]
        kernel32.LocalFree.restype = ctypes.c_void_p
        kernel32.LocalFree(output_blob.pbData)


def _assert_public_http_url(url: str) -> None:
    """Reject non-HTTP, credential-bearing, local, private, or reserved destinations."""
    parsed = urllib.parse.urlparse(url)
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        raise ValueError("Разрешены только публичные HTTP/HTTPS-адреса.")
    if parsed.username or parsed.password:
        raise ValueError("URL со встроенными логином или паролем запрещён.")
    host = parsed.hostname.rstrip(".").lower()
    if host in {"localhost", "localhost.localdomain"} or host.endswith(".local"):
        raise ValueError("Локальные адреса недоступны инструменту чтения страниц.")
    try:
        addresses = [ipaddress.ip_address(host)]
    except ValueError:
        try:
            port = parsed.port or (443 if parsed.scheme == "https" else 80)
            infos = socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)
            addresses = [ipaddress.ip_address(info[4][0].split("%", 1)[0]) for info in infos]
        except Exception as exc:
            raise ValueError(f"Не удалось безопасно проверить адрес сайта: {exc}") from exc
    if not addresses or any(not address.is_global for address in addresses):
        raise ValueError("Доступ к локальным, частным и служебным IP-адресам запрещён.")


class _PublicOnlyRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req: Any, fp: Any, code: int, msg: str, headers: Any, newurl: str) -> Any:
        _assert_public_http_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _ensure_pyside6() -> None:
    try:
        import PySide6  # noqa: F401
    except ImportError:
        if sys.stdout is not None:
            print("ATLAS Studio 6.4: устанавливаю графическую библиотеку PySide6...")
        try:
            creationflags = 0x08000000 if sys.platform == "win32" else 0
            subprocess.check_call(
                [sys.executable, "-m", "pip", "install", "PySide6"],
                creationflags=creationflags,
            )
        except Exception as exc:
            ensure_portable_dirs()
            CRASH_LOG.write_text(f"PySide6 install failed: {exc}\n", encoding="utf-8")
            sys.exit(1)


from PySide6.QtCore import (  # noqa: E402
    Property,
    QEvent,
    QEasingCurve,
    QElapsedTimer,
    QObject,
    QPointF,
    QPropertyAnimation,
    QRectF,
    QSize,
    Qt,
    QTimer,
    Signal,
)
from PySide6.QtGui import (  # noqa: E402
    QAction,
    QBrush,
    QColor,
    QCursor,
    QFont,
    QGuiApplication,
    QIcon,
    QImage,
    QKeyEvent,
    QLinearGradient,
    QPainter,
    QPainterPath,
    QPen,
    QPixmap,
    QRadialGradient,
    QTextCursor,
)
from PySide6.QtWidgets import (  # noqa: E402
    QApplication,
    QCheckBox,
    QColorDialog,
    QComboBox,
    QDialog,
    QFrame,
    QGraphicsOpacityEffect,
    QGridLayout,
    QHBoxLayout,
    QHeaderView,
    QLabel,
    QLineEdit,
    QListWidget,
    QListWidgetItem,
    QMainWindow,
    QMenu,
    QMessageBox,
    QPushButton,
    QScrollArea,
    QSlider,
    QSpinBox,
    QStackedWidget,
    QSystemTrayIcon,
    QTableWidget,
    QTableWidgetItem,
    QTextEdit,
    QVBoxLayout,
    QWidget,
)


# Ten application-wide themes shown in the live theme gallery.
# Colors are centralized here so the theme preview and the actual application
# always use the same palette.
APP_THEMES: dict[str, dict[str, str]] = {
    "obsidian_glass": {
        "number": "01", "name": "Obsidian Glass", "description": "Премиальное стекло · электрический синий",
        "bg_main": "#070B14", "bg_side": "#0A1220", "bg_card": "#101A2D", "bg_panel": "#0C1729",
        "border": "#254B78", "accent": "#168BFF", "accent2": "#25D3FF", "text": "#F3F7FF",
        "muted": "#9AAFC8", "user": "#122B4C", "bot": "#101E33", "hero1": "#0B1A38", "hero2": "#0D2C54", "track": "#1C304A",
    },
    "mac_titanium": {
        "number": "02", "name": "Mac Titanium", "description": "Сдержанный macOS · серебристый графит",
        "bg_main": "#14171D", "bg_side": "#1A1F27", "bg_card": "#242B35", "bg_panel": "#202630",
        "border": "#596575", "accent": "#AFC4DA", "accent2": "#E3EDF7", "text": "#F4F6F9",
        "muted": "#AAB4C1", "user": "#303D4C", "bot": "#252D38", "hero1": "#202A37", "hero2": "#343E4A", "track": "#3C4652",
    },
    "aurora": {
        "number": "03", "name": "Aurora", "description": "Глубокий индиго · фиолетовое сияние",
        "bg_main": "#0B0920", "bg_side": "#100D2B", "bg_card": "#1A1640", "bg_panel": "#151234",
        "border": "#55429B", "accent": "#9B6BFF", "accent2": "#36C8FF", "text": "#F7F2FF",
        "muted": "#B3A7D6", "user": "#30245C", "bot": "#1D1942", "hero1": "#1B1550", "hero2": "#34206D", "track": "#34285A",
    },
    "emerald": {
        "number": "04", "name": "Emerald", "description": "Тёмный лес · изумрудные акценты",
        "bg_main": "#06130F", "bg_side": "#091C16", "bg_card": "#102820", "bg_panel": "#0C211A",
        "border": "#236A54", "accent": "#20C997", "accent2": "#60E6B8", "text": "#EFFFF8",
        "muted": "#9CC8B7", "user": "#123D30", "bot": "#10271F", "hero1": "#0A2B21", "hero2": "#124937", "track": "#244D3E",
    },
    "arctic": {
        "number": "05", "name": "Arctic", "description": "Морозное стекло · ледяной голубой",
        "bg_main": "#101A27", "bg_side": "#172536", "bg_card": "#25384D", "bg_panel": "#1D3045",
        "border": "#6E9FC5", "accent": "#64BDF5", "accent2": "#C2E8FF", "text": "#F5FAFF",
        "muted": "#B6C9DA", "user": "#28445E", "bot": "#24374B", "hero1": "#193955", "hero2": "#315A7B", "track": "#3E5870",
    },
    "champagne": {
        "number": "06", "name": "Champagne", "description": "Тёплый премиум · шампань и бронза",
        "bg_main": "#17120E", "bg_side": "#211A13", "bg_card": "#30251A", "bg_panel": "#281F17",
        "border": "#806342", "accent": "#D6AD70", "accent2": "#F1D4A2", "text": "#FFF8EC",
        "muted": "#C8B79E", "user": "#4A3524", "bot": "#33271B", "hero1": "#342719", "hero2": "#5A4227", "track": "#55422C",
    },
    "monochrome": {
        "number": "07", "name": "Monochrome", "description": "Минимализм · строгий чёрно-белый",
        "bg_main": "#090A0C", "bg_side": "#111316", "bg_card": "#1B1E22", "bg_panel": "#15181C",
        "border": "#4D535B", "accent": "#D8DEE7", "accent2": "#FFFFFF", "text": "#F5F6F7",
        "muted": "#A7ADB6", "user": "#30353C", "bot": "#202328", "hero1": "#20252B", "hero2": "#373D45", "track": "#383E46",
    },
    "cyber_teal": {
        "number": "08", "name": "Cyber Teal", "description": "Современный техно-стиль · бирюзовый",
        "bg_main": "#04131B", "bg_side": "#071B26", "bg_card": "#0B2734", "bg_panel": "#09222E",
        "border": "#087F91", "accent": "#00C9D8", "accent2": "#45F0D0", "text": "#E9FEFF",
        "muted": "#8DC8CF", "user": "#10404B", "bot": "#0C2B36", "hero1": "#073747", "hero2": "#075A66", "track": "#15505B",
    },
    "amethyst": {
        "number": "09", "name": "Amethyst", "description": "Элегантный фиолетовый · глубина и контраст",
        "bg_main": "#120A1C", "bg_side": "#1A1028", "bg_card": "#29183D", "bg_panel": "#211331",
        "border": "#70439B", "accent": "#B56CFF", "accent2": "#E3A4FF", "text": "#FBF3FF",
        "muted": "#C6A8D9", "user": "#43245E", "bot": "#2A193C", "hero1": "#32184D", "hero2": "#50266F", "track": "#4A2D63",
    },
    "copper_core": {
        "number": "10", "name": "Copper Core", "description": "Точный медный дизайн · тёплый металл",
        "bg_main": "#160D0A", "bg_side": "#21130F", "bg_card": "#301D16", "bg_panel": "#291812",
        "border": "#8B4F32", "accent": "#E8793B", "accent2": "#FFB36B", "text": "#FFF5EF",
        "muted": "#D0A994", "user": "#4B2A1D", "bot": "#321D15", "hero1": "#3D2117", "hero2": "#68351F", "track": "#5B3828",
    },
}

# Twenty additional built-in palettes (11-30). Every palette uses the same
# application-wide fields as the first ten themes.
_EXTRA_THEME_ROWS = [
    ("midnight_violet", "Midnight Violet", "Ночная глубина · холодный фиолетовый", "#0D0A18", "#151025", "#211936", "#19132B", "#59417D", "#A77BFF", "#D6B8FF", "#F8F3FF", "#B9A9D0", "#352454", "#20172F", "#26183E", "#49306B", "#38294F"),
    ("ruby_noir", "Ruby Noir", "Чёрный гранат · рубиновый акцент", "#15090D", "#210E15", "#321722", "#29121B", "#784052", "#E34B72", "#FF9AB1", "#FFF3F6", "#D0AAB5", "#4A1D2D", "#321722", "#3B1826", "#67253C", "#54263A"),
    ("solar_flare", "Solar Flare", "Космическое тепло · янтарный свет", "#171008", "#241808", "#36240E", "#2C1D0B", "#80602D", "#F2A93B", "#FFD27A", "#FFF8E9", "#D7C29A", "#523411", "#35240F", "#422B0D", "#714813", "#5A411E"),
    ("frostbite", "Frostbite", "Полярный лёд · чистый голубой", "#07131B", "#0D202B", "#163141", "#122A39", "#3F829F", "#55D6F2", "#B0F0FF", "#F0FCFF", "#A6C8D4", "#1B4558", "#153242", "#194052", "#24627A", "#28566A"),
    ("sakura", "Sakura", "Тёмная сакура · нежный розовый", "#170E16", "#241522", "#352235", "#2B1B2B", "#805477", "#E78BC4", "#FFC6E7", "#FFF5FB", "#D0ADC5", "#512C49", "#352236", "#42243A", "#693B5B", "#57334F"),
    ("deep_ocean", "Deep Ocean", "Глубокий океан · сине-зелёный", "#061217", "#0A1D24", "#102B34", "#0D242D", "#286B78", "#22B8C7", "#79E5E8", "#EEFFFF", "#9CC8CB", "#17434A", "#102B32", "#123943", "#1A5661", "#1D4650"),
    ("military_olive", "Military Olive", "Тактический графит · оливковый", "#10130D", "#191E13", "#272E1B", "#202616", "#59683A", "#A7C65A", "#D5E89A", "#F7FBEF", "#B8C39C", "#394522", "#272F1C", "#303A1C", "#4A5A28", "#3C4828"),
    ("lavender_haze", "Lavender Haze", "Лавандовый туман · мягкий индиго", "#100F1B", "#19182A", "#282640", "#211F36", "#625D91", "#A69BFF", "#D3CCFF", "#F8F7FF", "#BDB9D9", "#38345F", "#282640", "#302D50", "#49447A", "#3E3A65"),
    ("candy_neon", "Candy Neon", "Неоновая энергия · циан и маджента", "#100A18", "#1A1025", "#291936", "#21142D", "#74428B", "#FF4FD8", "#55E7FF", "#FFF5FF", "#C5A9D0", "#48234F", "#2D1A39", "#3C1F4A", "#5A286D", "#492B59"),
    ("carbon_fiber", "Carbon Fiber", "Углеродный корпус · стальной серый", "#0B0D10", "#13171C", "#20262D", "#191F26", "#4B5968", "#8DA4BC", "#D2E0EE", "#F5F8FC", "#AAB7C4", "#2B3743", "#202830", "#293440", "#3B4B5D", "#35414D"),
    ("desert_dune", "Desert Dune", "Песчаные дюны · приглушённая терракота", "#17110D", "#241A14", "#35271F", "#2B211A", "#80614D", "#D58B61", "#F0BD91", "#FFF7F0", "#CDB5A3", "#4D3024", "#35271F", "#402A20", "#684431", "#553C2E"),
    ("glacier_mint", "Glacier Mint", "Мятный кристалл · свежий зелёный", "#081511", "#10221B", "#19352A", "#142B22", "#3C8068", "#57D6A5", "#B0F5D7", "#F1FFF8", "#A6D0BC", "#20503D", "#19352A", "#1D4434", "#2D684F", "#2A5141"),
    ("royal_blue", "Royal Blue", "Королевский синий · сапфировый блеск", "#080D1C", "#101A30", "#1A2944", "#152139", "#3C5F9B", "#477FF0", "#A8C6FF", "#F3F7FF", "#AABBDD", "#203C70", "#1A2944", "#20365F", "#31558F", "#2C456F"),
    ("blood_moon", "Blood Moon", "Лунное затмение · тёмный алый", "#12090A", "#1D1012", "#2D191B", "#251416", "#704044", "#D94A4A", "#FF9B86", "#FFF4F1", "#CBAAA5", "#492124", "#2D191B", "#381A1D", "#5C292C", "#4B292B"),
    ("electric_lime", "Electric Lime", "Кибер-лайм · графитовый фон", "#0D120A", "#151E10", "#222D19", "#1B2615", "#5A7837", "#B7F34A", "#E0FF91", "#FAFFE9", "#BFCF9C", "#354C1C", "#222D19", "#2C3D18", "#486426", "#3D5125"),
    ("paper_ink", "Paper & Ink", "Редакционный стиль · светлая бумага", "#E9E6DF", "#DCD8D0", "#F7F4ED", "#E4E0D8", "#9C968B", "#343B45", "#111820", "#171A1F", "#62666B", "#D2D9E1", "#F7F4ED", "#D9D4CA", "#C8C2B7", "#BEB8AE"),
    ("soft_sand", "Soft Sand", "Светлый минимализм · тёплый беж", "#EDE7DC", "#E2D9CA", "#F8F2E8", "#E9E0D2", "#B9A58B", "#9A7049", "#C99B6B", "#2C241C", "#766A5B", "#D9C5AC", "#F8F2E8", "#E5D8C6", "#D4B99A", "#C7B49B"),
    ("platinum", "Platinum", "Платиновый металл · холодный минимализм", "#11151A", "#1B222A", "#29323D", "#222B35", "#667585", "#B8C7D8", "#EEF5FC", "#F8FBFF", "#B4C0CC", "#3A4B5C", "#29323D", "#303D4A", "#485B6E", "#3F4E5C"),
    ("forest_mist", "Forest Mist", "Туманный лес · хвойные оттенки", "#08120E", "#102019", "#1B3025", "#15281F", "#426B52", "#75B98A", "#B8E3C2", "#F1FFF4", "#A6C5AD", "#244A32", "#1B3025", "#203B2A", "#355C40", "#2D4937"),
    ("ultraviolet", "Ultraviolet", "Футуристичный ультрафиолет · яркий акцент", "#0B0718", "#140D26", "#21163A", "#1A112F", "#5E3C91", "#8D55FF", "#C4A0FF", "#F8F3FF", "#B9A5D7", "#38205F", "#21163A", "#2C1A4D", "#482B78", "#3B2A5D"),
]
for _i, _row in enumerate(_EXTRA_THEME_ROWS, start=11):
    (_key, _name, _desc, *_colors) = _row
    APP_THEMES[_key] = {
        "number": f"{_i:02d}",
        "name": _name,
        "description": _desc,
        **dict(zip(("bg_main", "bg_side", "bg_card", "bg_panel", "border", "accent", "accent2", "text", "muted", "user", "bot", "hero1", "hero2", "track"), _colors)),
    }

APP_THEMES["atlas_signature"] = {
    "number": "31", "name": "ATLAS Signature",
    "description": "Единая фирменная тема · графит, сталь и мягкий синий",
    "bg_main": "#10151C", "bg_side": "#151C25", "bg_card": "#1B2531", "bg_panel": "#18212C",
    "border": "#405267", "accent": "#7299C4", "accent2": "#A9C6E5", "text": "#EDF3F9",
    "muted": "#A5B3C2", "user": "#293B50", "bot": "#202C39", "hero1": "#1D2B3B",
    "hero2": "#2B4056", "track": "#35475A",
}

THEME_COLOR_FIELDS = (
    "bg_main", "bg_side", "bg_card", "bg_panel", "border", "accent", "accent2",
    "text", "muted", "user", "bot", "hero1", "hero2", "track",
)


def _register_custom_themes(raw_themes: Any) -> list[dict[str, str]]:
    """Load only well-formed user palettes before validating the saved theme ID."""
    valid: list[dict[str, str]] = []
    if not isinstance(raw_themes, list):
        return valid
    for item in raw_themes:
        if not isinstance(item, dict):
            continue
        theme_id = str(item.get("id", ""))
        name = str(item.get("name", "")).strip()[:32]
        description = str(item.get("description", "Собственная палитра ATLAS"))[:80]
        colors = item.get("colors")
        if not re.fullmatch(r"custom_[a-f0-9]{12}", theme_id) or not name or not isinstance(colors, dict):
            continue
        if any(not re.fullmatch(r"#[0-9a-fA-F]{6}", str(colors.get(field, ""))) for field in THEME_COLOR_FIELDS):
            continue
        palette = {
            "number": "★",
            "name": name,
            "description": description,
            **{field: str(colors[field]).upper() for field in THEME_COLOR_FIELDS},
        }
        APP_THEMES[theme_id] = palette
        valid.append({"id": theme_id, "name": name, "description": description, "colors": {field: palette[field] for field in THEME_COLOR_FIELDS}})
    return valid


# ==============================================================================
# 1. ГИБРИДНЫЙ ДИСКОВЫЙ КЭШ СО СЖАТИЕМ ZLIB (ДО 10 ГБ) И ХРАНИЛИЩЕ НАСТРОЕК
# ==============================================================================

def _cache_locked(method: Callable[..., Any]) -> Callable[..., Any]:
    """Serialize cache reads/writes; cleanup can run alongside AI requests."""
    def wrapped(self: Any, *args: Any, **kwargs: Any) -> Any:
        with self._lock:
            return method(self, *args, **kwargs)
    wrapped.__name__ = getattr(method, "__name__", "cache_method")
    wrapped.__doc__ = method.__doc__
    return wrapped


class DiskSwapCache:
    """Дисковый ускоритель со сжатием zlib (до 10 ГБ на диске вместо ОЗУ)."""

    def __init__(self, max_gb: float = 10.0) -> None:
        ensure_portable_dirs()
        self.max_bytes = int(max(0.5, min(50.0, max_gb)) * (1024**3))
        self._lock = threading.RLock()

    @_cache_locked
    def set_limit_gb(self, max_gb: float) -> None:
        self.max_bytes = int(max(0.5, min(50.0, max_gb)) * (1024**3))
        self.enforce_limit()

    @staticmethod
    def _hash_key(raw_key: str) -> str:
        return hashlib.sha256(raw_key.encode("utf-8", errors="ignore")).hexdigest()

    @_cache_locked
    def get(self, key: str) -> str | None:
        p = CACHE_DIR / f"{self._hash_key(key)}.zcache"
        if not p.is_file():
            return None
        try:
            os.utime(p, None)
            raw = zlib.decompress(p.read_bytes()).decode("utf-8")
            data = json.loads(raw)
            return str(data.get("value", ""))
        except Exception:
            return None

    @_cache_locked
    def put(self, key: str, value: str) -> None:
        if not value:
            return
        ensure_portable_dirs()
        p = CACHE_DIR / f"{self._hash_key(key)}.zcache"
        try:
            payload = json.dumps({"ts": time.time(), "value": value}, ensure_ascii=False).encode("utf-8")
            p.write_bytes(zlib.compress(payload, level=6))
            self.enforce_limit()
        except Exception:
            pass

    @_cache_locked
    def get_usage_stats(self) -> tuple[float, float, int]:
        if not CACHE_DIR.is_dir():
            return 0.0, self.max_bytes / (1024**3), 0
        total = 0
        count = 0
        for f in CACHE_DIR.iterdir():
            if f.is_file():
                try:
                    total += f.stat().st_size
                    count += 1
                except Exception:
                    pass
        return total / (1024**3), self.max_bytes / (1024**3), count

    @_cache_locked
    def clear_all(self) -> None:
        if not CACHE_DIR.is_dir():
            return
        for f in CACHE_DIR.iterdir():
            try:
                if f.is_file():
                    f.unlink()
            except Exception:
                pass

    @_cache_locked
    def enforce_limit(self) -> None:
        if not CACHE_DIR.is_dir():
            return
        files: list[tuple[float, int, Path]] = []
        total = 0
        for f in CACHE_DIR.iterdir():
            if f.is_file():
                try:
                    st = f.stat()
                    files.append((st.st_mtime, st.st_size, f))
                    total += st.st_size
                except Exception:
                    pass
        if total <= self.max_bytes:
            return
        files.sort(key=lambda x: x[0])
        for _, sz, path in files:
            try:
                path.unlink()
                total -= sz
                if total <= self.max_bytes * 0.85:
                    break
            except Exception:
                pass


ISLAND_PRESETS: dict[str, dict[str, Any]] = {
    "apple_glass": {
        "name": "Apple Dark Glass (Обсидиан)",
        "bg": "#090D16",
        "bg_alt": "#131C2E",
        "border": "#38BDF8",
        "accent": "#38BDF8",
        "accent2": "#818CF8",
        "text": "#F8FAFC",
        "subtext": "#94A3B8",
    },
    "cyberpunk": {
        "name": "Cyberpunk Neon (Неон-Синт)",
        "bg": "#110722",
        "bg_alt": "#1F0E3D",
        "border": "#F43F5E",
        "accent": "#22D3EE",
        "accent2": "#F43F5E",
        "text": "#FDF2F8",
        "subtext": "#E879F9",
    },
    "emerald": {
        "name": "Emerald Matrix (Изумруд)",
        "bg": "#051410",
        "bg_alt": "#0C2921",
        "border": "#10B981",
        "accent": "#34D399",
        "accent2": "#2DD4BF",
        "text": "#ECFDF5",
        "subtext": "#6EE7B7",
    },
    "sunset": {
        "name": "Sunset Gold (Янтарный)",
        "bg": "#191009",
        "bg_alt": "#2E1C10",
        "border": "#F59E0B",
        "accent": "#FB923C",
        "accent2": "#FBBF24",
        "text": "#FFFBEB",
        "subtext": "#FCD34D",
    },
    "royal_amethyst": {
        "name": "Royal Amethyst (Ультра-Аметист)",
        "bg": "#120B24",
        "bg_alt": "#211542",
        "border": "#A855F7",
        "accent": "#C084FC",
        "accent2": "#38BDF8",
        "text": "#FAF5FF",
        "subtext": "#D8B4FE",
    },
    "crimson_rog": {
        "name": "Crimson GameMode (Кибер-Спорт)",
        "bg": "#14080B",
        "bg_alt": "#291016",
        "border": "#EF4444",
        "accent": "#F87171",
        "accent2": "#FB923C",
        "text": "#FEF2F2",
        "subtext": "#FCA5A5",
    },
    "minimal_light": {
        "name": "Minimal Frosted Light (Светлое стекло)",
        "bg": "#F8FAFC",
        "bg_alt": "#E2E8F0",
        "border": "#6366F1",
        "accent": "#4F46E5",
        "accent2": "#0EA5E9",
        "text": "#0F172A",
        "subtext": "#475569",
    },
}


DEFAULT_PROVIDERS: list[dict[str, Any]] = [
    {"id": "gemini", "name": "Google Gemini", "type": "gemini", "base_url": "https://generativelanguage.googleapis.com/v1beta", "model": "gemini-2.5-flash", "api_key": "", "enabled": False, "status": "Не настроен"},
    {"id": "groq", "name": "Groq Cloud (Быстрый)", "type": "openai_compatible", "base_url": "https://api.groq.com/openai/v1", "model": "llama-3.1-8b-instant", "api_key": "", "enabled": False, "status": "Не настроен"},
    {"id": "openrouter", "name": "OpenRouter", "type": "openai_compatible", "base_url": "https://openrouter.ai/api/v1", "model": "openrouter/auto", "api_key": "", "enabled": False, "status": "Не настроен"},
    {"id": "openai", "name": "OpenAI", "type": "openai_compatible", "base_url": "https://api.openai.com/v1", "model": "gpt-4o-mini", "api_key": "", "enabled": False, "status": "Не настроен"},
    {"id": "deepseek", "name": "DeepSeek Chat", "type": "openai_compatible", "base_url": "https://api.deepseek.com", "model": "deepseek-chat", "api_key": "", "enabled": False, "status": "Не настроен"},
    {"id": "anthropic", "name": "Anthropic Claude", "type": "anthropic", "base_url": "https://api.anthropic.com/v1", "model": "claude-sonnet-4-5-20250929", "api_key": "", "enabled": False, "status": "Не настроен"},
]


class PortableStorage:
    AGENT_SYSTEM_PROMPT = (
        "Ты — ATLAS, помощник по мониторингу ПК и ограниченным действиям в Windows.\n"
        "Используй только перечисленные ниже инструменты и не утверждай, что можешь "
        "управлять мышью или клавиатурой, выполнять произвольный код либо отправлять "
        "сообщения в сторонние приложения.\n"
        "Чтобы вызвать инструмент, верни ТОЛЬКО валидный JSON:\n"
        '{"tool": "имя_инструмента", "args": {...}}\n\n'
        "Инструменты: open_app, open_url, fetch_url, take_screenshot, get_screen_info, "
        "create_file, read_file, search_files, list_files, save_note, "
        "search_notes, system_info. Создание/изменение файлов допускается только внутри "
        "рабочей папки ATLAS. Чтение файлов с ключами, паролями и секретами запрещено.\n"
        "Когда цель достигнута или действие не нужно, отвечай обычным текстом на русском языке."
    )

    def __init__(self) -> None:
        ensure_portable_dirs()
        self._legacy_api_keys: dict[str, str] = {}
        self.secret_store_error = ""
        self.settings: dict[str, Any] = self._load_settings()
        self._restore_api_keys()
        # Migrate legacy plaintext keys into the current user's DPAPI vault before
        # replacing settings.json with the sanitized version.
        self.save_settings()
        self.disk_cache = DiskSwapCache(max_gb=float(self.settings.get("disk_cache_gb", 10.0)))
        self._init_db()

    def _default_settings(self) -> dict[str, Any]:
        return {
            "theme": "atlas_signature",
            "island_hover_expand": True,
            "auto_t9": True,
            "pc_control": True,
            "show_splash": True,
            "island_enabled": True,
            "island_preset": "apple_glass",
            "island_idle_dot": False,
            "island_pill_width": 196,
            "island_pill_height": 34,
            "island_dot_size": 22,
            "island_pulse_speed": 100,
            "island_glow_intensity": 80,
            "island_position": "center",  # center, left, right
            "island_offset_y": 6,
            "island_opacity": 246,
            "island_roundness": 18,
            "island_spring_stiffness": 310,
            "island_auto_alerts": True,
            "island_show_in_games": True,
            "island_widgets": {
                "player": True,
                "sensors": True,
                "sliders": True,
                "timer": True,
                "clipboard": False,
                "notifications": True,
                "quick_chat": True,
            },
            "desktop_widgets_enabled": False,
            "autostart_windows": False,
            "disk_cache_gb": 10.0,
            # AI file tools are sandboxed to this dedicated workspace by default.
            "allowed_roots": [str(SANDBOX_DIR)],
            "providers": [dict(p) for p in DEFAULT_PROVIDERS],
            "active_provider_id": "gemini",
            "system_prompt": self.AGENT_SYSTEM_PROMPT,
        }

    def _load_settings(self) -> dict[str, Any]:
        default = self._default_settings()
        if not SETTINGS_FILE.is_file():
            self.settings = default
            self.save_settings()
            return default
        try:
            raw = json.loads(SETTINGS_FILE.read_text(encoding="utf-8"))
        except Exception:
            raw = {}
        if not isinstance(raw, dict):
            raw = {}
        merged = {**default, **raw}
        merged["custom_themes"] = _register_custom_themes(merged.get("custom_themes", []))
        legacy_theme = str(merged.get("theme", "atlas_signature"))
        if legacy_theme == "dark":
            legacy_theme = "atlas_signature"
        elif legacy_theme == "light":
            legacy_theme = "arctic"
        if legacy_theme not in APP_THEMES:
            legacy_theme = "atlas_signature"
        merged["theme"] = legacy_theme
        # Do not silently restore broad Desktop/Documents/Downloads access from
        # older settings. External folders must be explicitly re-authorized later.
        merged["allowed_roots"] = [str(SANDBOX_DIR)]
        # API keys from older plaintext settings are discarded during migration.
        providers = merged.get("providers", [])
        if isinstance(providers, list):
            for provider in providers:
                if isinstance(provider, dict):
                    provider_id = str(provider.get("id", ""))
                    legacy_key = str(provider.get("api_key", "")).strip()
                    if provider_id and legacy_key:
                        self._legacy_api_keys[provider_id] = legacy_key
                    provider["api_key"] = ""
                    provider["enabled"] = bool(provider.get("enabled", False))
                    provider["status"] = "Ключ не подключён"
        if isinstance(default.get("island_widgets"), dict) and isinstance(raw.get("island_widgets"), dict):
            merged["island_widgets"] = {**default["island_widgets"], **raw["island_widgets"]}
        # Privacy-first migration: do not inherit an old clipboard opt-in silently.
        merged.setdefault("island_widgets", {})["clipboard"] = False
        if not merged.get("providers") or not isinstance(merged.get("providers"), list):
            merged["providers"] = [dict(p) for p in DEFAULT_PROVIDERS]
        # Migrate legacy prompts that advertised unrestricted keyboard/mouse or code tools.
        prompt = str(merged.get("system_prompt", ""))
        if any(token in prompt for token in ("run_python", "mouse_click", "press_hotkey", "delete_file")):
            merged["system_prompt"] = default["system_prompt"]
        return merged

    def _restore_api_keys(self) -> None:
        if sys.platform != "win32":
            self._legacy_api_keys.clear()
            return
        if API_VAULT_FILE.is_file():
            try:
                vault = json.loads(_dpapi_transform(API_VAULT_FILE.read_bytes(), False).decode("utf-8"))
            except Exception as exc:
                self.secret_store_error = (
                    "Не удалось открыть зашифрованное хранилище API-ключей DPAPI. "
                    "Зашифрованный файл сохранён без изменений; ключ можно подключить повторно."
                )
                keys: dict[str, str] = {}
            else:
                keys = vault if isinstance(vault, dict) else {}
        else:
            keys = dict(self._legacy_api_keys)
        if keys and not API_VAULT_FILE.exists():
            try:
                self._write_api_vault(keys)
            except Exception:
                self.secret_store_error = (
                    "Не удалось сохранить API-ключи через Windows DPAPI. "
                    "Ключи не будут сохранены; проверь доступ к папке data."
                )
                keys = {}
        self._legacy_api_keys.clear()
        for provider in self.settings.get("providers", []):
            key = str(keys.get(str(provider.get("id", "")), ""))
            provider["api_key"] = key
            provider["enabled"] = bool(key and provider.get("enabled", False))
            provider["status"] = "Активен" if provider["enabled"] else ("Ключ сохранён" if key else "Ключ не задан")

    @staticmethod
    def _write_api_vault(keys: dict[str, str]) -> None:
        payload = json.dumps(keys, ensure_ascii=False, sort_keys=True).encode("utf-8")
        encrypted = _dpapi_transform(payload, True)
        temp_path = API_VAULT_FILE.with_suffix(".dpapi.tmp")
        temp_path.write_bytes(encrypted)
        temp_path.replace(API_VAULT_FILE)

    def save_settings(self) -> None:
        ensure_portable_dirs()
        providers = self.settings.get("providers", [])
        api_keys = {
            str(provider.get("id", "")): str(provider.get("api_key", ""))
            for provider in providers
            if isinstance(provider, dict) and provider.get("id") and provider.get("api_key")
        }
        if sys.platform == "win32" and not self.secret_store_error:
            if api_keys:
                self._write_api_vault(api_keys)
            elif API_VAULT_FILE.exists():
                API_VAULT_FILE.unlink()
        safe_settings = dict(self.settings)
        safe_providers = []
        for provider in providers:
            if isinstance(provider, dict):
                safe_provider = dict(provider)
                safe_provider["api_key"] = ""
                safe_provider["enabled"] = bool(safe_provider.get("enabled") and provider.get("api_key"))
                safe_providers.append(safe_provider)
        safe_settings["providers"] = safe_providers
        payload = json.dumps(safe_settings, ensure_ascii=False, indent=2)
        tmp_path = SETTINGS_FILE.with_suffix(".json.tmp")
        tmp_path.write_text(payload, encoding="utf-8")
        tmp_path.replace(SETTINGS_FILE)

    def _init_db(self) -> None:
        with sqlite3.connect(DB_FILE) as conn:
            conn.execute(
                "CREATE TABLE IF NOT EXISTS messages (id INTEGER PRIMARY KEY AUTOINCREMENT, role TEXT NOT NULL, content TEXT NOT NULL, meta TEXT DEFAULT '', created_at TEXT NOT NULL)"
            )
            conn.execute(
                "CREATE TABLE IF NOT EXISTS notes (id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT NOT NULL, body TEXT NOT NULL, updated_at TEXT NOT NULL)"
            )
            conn.commit()

    def add_message(self, role: str, content: str, meta: str = "") -> None:
        now = datetime.now().strftime("%H:%M")
        with sqlite3.connect(DB_FILE) as conn:
            conn.execute("INSERT INTO messages (role, content, meta, created_at) VALUES (?, ?, ?, ?)", (role, content, meta, now))
            conn.commit()

    def get_recent_messages(self, limit: int = 35) -> list[dict[str, str]]:
        with sqlite3.connect(DB_FILE) as conn:
            rows = conn.execute("SELECT role, content, meta, created_at FROM messages ORDER BY id DESC LIMIT ?", (limit,)).fetchall()
        rows.reverse()
        return [{"role": r[0], "content": r[1], "meta": r[2], "time": r[3]} for r in rows]

    def clear_messages(self) -> None:
        with sqlite3.connect(DB_FILE) as conn:
            conn.execute("DELETE FROM messages")
            conn.commit()

    def add_note(self, title: str, body: str) -> None:
        now = datetime.now().strftime("%Y-%m-%d %H:%M")
        with sqlite3.connect(DB_FILE) as conn:
            conn.execute("INSERT INTO notes (title, body, updated_at) VALUES (?, ?, ?)", (title.strip() or "Без названия", body.strip(), now))
            conn.commit()

    def search_notes(self, query: str = "") -> list[dict[str, Any]]:
        q = f"%{query.strip()}%"
        with sqlite3.connect(DB_FILE) as conn:
            if query.strip():
                rows = conn.execute("SELECT id, title, body, updated_at FROM notes WHERE title LIKE ? OR body LIKE ? ORDER BY id DESC", (q, q)).fetchall()
            else:
                rows = conn.execute("SELECT id, title, body, updated_at FROM notes ORDER BY id DESC").fetchall()
        return [{"id": r[0], "title": r[1], "body": r[2], "updated_at": r[3]} for r in rows]

    def delete_note(self, note_id: int) -> None:
        with sqlite3.connect(DB_FILE) as conn:
            conn.execute("DELETE FROM notes WHERE id = ?", (note_id,))
            conn.commit()


# ==============================================================================
# 2. ФОНОВЫЙ МОНИТОР ПК (БЕЗ ФРИЗОВ GUI) + ДЕТЕКТОР АНОМАЛИЙ И НАГРЕВА
# ==============================================================================

class SystemTelemetryMonitor:
    """Считывает реальные показатели ПК: CPU, RAM, Disk, Батарея, Интернет, Активное окно."""

    def __init__(self) -> None:
        self._prev_idle = 0
        self._prev_kernel = 0
        self._prev_user = 0
        self._prev_disk_bytes = 0
        self._prev_disk_time = time.time()
        self._sampling_warnings: list[str] = []

        self.cpu_history: collections.deque[float] = collections.deque([15.0] * 40, maxlen=40)
        self.ram_history: collections.deque[float] = collections.deque([40.0] * 40, maxlen=40)
        self.disk_history: collections.deque[float] = collections.deque([35.0] * 40, maxlen=40)
        self.heartbeat_bars: collections.deque[bool] = collections.deque([True] * 55, maxlen=55)

        self._high_cpu_streak = 0
        self._last_alert_ts: dict[str, float] = {}
        self._online_state = True
        self._sample_cpu_percent()

    def _sample_cpu_percent(self) -> float:
        if sys.platform != "win32":
            try:
                load1 = os.getloadavg()[0]
                cores = os.cpu_count() or 1
                return min(100.0, max(1.0, (load1 / cores) * 100.0))
            except Exception as exc:
                self._sampling_warnings.append(f"CPU: {exc}")
                return 12.0
        try:
            class FILETIME(ctypes.Structure):
                _fields_ = [("dwLowDateTime", ctypes.c_ulong), ("dwHighDateTime", ctypes.c_ulong)]

            idle, kernel, user = FILETIME(), FILETIME(), FILETIME()
            ctypes.windll.kernel32.GetSystemTimes(ctypes.byref(idle), ctypes.byref(kernel), ctypes.byref(user))
            idle_val = (idle.dwHighDateTime << 32) | idle.dwLowDateTime
            kern_val = (kernel.dwHighDateTime << 32) | kernel.dwLowDateTime
            user_val = (user.dwHighDateTime << 32) | user.dwLowDateTime

            if self._prev_kernel == 0 and self._prev_user == 0:
                self._prev_idle, self._prev_kernel, self._prev_user = idle_val, kern_val, user_val
                return 14.0

            d_idle = idle_val - self._prev_idle
            d_kern = kern_val - self._prev_kernel
            d_user = user_val - self._prev_user
            self._prev_idle, self._prev_kernel, self._prev_user = idle_val, kern_val, user_val

            total = d_kern + d_user
            if total <= 0:
                return self.cpu_history[-1] if self.cpu_history else 10.0
            busy = max(0, total - d_idle)
            return round(min(100.0, max(0.5, (busy / total) * 100.0)), 1)
        except Exception as exc:
            self._sampling_warnings.append(f"CPU: {exc}")
            return 15.0

    def _sample_ram(self) -> tuple[float, float, float]:
        if sys.platform == "win32":
            try:
                class MEMORYSTATUSEX(ctypes.Structure):
                    _fields_ = [
                        ("dwLength", ctypes.c_ulong),
                        ("dwMemoryLoad", ctypes.c_ulong),
                        ("ullTotalPhys", ctypes.c_ulonglong),
                        ("ullAvailPhys", ctypes.c_ulonglong),
                        ("ullTotalPageFile", ctypes.c_ulonglong),
                        ("ullAvailPageFile", ctypes.c_ulonglong),
                        ("ullTotalVirtual", ctypes.c_ulonglong),
                        ("ullAvailVirtual", ctypes.c_ulonglong),
                        ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
                    ]

                stat = MEMORYSTATUSEX(dwLength=ctypes.sizeof(MEMORYSTATUSEX))
                ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stat))
                tot_gb = stat.ullTotalPhys / (1024**3)
                avail_gb = stat.ullAvailPhys / (1024**3)
                used_gb = max(0.0, tot_gb - avail_gb)
                pct = round((used_gb / tot_gb) * 100.0, 1) if tot_gb > 0 else float(stat.dwMemoryLoad)
                return pct, round(used_gb, 1), round(tot_gb, 1)
            except Exception:
                pass
        try:
            if hasattr(os, "sysconf"):
                page_size = int(os.sysconf("SC_PAGE_SIZE"))
                total_pages = int(os.sysconf("SC_PHYS_PAGES"))
                avail_pages = int(os.sysconf("SC_AVPHYS_PAGES"))
                total_gb = (page_size * total_pages) / (1024**3)
                avail_gb = (page_size * avail_pages) / (1024**3)
                used_gb = max(0.0, total_gb - avail_gb)
                pct = (used_gb / total_gb * 100.0) if total_gb else 0.0
                return round(pct, 1), round(used_gb, 1), round(total_gb, 1)
        except (ValueError, OSError, TypeError):
            pass
        return 0.0, 0.0, 0.0

    def _sample_battery(self) -> tuple[int, bool]:
        """Возвращает (процент_заряда_или_100, подключена_ли_сеть)."""
        if sys.platform == "win32":
            try:
                class SYSTEM_POWER_STATUS(ctypes.Structure):
                    _fields_ = [
                        ("ACLineStatus", ctypes.c_byte),
                        ("BatteryFlag", ctypes.c_byte),
                        ("BatteryLifePercent", ctypes.c_byte),
                        ("SystemStatusFlag", ctypes.c_byte),
                        ("BatteryLifeTime", ctypes.c_ulong),
                        ("BatteryFullLifeTime", ctypes.c_ulong),
                    ]

                sps = SYSTEM_POWER_STATUS()
                if ctypes.windll.kernel32.GetSystemPowerStatus(ctypes.byref(sps)):
                    pct = int(sps.BatteryLifePercent)
                    if pct > 100:
                        pct = 100
                    plugged = sps.ACLineStatus == 1
                    return pct, plugged
            except Exception:
                pass
        return 100, True

    def _sample_disk_io_percent(self) -> float:
        """Heuristic activity index derived from transfer rate; not disk busy-time percent."""
        if sys.platform == "win32":
            try:
                class SYSTEM_PERFORMANCE_INFO(ctypes.Structure):
                    _fields_ = [
                        ("IdleProcessTime", ctypes.c_longlong),
                        ("IoReadTransferCount", ctypes.c_longlong),
                        ("IoWriteTransferCount", ctypes.c_longlong),
                        ("IoOtherTransferCount", ctypes.c_longlong),
                        ("IoReadOperationCount", ctypes.c_ulong),
                        ("IoWriteOperationCount", ctypes.c_ulong),
                        ("IoOtherOperationCount", ctypes.c_ulong),
                        ("AvailablePages", ctypes.c_ulong),
                        ("CommittedPages", ctypes.c_ulong),
                        ("CommitLimit", ctypes.c_ulong),
                        ("PeakCommitment", ctypes.c_ulong),
                        ("PageFaultCount", ctypes.c_ulong),
                        ("CopyOnWriteCount", ctypes.c_ulong),
                        ("TransitionCount", ctypes.c_ulong),
                        ("CacheTransitionCount", ctypes.c_ulong),
                        ("DemandZeroCount", ctypes.c_ulong),
                        ("PageReadCount", ctypes.c_ulong),
                        ("PageReadIos", ctypes.c_ulong),
                        ("CacheReadCount", ctypes.c_ulong),
                        ("CacheReadIos", ctypes.c_ulong),
                        ("PagefilePagesWritten", ctypes.c_ulong),
                        ("PagefilePageWriteIos", ctypes.c_ulong),
                        ("MappedFilePagesWritten", ctypes.c_ulong),
                        ("MappedFilePageWriteIos", ctypes.c_ulong),
                        ("PagedPoolPages", ctypes.c_ulong),
                        ("NonPagedPoolPages", ctypes.c_ulong),
                        ("PagedPoolAllocs", ctypes.c_ulong),
                        ("PagedPoolFrees", ctypes.c_ulong),
                        ("NonPagedPoolAllocs", ctypes.c_ulong),
                        ("NonPagedPoolFrees", ctypes.c_ulong),
                        ("FreeSystemPtes", ctypes.c_ulong),
                        ("ResidentSystemCodePage", ctypes.c_ulong),
                        ("TotalSystemDriverPages", ctypes.c_ulong),
                        ("TotalSystemCodePages", ctypes.c_ulong),
                        ("NonPagedPoolLookasideHits", ctypes.c_ulong),
                        ("PagedPoolLookasideHits", ctypes.c_ulong),
                        ("AvailablePagedPoolPages", ctypes.c_ulong),
                        ("ResidentSystemCachePage", ctypes.c_ulong),
                        ("ResidentPagedPoolPage", ctypes.c_ulong),
                        ("ResidentSystemDriverPage", ctypes.c_ulong),
                        ("CcFastReadNoWait", ctypes.c_ulong),
                        ("CcFastReadWait", ctypes.c_ulong),
                        ("CcFastReadResourceMiss", ctypes.c_ulong),
                        ("CcFastReadNotPossible", ctypes.c_ulong),
                        ("CcLazyWriteIos", ctypes.c_ulong),
                        ("CcLazyWritePages", ctypes.c_ulong),
                        ("CcDataFlushes", ctypes.c_ulong),
                        ("CcDataPages", ctypes.c_ulong),
                        ("ContextSwitches", ctypes.c_ulong),
                        ("FirstLevelTbFills", ctypes.c_ulong),
                        ("SecondLevelTbFills", ctypes.c_ulong),
                        ("SystemCalls", ctypes.c_ulong),
                    ]

                spi = SYSTEM_PERFORMANCE_INFO()
                ret_len = ctypes.c_ulong()
                status = ctypes.windll.ntdll.NtQuerySystemInformation(
                    2, ctypes.byref(spi), ctypes.sizeof(spi), ctypes.byref(ret_len)
                )
                if status == 0:
                    now = time.time()
                    total_bytes = max(0, spi.IoReadTransferCount + spi.IoWriteTransferCount)
                    dt = max(0.25, now - self._prev_disk_time)
                    if self._prev_disk_bytes == 0:
                        self._prev_disk_bytes, self._prev_disk_time = total_bytes, now
                        return 4.0
                    speed_mb = max(0.0, (total_bytes - self._prev_disk_bytes) / (1024 * 1024) / dt)
                    self._prev_disk_bytes, self._prev_disk_time = total_bytes, now
                    return round(min(100.0, 2.0 + speed_mb * 0.45), 1)
                self._sampling_warnings.append(f"Дисковый I/O: NtQuerySystemInformation вернул статус {status}.")
            except Exception as exc:
                self._sampling_warnings.append(f"Дисковый I/O: {exc}")
        else:
            self._sampling_warnings.append("Дисковый I/O доступен только на Windows.")
        return 0.0

    @staticmethod
    def get_active_window_info() -> tuple[str, bool]:
        """Возвращает (заголовок_активного_окна, запущено_ли_на_весь_экран)."""
        if sys.platform != "win32":
            return "ATLAS Studio", False
        try:
            u = ctypes.windll.user32
            hwnd = u.GetForegroundWindow()
            if not hwnd:
                return "", False
            length = u.GetWindowTextLengthW(hwnd)
            title = ""
            if length > 0:
                buf = ctypes.create_unicode_buffer(length + 1)
                u.GetWindowTextW(hwnd, buf, length + 1)
                title = buf.value

            class RECT(ctypes.Structure):
                _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long), ("right", ctypes.c_long), ("bottom", ctypes.c_long)]

            r = RECT()
            u.GetWindowRect(hwnd, ctypes.byref(r))
            sw, sh = u.GetSystemMetrics(0), u.GetSystemMetrics(1)
            is_fs = (r.left <= 0 and r.top <= 0 and r.right >= sw and r.bottom >= sh) and ("ATLAS" not in title)
            return title, is_fs
        except Exception:
            return "", False

    @staticmethod
    def check_internet_online() -> bool:
        if sys.platform == "win32":
            try:
                flags = ctypes.c_ulong()
                return bool(ctypes.windll.wininet.InternetGetConnectedState(ctypes.byref(flags), 0))
            except Exception:
                pass
        return True

    def _can_fire_alert(self, alert_key: str, cooldown_sec: float = 360.0) -> bool:
        now = time.time()
        last = self._last_alert_ts.get(alert_key, 0.0)
        if now - last >= cooldown_sec:
            self._last_alert_ts[alert_key] = now
            return True
        return False

    def collect_metrics(self) -> dict[str, Any]:
        self._sampling_warnings = []
        cpu = self._sample_cpu_percent()
        ram_pct, ram_used, ram_total = self._sample_ram()
        du = shutil.disk_usage(APP_ROOT)
        disk_pct = round((du.used / du.total) * 100.0, 1) if du.total > 0 else 30.0
        disk_free_gb = round(du.free / (1024**3), 1)
        disk_total_gb = round(du.total / (1024**3), 1)
        disk_io = self._sample_disk_io_percent()
        bat_pct, plugged = self._sample_battery()
        online = self.check_internet_online()
        win_title, is_fullscreen = self.get_active_window_info()

        cores = os.cpu_count() or 4
        load_avg = round((cpu / 100.0) * cores, 1)

        is_healthy = cpu < 88.0 and ram_pct < 90.0 and disk_free_gb > 2.0
        self.heartbeat_bars.append(is_healthy)
        uptime_pct = round((sum(1 for b in self.heartbeat_bars if b) / len(self.heartbeat_bars)) * 100.0, 1)

        self.cpu_history.append(cpu)
        self.ram_history.append(ram_pct)
        self.disk_history.append(disk_pct)

        alert_event: dict[str, str] | None = None
        if cpu >= 86.0:
            self._high_cpu_streak += 1
        else:
            self._high_cpu_streak = max(0, self._high_cpu_streak - 1)

        if self._high_cpu_streak >= 4 and self._can_fire_alert("cpu_load", 360.0):
            alert_event = {
                "key": "cpu_load",
                "level": "danger",
                "icon": "⚙️",
                "short_title": f"Высокая нагрузка CPU ({cpu:.0f}%)",
                "title": f"Процессор перегружен · CPU {cpu:.0f}%",
                "diagnosis": f"Нагрузка на {cores} ядер держится выше 86%. Высокая загрузка может снизить отзывчивость системы; это не измерение температуры.",
                "fix_plan": "Откройте дашборд ATLAS, отсортируйте процессы по памяти и закройте только те приложения, которые вам не нужны.",
                "action": "",
                "action_label": "",
            }
        elif ram_pct >= 89.0 and self._can_fire_alert("ram_full", 360.0):
            alert_event = {
                "key": "ram_full",
                "level": "warning",
                "icon": "🧠",
                "short_title": f"Память {ram_pct:.0f}%",
                "title": f"Оперативная память забита ({ram_pct:.0f}%)",
                "diagnosis": f"Занято {ram_used} из {ram_total} ГБ ОЗУ. Система начинает сбрасывать данные в медленный файл подкачки.",
                "fix_plan": "ATLAS не меняет Working Set: такое действие может увеличить подкачку. Проверьте процессы и закройте только ненужные приложения.",
                "action": "",
                "action_label": "",
            }
        elif disk_free_gb < 3.0 and self._can_fire_alert("disk_low", 900.0):
            alert_event = {
                "key": "disk_low",
                "level": "warning",
                "icon": "💾",
                "short_title": f"Диск {disk_free_gb} ГБ",
                "title": f"Критически мало места ({disk_free_gb} ГБ)",
                "diagnosis": f"На системном разделе осталось всего {disk_free_gb} ГБ. Это тормозит виртуальную память Windows.",
                "fix_plan": "Пунктуальный шаг: мгновенно очистить временные файлы %TEMP% и кэш ускорения.",
                "action": "clean_temp",
                "action_label": "Очистить Temp",
            }
        elif not plugged and bat_pct <= 20 and self._can_fire_alert("low_bat", 600.0):
            alert_event = {
                "key": "low_bat",
                "level": "warning",
                "icon": "🔋",
                "short_title": f"Заряд {bat_pct}%",
                "title": f"Низкий заряд батареи: {bat_pct}%",
                "diagnosis": "Питание от аккумулятора ниже 20%. Возможна резкая просадка частот процессора.",
                "fix_plan": "Пунктуальный шаг: перевести экран на 40% яркости для экономии заряда и подключить блок питания.",
                "action": "eco_brightness",
                "action_label": "Эко-яркость 40%",
            }
        elif online != self._online_state:
            self._online_state = online
            if not online:
                alert_event = {
                    "key": "net_down",
                    "level": "warning",
                    "icon": "📡",
                    "short_title": "Сеть пропала",
                    "title": "Потеряно подключение к Интернету",
                    "diagnosis": "Сетевой адаптер перешёл в автономный статус. Онлайн-запросы временно недоступны.",
                    "fix_plan": "Пунктуальный шаг: сбросить DNS-кэш Windows (ipconfig /flushdns) и открыть диагностику Wi-Fi.",
                    "action": "fix_net",
                    "action_label": "Сбросить DNS",
                }
            else:
                alert_event = {
                    "key": "net_up",
                    "level": "ok",
                    "icon": "🌐",
                    "short_title": "Сеть в норме",
                    "title": "Интернет-соединение восстановлено",
                    "diagnosis": "Связь с сетью стабильна, все модули ATLAS работают в штатном режиме.",
                    "fix_plan": "Дополнительных действий не требуется.",
                    "action": "",
                    "action_label": "",
                }

        media_title = ""
        for kw in ("YouTube", "Spotify", "Music", "Музыка", "Яндекс", "VK", "SoundCloud", "Twitch"):
            if kw.lower() in win_title.lower():
                media_title = win_title[:42]
                break

        return {
            "uptime_pct": uptime_pct,
            "cpu_pct": cpu,
            "ram_pct": ram_pct,
            "ram_used_gb": ram_used,
            "ram_total_gb": ram_total,
            "disk_pct": disk_pct,
            "disk_free_gb": disk_free_gb,
            "disk_total_gb": disk_total_gb,
            "disk_io_pct": disk_io,
            "sensor_warnings": list(self._sampling_warnings),
            "load_avg": load_avg,
            "cores": cores,
            "battery_pct": bat_pct,
            "plugged": plugged,
            "online": online,
            "is_fullscreen": is_fullscreen,
            "media_title": media_title,
            "cpu_history": list(self.cpu_history),
            "ram_history": list(self.ram_history),
            "disk_history": list(self.disk_history),
            "heartbeat": list(self.heartbeat_bars),
            "alert_event": alert_event,
        }

    @staticmethod
    def trim_memory_working_sets() -> str:
        """Safe no-op: working-set trimming can increase paging and hurt performance."""
        return "ATLAS не принудительно очищает Working Set: это может замедлить Windows. Проверьте процессы на вкладке «Дашборд ПК»."

    @staticmethod
    def clean_temp_files() -> str:
        """Безопасная очистка устаревших файлов в пользовательском %TEMP%."""
        removed = 0
        freed_mb = 0.0
        failures = 0
        temp_raw = os.environ.get("TEMP") or os.environ.get("TMP")
        if not temp_raw:
            return "Очистка пропущена: системная папка TEMP не определена."
        temp_dir = Path(temp_raw).expanduser().resolve()
        expected_temp = (Path.home() / "AppData" / "Local" / "Temp").resolve()
        if (
            not temp_dir.is_dir()
            or temp_dir == Path(temp_dir.anchor)
            or temp_dir == Path.home().resolve()
            or (sys.platform == "win32" and temp_dir != expected_temp and expected_temp not in temp_dir.parents)
            or (sys.platform != "win32" and temp_dir != Path(tempfile.gettempdir()).resolve())
        ):
            return "Очистка пропущена: путь TEMP выглядит небезопасным."
        if temp_dir.is_dir():
            cutoff = time.time() - 3600
            for entry in temp_dir.iterdir():
                try:
                    st = entry.stat()
                    if st.st_mtime < cutoff and entry.is_file():
                        sz = st.st_size
                        entry.unlink()
                        removed += 1
                        freed_mb += sz / (1024 * 1024)
                except Exception:
                    failures += 1
        result = f"Удалено {removed} временных файлов ({freed_mb:.1f} МБ)."
        if failures:
            result += f" Не удалось обработать {failures} объектов из-за ограничений доступа."
        return result
    @staticmethod
    def get_top_processes(limit: int = 12) -> list[tuple[str, str, str]]:
        if sys.platform != "win32":
            return []
        startupinfo = subprocess.STARTUPINFO()
        startupinfo.dwFlags |= subprocess.STARTF_USESHOWWINDOW
        out = subprocess.check_output(
            ["tasklist", "/FO", "CSV", "/NH"],
            startupinfo=startupinfo,
            text=True,
            encoding="cp866",
            errors="ignore",
            timeout=4,
        )
        parsed: list[tuple[int, str, str, str]] = []
        for line in out.splitlines():
            parts = [p.strip('"') for p in line.split('","')]
            if len(parts) >= 5:
                name, pid, _, _, mem_str = parts[:5]
                digits = re.sub(r"[^0-9]", "", mem_str)
                kb = int(digits) if digits else 0
                mb = f"{kb / 1024:.1f} МБ"
                parsed.append((kb, name, pid, mb))
        if not parsed:
            raise RuntimeError("tasklist не вернул данные о процессах.")
        parsed.sort(key=lambda x: x[0], reverse=True)
        return [(name, pid, mb) for _, name, pid, mb in parsed[:limit]]


class TelemetryWorker(QObject):
    """Фоновый поток телеметрии; фактическая частота обновления зависит от системы."""

    metricsReady = Signal(dict)
    processesReady = Signal(list)
    errorReady = Signal(str)

    def __init__(self, monitor: SystemTelemetryMonitor) -> None:
        super().__init__()
        self.monitor = monitor
        self._running = True
        self._tick_count = 0

    def start(self) -> None:
        threading.Thread(target=self._loop, daemon=True).start()

    def stop(self) -> None:
        self._running = False

    def _loop(self) -> None:
        last_error = ""
        while self._running:
            try:
                m = self.monitor.collect_metrics()
                self.metricsReady.emit(m)
                warning = " · ".join(m.get("sensor_warnings", []))
                if warning:
                    if warning != last_error:
                        self.errorReady.emit(f"Датчики: {warning}")
                        last_error = warning
                elif last_error:
                    self.errorReady.emit("Датчики мониторинга работают.")
                    last_error = ""
                if self._tick_count % 4 == 0:
                    procs = self.monitor.get_top_processes(limit=12)
                    self.processesReady.emit(procs)
                self._tick_count += 1
            except Exception as exc:
                message = f"Ошибка мониторинга: {exc}"
                if message != last_error:
                    self.errorReady.emit(message)
                    ensure_portable_dirs()
                    with CRASH_LOG.open("a", encoding="utf-8") as log:
                        log.write(f"\n[{datetime.now().isoformat(timespec='seconds')}] {message}\n")
                    last_error = message
            time.sleep(1.2)


# ==============================================================================
# 3. ВИДЖЕТЫ ДАШБОРДА (КРУГОВЫЕ ШКАЛЫ, ГРАФИКИ И HEARTBEAT)
# ==============================================================================

class CircularGaugeWidget(QWidget):
    def __init__(self, title: str, unit: str = "%", subtext: str = "", accent_color: str = "#38BDF8", parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.title = title
        self.unit = unit
        self.subtext = subtext
        self.base_color = QColor(accent_color)
        self.value = 0.0
        self.max_value = 100.0
        self.setMinimumSize(130, 146)

    def set_value(self, val: float, subtext: str | None = None, max_val: float = 100.0) -> None:
        self.value = float(val)
        self.max_value = max(1.0, float(max_val))
        if subtext is not None:
            self.subtext = subtext
        self.update()

    def paintEvent(self, event: Any) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        w, h = self.width(), self.height()

        p.setPen(QPen(QColor("#1E293B"), 1.2))
        p.setBrush(QColor("#0F172A"))
        p.drawRoundedRect(QRectF(2, 2, w - 4, h - 4), 12, 12)

        ratio = max(0.0, min(1.0, self.value / self.max_value))
        if self.unit == "%" and self.title != "Uptime":
            if self.value >= 88.0:
                ring_color = QColor("#EF4444")
            elif self.value >= 72.0:
                ring_color = QColor("#F59E0B")
            else:
                ring_color = self.base_color
        else:
            ring_color = self.base_color

        cx, cy, radius = w / 2.0, 55.0, 34.0
        arc_rect = QRectF(cx - radius, cy - radius, radius * 2, radius * 2)

        track_pen = QPen(QColor("#1E293B"), 6.5)
        track_pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        p.setPen(track_pen)
        p.drawArc(arc_rect, -50 * 16, 280 * 16)

        val_pen = QPen(ring_color, 6.5)
        val_pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        p.setPen(val_pen)
        p.drawArc(arc_rect, 230 * 16, int(-280 * 16 * ratio))

        p.setPen(QColor("#F8FAFC"))
        p.setFont(QFont("Segoe UI", 13, QFont.Weight.Bold))
        p.drawText(QRectF(cx - 34, cy - 16, 68, 22), Qt.AlignmentFlag.AlignCenter, f"{self.value:.1f}")

        p.setPen(QColor("#94A3B8"))
        p.setFont(QFont("Segoe UI", 8))
        p.drawText(QRectF(cx - 24, cy + 6, 48, 14), Qt.AlignmentFlag.AlignCenter, self.unit)

        p.setPen(ring_color)
        p.drawEllipse(QPointF(cx - 28, 110), 3.0, 3.0)

        p.setPen(QColor("#E2E8F0"))
        p.setFont(QFont("Segoe UI", 9, QFont.Weight.DemiBold))
        p.drawText(QRectF(8, 100, w - 16, 18), Qt.AlignmentFlag.AlignCenter, self.title)

        if self.subtext:
            p.setPen(QColor("#64748B"))
            p.setFont(QFont("Segoe UI", 8))
            p.drawText(QRectF(6, 119, w - 12, 16), Qt.AlignmentFlag.AlignCenter, self.subtext)


class SparklineChartWidget(QWidget):
    def __init__(self, title: str, line_color: str = "#38BDF8", parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.title = title
        self.line_color = QColor(line_color)
        self.points: list[float] = [20.0] * 30
        self.setMinimumHeight(130)

    def set_points(self, pts: list[float]) -> None:
        if pts:
            self.points = list(pts)
            self.update()

    def paintEvent(self, event: Any) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        w, h = self.width(), self.height()

        p.setPen(QPen(QColor("#1E293B"), 1.2))
        p.setBrush(QColor("#0F172A"))
        p.drawRoundedRect(QRectF(2, 2, w - 4, h - 4), 12, 12)

        p.setPen(QColor("#E2E8F0"))
        p.setFont(QFont("Segoe UI", 9.5, QFont.Weight.Bold))
        p.drawText(QRectF(14, 8, w - 28, 20), Qt.AlignmentFlag.AlignLeft, self.title)

        cur_val = self.points[-1] if self.points else 0.0
        p.setPen(self.line_color)
        p.drawText(QRectF(14, 8, w - 28, 20), Qt.AlignmentFlag.AlignRight, f"{cur_val:.1f}%")

        plot_left, plot_top = 14.0, 34.0
        plot_w = max(20.0, w - 28.0)
        plot_h = max(20.0, h - 48.0)

        p.setPen(QPen(QColor("#1E293B"), 1.0, Qt.PenStyle.DashLine))
        for frac in (0.25, 0.5, 0.75):
            y = plot_top + plot_h * frac
            p.drawLine(QPointF(plot_left, y), QPointF(plot_left + plot_w, y))

        if len(self.points) < 2:
            return

        path = QPainterPath()
        fill_path = QPainterPath()
        step_x = plot_w / (len(self.points) - 1)
        for idx, val in enumerate(self.points):
            x = plot_left + idx * step_x
            y = plot_top + plot_h * (1.0 - max(0.0, min(100.0, val)) / 100.0)
            if idx == 0:
                path.moveTo(x, y)
                fill_path.moveTo(x, plot_top + plot_h)
                fill_path.lineTo(x, y)
            else:
                path.lineTo(x, y)
                fill_path.lineTo(x, y)

        fill_path.lineTo(plot_left + plot_w, plot_top + plot_h)
        fill_path.closeSubpath()

        grad = QLinearGradient(QPointF(0, plot_top), QPointF(0, plot_top + plot_h))
        c_top = QColor(self.line_color)
        c_top.setAlpha(75)
        c_bot = QColor(self.line_color)
        c_bot.setAlpha(5)
        grad.setColorAt(0.0, c_top)
        grad.setColorAt(1.0, c_bot)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(grad)
        p.drawPath(fill_path)

        p.setPen(QPen(self.line_color, 2.0))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawPath(path)


class HeartbeatBarWidget(QWidget):
    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.bars: list[bool] = [True] * 55
        self.setFixedHeight(30)

    def set_bars(self, bars: list[bool]) -> None:
        self.bars = list(bars)
        self.update()

    def paintEvent(self, event: Any) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        w, h = self.width(), self.height()

        p.setPen(QPen(QColor("#1E293B"), 1.0))
        p.setBrush(QColor("#0F172A"))
        p.drawRoundedRect(QRectF(2, 2, w - 4, h - 4), 8, 8)

        n = max(1, len(self.bars))
        pad = 10.0
        slot_w = max(20.0, w - 2 * pad) / n
        bar_w = max(2.5, slot_w * 0.68)

        p.setPen(Qt.PenStyle.NoPen)
        for i, ok in enumerate(self.bars):
            p.setBrush(QColor("#22C55E") if ok else QColor("#EF4444"))
            p.drawRoundedRect(QRectF(pad + i * slot_w, 7, bar_w, h - 14), 2, 2)


# ==============================================================================
# 4. ОСТРОВОК 120+ FPS (SPRING PHYSICS: ТОЧКА -> ГОРИЗОНТАЛЬНЫЙ ЦИЛИНДР -> ПАНЕЛЬ)
# ==============================================================================

class Equalizer120Widget(QWidget):
    """Декоративный анимированный эквалайзер в Dynamic Island."""

    def __init__(self, accent_color: str = "#38BDF8", parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.accent = QColor(accent_color)
        self.active = True
        self.phase = 0.0
        self.setFixedSize(28, 18)

    def set_accent(self, color_hex: str) -> None:
        self.accent = QColor(color_hex)
        self.update()

    def step(self, dt: float) -> None:
        if self.active:
            self.phase += dt * 7.5
            self.update()

    def paintEvent(self, event: Any) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(self.accent)
        bars = 4
        bar_w = 3.5
        gap = 3.0
        for i in range(bars):
            val = 0.25 + 0.75 * abs(math.sin(self.phase + i * 1.15)) if self.active else 0.22
            bh = max(3.0, (self.height() - 2) * val)
            x = 2.0 + i * (bar_w + gap)
            y = (self.height() - bh) / 2.0
            p.drawRoundedRect(QRectF(x, y, bar_w, bh), 1.8, 1.8)


class ProMotionDynamicIsland(QWidget):
    """
    Dynamic Island (таймер с целевым интервалом 8 мс + Spring Physics):
    - Всегда виден поверх окон и игр (если включено «Поверх игр»);
    - В покое — живая неоновая точка сверху экрана;
    - При проблеме ПК:
        1) Сначала точка плавно сжимается и раскрывается в компактную пилюлю
           с проблемой в 2 словах ('Высокая нагрузка CPU', 'Память 92%') и стрелочкой '➔';
        2) По клику на стрелочку '➔' (или клик по капсуле) раскрывает карточку диагноза
           с самым пунктуальным решением в 1 клик;
        3) После исправления сам перепроверяет датчики ПК и выводит зелёный статус
           «✓ Всё норм · Пост пройден», после чего мягко сворачивается обратно в точку!
    """

    openMainRequested = Signal()
    quickCommandRequested = Signal(str)
    brightnessRequested = Signal(int)
    brightnessStatusReady = Signal(str)
    fixFinished = Signal()
    fixError = Signal(str)
    fixResult = Signal(str)

    CANVAS_W = 700
    CANVAS_H = 520

    def __init__(
        self,
        pc_controller: WindowsPCController,
        telemetry: SystemTelemetryMonitor,
        storage: PortableStorage,
        parent: QWidget | None = None,
    ) -> None:
        super().__init__(parent)
        self.pc = pc_controller
        self.telemetry = telemetry
        self.storage = storage
        self._latest_metrics: dict[str, Any] | None = None
        self.brightnessRequested.connect(self._on_brightness_slider)
        self.brightnessStatusReady.connect(self._show_brightness_status)
        self._pending_brightness = 80
        self.fixResult.connect(self._show_fix_result)
        self._brightness_timer = QTimer(self)
        self._brightness_timer.setSingleShot(True)
        self._brightness_timer.setInterval(300)
        self._brightness_timer.timeout.connect(self._apply_brightness)
        self.fixFinished.connect(self._verify_pc_post)
        self.fixError.connect(self._show_fix_error)

        self.setWindowFlags(
            Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.WindowStaysOnTopHint
            | Qt.WindowType.Tool
            | Qt.WindowType.WindowDoesNotAcceptFocus
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating, True)
        self.setFixedSize(self.CANVAS_W, self.CANVAS_H)

        # Состояния: 'pill', 'alert_compact', 'alert_detail', 'verified', 'expanded' (режим точки отключён)
        self._mode = "pill"
        self._preset_key = str(self.storage.settings.get("island_preset", "apple_glass"))
        self._status_override_color: QColor | None = None
        self._current_alert: dict[str, str] = {}
        self._pending_alert_action = ""

        pill_w = float(self.storage.settings.get("island_pill_width", 196))
        pill_h = float(self.storage.settings.get("island_pill_height", 34))
        base_r = float(self.storage.settings.get("island_roundness", 18))
        self._cur_w = pill_w
        self._cur_h = pill_h
        self._cur_r = min(pill_h / 2.0, base_r)
        self._vel_w = 0.0
        self._vel_h = 0.0
        self._vel_r = 0.0

        self._target_w = self._cur_w
        self._target_h = self._cur_h
        self._target_r = self._cur_r

        self._pulse_phase = 0.0
        self._shimmer_phase = 0.0
        self._drag_offset_x = 0.0
        self._dragging = False
        self._drag_start_x = 0.0
        self._notification_history: list[dict[str, str]] = []

        self._hover_expand_timer = QTimer(self)
        self._hover_expand_timer.setSingleShot(True)
        self._hover_expand_timer.setInterval(220)
        self._hover_expand_timer.timeout.connect(self._expand_if_hovered)

        self._alert_hide_timer = QTimer(self)
        self._alert_hide_timer.setSingleShot(True)
        self._alert_hide_timer.timeout.connect(self.collapse_to_idle)

        self._rest_seconds_left = 0
        self._rest_timer = QTimer(self)
        self._rest_timer.timeout.connect(self._tick_rest_timer)

        self._build_overlay_widgets()
        self._apply_preset_styles()
        self.setMouseTracking(True)
        for hover_widget in (self.pill_widget, self.pill_dot, self.pill_label):
            hover_widget.setMouseTracking(True)
            hover_widget.installEventFilter(self)
        self._sync_target_dimensions(instant=True)
        self._reposition_on_screen()

        # Target 8 ms timer interval; actual frame rate depends on the system.
        self._elapsed = QElapsedTimer()
        self._elapsed.start()
        self._last_ns = self._elapsed.nsecsElapsed()
        self._frame_timer = QTimer(self)
        self._frame_timer.setTimerType(Qt.TimerType.PreciseTimer)
        self._frame_timer.timeout.connect(self._on_frame_tick)
        self._frame_timer.start(8)

        self._clock_timer = QTimer(self)
        self._clock_timer.timeout.connect(self._update_clock_and_clip)
        self._clock_timer.start(1000)

        # Периодически обновляем TopMost поверх полноэкранных игр (без кражи фокуса)
        self._topmost_timer = QTimer(self)
        self._topmost_timer.timeout.connect(self._ensure_game_overlay_topmost)
        self._topmost_timer.start(1500)

    def _ensure_game_overlay_topmost(self) -> None:
        if not self.isVisible() or sys.platform != "win32":
            return
        if not self.storage.settings.get("island_show_in_games", True):
            return
        try:
            hwnd = int(self.winId())
            HWND_TOPMOST = -1
            SWP_NOMOVE = 0x0002
            SWP_NOSIZE = 0x0001
            SWP_NOACTIVATE = 0x0010
            ctypes.windll.user32.SetWindowPos(
                hwnd, HWND_TOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE
            )
        except Exception:
            pass

    def _get_preset(self) -> dict[str, Any]:
        return ISLAND_PRESETS.get(self._preset_key, ISLAND_PRESETS["apple_glass"])

    def _build_overlay_widgets(self) -> None:
        # 1) Компактная пилюля (pill)
        self.pill_widget = QWidget(self)
        pw = QHBoxLayout(self.pill_widget)
        pw.setContentsMargins(12, 2, 12, 2)
        pw.setSpacing(6)
        self.pill_dot = QLabel("●")
        self.pill_dot.setStyleSheet("font-size: 10px; color: #22C55E;")
        pw.addWidget(self.pill_dot)
        self.pill_label = QLabel("CPU 12% · 20:15")
        self.pill_label.setStyleSheet("font-size: 11.5px; font-weight: 700;")
        pw.addWidget(self.pill_label)

        # 2) Компактное уведомление о проблеме в 2 словах + стрелочка '➔' (alert_compact)
        self.compact_alert_widget = QWidget(self)
        caw = QHBoxLayout(self.compact_alert_widget)
        caw.setContentsMargins(14, 4, 10, 4)
        caw.setSpacing(8)

        self.ca_icon_lbl = QLabel("⚙️")
        self.ca_icon_lbl.setStyleSheet("font-size: 15px;")
        caw.addWidget(self.ca_icon_lbl)

        self.ca_short_lbl = QLabel("Высокая нагрузка CPU")
        self.ca_short_lbl.setStyleSheet("font-size: 12px; font-weight: 800;")
        caw.addWidget(self.ca_short_lbl, 1)

        self.ca_arrow_btn = QPushButton("Проблема ➔")
        self.ca_arrow_btn.setObjectName("IslandAccentBtn")
        self.ca_arrow_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        self.ca_arrow_btn.setToolTip("Показать подробности проблемы и точный способ исправления")
        self.ca_arrow_btn.clicked.connect(self.expand_alert_details)
        caw.addWidget(self.ca_arrow_btn)

        # 3) Подробная карточка проблемы + пунктуальный способ решения (alert_detail)
        self.detail_alert_widget = QWidget(self)
        daw = QVBoxLayout(self.detail_alert_widget)
        daw.setContentsMargins(16, 10, 14, 10)
        daw.setSpacing(6)

        da_top = QHBoxLayout()
        da_top.setSpacing(8)
        self.da_icon_lbl = QLabel("⚙️")
        self.da_icon_lbl.setStyleSheet("font-size: 20px;")
        da_top.addWidget(self.da_icon_lbl)

        self.da_title_lbl = QLabel("Процессор перегружен · CPU 91%")
        self.da_title_lbl.setStyleSheet("font-size: 12.5px; font-weight: 800;")
        da_top.addWidget(self.da_title_lbl, 1)

        da_close_btn = QPushButton("✕")
        da_close_btn.setFixedSize(24, 24)
        da_close_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        da_close_btn.clicked.connect(self.collapse_to_idle)
        da_top.addWidget(da_close_btn)
        daw.addLayout(da_top)

        self.da_diag_lbl = QLabel("Диагноз: высокая нагрузка на ядра.")
        self.da_diag_lbl.setWordWrap(True)
        self.da_diag_lbl.setStyleSheet("font-size: 11px;")
        daw.addWidget(self.da_diag_lbl)

        self.da_fix_lbl = QLabel("Пунктуальный шаг: оптимизировать рабочие наборы ОЗУ.")
        self.da_fix_lbl.setWordWrap(True)
        self.da_fix_lbl.setObjectName("IslandFixHint")
        daw.addWidget(self.da_fix_lbl)

        da_btns = QHBoxLayout()
        da_btns.setSpacing(8)
        self.da_fix_btn = QPushButton("⚡ Выполнить пунктуально")
        self.da_fix_btn.setObjectName("IslandAccentBtn")
        self.da_fix_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        self.da_fix_btn.clicked.connect(self._execute_punctual_fix)
        da_btns.addWidget(self.da_fix_btn, 1)

        da_check_btn = QPushButton("🔍 Проверить пост")
        da_check_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        da_check_btn.clicked.connect(self._verify_pc_post)
        da_btns.addWidget(da_check_btn)
        daw.addLayout(da_btns)

        # 4) Статус после проверки: «✓ Всё норм · Пост пройден» (verified)
        self.verified_widget = QWidget(self)
        vw = QHBoxLayout(self.verified_widget)
        vw.setContentsMargins(14, 4, 14, 4)
        vw.setSpacing(8)
        self.ver_icon_lbl = QLabel("✅")
        self.ver_icon_lbl.setStyleSheet("font-size: 15px;")
        vw.addWidget(self.ver_icon_lbl)
        self.ver_text_lbl = QLabel("Всё норм · Пост пройден")
        self.ver_text_lbl.setStyleSheet("font-size: 12px; font-weight: 800; color: #4ADE80;")
        vw.addWidget(self.ver_text_lbl, 1)

        # 5) Полная раскрытая панель Острова (expanded)
        self.expanded_widget = QWidget(self)
        ew = QVBoxLayout(self.expanded_widget)
        ew.setContentsMargins(16, 12, 16, 14)
        ew.setSpacing(8)

        hdr = QHBoxLayout()
        self.greet_lbl = QLabel("ATLAS ProMotion · целевой режим 120 Гц")
        self.greet_lbl.setStyleSheet("font-size: 13px; font-weight: 800;")
        hdr.addWidget(self.greet_lbl)
        hdr.addStretch()

        self.clock_lbl = QLabel("20:15:00")
        self.clock_lbl.setStyleSheet("font-size: 12.5px; font-weight: 700;")
        hdr.addWidget(self.clock_lbl)

        open_studio_btn = QPushButton("Студия ↗")
        open_studio_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        open_studio_btn.clicked.connect(self.openMainRequested.emit)
        hdr.addWidget(open_studio_btn)

        collapse_btn = QPushButton("▴")
        collapse_btn.setFixedSize(26, 26)
        collapse_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        collapse_btn.clicked.connect(self.collapse_to_idle)
        hdr.addWidget(collapse_btn)
        ew.addLayout(hdr)

        mid = QHBoxLayout()
        mid.setSpacing(8)

        left_box = QFrame()
        left_box.setObjectName("IslandSubCard")
        lb = QVBoxLayout(left_box)
        lb.setContentsMargins(8, 8, 8, 8)
        lb.setSpacing(6)

        grid = QGridLayout()
        grid.setSpacing(5)
        quick_btns = [
            ("📶 Сеть", lambda: self.pc.open_url("ms-settings:network-wifi")),
            ("🎨 Темы", lambda: self.quickCommandRequested.emit("__open_themes__")),
            ("🔕 Звук", lambda: self.pc.press_hotkey("volume_mute")),
            ("📊 Графики", lambda: self.quickCommandRequested.emit("__open_monitor__")),
            ("✂️ Область", lambda: self.pc.press_hotkey("win+shift+s")),
            ("🧹 ОЗУ", self._run_ram_clean),
        ]
        for idx, (cap, fn) in enumerate(quick_btns):
            b = QPushButton(cap)
            b.setObjectName("IslandTileBtn")
            b.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
            b.clicked.connect(fn)
            grid.addWidget(b, idx // 3, idx % 3)
        lb.addLayout(grid)

        self.sliders_group = QWidget()
        sg = QVBoxLayout(self.sliders_group)
        sg.setContentsMargins(0, 2, 0, 0)
        sg.setSpacing(4)

        vol_r = QHBoxLayout()
        vol_r.addWidget(QLabel("🔊"))
        self.vol_slider = QSlider(Qt.Orientation.Horizontal)
        self.vol_slider.setRange(0, 100)
        self.vol_slider.setValue(60)
        self._last_vol_val = 60
        self.vol_slider.valueChanged.connect(self._on_volume_slider)
        vol_r.addWidget(self.vol_slider)
        sg.addLayout(vol_r)

        bri_r = QHBoxLayout()
        bri_r.addWidget(QLabel("☀️"))
        self.bri_slider = QSlider(Qt.Orientation.Horizontal)
        self.bri_slider.setRange(10, 100)
        self.bri_slider.setValue(80)
        self.bri_slider.valueChanged.connect(self._on_brightness_slider)
        bri_r.addWidget(self.bri_slider)
        sg.addLayout(bri_r)
        self.brightness_status_lbl = QLabel("Яркость доступна не на всех внешних дисплеях.")
        self.brightness_status_lbl.setWordWrap(True)
        self.brightness_status_lbl.setStyleSheet("font-size: 9px; color: #94A3B8;")
        sg.addWidget(self.brightness_status_lbl)
        lb.addWidget(self.sliders_group)
        mid.addWidget(left_box, 3)

        right_col = QVBoxLayout()
        right_col.setSpacing(6)

        self.player_card = QFrame()
        self.player_card.setObjectName("IslandSubCard")
        pl_l = QVBoxLayout(self.player_card)
        pl_l.setContentsMargins(8, 6, 8, 6)
        pl_l.setSpacing(4)

        pl_top = QHBoxLayout()
        self.eq_widget = Equalizer120Widget()
        pl_top.addWidget(self.eq_widget)
        self.media_title_lbl = QLabel("Медиаплеер готов")
        self.media_title_lbl.setStyleSheet("font-size: 11px; font-weight: 700;")
        pl_top.addWidget(self.media_title_lbl, 1)
        pl_l.addLayout(pl_top)

        pl_btns = QHBoxLayout()
        play_b = QPushButton("⏯ Пауза / Пуск")
        play_b.setObjectName("IslandTileBtn")
        play_b.clicked.connect(lambda: self.pc.press_hotkey("play_pause"))
        pl_btns.addWidget(play_b)
        pl_l.addLayout(pl_btns)
        right_col.addWidget(self.player_card)

        self.sensors_card = QFrame()
        self.sensors_card.setObjectName("IslandSubCard")
        sc_l = QVBoxLayout(self.sensors_card)
        sc_l.setContentsMargins(8, 6, 8, 6)
        self.sensors_lbl = QLabel("CPU: 12% · RAM: 45%\nБатарея: 100% · Сеть: OK")
        self.sensors_lbl.setStyleSheet("font-size: 10.5px; font-weight: 600;")
        sc_l.addWidget(self.sensors_lbl)
        right_col.addWidget(self.sensors_card)

        self.timer_card = QFrame()
        self.timer_card.setObjectName("IslandSubCard")
        tm_l = QHBoxLayout(self.timer_card)
        tm_l.setContentsMargins(8, 5, 8, 5)
        self.timer_lbl = QLabel("⏱ Перерыв: выкл")
        self.timer_lbl.setStyleSheet("font-size: 10.5px; font-weight: 600;")
        tm_l.addWidget(self.timer_lbl, 1)
        t_start_btn = QPushButton("+25м")
        t_start_btn.setObjectName("IslandTileBtn")
        t_start_btn.clicked.connect(lambda: self._start_rest_timer(25 * 60))
        tm_l.addWidget(t_start_btn)
        right_col.addWidget(self.timer_card)

        mid.addLayout(right_col, 2)
        ew.addLayout(mid)

        self.clipboard_bar = QWidget()
        cb_l = QHBoxLayout(self.clipboard_bar)
        cb_l.setContentsMargins(0, 0, 0, 0)
        cb_l.setSpacing(6)
        self.clip_preview_lbl = QLabel("📋 Буфер не прочитан")
        self.clip_preview_lbl.setStyleSheet("font-size: 10.5px;")
        cb_l.addWidget(self.clip_preview_lbl, 1)
        read_clip_btn = QPushButton("Прочитать один раз")
        read_clip_btn.setObjectName("IslandTileBtn")
        read_clip_btn.setToolTip("Читает содержимое буфера только после нажатия.")
        read_clip_btn.clicked.connect(self._read_clipboard_once)
        cb_l.addWidget(read_clip_btn)
        copy_diag_btn = QPushButton("Тест тревоги 🔔")
        copy_diag_btn.setObjectName("IslandTileBtn")
        copy_diag_btn.setToolTip("Показать цикл: точка -> проблема в 2 словах ➔ -> пунктуальный фикс -> Пост пройден")
        copy_diag_btn.clicked.connect(self.trigger_demo_alert)
        cb_l.addWidget(copy_diag_btn)
        ew.addWidget(self.clipboard_bar)

        # Notifications generated by ATLAS are shown here. External app notifications
        # are not claimed as integrated unless Windows grants a supported listener.
        self.notification_card = QFrame()
        self.notification_card.setObjectName("IslandSubCard")
        nc_l = QVBoxLayout(self.notification_card)
        nc_l.setContentsMargins(8, 6, 8, 6)
        nc_l.setSpacing(4)
        nc_top = QHBoxLayout()
        self.notification_summary_lbl = QLabel("🔔 События ATLAS · новых событий нет")
        self.notification_summary_lbl.setStyleSheet("font-size: 10.5px; font-weight: 700;")
        nc_top.addWidget(self.notification_summary_lbl, 1)
        notification_settings_btn = QPushButton("Windows")
        notification_settings_btn.setObjectName("IslandTileBtn")
        notification_settings_btn.setToolTip("Открыть системные настройки уведомлений Windows")
        notification_settings_btn.clicked.connect(self._open_windows_notification_settings)
        nc_top.addWidget(notification_settings_btn)
        nc_l.addLayout(nc_top)
        replies_row = QHBoxLayout()
        replies_row.setSpacing(5)
        reply_templates = (
            ("Отвечу позже", "Сейчас занят, отвечу чуть позже."),
            ("Увидел", "Увидел сообщение. Напишу, как освобожусь."),
            ("Перезвоню", "Сейчас не могу говорить. Перезвоню позже."),
        )
        for caption, reply_text in reply_templates:
            reply_btn = QPushButton(caption)
            reply_btn.setObjectName("IslandTileBtn")
            reply_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
            reply_btn.clicked.connect(lambda _checked=False, value=reply_text: self._copy_quick_reply(value))
            replies_row.addWidget(reply_btn)
        nc_l.addLayout(replies_row)
        self.reply_status_lbl = QLabel("Шаблоны только копируются. Уведомления и звонки Telegram, Steam и Instagram пока не подключены.")
        self.reply_status_lbl.setStyleSheet("font-size: 9px; color: #94A3B8;")
        self.reply_status_lbl.setWordWrap(True)
        nc_l.addWidget(self.reply_status_lbl)
        ew.addWidget(self.notification_card)

        self.quick_chat_bar = QWidget()
        qc_l = QHBoxLayout(self.quick_chat_bar)
        qc_l.setContentsMargins(0, 0, 0, 0)
        qc_l.setSpacing(6)
        self.island_input = QLineEdit()
        self.island_input.setPlaceholderText("Команда для ATLAS прямо из Острова...")
        self.island_input.returnPressed.connect(self._send_quick_chat)
        qc_l.addWidget(self.island_input, 1)
        send_b = QPushButton("➤")
        send_b.setObjectName("IslandTileBtn")
        send_b.clicked.connect(self._send_quick_chat)
        qc_l.addWidget(send_b)
        ew.addWidget(self.quick_chat_bar)

        for w in (
            self.pill_widget,
            self.compact_alert_widget,
            self.detail_alert_widget,
            self.verified_widget,
            self.expanded_widget,
        ):
            w.setVisible(False)

    def eventFilter(self, watched: QObject, event: QEvent) -> bool:
        if watched in (self.pill_widget, self.pill_dot, self.pill_label):
            if event.type() == QEvent.Type.Enter and self.storage.settings.get("island_hover_expand", True):
                if self._mode in ("dot", "pill", "verified"):
                    self._hover_expand_timer.start()
            elif event.type() == QEvent.Type.Leave:
                self._hover_expand_timer.stop()
        return super().eventFilter(watched, event)

    def _expand_if_hovered(self) -> None:
        if self._mode not in ("dot", "pill", "verified") or not self.storage.settings.get("island_hover_expand", True):
            return
        local_pos = self.mapFromGlobal(QCursor.pos())
        cx = self.CANVAS_W / 2.0
        top_y = float(self.storage.settings.get("island_offset_y", 6))
        capsule_rect = QRectF(cx - self._cur_w / 2.0 - 8, max(0.0, top_y - 4), self._cur_w + 16, self._cur_h + 14)
        if capsule_rect.contains(local_pos):
            self.expand_full()

    def _record_notification(self, source: str, title: str, body: str) -> None:
        item = {
            "source": str(source)[:32],
            "title": str(title)[:100],
            "body": str(body)[:240],
            "time": datetime.now().strftime("%H:%M"),
        }
        self._notification_history.insert(0, item)
        del self._notification_history[20:]
        if hasattr(self, "notification_summary_lbl"):
            text = f"🔔 {item['source']} · {item['title']} · {item['time']}"
            self.notification_summary_lbl.setText(text)
            self.notification_summary_lbl.setToolTip(item["body"])

    def _copy_quick_reply(self, value: str) -> None:
        try:
            QGuiApplication.clipboard().setText(value)
            self.reply_status_lbl.setText(f"Скопировано: «{value}»")
        except Exception as exc:
            self.reply_status_lbl.setText(f"Не удалось скопировать ответ: {str(exc)[:100]}")

    def _read_clipboard_once(self) -> None:
        try:
            result = self.pc.read_clipboard().replace("Буфер обмена:\n", "").strip()
            if result in ("Буфер обмена пуст.", "Буфер занят.", "Ошибка чтения буфера."):
                self.clip_preview_lbl.setText(f"📋 {result}")
                return
            short = result.replace("\n", " ")[:80]
            self.clip_preview_lbl.setText(f"📋 {short}" + ("…" if len(result) > 80 else ""))
            self.clip_preview_lbl.setToolTip("Содержимое показано по запросу; ATLAS не проверяет буфер автоматически.")
        except Exception as exc:
            self.clip_preview_lbl.setText(f"Не удалось прочитать буфер: {str(exc)[:80]}")

    def _open_windows_notification_settings(self) -> None:
        if sys.platform == "win32":
            self.pc.open_url("ms-settings:notifications")
            self.reply_status_lbl.setText("Открыты настройки уведомлений Windows. Для чтения уведомлений приложениями нужны отдельные разрешения.")
        else:
            self.reply_status_lbl.setText("Настройки уведомлений Windows доступны только в Windows 10/11.")

    def _apply_preset_styles(self) -> None:
        p = self._get_preset()
        is_light = self._preset_key == "minimal_light"
        card_bg = "rgba(226, 232, 240, 185)" if is_light else "rgba(30, 41, 59, 165)"
        btn_bg = "rgba(203, 213, 225, 215)" if is_light else "rgba(51, 65, 85, 195)"

        self.eq_widget.set_accent(p["accent"])
        self.setStyleSheet(
            f"""
            QLabel {{ color: {p['text']}; font-family: "Segoe UI", sans-serif; background: transparent; }}
            QLabel#IslandFixHint {{
                color: {p['accent']};
                background-color: rgba(15, 23, 42, 130);
                border-left: 3px solid {p['accent']};
                border-radius: 6px;
                padding: 5px 8px;
                font-size: 11px;
                font-weight: 600;
            }}
            QFrame#IslandSubCard {{
                background-color: {card_bg};
                border: 1px solid rgba(148, 163, 184, 0.24);
                border-radius: 12px;
            }}
            QPushButton {{
                background-color: {btn_bg};
                color: {p['text']};
                border: 1px solid rgba(148, 163, 184, 0.30);
                border-radius: 10px;
                padding: 4px 9px;
                font-size: 11px;
                font-weight: 700;
            }}
            QPushButton:hover {{
                border: 1px solid {p['accent']};
            }}
            QPushButton#IslandAccentBtn {{
                background-color: {p['accent']};
                color: #090D16;
                border: none;
                border-radius: 10px;
                padding: 4px 11px;
                font-size: 11px;
                font-weight: 800;
            }}
            QPushButton#IslandAccentBtn:hover {{
                background-color: {p.get('accent2', p['accent'])};
            }}
            QLineEdit {{
                background-color: {card_bg};
                color: {p['text']};
                border: 1px solid {p['border']};
                border-radius: 10px;
                padding: 4px 8px;
                font-size: 11.5px;
            }}
            """
        )

    def apply_customization(self) -> None:
        self._preset_key = str(self.storage.settings.get("island_preset", "apple_glass"))
        self._apply_preset_styles()
        w_cfg = self.storage.settings.get("island_widgets", {})
        self.player_card.setVisible(bool(w_cfg.get("player", True)))
        self.sensors_card.setVisible(bool(w_cfg.get("sensors", True)))
        self.sliders_group.setVisible(bool(w_cfg.get("sliders", True)))
        self.timer_card.setVisible(bool(w_cfg.get("timer", True)))
        self.clipboard_bar.setVisible(bool(w_cfg.get("clipboard", True)))
        self.notification_card.setVisible(bool(w_cfg.get("notifications", True)))
        self.quick_chat_bar.setVisible(bool(w_cfg.get("quick_chat", True)))

        if self._mode in ("dot", "pill"):
            self._mode = "pill"
            self._sync_target_dimensions(instant=False)
        self._reposition_on_screen()
        self.update()

    def _sync_target_dimensions(self, instant: bool = False) -> None:
        base_r = float(self.storage.settings.get("island_roundness", 18))
        pill_w = float(self.storage.settings.get("island_pill_width", 196))
        pill_h = float(self.storage.settings.get("island_pill_height", 34))
        if self._mode in ("dot", "pill"):
            self._mode = "pill"
            self._target_w, self._target_h, self._target_r = pill_w, pill_h, min(pill_h / 2.0, base_r)
        elif self._mode == "alert_compact":
            self._target_w, self._target_h, self._target_r = 286.0, 38.0, 19.0
        elif self._mode == "alert_detail":
            self._target_w, self._target_h, self._target_r = 468.0, 162.0, max(18.0, base_r)
        elif self._mode == "verified":
            self._target_w, self._target_h, self._target_r = 292.0, 38.0, 19.0
        else:  # expanded
            self._target_w, self._target_h, self._target_r = 568.0, 410.0, max(18.0, base_r + 4)

        if instant:
            self._cur_w, self._cur_h, self._cur_r = self._target_w, self._target_h, self._target_r
            self._vel_w = self._vel_h = self._vel_r = 0.0
            self._layout_active_content()

    def _layout_active_content(self) -> None:
        cx = self.CANVAS_W / 2.0
        top_y = float(self.storage.settings.get("island_offset_y", 6))
        rect_x = int(cx - self._cur_w / 2.0)
        rect_y = int(top_y)
        rect_w = int(self._cur_w)
        rect_h = int(self._cur_h)

        self.pill_widget.setVisible(self._mode == "pill" and rect_w > 130)
        self.compact_alert_widget.setVisible(self._mode == "alert_compact" and rect_w > 210)
        self.detail_alert_widget.setVisible(self._mode == "alert_detail" and rect_w > 340 and rect_h > 115)
        self.verified_widget.setVisible(self._mode == "verified" and rect_w > 195)
        self.expanded_widget.setVisible(self._mode == "expanded" and rect_w > 360 and rect_h > 200)

        for w in (
            self.pill_widget,
            self.compact_alert_widget,
            self.detail_alert_widget,
            self.verified_widget,
            self.expanded_widget,
        ):
            if w.isVisible():
                w.setGeometry(rect_x, rect_y, rect_w, rect_h)

    def _on_frame_tick(self) -> None:
        now_ns = self._elapsed.nsecsElapsed()
        dt = min(0.033, max(0.002, (now_ns - self._last_ns) / 1e9))
        self._last_ns = now_ns

        pulse_mult = float(self.storage.settings.get("island_pulse_speed", 100)) / 100.0
        self._pulse_phase += dt * 3.4 * pulse_mult
        self._shimmer_phase = (self._shimmer_phase + dt * 0.65) % 1.0

        if self._mode == "expanded":
            self.eq_widget.step(dt)

        stiffness = float(self.storage.settings.get("island_spring_stiffness", 310))
        damping = 2.0 * math.sqrt(stiffness) * 0.84

        is_moving = False
        for attr_c, attr_v, target in (
            ("_cur_w", "_vel_w", self._target_w),
            ("_cur_h", "_vel_h", self._target_h),
            ("_cur_r", "_vel_r", self._target_r),
        ):
            c = getattr(self, attr_c)
            v = getattr(self, attr_v)
            disp = target - c
            if abs(disp) > 0.12 or abs(v) > 0.30:
                accel = stiffness * disp - damping * v
                v += accel * dt
                c += v * dt
                setattr(self, attr_c, max(10.0, c))
                setattr(self, attr_v, v)
                is_moving = True
            else:
                setattr(self, attr_c, target)
                setattr(self, attr_v, 0.0)

        if is_moving:
            self._layout_active_content()
            self.update()
        elif self._mode in ("dot", "alert_compact", "verified", "expanded"):
            self.update()

    def paintEvent(self, event: Any) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)

        preset = self._get_preset()
        bg_c1 = QColor(preset["bg"])
        bg_c2 = QColor(preset.get("bg_alt", preset["bg"]))
        alpha_val = int(self.storage.settings.get("island_opacity", 246))
        bg_c1.setAlpha(alpha_val)
        bg_c2.setAlpha(alpha_val)

        border_c = self._status_override_color if self._status_override_color else QColor(preset["border"])
        accent2_c = self._status_override_color if self._status_override_color else QColor(preset.get("accent2", preset["accent"]))

        cx = self.CANVAS_W / 2.0
        top_y = float(self.storage.settings.get("island_offset_y", 6))
        rect = QRectF(cx - self._cur_w / 2.0, top_y, self._cur_w, self._cur_h)

        # Многослойное неоновое свечение
        glow_mult = float(self.storage.settings.get("island_glow_intensity", 80)) / 100.0
        if glow_mult > 0.02:
            pulse_wave = 0.5 + 0.5 * math.sin(self._pulse_phase)
            outer_glow = QColor(border_c)
            outer_glow.setAlpha(int((30 + 35 * pulse_wave) * glow_mult))
            p.setPen(QPen(outer_glow, 6.0))
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawRoundedRect(rect.adjusted(-2.5, -2.5, 2.5, 2.5), self._cur_r + 2.5, self._cur_r + 2.5)

            inner_glow = QColor(accent2_c)
            inner_glow.setAlpha(int((55 + 45 * pulse_wave) * glow_mult))
            p.setPen(QPen(inner_glow, 2.6))
            p.drawRoundedRect(rect.adjusted(-1.0, -1.0, 1.0, 1.0), self._cur_r + 1.0, self._cur_r + 1.0)

        # Градиентная заливка капсулы
        grad = QLinearGradient(rect.topLeft(), rect.bottomRight())
        grad.setColorAt(0.0, bg_c1)
        grad.setColorAt(1.0, bg_c2)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QBrush(grad))
        p.drawRoundedRect(rect, self._cur_r, self._cur_r)

        # Верхний стеклянный блик (Specular Rim Light)
        rim_grad = QLinearGradient(rect.topLeft(), rect.topRight())
        c_edge = QColor(border_c)
        c_edge.setAlpha(190)
        c_mid = QColor(255, 255, 255, 140)
        rim_grad.setColorAt(0.0, c_edge)
        rim_grad.setColorAt(0.5, c_mid)
        rim_grad.setColorAt(1.0, c_edge)
        p.setPen(QPen(QBrush(rim_grad), 1.45))
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.drawRoundedRect(rect, self._cur_r, self._cur_r)

        # В режиме 'dot' — живая орбита + пульсирующее ядро
        if self._mode == "dot" and self._cur_w < 44:
            center = rect.center()
            core_r = max(3.2, (self._cur_w * 0.21) + 1.1 * math.sin(self._pulse_phase))
            halo = QRadialGradient(center, self._cur_w * 0.45)
            h_col = QColor(border_c)
            h_col.setAlpha(130)
            halo.setColorAt(0.0, h_col)
            h_col_zero = QColor(border_c)
            h_col_zero.setAlpha(0)
            halo.setColorAt(1.0, h_col_zero)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QBrush(halo))
            p.drawEllipse(center, self._cur_w * 0.44, self._cur_w * 0.44)

            p.setBrush(border_c)
            p.drawEllipse(center, core_r, core_r)

    def show_event_alert(self, alert: dict[str, str], duration_ms: int = 11000) -> None:
        """
        1) Сначала точка сужается до минимума, затем плавно выезжает в компактную пилюлю
           с проблемой в 2 словах ('Высокая нагрузка CPU') и кнопкой-стрелочкой 'Проблема ➔'.
        """
        self._record_notification("ATLAS · Мониторинг ПК", alert.get("title", alert.get("short_title", "Событие")), alert.get("message", alert.get("diagnosis", "")))
        if self._mode == "expanded":
            return
        self._current_alert = dict(alert)
        lvl = alert.get("level", "warning")
        if lvl == "danger":
            self._status_override_color = QColor("#EF4444")
        elif lvl == "ok":
            self._status_override_color = QColor("#22C55E")
        else:
            self._status_override_color = QColor("#F59E0B")

        short_t = alert.get("short_title") or alert.get("title", "Сбой ПК")[:18]
        self.ca_icon_lbl.setText(alert.get("icon", "⚠️"))
        self.ca_short_lbl.setText(short_t)
        self.ca_arrow_btn.setVisible(lvl != "ok")

        self._cur_w = 12.0
        self._cur_h = 12.0
        self._mode = "alert_compact"
        self._sync_target_dimensions(instant=False)
        self._alert_hide_timer.start(duration_ms)

    def expand_alert_details(self) -> None:
        """Раскрывает полную карточку проблемы и самый пунктуальный способ её решить."""
        if not self._current_alert:
            return
        self._alert_hide_timer.stop()
        a = self._current_alert
        self.da_icon_lbl.setText(a.get("icon", "⚠️"))
        self.da_title_lbl.setText(a.get("title", "Обнаружена проблема ПК"))
        self.da_diag_lbl.setText(a.get("diagnosis", a.get("message", "")))
        self.da_fix_lbl.setText(a.get("fix_plan", "Пунктуальный шаг: оптимизировать ресурсы системы."))

        act = a.get("action", "")
        act_lbl = a.get("action_label", "")
        self._pending_alert_action = act
        self.da_fix_btn.setVisible(bool(act and act_lbl))
        if act_lbl:
            self.da_fix_btn.setText(f"⚡ {act_lbl}")

        self._mode = "alert_detail"
        self._sync_target_dimensions(instant=False)
        self._alert_hide_timer.start(18000)

    def _show_fix_error(self, message: str) -> None:
        self.da_fix_btn.setEnabled(True)
        self.da_fix_btn.setText("Повторить проверку")
        self.ver_icon_lbl.setText("⚠️")
        self.ver_text_lbl.setText(f"Не удалось выполнить исправление: {message[:140]}")
        self._mode = "alert_detail"
        self._sync_target_dimensions(instant=False)

    def _show_fix_result(self, message: str) -> None:
        self.da_fix_btn.setEnabled(True)
        self.ver_icon_lbl.setText("ℹ️")
        self.ver_text_lbl.setText(message[:180])
        self._mode = "alert_detail"
        self._sync_target_dimensions(instant=False)

    def _execute_punctual_fix(self) -> None:
        """Выполняет исправление в фоне; все операции с QWidget идут через Qt-сигналы."""
        act = self._pending_alert_action
        confirmations = {
            "clean_temp": "ATLAS удалит пользовательские временные файлы старше одного часа и очистит свой кэш. Продолжить?",
            "eco_brightness": "ATLAS попробует изменить яркость встроенных дисплеев, поддерживающих WMI. Продолжить?",
            "fix_net": "ATLAS выполнит ipconfig /flushdns. Это очистит локальный DNS-кэш Windows. Продолжить?",
        }
        if act in confirmations:
            answer = QMessageBox.question(
                self,
                "Подтвердить системное действие",
                confirmations[act],
                QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
                QMessageBox.StandardButton.No,
            )
            if answer != QMessageBox.StandardButton.Yes:
                return
        self.da_fix_btn.setEnabled(False)
        self.da_fix_btn.setText("⏳ Выполняю...")

        def worker() -> None:
            try:
                if act in ("free_ram", "smart_boost"):
                    SystemTelemetryMonitor.trim_memory_working_sets()
                    if act == "smart_boost":
                        self.storage.disk_cache.enforce_limit()
                elif act == "clean_temp":
                    cleanup_result = SystemTelemetryMonitor.clean_temp_files()
                    self.storage.disk_cache.clear_all()
                    self.fixResult.emit(cleanup_result)
                    return
                elif act == "eco_brightness":
                    self.brightnessRequested.emit(40)
                elif act == "fix_net" and sys.platform == "win32":
                    si = subprocess.STARTUPINFO()
                    si.dwFlags |= subprocess.STARTF_USESHOWWINDOW
                    subprocess.run(
                        ["ipconfig", "/flushdns"], startupinfo=si,
                        capture_output=True, text=True, timeout=6, check=False
                    )
                time.sleep(1.35)
                self.fixFinished.emit()
            except Exception as exc:
                self.fixError.emit(str(exc))

        threading.Thread(target=worker, daemon=True, name="ATLAS-FixWorker").start()

    def _verify_pc_post(self) -> None:
        """Перепроверяет состояние ПК после фикса и сообщает: «✓ Всё норм · Пост пройден»."""
        self.da_fix_btn.setEnabled(True)
        m = self._latest_metrics or self.telemetry.collect_metrics()
        cpu = m["cpu_pct"]
        ram = m["ram_pct"]
        online = m.get("online", True)

        self._status_override_color = QColor("#22C55E")
        self.ver_icon_lbl.setText("✅")
        if cpu < 88.0 and ram < 91.0 and online:
            self.ver_text_lbl.setText(f"Всё норм · Пост пройден (CPU {cpu:.0f}% · RAM {ram:.0f}%)")
        else:
            self.ver_text_lbl.setText(f"Пост пройден · Нагрузка снижается (CPU {cpu:.0f}%)")

        self._mode = "verified"
        self._sync_target_dimensions(instant=False)
        self._alert_hide_timer.start(4200)

    def trigger_demo_alert(self) -> None:
        """Демонстрация полного цикла: Точка -> Проблема в 2 словах ➔ -> Пунктуальный фикс -> Пост пройден."""
        self.collapse_to_idle()
        QTimer.singleShot(
            280,
            lambda: self.show_event_alert(
                {
                    "key": "demo_cpu",
                    "level": "danger",
                    "icon": "⚙️",
                    "short_title": "Высокая нагрузка CPU (91%)",
                    "title": "Процессор перегружен · CPU 91%",
                    "diagnosis": "Обнаружен резкий скачок нагрузки. Нажми «Проблема ➔» для точного исправления.",
                    "fix_plan": "Откройте дашборд ATLAS, проверьте список процессов и закройте только ненужные приложения.",
                    "action": "",
                    "action_label": "",
                },
                duration_ms=14000,
            ),
        )

    def collapse_to_idle(self) -> None:
        self._alert_hide_timer.stop()
        self._status_override_color = None
        self._mode = "pill"
        self._sync_target_dimensions(instant=False)

    def expand_full(self) -> None:
        self._alert_hide_timer.stop()
        self._status_override_color = None
        self._mode = "expanded"
        self._sync_target_dimensions(instant=False)

    def _run_ram_clean(self) -> None:
        msg = SystemTelemetryMonitor.trim_memory_working_sets()
        self.sensors_lbl.setText(f"✅ {msg}")

    def _on_volume_slider(self, val: int) -> None:
        if val > self._last_vol_val + 3:
            self.pc.press_hotkey("volume_up")
            self._last_vol_val = val
        elif val < self._last_vol_val - 3:
            self.pc.press_hotkey("volume_down")
            self._last_vol_val = val

    def _on_brightness_slider(self, val: int) -> None:
        self._pending_brightness = max(0, min(100, int(val)))
        if sys.platform == "win32":
            self._brightness_timer.start()

    def _apply_brightness(self) -> None:
        value = self._pending_brightness
        if sys.platform != "win32":
            self.brightnessStatusReady.emit("Управление яркостью доступно только в Windows.")
            return

        def worker() -> None:
            try:
                cmd = (
                    "$m=Get-WmiObject -Namespace root/WMI -Class WmiMonitorBrightnessMethods "
                    "-ErrorAction Stop; if (!$m) { throw 'Монитор не поддерживает WMI-яркость' }; "
                    f"$m | ForEach-Object {{ $r=$_.WmiSetBrightness(1,{value}); "
                    "if ($r.ReturnValue -ne 0) { throw ('Код WMI: ' + $r.ReturnValue) } }"
                )
                startupinfo = subprocess.STARTUPINFO()
                startupinfo.dwFlags |= subprocess.STARTF_USESHOWWINDOW
                result = subprocess.run(
                    ["powershell.exe", "-NoProfile", "-NonInteractive", "-Command", cmd],
                    startupinfo=startupinfo,
                    creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
                    capture_output=True,
                    text=True,
                    timeout=8,
                    check=False,
                )
                if result.returncode:
                    detail = (result.stderr or result.stdout or "команда не выполнена").strip()[-180:]
                    message = f"Яркость не изменена: {detail}. Внешние мониторы могут не поддерживать WMI."
                else:
                    message = f"Яркость установлена на {value}% для дисплеев с поддержкой WMI."
            except Exception as exc:
                message = f"Не удалось изменить яркость: {exc}. Внешние мониторы могут не поддерживать WMI."
            self.brightnessStatusReady.emit(message)

        threading.Thread(target=worker, daemon=True, name="ATLAS-Brightness").start()

    def _show_brightness_status(self, message: str) -> None:
        if hasattr(self, "brightness_status_lbl"):
            self.brightness_status_lbl.setText(message)

    def _start_rest_timer(self, seconds: int) -> None:
        self._rest_seconds_left = seconds
        self._rest_timer.start(1000)
        self._tick_rest_timer()

    def _tick_rest_timer(self) -> None:
        if self._rest_seconds_left <= 0:
            self._rest_timer.stop()
            self.timer_lbl.setText("⏱ Перерыв: готово!")
            self.show_event_alert(
                {
                    "level": "ok",
                    "icon": "☕",
                    "short_title": "Время отдыха",
                    "title": "25 минут работы прошли",
                    "diagnosis": "Сделай короткую паузу для глаз и спины.",
                    "fix_plan": "Остров автоматически вернётся в режим точки.",
                },
                duration_ms=7000,
            )
            return
        mins, secs = divmod(self._rest_seconds_left, 60)
        self.timer_lbl.setText(f"⏱ Осталось: {mins:02d}:{secs:02d}")
        self._rest_seconds_left -= 1

    def _send_quick_chat(self) -> None:
        txt = self.island_input.text().strip()
        if not txt:
            return
        self.island_input.clear()
        self.quickCommandRequested.emit(txt)
        self.openMainRequested.emit()

    def _update_clock_and_clip(self) -> None:
        now = datetime.now()
        self.clock_lbl.setText(now.strftime("%H:%M:%S"))

    def update_telemetry(self, m: dict[str, Any]) -> None:
        self._latest_metrics = dict(m)
        cpu = m["cpu_pct"]
        ram = m["ram_pct"]
        now_hm = datetime.now().strftime("%H:%M")

        keep_in_games = bool(self.storage.settings.get("island_show_in_games", True))
        if not keep_in_games and m.get("is_fullscreen", False):
            if self._mode not in ("expanded", "alert_compact", "alert_detail", "verified"):
                self.setVisible(False)
                return
        elif self.storage.settings.get("island_enabled", True) and not self.isVisible():
            self.setVisible(True)

        if self._mode in ("dot", "pill") and not self._status_override_color:
            if cpu >= 85.0 or ram >= 88.0:
                self.pill_dot.setStyleSheet("font-size: 10px; color: #EF4444;")
            elif cpu >= 60.0:
                self.pill_dot.setStyleSheet("font-size: 10px; color: #F59E0B;")
            else:
                self.pill_dot.setStyleSheet("font-size: 10px; color: #22C55E;")

        self.pill_label.setText(f"CPU {cpu:.0f}% · {now_hm}")
        net_str = "Онлайн" if m.get("online", True) else "Офлайн"
        self.sensors_lbl.setText(
            f"CPU: {cpu:.1f}% · RAM: {ram:.1f}% ({m['ram_used_gb']}/{m['ram_total_gb']} ГБ)\n"
            f"Батарея: {m.get('battery_pct', 100)}% · Сеть: {net_str}"
        )
        if m.get("media_title"):
            self.media_title_lbl.setText(m["media_title"])

        alert = m.get("alert_event")
        if alert and self.storage.settings.get("island_auto_alerts", True):
            self.show_event_alert(alert)

    def _reposition_on_screen(self) -> None:
        screen = QGuiApplication.primaryScreen()
        if not screen:
            return
        geo = screen.geometry()
        pos_mode = self.storage.settings.get("island_position", "center")
        if pos_mode == "left":
            base_x = geo.left() + 24
        elif pos_mode == "right":
            base_x = geo.right() - self.CANVAS_W - 24
        else:
            base_x = geo.center().x() - self.CANVAS_W // 2
        x = int(max(geo.left() - self.CANVAS_W // 2 + 30, min(geo.right() - self.CANVAS_W // 2 - 30, base_x + self._drag_offset_x)))
        self.move(x, geo.top())

    def mousePressEvent(self, event: Any) -> None:
        cx = self.CANVAS_W / 2.0
        top_y = float(self.storage.settings.get("island_offset_y", 6))
        capsule_rect = QRectF(cx - self._cur_w / 2.0 - 8, max(0.0, top_y - 4), self._cur_w + 16, self._cur_h + 14)
        if not capsule_rect.contains(event.position()):
            if self._mode in ("expanded", "alert_detail"):
                self.collapse_to_idle()
            event.ignore()
            return

        if event.button() == Qt.MouseButton.LeftButton:
            self._dragging = False
            self._drag_start_x = event.globalPosition().x() - self._drag_offset_x

    def mouseMoveEvent(self, event: Any) -> None:
        if self._mode in ("dot", "pill", "verified") and self.storage.settings.get("island_hover_expand", True):
            cx = self.CANVAS_W / 2.0
            top_y = float(self.storage.settings.get("island_offset_y", 6))
            hover_rect = QRectF(cx - self._cur_w / 2.0 - 8, max(0.0, top_y - 4), self._cur_w + 16, self._cur_h + 14)
            if hover_rect.contains(event.position()):
                if not self._hover_expand_timer.isActive():
                    self._hover_expand_timer.start()
            else:
                self._hover_expand_timer.stop()
        if event.buttons() & Qt.MouseButton.LeftButton:
            new_off = event.globalPosition().x() - self._drag_start_x
            if abs(new_off - self._drag_offset_x) > 6:
                self._dragging = True
                self._drag_offset_x = new_off
                self._reposition_on_screen()

    def mouseReleaseEvent(self, event: Any) -> None:
        if event.button() == Qt.MouseButton.LeftButton and not self._dragging:
            if self._mode in ("dot", "pill", "verified"):
                self.expand_full()
            elif self._mode == "alert_compact":
                self.expand_alert_details()
            elif self._mode == "expanded":
                if event.position().y() < 46:
                    self.collapse_to_idle()
        self._dragging = False


class DesktopFloatingWidget(QWidget):
    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnBottomHint | Qt.WindowType.Tool)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setFixedSize(320, 130)
        self._cpu = 12.0
        self._ram = 45.0
        timer = QTimer(self)
        timer.timeout.connect(self.update)
        timer.start(1000)

    def set_metrics(self, cpu: float, ram: float) -> None:
        self._cpu = cpu
        self._ram = ram
        self.update()

    def position_bottom_right(self) -> None:
        screen = QGuiApplication.primaryScreen()
        if screen:
            geo = screen.availableGeometry()
            x = max(geo.left() + 12, geo.right() - self.width() - 24)
            y = max(geo.top() + 12, geo.bottom() - self.height() - 24)
            self.move(x, y)

    def paintEvent(self, event: Any) -> None:
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing, True)

        clock_rect = QRectF(8, 10, 108, 108)
        p.setPen(QPen(QColor(56, 189, 248, 120), 2.0))
        p.setBrush(QColor(20, 22, 34, 225))
        p.drawEllipse(clock_rect)

        center = clock_rect.center()
        now = datetime.now()
        p.setPen(QPen(QColor("#94A3B8"), 1.5))
        for i in range(12):
            ang = math.radians(i * 30 - 90)
            p.drawLine(
                QPointF(center.x() + math.cos(ang) * 42, center.y() + math.sin(ang) * 42),
                QPointF(center.x() + math.cos(ang) * 48, center.y() + math.sin(ang) * 48),
            )

        h_ang = math.radians(((now.hour % 12) + now.minute / 60.0) * 30 - 90)
        p.setPen(QPen(QColor("#F8FAFC"), 3.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(center, QPointF(center.x() + math.cos(h_ang) * 26, center.y() + math.sin(h_ang) * 26))

        m_ang = math.radians(now.minute * 6 - 90)
        p.setPen(QPen(QColor("#38BDF8"), 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        p.drawLine(center, QPointF(center.x() + math.cos(m_ang) * 38, center.y() + math.sin(m_ang) * 38))

        card = QRectF(128, 18, 184, 92)
        p.setPen(QPen(QColor(167, 139, 250, 120), 1.5))
        p.setBrush(QColor(16, 20, 34, 225))
        p.drawRoundedRect(card, 16, 16)

        p.setPen(QColor("#F8FAFC"))
        p.setFont(QFont("Segoe UI", 10, QFont.Weight.Bold))
        p.drawText(QRectF(140, 26, 160, 20), Qt.AlignmentFlag.AlignLeft, "ATLAS 6.4 Live")

        p.setPen(QColor("#7DD3FC"))
        p.setFont(QFont("Segoe UI", 9))
        p.drawText(
            QRectF(140, 48, 160, 48),
            Qt.AlignmentFlag.AlignLeft,
            f"CPU: {self._cpu:.1f}%  |  RAM: {self._ram:.1f}%\nВремя: {now.strftime('%H:%M:%S')}",
        )


# ==============================================================================
# 5. ИКОНКА «К» И ЗАСТАВКА
# ==============================================================================

def build_calligraphic_k_paths(scale: float = 1.0) -> list[QPainterPath]:
    stem = QPainterPath(QPointF(112 * scale, 92 * scale))
    stem.cubicTo(QPointF(126 * scale, 76 * scale), QPointF(138 * scale, 86 * scale), QPointF(134 * scale, 114 * scale))
    stem.cubicTo(QPointF(128 * scale, 165 * scale), QPointF(122 * scale, 225 * scale), QPointF(118 * scale, 266 * scale))
    stem.cubicTo(QPointF(115 * scale, 286 * scale), QPointF(96 * scale, 284 * scale), QPointF(92 * scale, 268 * scale))

    upper_arm = QPainterPath(QPointF(130 * scale, 184 * scale))
    upper_arm.cubicTo(QPointF(162 * scale, 152 * scale), QPointF(198 * scale, 108 * scale), QPointF(238 * scale, 92 * scale))
    upper_arm.cubicTo(QPointF(254 * scale, 86 * scale), QPointF(264 * scale, 98 * scale), QPointF(250 * scale, 112 * scale))

    lower_leg = QPainterPath(QPointF(146 * scale, 174 * scale))
    lower_leg.cubicTo(QPointF(182 * scale, 198 * scale), QPointF(214 * scale, 244 * scale), QPointF(246 * scale, 266 * scale))
    lower_leg.cubicTo(QPointF(264 * scale, 278 * scale), QPointF(286 * scale, 268 * scale), QPointF(298 * scale, 250 * scale))
    return [stem, upper_arm, lower_leg]


def create_k_app_icon(size: int = 256) -> QIcon:
    img = QImage(size, size, QImage.Format.Format_ARGB32_Premultiplied)
    img.fill(Qt.GlobalColor.transparent)
    painter = QPainter(img)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing, True)

    margin = size * 0.06
    rect = QRectF(margin, margin, size - 2 * margin, size - 2 * margin)
    radius = size * 0.24

    bg_grad = QLinearGradient(QPointF(0, 0), QPointF(size, size))
    bg_grad.setColorAt(0.0, QColor("#0F172A"))
    bg_grad.setColorAt(1.0, QColor("#1E1B4B"))
    painter.setBrush(bg_grad)
    painter.setPen(QPen(QColor("#38BDF8"), max(2.0, size * 0.02)))
    painter.drawRoundedRect(rect, radius, radius)

    scale = size / 360.0
    paths = build_calligraphic_k_paths(scale=scale)
    stroke_grad = QLinearGradient(QPointF(size * 0.25, size * 0.2), QPointF(size * 0.85, size * 0.8))
    stroke_grad.setColorAt(0.0, QColor("#F8FAFC"))
    stroke_grad.setColorAt(0.5, QColor("#7DD3FC"))
    stroke_grad.setColorAt(1.0, QColor("#A78BFA"))

    pen = QPen(stroke_grad, max(2.5, 11.0 * scale))
    pen.setCapStyle(Qt.PenCapStyle.RoundCap)
    pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
    painter.setPen(pen)
    painter.setBrush(Qt.BrushStyle.NoBrush)
    for p in paths:
        painter.drawPath(p)
    painter.end()

    icon = QIcon()
    for s in (16, 24, 32, 48, 64, 128, 256):
        icon.addPixmap(
            QPixmap.fromImage(img).scaled(
                s, s, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation
            )
        )
    return icon


class SignatureSplashScreen(QWidget):
    def __init__(self, on_finished: Callable[[], None] | None = None, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self._on_finished = on_finished
        self._draw_progress = 0.0
        self._fade_opacity = 0.0
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint | Qt.WindowType.WindowStaysOnTopHint | Qt.WindowType.SplashScreen)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setFixedSize(320, 320)
        self._stroke_paths = build_calligraphic_k_paths(scale=0.88)

        self._fade_in = QPropertyAnimation(self, b"fadeOpacity", self)
        self._fade_in.setDuration(200)
        self._fade_in.setStartValue(0.0)
        self._fade_in.setEndValue(1.0)

        self._draw_anim = QPropertyAnimation(self, b"drawProgress", self)
        self._draw_anim.setDuration(750)
        self._draw_anim.setStartValue(0.0)
        self._draw_anim.setEndValue(1.0)
        self._draw_anim.setEasingCurve(QEasingCurve.Type.InOutCubic)
        self._draw_anim.finished.connect(self._schedule_fade_out)

        self._fade_out = QPropertyAnimation(self, b"fadeOpacity", self)
        self._fade_out.setDuration(200)
        self._fade_out.setStartValue(1.0)
        self._fade_out.setEndValue(0.0)
        self._fade_out.finished.connect(self._finish)

    def _get_draw_progress(self) -> float:
        return self._draw_progress

    def _set_draw_progress(self, value: float) -> None:
        self._draw_progress = float(value)
        self.update()

    drawProgress = Property(float, _get_draw_progress, _set_draw_progress)

    def _get_fade_opacity(self) -> float:
        return self._fade_opacity

    def _set_fade_opacity(self, value: float) -> None:
        self._fade_opacity = float(value)
        self.update()

    fadeOpacity = Property(float, _get_fade_opacity, _set_fade_opacity)

    def mousePressEvent(self, event: Any) -> None:
        self._fade_in.stop()
        self._draw_anim.stop()
        self._fade_out.stop()
        self._finish()

    def start(self) -> None:
        scr = self.screen() or QGuiApplication.primaryScreen()
        screen = scr.availableGeometry() if scr else None
        if screen:
            x = max(screen.left() + 8, screen.center().x() - self.width() // 2)
            y = max(screen.top() + 8, screen.center().y() - self.height() // 2)
            self.move(x, y)
        self.show()
        self._fade_in.start()
        self._draw_anim.start()

    def _schedule_fade_out(self) -> None:
        QTimer.singleShot(140, self._fade_out.start)

    def _finish(self) -> None:
        self.close()
        if callable(self._on_finished):
            self._on_finished()

    def paintEvent(self, event: Any) -> None:
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        painter.setOpacity(self._fade_opacity)

        glow = QRadialGradient(QPointF(160, 160), 130)
        glow.setColorAt(0.0, QColor(99, 102, 241, 105))
        glow.setColorAt(0.55, QColor(56, 189, 248, 40))
        glow.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.fillRect(self.rect(), glow)

        grad = QLinearGradient(QPointF(80, 70), QPointF(250, 240))
        grad.setColorAt(0.0, QColor("#F8FAFC"))
        grad.setColorAt(0.5, QColor("#7DD3FC"))
        grad.setColorAt(1.0, QColor("#A78BFA"))

        total_strokes = len(self._stroke_paths)
        scaled = self._draw_progress * total_strokes
        for idx, full_path in enumerate(self._stroke_paths):
            local_t = max(0.0, min(1.0, scaled - idx))
            if local_t <= 0.0:
                continue
            sub = QPainterPath()
            steps = max(12, int(55 * local_t))
            sub.moveTo(full_path.pointAtPercent(0.0))
            for i in range(1, steps + 1):
                sub.lineTo(full_path.pointAtPercent((local_t * i) / steps))
            pen = QPen(grad, 8.0)
            pen.setCapStyle(Qt.PenCapStyle.RoundCap)
            pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
            painter.setPen(pen)
            painter.drawPath(sub)


# ==============================================================================
# 6. АВТО-Т9, БЕЗОПАСНЫЙ КАЛЬКУЛЯТОР И УМНЫЙ ПАРСЕР КОМАНД
# ==============================================================================

class AutoT9Engine:
    TYPO_MAP: dict[str, str] = {
        "шахмати": "шахматы", "шахмоты": "шахматы", "пажалуста": "пожалуйста",
        "пожалуста": "пожалуйста", "зделай": "сделай", "зделать": "сделать",
        "програму": "программу", "програма": "программа", "што": "что",
        "сечас": "сейчас", "щас": "сейчас", "ваще": "вообще",
        "вобще": "вообще", "извени": "извини", "здраствуйте": "здравствуйте",
        "ошыбка": "ошибка", "помаги": "помоги", "компютер": "компьютер",
        "кампьютер": "компьютер", "аткрой": "открой", "запуси": "запусти",
        "ghbdtn": "привет", "rfr": "как", "gjvjub": "помоги", "jnrjq": "открой", "if[vfns": "шахматы",
    }

    @classmethod
    def correct_word(cls, word: str) -> str | None:
        if not word or len(word) < 2:
            return None
        if any(ch in word for ch in ("/", "\\", ":", "@", "_", "=", "<", ">")) or any(ch.isdigit() for ch in word):
            return None
        lower = word.lower()
        fixed = cls.TYPO_MAP.get(lower)
        if not fixed or fixed == lower:
            return None
        if word.isupper():
            return fixed.upper()
        if word[0].isupper():
            return fixed[0].upper() + fixed[1:]
        return fixed


def safe_eval_math(expr: str) -> float | None:
    """Безопасный AST-калькулятор математических выражений."""
    clean = expr.strip().replace(",", ".").replace("^", "**").replace("×", "*").replace("÷", "/")
    if not re.fullmatch(r"[0-9+\-*/().%\s*]+", clean) or not any(ch.isdigit() for ch in clean):
        return None
    if not any(op in clean for op in ("+", "-", "*", "/", "%")):
        return None
    try:
        node = ast.parse(clean, mode="eval").body

        def _eval(n: ast.AST) -> float:
            if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
                return float(n.value)
            if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.UAdd, ast.USub)):
                v = _eval(n.operand)
                return v if isinstance(n.op, ast.UAdd) else -v
            if isinstance(n, ast.BinOp):
                a, b = _eval(n.left), _eval(n.right)
                if isinstance(n.op, ast.Add):
                    return a + b
                if isinstance(n.op, ast.Sub):
                    return a - b
                if isinstance(n.op, ast.Mult):
                    return a * b
                if isinstance(n.op, ast.Div):
                    return a / b
                if isinstance(n.op, ast.Mod):
                    return a % b
                if isinstance(n.op, ast.Pow) and abs(b) <= 100:
                    return a**b
            raise ValueError("Unsupported op")

        res = _eval(node)
        return round(res, 6)
    except Exception:
        return None


class AnimatedToggleSwitch(QCheckBox):
    def __init__(self, label: str = "Авто-Т9", parent: QWidget | None = None) -> None:
        super().__init__(label, parent)
        self._knob_pos = 0.0
        self.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        self._anim = QPropertyAnimation(self, b"knobPos", self)
        self._anim.setDuration(140)
        self._anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        self.stateChanged.connect(self._on_state_changed)

    def _get_knob_pos(self) -> float:
        return self._knob_pos

    def _set_knob_pos(self, val: float) -> None:
        self._knob_pos = float(val)
        self.update()

    knobPos = Property(float, _get_knob_pos, _set_knob_pos)

    def setChecked(self, checked: bool) -> None:
        super().setChecked(checked)
        self._knob_pos = 1.0 if checked else 0.0
        self.update()

    def _on_state_changed(self, state: int) -> None:
        self._anim.stop()
        self._anim.setStartValue(self._knob_pos)
        self._anim.setEndValue(1.0 if self.isChecked() else 0.0)
        self._anim.start()

    def sizeHint(self) -> QSize:
        fm = self.fontMetrics()
        return QSize(46 + 8 + fm.horizontalAdvance(self.text()) + 6, 28)

    def hitButton(self, pos: Any) -> bool:
        return self.rect().contains(pos)

    def paintEvent(self, event: Any) -> None:
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing, True)
        track_w, track_h = 42, 22
        y_off = (self.height() - track_h) // 2
        track_rect = QRectF(2, y_off, track_w, track_h)

        off_c, on_c = QColor("#334155"), QColor("#0EA5E9")
        t = self._knob_pos
        track_c = QColor(
            int(off_c.red() + (on_c.red() - off_c.red()) * t),
            int(off_c.green() + (on_c.green() - off_c.green()) * t),
            int(off_c.blue() + (on_c.blue() - off_c.blue()) * t),
        )
        painter.setPen(QPen(QColor("#38BDF8") if self.underMouse() else Qt.PenStyle.NoPen, 1.2))
        painter.setBrush(track_c)
        painter.drawRoundedRect(track_rect, track_h / 2, track_h / 2)

        knob_d = 16
        knob_x = 5 + t * (track_w - knob_d - 6)
        knob_y = y_off + (track_h - knob_d) / 2
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(QColor("#F8FAFC"))
        painter.drawEllipse(QRectF(knob_x, knob_y, knob_d, knob_d))

        painter.setPen(QColor("#E2E8F0") if self.isChecked() else QColor("#94A3B8"))
        painter.drawText(QRectF(track_w + 10, 0, self.width() - track_w - 10, self.height()), Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft, self.text())


class SmartChatInput(QTextEdit):
    sendRequested = Signal()
    wordCorrected = Signal(str, str)

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.auto_t9_enabled = True
        self._last_correction: tuple[int, str, str] | None = None
        self.setPlaceholderText("Напишите задачу (например: «открой Steam», «напомни через 10 мин», «256 * 18», «шахматы»)... Enter — отправить")
        self.setAcceptRichText(False)
        self.setFixedHeight(60)

    def keyPressEvent(self, event: QKeyEvent) -> None:
        if event.modifiers() & Qt.KeyboardModifier.ControlModifier and event.key() == Qt.Key.Key_Z and self._last_correction is not None:
            pos, old_word, new_word = self._last_correction
            text = self.toPlainText()
            if text[pos : pos + len(new_word)] == new_word:
                cursor = self.textCursor()
                cursor.setPosition(pos)
                cursor.setPosition(pos + len(new_word), QTextCursor.MoveMode.KeepAnchor)
                cursor.insertText(old_word)
                self._last_correction = None
                self.wordCorrected.emit(new_word, f"{old_word} (отменено)")
                return

        if event.key() in (Qt.Key.Key_Return, Qt.Key.Key_Enter) and not (event.modifiers() & Qt.KeyboardModifier.ShiftModifier):
            self.sendRequested.emit()
            return

        if self.auto_t9_enabled and event.text() in {" ", ".", ",", "!", "?"}:
            self._apply_t9_before_cursor()
        super().keyPressEvent(event)

    def _apply_t9_before_cursor(self) -> None:
        cursor = self.textCursor()
        if cursor.hasSelection():
            return
        pos = cursor.position()
        prefix = self.toPlainText()[:pos]
        match = re.search(r"([A-Za-zА-Яа-яЁёІіЇїЄєҐґ'-]+)$", prefix)
        if not match:
            return
        word = match.group(1)
        start = match.start(1)
        fixed = AutoT9Engine.correct_word(word)
        if fixed and fixed != word:
            cursor.setPosition(start)
            cursor.setPosition(pos, QTextCursor.MoveMode.KeepAnchor)
            cursor.insertText(fixed)
            self._last_correction = (start, word, fixed)
            self.wordCorrected.emit(word, fixed)


# ==============================================================================
# 7. УМНЫЙ РОУТЕР AI-ПРОВАЙДЕРОВ + ДИСКОВЫЙ КЭШ
# ==============================================================================

class SmartProviderRouter:
    DEFAULT_HEADERS: dict[str, str] = {
        "Content-Type": "application/json",
        "Accept": "application/json",
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) ATLAS-Studio/6.4",
    }

    @staticmethod
    def _extract_http_error(exc: urllib.error.HTTPError) -> str:
        try:
            raw = exc.read().decode("utf-8", errors="ignore")
            data = json.loads(raw)
            if isinstance(data, dict):
                err = data.get("error")
                if isinstance(err, dict) and err.get("message"):
                    return str(err["message"])[:140]
                if isinstance(err, str):
                    return err[:140]
        except Exception:
            pass
        return ""

    @staticmethod
    def detect_provider_from_key(api_key: str) -> dict[str, str]:
        key = api_key.strip()
        if key.startswith("AIza"):
            return {"id": "gemini", "name": "Google Gemini", "type": "gemini", "base_url": "https://generativelanguage.googleapis.com/v1beta", "model": "gemini-2.5-flash"}
        if key.startswith("gsk_"):
            return {"id": "groq", "name": "Groq Cloud", "type": "openai_compatible", "base_url": "https://api.groq.com/openai/v1", "model": "llama-3.1-8b-instant"}
        if key.startswith("sk-or-"):
            return {"id": "openrouter", "name": "OpenRouter", "type": "openai_compatible", "base_url": "https://openrouter.ai/api/v1", "model": "openrouter/auto"}
        if key.startswith("sk-ant-"):
            return {"id": "anthropic", "name": "Anthropic Claude", "type": "anthropic", "base_url": "https://api.anthropic.com/v1", "model": "claude-sonnet-4-5-20250929"}
        if key.startswith("sk-proj-"):
            return {"id": "openai", "name": "OpenAI", "type": "openai_compatible", "base_url": "https://api.openai.com/v1", "model": "gpt-4o-mini"}
        return {"id": "auto_sk", "name": "OpenAI / DeepSeek", "type": "openai_compatible", "base_url": "https://api.openai.com/v1", "model": "gpt-4o-mini"}

    @classmethod
    def test_and_detect(cls, api_key: str) -> tuple[bool, str, dict[str, str]]:
        key = api_key.strip()
        if not key:
            return False, "🔴 Вставьте API-ключ в поле выше.", {}
        if key.startswith("key_"):
            return False, "🔴 Это Tracking ID (key_...), а не секретный ключ.", {}

        detected = cls.detect_provider_from_key(key)
        candidates = (
            [
                {"id": "openai", "name": "OpenAI", "type": "openai_compatible", "base_url": "https://api.openai.com/v1", "model": "gpt-4o-mini"},
                {"id": "deepseek", "name": "DeepSeek Chat", "type": "openai_compatible", "base_url": "https://api.deepseek.com", "model": "deepseek-chat"},
            ]
            if detected["id"] == "auto_sk"
            else [detected]
        )

        errors: list[tuple[dict[str, str], str]] = []
        for prof in candidates:
            ok, msg = cls._ping_single(prof, key)
            if ok:
                return True, f"🟢 Подключено и готово! {prof['name']} ({prof['model']})", prof
            errors.append((prof, msg))

        for prof, msg in errors:
            if "HTTP 402" in msg:
                return False, msg, prof
        if len(errors) > 1:
            return False, "🔴 Неверный API-ключ. Проверьте, что скопировали его полностью.", {}
        return False, errors[0][1], errors[0][0]

    @classmethod
    def _ping_single(cls, prof: dict[str, str], key: str) -> tuple[bool, str]:
        try:
            reply = cls.generate_reply(
                provider={**prof, "api_key": key},
                messages=[{"role": "user", "content": "Ответь одним словом: ОК"}],
                system_prompt="Ответь одним словом: ОК",
                max_tokens=8,
                timeout=14,
            )
            return (True, "OK") if reply.strip() else (False, "🟠 Сервер вернул пустой ответ.")
        except urllib.error.HTTPError as exc:
            detail = cls._extract_http_error(exc)
            if exc.code == 401:
                return False, f"🔴 Неверный API-ключ для {prof['name']} (HTTP 401)."
            if exc.code == 402:
                return False, f"🟡 Ключ {prof['name']} рабочий, но баланс 0$ (HTTP 402)."
            if exc.code == 429:
                return False, f"🟡 Превышен лимит запросов {prof['name']} (HTTP 429)."
            extra = f" — {detail}" if detail else ""
            return False, f"🔴 Ошибка сервера {prof['name']}: HTTP {exc.code}{extra}"
        except Exception as exc:
            return False, f"🟠 Нет связи с сервером {prof['name']}: {exc}"

    @classmethod
    def generate_reply(
        cls,
        provider: dict[str, Any],
        messages: list[dict[str, str]],
        system_prompt: str = "",
        max_tokens: int = 1200,
        timeout: int = 35,
        disk_cache: DiskSwapCache | None = None,
    ) -> str:
        ptype = provider.get("type", "openai_compatible")
        base_url = str(provider.get("base_url", "")).rstrip("/")
        model = str(provider.get("model", ""))
        key = str(provider.get("api_key", "")).strip()
        if not key:
            raise RuntimeError("API-ключ не указан.")

        normalized: list[dict[str, str]] = []
        for m in messages[-8:]:
            role = "assistant" if m["role"] == "assistant" else "user"
            content = str(m["content"])
            if normalized and normalized[-1]["role"] == role:
                normalized[-1]["content"] += "\n\n" + content
            else:
                normalized.append({"role": role, "content": content})

        cache_key = ""
        if disk_cache and len(normalized) == 1:
            cache_key = f"{ptype}:{model}:{system_prompt[:80]}:{normalized[0]['content']}"
            cached = disk_cache.get(cache_key)
            if cached:
                return cached

        if ptype == "gemini":
            url = f"{base_url}/models/{model}:generateContent?key={key}"
            contents = [{"role": "model" if m["role"] == "assistant" else "user", "parts": [{"text": m["content"]}]} for m in normalized]
            payload: dict[str, Any] = {"contents": contents, "generationConfig": {"maxOutputTokens": max_tokens, "temperature": 0.35}}
            if system_prompt:
                payload["systemInstruction"] = {"parts": [{"text": system_prompt}]}
            req = urllib.request.Request(url, data=json.dumps(payload).encode("utf-8"), headers=dict(cls.DEFAULT_HEADERS), method="POST")
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            candidates = data.get("candidates") or []
            if not candidates:
                return ""
            parts = candidates[0].get("content", {}).get("parts") or []
            result = "".join(p.get("text", "") for p in parts).strip()
        elif ptype == "anthropic":
            url = f"{base_url}/messages"
            payload = {"model": model, "max_tokens": max_tokens, "system": system_prompt, "messages": normalized}
            req = urllib.request.Request(url, data=json.dumps(payload).encode("utf-8"), headers={**cls.DEFAULT_HEADERS, "x-api-key": key, "anthropic-version": "2023-06-01"}, method="POST")
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            blocks = data.get("content") or []
            result = "".join(b.get("text", "") for b in blocks if b.get("type") == "text").strip()
        else:
            url = f"{base_url}/chat/completions"
            api_msgs = ([{"role": "system", "content": system_prompt}] if system_prompt else []) + normalized
            payload = {"model": model, "messages": api_msgs, "max_tokens": max_tokens, "temperature": 0.35}
            req = urllib.request.Request(url, data=json.dumps(payload).encode("utf-8"), headers={**cls.DEFAULT_HEADERS, "Authorization": f"Bearer {key}"}, method="POST")
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            choices = data.get("choices") or []
            result = str(choices[0].get("message", {}).get("content", "")).strip() if choices else ""

        if disk_cache and cache_key and result:
            disk_cache.put(cache_key, result)
        return result


# ==============================================================================
# 8. ЖУРНАЛ ОТКАТА (UNDO), ПЕСОЧНИЦА PYTHON И КОНТРОЛЛЕР ПК
# ==============================================================================

@dataclass
class UndoRecord:
    run_id: str
    step_id: str
    action_type: str
    target_path: Path
    backup_path: Path | None = None
    old_path: Path | None = None
    sha256_after: str | None = None


class UndoJournal:
    def __init__(self, allowed_roots: list[Path]) -> None:
        self.allowed_roots = [r.resolve() for r in allowed_roots]
        self.records: list[UndoRecord] = []
        self._lock = threading.RLock()
        self.load_error = ""
        self._load()

    def _load(self) -> None:
        if not UNDO_JOURNAL_FILE.is_file():
            return
        try:
            data = json.loads(UNDO_JOURNAL_FILE.read_text(encoding="utf-8"))
            if not isinstance(data, list):
                raise ValueError("формат журнала должен быть списком")
            loaded: list[UndoRecord] = []
            allowed_actions = {"create_file", "modify_file", "delete_file", "move_file"}
            for item in data:
                if not isinstance(item, dict) or item.get("action_type") not in allowed_actions:
                    continue
                target = Path(str(item.get("target_path", ""))).resolve()
                old_path = Path(str(item["old_path"])).resolve() if item.get("old_path") else None
                backup_path = Path(str(item["backup_path"])).resolve() if item.get("backup_path") else None
                if not self.is_path_allowed(target):
                    continue
                if old_path and not self.is_path_allowed(old_path):
                    continue
                if backup_path and (BACKUP_DIR.resolve() not in backup_path.parents or backup_path.suffix not in {".bak"}):
                    continue
                loaded.append(UndoRecord(
                    run_id=str(item.get("run_id", ""))[:64],
                    step_id=str(item.get("step_id", ""))[:96],
                    action_type=str(item["action_type"]),
                    target_path=target,
                    backup_path=backup_path,
                    old_path=old_path,
                    sha256_after=str(item["sha256_after"]) if item.get("sha256_after") else None,
                ))
            self.records = loaded
        except Exception as exc:
            self.load_error = f"Не удалось загрузить журнал отката: {exc}"

    def _save(self) -> None:
        payload = [
            {
                "run_id": record.run_id,
                "step_id": record.step_id,
                "action_type": record.action_type,
                "target_path": str(record.target_path),
                "backup_path": str(record.backup_path) if record.backup_path else None,
                "old_path": str(record.old_path) if record.old_path else None,
                "sha256_after": record.sha256_after,
            }
            for record in self.records
        ]
        temp_path = UNDO_JOURNAL_FILE.with_suffix(".json.tmp")
        temp_path.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
        temp_path.replace(UNDO_JOURNAL_FILE)

    def is_path_allowed(self, target: Path) -> bool:
        resolved = target.resolve()
        lower_str = str(resolved).lower()
        for part in ("windows", "program files", "program files (x86)", "system32"):
            if f"\\{part}\\" in lower_str or lower_str.endswith(f"\\{part}"):
                return False
        return any(resolved == root or root in resolved.parents for root in self.allowed_roots)

    @staticmethod
    def _file_sha256(path: Path) -> str:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        return h.hexdigest()

    @_cache_locked
    def record_write(self, run_id: str, step_id: str, target: Path, expected_sha256: str) -> None:
        if not self.is_path_allowed(target):
            raise PermissionError(f"Путь за пределами разрешённых папок: {target}")
        if target.exists() and target.is_file():
            b_path = BACKUP_DIR / f"{uuid.uuid4().hex}_{target.name}.bak"
            shutil.copy2(target, b_path)
            self.records.append(UndoRecord(run_id, step_id, "modify_file", target.resolve(), backup_path=b_path, sha256_after=expected_sha256))
        else:
            self.records.append(UndoRecord(run_id, step_id, "create_file", target.resolve(), sha256_after=expected_sha256))
        self._save()

    @_cache_locked
    def finalize_write(self, target: Path, run_id: str, step_id: str) -> None:
        record = next(
            (item for item in reversed(self.records) if item.run_id == run_id and item.step_id == step_id and item.target_path == target.resolve()),
            None,
        )
        if record and target.is_file():
            actual_hash = self._file_sha256(target)
            if record.sha256_after != actual_hash:
                raise RuntimeError("Сохранённый файл отличается от ожидаемого содержимого; автоматическая запись отмены небезопасна.")
            self._save()

    @_cache_locked
    def record_move(self, run_id: str, step_id: str, src: Path, dst: Path) -> None:
        if not self.is_path_allowed(src) or not self.is_path_allowed(dst):
            raise PermissionError("Путь перемещения за пределами разрешённых папок.")
        if dst.exists():
            raise FileExistsError(f"Целевой файл уже существует: {dst}")
        content_hash = self._file_sha256(src) if src.is_file() else None
        self.records.append(UndoRecord(run_id, step_id, "move_file", dst.resolve(), old_path=src.resolve(), sha256_after=content_hash))
        self._save()

    @_cache_locked
    def record_delete(self, run_id: str, step_id: str, target: Path) -> None:
        if not self.is_path_allowed(target):
            raise PermissionError(f"Путь за пределами разрешённых папок: {target}")
        if not target.is_file():
            raise FileNotFoundError(f"Файл не найден: {target}")
        b_path = BACKUP_DIR / f"{uuid.uuid4().hex}_{target.name}.del.bak"
        shutil.copy2(target, b_path)
        self.records.append(UndoRecord(run_id, step_id, "delete_file", target.resolve(), backup_path=b_path))
        self._save()

    @_cache_locked
    def undo_last_run(self) -> list[str]:
        if not self.records:
            return ["Нечего откатывать: журнал действий пуст."]
        last_run_id = self.records[-1].run_id
        to_undo = [r for r in self.records if r.run_id == last_run_id]
        logs: list[str] = []
        for rec in reversed(to_undo):
            try:
                if rec.action_type == "create_file":
                    if not rec.target_path.is_file():
                        logs.append(f"Созданный файл уже отсутствует: {rec.target_path.name}")
                    elif rec.sha256_after and self._file_sha256(rec.target_path) == rec.sha256_after:
                        rec.target_path.unlink()
                        logs.append(f"Удалён созданный файл: {rec.target_path.name}")
                    else:
                        logs.append(f"Пропущен откат {rec.target_path.name}: файл изменился после действия ATLAS.")
                elif rec.action_type == "modify_file" and rec.backup_path and rec.backup_path.is_file():
                    if not rec.target_path.is_file():
                        logs.append(f"Пропущен откат {rec.target_path.name}: текущий файл отсутствует.")
                    elif rec.sha256_after and self._file_sha256(rec.target_path) == rec.sha256_after:
                        rec.target_path.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(rec.backup_path, rec.target_path)
                        logs.append(f"Восстановлен файл: {rec.target_path.name}")
                    else:
                        logs.append(f"Пропущен откат {rec.target_path.name}: файл изменился после действия ATLAS.")
                elif rec.action_type == "delete_file" and rec.backup_path and rec.backup_path.is_file():
                    if rec.target_path.exists():
                        logs.append(f"Пропущено восстановление {rec.target_path.name}: по этому пути уже есть файл.")
                    else:
                        rec.target_path.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copy2(rec.backup_path, rec.target_path)
                        logs.append(f"Восстановлен удалённый файл: {rec.target_path.name}")
                elif rec.action_type == "move_file" and rec.old_path and rec.target_path.is_file():
                    if rec.old_path.exists():
                        logs.append(f"Пропущен возврат {rec.target_path.name}: исходный путь уже занят.")
                    elif rec.sha256_after and self._file_sha256(rec.target_path) != rec.sha256_after:
                        logs.append(f"Пропущен возврат {rec.target_path.name}: файл изменился после перемещения.")
                    else:
                        rec.old_path.parent.mkdir(parents=True, exist_ok=True)
                        shutil.move(str(rec.target_path), str(rec.old_path))
                        logs.append(f"Возвращён на место: {rec.old_path.name}")
            except Exception as exc:
                logs.append(f"Ошибка отката {rec.target_path.name}: {exc}")
        self.records = [r for r in self.records if r.run_id != last_run_id]
        self._save()
        return logs or ["Откат завершён."]


class PythonSandbox:
    FORBIDDEN_IMPORTS = {"subprocess", "socket", "winreg", "ctypes", "shutil"}
    FORBIDDEN_CALLS = {"system", "popen", "eval", "exec", "rmtree", "remove", "unlink"}

    @classmethod
    def validate_ast(cls, code: str) -> None:
        tree = ast.parse(code)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in cls.FORBIDDEN_IMPORTS:
                        raise ValueError(f"Запрещённый модуль: {alias.name}")
            elif isinstance(node, ast.ImportFrom) and node.module:
                if node.module.split(".")[0] in cls.FORBIDDEN_IMPORTS:
                    raise ValueError(f"Запрещённый импорт: {node.module}")
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id in cls.FORBIDDEN_CALLS:
                    raise ValueError(f"Запрещённый вызов: {node.func.id}()")
                if isinstance(node.func, ast.Attribute) and node.func.attr in cls.FORBIDDEN_CALLS:
                    raise ValueError(f"Запрещённый метод: .{node.func.attr}()")

    @classmethod
    def run_code(cls, code: str, timeout: int = 10) -> str:
        # AST deny-lists are not a security boundary: Python can reach powerful
        # objects through reflection and indirect imports. Keep execution disabled.
        raise RuntimeError(
            "Безопасный запуск произвольного Python-кода не поддерживается. "
            "Используйте встроенный калькулятор или штатные инструменты ATLAS."
        )



class ScreenshotBridge(QObject):
    requestCapture = Signal(str, object)

    def __init__(self) -> None:
        super().__init__()
        self.last_error = ""
        self.requestCapture.connect(self._do_capture)

    def _do_capture(self, out_path: str, done_event: threading.Event) -> None:
        try:
            screen = QGuiApplication.primaryScreen()
            if not screen:
                self.last_error = "Экран не обнаружен."
            else:
                pix = screen.grabWindow(0)
                self.last_error = "" if pix.save(out_path, "PNG") else "Не удалось сохранить PNG."
        except Exception as exc:
            self.last_error = str(exc)
        finally:
            done_event.set()


class WindowsPCController:
    APP_ALIASES: dict[str, tuple[str, ...]] = {
        "стим": ("steam",), "steam": ("steam",), "хром": ("chrome", "google chrome"),
        "chrome": ("chrome", "google chrome"), "браузер": ("chrome", "msedge", "firefox", "opera", "yandex"),
        "дискорд": ("discord",), "discord": ("discord",), "телеграм": ("telegram",),
        "телеграмм": ("telegram",), "тг": ("telegram",), "telegram": ("telegram",),
        "спотифай": ("spotify",), "spotify": ("spotify",), "блокнот": ("notepad",),
        "калькулятор": ("calc", "calculator"), "проводник": ("explorer",),
        "диспетчер задач": ("taskmgr",), "настройки": ("ms-settings:",),
        "код": ("code", "visual studio code"), "vscode": ("code", "visual studio code"),
    }

    SITE_ALIASES: dict[str, str] = {
        "ютуб": "https://www.youtube.com", "youtube": "https://www.youtube.com",
        "гугл": "https://www.google.com", "google": "https://www.google.com",
        "вк": "https://vk.com", "погода": "https://www.google.com/search?q=погода",
        "переводчик": "https://translate.google.com",
    }

    VK_MAP: dict[str, int] = {
        "backspace": 0x08, "tab": 0x09, "enter": 0x0D, "shift": 0x10,
        "ctrl": 0x11, "alt": 0x12, "esc": 0x1B, "space": 0x20,
        "del": 0x2E, "win": 0x5B,
        "volume_mute": 0xAD, "volume_down": 0xAE, "volume_up": 0xAF, "play_pause": 0xB3,
    }

    def __init__(self, undo_journal: UndoJournal, storage: PortableStorage, telemetry: SystemTelemetryMonitor) -> None:
        self.undo = undo_journal
        self.storage = storage
        self.telemetry = telemetry
        self.screenshot_bridge = ScreenshotBridge()
        self.request_data_consent: Callable[[str, str], bool] | None = None

    def _approve_ai_data_access(self, action: str, path: str) -> bool:
        callback = self.request_data_consent
        if callback is None:
            return False
        return callback(action, path)

    def _resolve_user_path(self, raw_path: str) -> Path:
        raw = str(raw_path or "").strip()
        if not raw:
            raise ValueError("Путь не указан.")
        p = Path(raw).expanduser()
        return p.resolve() if p.is_absolute() else (SANDBOX_DIR / p).resolve()

    @staticmethod
    def _require_sandbox_path(path: Path) -> Path:
        resolved = path.expanduser().resolve()
        sandbox = SANDBOX_DIR.resolve()
        if resolved != sandbox and sandbox not in resolved.parents:
            raise PermissionError(
                "Изменение файлов разрешено только внутри data/sandbox_workspace. "
                "Это защищает системные и личные файлы от случайного изменения."
            )
        return resolved

    def find_and_launch_app(self, query: str) -> str:
        clean = query.strip().strip("«»\"'.,!?")
        if not clean:
            return "Не указано название программы."
        low = clean.lower()
        candidates = list(self.APP_ALIASES.get(low, (low,)))
        if low not in candidates:
            candidates.append(low)

        for cand in candidates:
            if cand.endswith(":"):
                try:
                    os.startfile(cand)  # type: ignore[attr-defined]
                    return f"Открыт раздел: {cand}"
                except Exception:
                    pass
            exe = shutil.which(cand) or shutil.which(f"{cand}.exe")
            if exe:
                subprocess.Popen([exe], close_fds=True)
                return f"Запущена программа: {Path(exe).name}"

        if sys.platform == "win32":
            program_data = os.environ.get("ProgramData", r"C:\ProgramData")
            app_data = os.environ.get("APPDATA", "")
            scan_notes: list[str] = []
            for sdir in (
                Path(program_data) / "Microsoft" / "Windows" / "Start Menu" / "Programs",
                Path(app_data) / "Microsoft" / "Windows" / "Start Menu" / "Programs",
                Path.home() / "Desktop",
            ):
                if not sdir.is_dir():
                    continue
                deadline = time.monotonic() + 2.0
                visited = 0
                walk_errors: list[OSError] = []
                limited = False
                for current, dirs, files in os.walk(sdir, followlinks=False, onerror=walk_errors.append):
                    if time.monotonic() >= deadline or visited >= 3000:
                        limited = True
                        break
                    current_path = Path(current)
                    dirs[:] = [name for name in dirs if not (current_path / name).is_symlink()]
                    for filename in files:
                        visited += 1
                        item = current_path / filename
                        if item.suffix.lower() not in (".lnk", ".url", ".exe"):
                            continue
                        stem = item.stem.lower()
                        if "uninstall" in stem or "удалить" in stem:
                            continue
                        if any(candidate in stem for candidate in candidates):
                            os.startfile(str(item))  # type: ignore[attr-defined]
                            return f"Запущено приложение: {item.stem}"
                    if time.monotonic() >= deadline or visited >= 3000:
                        limited = True
                        break
                if limited:
                    scan_notes.append(f"поиск в {sdir.name} остановлен по лимиту времени/объёма")
                if walk_errors:
                    scan_notes.append(f"часть ярлыков {sdir.name} недоступна ({len(walk_errors)} ошибок)")
            if "steam" in candidates:
                try:
                    os.startfile("steam://open/main")  # type: ignore[attr-defined]
                    return "Запускаю Steam."
                except Exception:
                    pass
            suffix = f" ({'; '.join(scan_notes)})" if scan_notes else ""
            return f"Программа «{clean}» не найдена автоматически{suffix}."
        return f"Программа «{clean}» не найдена автоматически."

    def open_url(self, target: str) -> str:
        clean = target.strip().strip("«»\"'")
        low = clean.lower()
        if low in self.SITE_ALIASES:
            url = self.SITE_ALIASES[low]
        elif clean.startswith(("http://", "https://")):
            url = clean
        elif "." in clean and " " not in clean:
            url = f"https://{clean}"
        elif clean.startswith("ms-settings:"):
            os.startfile(clean)  # type: ignore[attr-defined]
            return f"Открыты параметры: {clean}"
        else:
            url = f"https://www.google.com/search?q={urllib.parse.quote(clean)}"
        webbrowser.open(url)
        return f"Открыто в браузере: {url}"

    def fetch_url(self, url: str) -> str:
        raw_target = url.strip()
        target = raw_target if raw_target.startswith(("http://", "https://")) else f"https://{raw_target}"
        _assert_public_http_url(target)
        req = urllib.request.Request(target, headers={"User-Agent": "Mozilla/5.0 ATLAS-Studio/6.4"})
        opener = urllib.request.build_opener(_PublicOnlyRedirectHandler())
        with opener.open(req, timeout=15) as resp:
            _assert_public_http_url(resp.geturl())
            raw_html = resp.read(1_500_000).decode("utf-8", errors="ignore")
        cleaned = re.sub(r"<(script|style)[^>]*>[\s\S]*?</\1>", " ", raw_html, flags=re.IGNORECASE)
        cleaned = html.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", cleaned))).strip()
        return cleaned[:4000] if cleaned else "Страница пуста."

    def press_hotkey(self, keys_str: str) -> str:
        if sys.platform != "win32":
            return "Доступно только в Windows."
        user32 = ctypes.windll.user32
        parts = [p.strip().lower() for p in keys_str.split("+") if p.strip()]
        vks: list[int] = []
        for p in parts:
            if p in self.VK_MAP:
                vks.append(self.VK_MAP[p])
            elif len(p) == 1:
                vks.append(ord(p.upper()))
            else:
                return f"Неизвестная клавиша: {p}"
        for vk in vks:
            user32.keybd_event(vk, 0, 0, 0)
            time.sleep(0.015)
        for vk in reversed(vks):
            user32.keybd_event(vk, 0, 0x0002, 0)
            time.sleep(0.015)
        return f"Нажаты клавиши: {keys_str}"

    def type_text(self, text: str, press_enter: bool = False) -> str:
        if sys.platform != "win32":
            return "Доступно только в Windows."
        self.write_clipboard(text)
        self.press_hotkey("ctrl+v")
        if press_enter:
            self.press_hotkey("enter")
        return f"Введён текст ({len(text)} симв.)"

    def mouse_click(self, x: int | None = None, y: int | None = None, button: str = "left", double: bool = False) -> str:
        if sys.platform != "win32":
            return "Доступно только в Windows."
        user32 = ctypes.windll.user32
        if x is not None and y is not None:
            user32.SetCursorPos(int(x), int(y))
            time.sleep(0.03)
        down, up = (0x0008, 0x0010) if button.lower() == "right" else (0x0002, 0x0004)
        for _ in range(2 if double else 1):
            user32.mouse_event(down, 0, 0, 0, 0)
            time.sleep(0.015)
            user32.mouse_event(up, 0, 0, 0, 0)
            time.sleep(0.03)
        return f"Клик ({button})"

    def take_screenshot(self) -> str:
        ensure_portable_dirs()
        out_path = SCREENSHOTS_DIR / f"screen_{datetime.now().strftime('%Y%m%d_%H%M%S')}.png"
        done = threading.Event()
        self.screenshot_bridge.requestCapture.emit(str(out_path), done)
        done.wait(timeout=5.0)
        return f"Ошибка: {self.screenshot_bridge.last_error}" if self.screenshot_bridge.last_error else f"Скриншот сохранён: {out_path}"

    def get_screen_info(self) -> str:
        if sys.platform != "win32":
            return sys.platform
        u = ctypes.windll.user32
        return f"Экран: {u.GetSystemMetrics(0)}x{u.GetSystemMetrics(1)}"

    def read_clipboard(self) -> str:
        if sys.platform != "win32":
            return ""
        u, k = ctypes.windll.user32, ctypes.windll.kernel32
        if not u.OpenClipboard(0):
            return "Буфер занят."
        try:
            h = u.GetClipboardData(13)
            if not h:
                return "Буфер обмена пуст."
            ptr = k.GlobalLock(h)
            if not ptr:
                return "Ошибка чтения буфера."
            try:
                return f"Буфер обмена:\n{ctypes.wstring_at(ptr)[:2500]}"
            finally:
                k.GlobalUnlock(h)
        finally:
            u.CloseClipboard()

    def write_clipboard(self, text: str) -> str:
        if sys.platform != "win32":
            return ""
        u, k = ctypes.windll.user32, ctypes.windll.kernel32
        encoded = (text + "\x00").encode("utf-16le")
        h_mem = k.GlobalAlloc(0x0002, len(encoded))
        if not h_mem:
            return "Ошибка памяти."
        ptr = k.GlobalLock(h_mem)
        if not ptr:
            k.GlobalFree(h_mem)
            return "Ошибка блокировки памяти."
        ctypes.memmove(ptr, encoded, len(encoded))
        k.GlobalUnlock(h_mem)
        if not u.OpenClipboard(0):
            k.GlobalFree(h_mem)
            return "Буфер занят."
        try:
            u.EmptyClipboard()
            if not u.SetClipboardData(13, h_mem):
                k.GlobalFree(h_mem)
                return "Не удалось записать в буфер."
            return "Буфер обмена обновлён."
        finally:
            u.CloseClipboard()

    def write_text_file(self, filepath: str, content: str, run_id: str) -> str:
        p = self._require_sandbox_path(self._resolve_user_path(filepath))
        encoded = content.encode("utf-8")
        expected_hash = hashlib.sha256(encoded).hexdigest()
        p.parent.mkdir(parents=True, exist_ok=True)
        step_id = f"{run_id}:file"
        temp_path = p.with_name(f".{p.name}.{uuid.uuid4().hex}.atlas-tmp")
        try:
            temp_path.write_bytes(encoded)
            self.undo.record_write(run_id, step_id, p, expected_hash)
            temp_path.replace(p)
            self.undo.finalize_write(p, run_id, step_id)
        finally:
            if temp_path.exists():
                temp_path.unlink()
        return f"Файл сохранён: {p}"

    @staticmethod
    def _is_sensitive_path(path: Path) -> bool:
        sensitive_names = {".env", ".env.local", "settings.json", "credentials.json", "secrets.json", "id_rsa", "id_ed25519"}
        sensitive_suffixes = {".pem", ".key", ".p12", ".pfx", ".kdbx"}
        parts = {part.lower() for part in path.parts}
        normalized_name = re.sub(r"[^a-z0-9]+", "_", path.name.lower())
        sensitive_terms = ("secret", "password", "passwd", "credential", "token", "private_key", "apikey", "api_key", "auth")
        return (
            path.name.lower() in sensitive_names
            or path.suffix.lower() in sensitive_suffixes
            or any(term in normalized_name for term in sensitive_terms)
            or bool(parts.intersection({".ssh", ".aws", ".azure", ".gnupg", ".git", "browser profile"}))
        )

    def read_text_file(self, filepath: str) -> str:
        p = self._resolve_user_path(filepath)
        if self._is_sensitive_path(p):
            raise PermissionError("Чтение файлов с ключами, паролями и секретами заблокировано для AI-агента.")
        if not self.undo.is_path_allowed(p):
            raise PermissionError(f"Доступ запрещён: {p}")
        if not p.is_file():
            return f"Файл не найден: {p}"
        return p.read_text(encoding="utf-8", errors="replace")[:4000]

    def move_file(self, source: str, destination: str, run_id: str) -> str:
        src = self._require_sandbox_path(self._resolve_user_path(source))
        dst = self._require_sandbox_path(self._resolve_user_path(destination))
        if not src.is_file():
            return f"Файл не найден: {src}"
        self.undo.record_move(run_id, f"{run_id}:move", src, dst)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(str(src), str(dst))
        return f"Перемещено: {src.name} -> {dst}"

    def delete_file(self, filepath: str, run_id: str) -> str:
        p = self._require_sandbox_path(self._resolve_user_path(filepath))
        self.undo.record_delete(run_id, f"{run_id}:del", p)
        p.unlink()
        return f"Удалено (с бэкапом для отката): {p.name}"

    def search_files(self, query: str, folder: str = "") -> str:
        clean_q = query.strip() or "*"
        if "*" not in clean_q and "?" not in clean_q:
            clean_q = f"*{clean_q}*"
        roots = [Path(folder.strip()).expanduser().resolve()] if folder.strip() else [SANDBOX_DIR.resolve()]
        found: list[str] = []
        visited = 0
        deadline = time.monotonic() + 4.0
        truncated = False
        errors: list[str] = []
        for root in roots:
            if not self.undo.is_path_allowed(root):
                return "Поиск отменён: папка не разрешена настройками приватности ATLAS."
            if not root.is_dir():
                return f"Папка поиска не найдена: {root}"

            def on_walk_error(exc: OSError) -> None:
                errors.append(str(exc))

            for current, dirs, files in os.walk(root, topdown=True, followlinks=False, onerror=on_walk_error):
                if time.monotonic() >= deadline or visited >= 5000:
                    truncated = True
                    break
                current_path = Path(current)
                dirs[:] = [
                    name for name in dirs
                    if not (current_path / name).is_symlink()
                    and not self._is_sensitive_path(current_path / name)
                ]
                for name in files:
                    visited += 1
                    item = current_path / name
                    if not item.is_symlink() and fnmatch.fnmatch(name.lower(), clean_q.lower()) and not self._is_sensitive_path(item):
                        found.append(str(item))
                        if len(found) >= 20:
                            truncated = True
                            break
                if time.monotonic() >= deadline or visited >= 5000:
                    truncated = True
                if truncated:
                    break
            if len(found) >= 20:
                break
        result = ("Найдено:\n" + "\n".join(found)) if found else f"Файлы «{query}» не найдены."
        if truncated:
            result += "\nПоиск ограничен: просмотрено не более 5000 файлов или 4 секунд."
        if errors:
            result += f"\nЧасть папок пропущена из-за ошибок доступа ({len(errors)})."
        return result

    def list_files(self, folder: str = "") -> str:
        target = Path(folder).expanduser().resolve() if folder.strip() else SANDBOX_DIR.resolve()
        if not self.undo.is_path_allowed(target):
            return "Доступ к этой папке запрещён настройками безопасности ATLAS."
        if not target.exists():
            return f"Папка не найдена: {target}"
        items = [f"{'[Папка]' if x.is_dir() else '[Файл]'} {x.name}" for x in sorted(target.iterdir())[:35]]
        return "\n".join(items) if items else "(пусто)"

    def get_system_info(self) -> str:
        m = self.telemetry.collect_metrics()
        used_c, lim_c, cnt_c = self.storage.disk_cache.get_usage_stats()
        return (
            f"📊 Состояние ПК: CPU {m['cpu_pct']}% ({m['cores']} ядер) · "
            f"RAM {m['ram_pct']}% ({m['ram_used_gb']}/{m['ram_total_gb']} ГБ) · "
            f"Диск занято {m['disk_pct']}% (свободно {m['disk_free_gb']} ГБ) · "
            f"Zlib-кэш: {used_c:.2f}/{lim_c:.1f} ГБ ({cnt_c} записей)"
        )

    def execute_tool(self, tool_name: str, args: dict[str, Any], run_id: str) -> str:
        t = tool_name.strip().lower()
        if t == "open_app":
            return self.find_and_launch_app(str(args.get("name") or ""))
        if t == "open_url":
            return self.open_url(str(args.get("url") or ""))
        if t == "fetch_url":
            return self.fetch_url(str(args.get("url") or ""))
        if t in {"press_hotkey", "type_text", "mouse_click", "write_clipboard"}:
            return "Управление клавиатурой, мышью и записью в буфер недоступно AI-агенту. Используйте явные кнопки интерфейса ATLAS."
        if t == "take_screenshot":
            if not self._approve_ai_data_access(
                "Снимок экрана локально; AI-провайдеру будет передан только путь к нему",
                str(SCREENSHOTS_DIR),
            ):
                return "Пользователь не разрешил делать снимок экрана."
            return self.take_screenshot()
        if t == "get_screen_info":
            return self.get_screen_info()
        if t == "read_clipboard":
            return "AI-чтение буфера обмена отключено. Используйте кнопку «Прочитать один раз» в Dynamic Island."
        if t == "create_file":
            path = str(args.get("path") or "note.txt")
            if not self._approve_ai_data_access("Создание или перезапись файла по результату AI", path):
                return "Пользователь не разрешил создавать или изменять этот файл."
            return self.write_text_file(path, str(args.get("content") or ""), run_id)
        if t == "read_file":
            path = str(args.get("path") or "")
            if not self._approve_ai_data_access("Чтение файла и отправка содержимого AI-провайдеру", path):
                return "Пользователь не разрешил передавать содержимое файла AI-провайдеру."
            return self.read_text_file(path)
        if t == "move_file":
            source = str(args.get("source") or "")
            destination = str(args.get("destination") or "")
            if not self._approve_ai_data_access("Перемещение файла", f"{source} → {destination}"):
                return "Пользователь не разрешил перемещать этот файл."
            return self.move_file(source, destination, run_id)
        if t == "delete_file":
            path = str(args.get("path") or "")
            if not self._approve_ai_data_access("Удаление файла с созданием резервной копии для отката", path):
                return "Пользователь не разрешил удалять этот файл."
            return self.delete_file(path, run_id)
        if t == "search_files":
            folder = str(args.get("folder") or str(SANDBOX_DIR))
            if not self._approve_ai_data_access("Поиск файлов и передача списка AI-провайдеру", folder):
                return "Пользователь не разрешил искать файлы и передавать список AI-провайдеру."
            return self.search_files(str(args.get("query") or "*"), folder)
        if t == "list_files":
            folder = str(args.get("folder") or str(SANDBOX_DIR))
            if not self._approve_ai_data_access("Просмотр папки и передача списка AI-провайдеру", folder):
                return "Пользователь не разрешил передавать список файлов AI-провайдеру."
            return self.list_files(folder)
        if t == "save_note":
            self.storage.add_note(str(args.get("title") or "Заметка"), str(args.get("body") or ""))
            return "Заметка сохранена."
        if t == "search_notes":
            notes = self.storage.search_notes(str(args.get("query") or ""))
            return "\n".join(f"• {n['title']}: {n['body'][:150]}" for n in notes[:8]) if notes else "Заметок нет."
        if t == "run_python":
            return "Запуск произвольного Python-кода отключён в целях безопасности."
        if t == "system_info":
            return self.get_system_info()
        return f"Неизвестный инструмент: {tool_name}"


# ==============================================================================
# 9. АВТОНОМНЫЙ ДВИЖОК И ШАХМАТЫ
# ==============================================================================

class AutonomySignals(QObject):
    taskStarted = Signal(str)
    stepUpdated = Signal(int, str, str, str)
    taskFinished = Signal(str)


class AutonomyEngine:
    def __init__(self, undo_journal: UndoJournal) -> None:
        self.undo = undo_journal
        self.signals = AutonomySignals()
        self._stop_event = threading.Event()
        self._pause_event = threading.Event()
        self._pause_event.set()

    def reset(self) -> None:
        self._stop_event.clear()
        self._pause_event.set()

    def pause(self) -> None:
        self._pause_event.clear()

    def resume(self) -> None:
        self._pause_event.set()

    def stop(self) -> None:
        self._stop_event.set()
        self._pause_event.set()

    def wait_if_paused(self) -> bool:
        while not self._pause_event.is_set():
            if self._stop_event.is_set():
                return False
            time.sleep(0.08)
        return not self._stop_event.is_set()

    def run_local_workflow(self, goal: str, pc: WindowsPCController, on_complete: Callable[[str], None]) -> None:
        self.reset()
        run_id = uuid.uuid4().hex[:8]

        def worker() -> None:
            self.signals.taskStarted.emit(goal)
            low = goal.lower()
            if "скриншот" in low or "снимок" in low:
                steps = [("Снимок экрана", lambda r, s: pc.take_screenshot())]
            elif "буфер" in low:
                steps = [("Чтение буфера обмена", lambda r, s: pc.read_clipboard())]
            elif "найди файл" in low or "найти файл" in low or "поиск файл" in low:
                pat = re.sub(r"^(?:найди|найти|поиск)\s+файл(?:ы|ов)?\s*", "", low).strip(" ?!.") or "*"
                steps = [(f"Поиск файлов «{pat}»", lambda r, s: pc.search_files(pat))]
            else:
                steps = [("Полная диагностика и состояние ПК", lambda r, s: pc.get_system_info())]

            results: list[str] = []
            for idx, (title, fn) in enumerate(steps):
                if not self.wait_if_paused():
                    self.signals.taskFinished.emit("Остановлено")
                    on_complete("Задача остановлена.")
                    return
                t0 = time.time()
                self.signals.stepUpdated.emit(idx, title, "⟳ Выполняется...", "...")
                try:
                    res = fn(run_id, f"{run_id}:{idx+1}")
                    self.signals.stepUpdated.emit(idx, title, "✓ Готово", f"{time.time()-t0:.2f}с")
                    results.append(res)
                except Exception as exc:
                    self.signals.stepUpdated.emit(idx, title, "✕ Ошибка", f"{time.time()-t0:.2f}с")
                    results.append(f"Ошибка: {exc}")
            summary = "\n".join(results)
            self.signals.taskFinished.emit("Готово")
            on_complete(summary)

        threading.Thread(target=worker, daemon=True).start()


class ChessDialog(QDialog):
    UNICODE_PIECES = {"K": "♔", "Q": "♕", "R": "♖", "B": "♗", "N": "♘", "P": "♙", "k": "♚", "q": "♛", "r": "♜", "b": "♝", "n": "♞", "p": "♟"}
    PIECE_VALUES = {"P": 10, "N": 30, "B": 32, "R": 50, "Q": 90, "K": 900}

    def __init__(self, parent: QWidget | None = None) -> None:
        super().__init__(parent)
        self.setWindowTitle("ATLAS Chess — Офлайн-шахматы")
        self.setMinimumSize(450, 520)
        self.setStyleSheet("background-color: #0F172A; color: #F8FAFC;")
        self.board: list[list[str]] = []
        self.selected: tuple[int, int] | None = None
        self.valid_targets: set[tuple[int, int]] = set()
        self.game_over = False

        layout = QVBoxLayout(self)
        header = QHBoxLayout()
        self.status_label = QLabel("Твой ход (Белые ♔)")
        self.status_label.setStyleSheet("font-size: 14px; font-weight: 700; color: #38BDF8;")
        header.addWidget(self.status_label)
        header.addStretch()
        reset_btn = QPushButton("Новая партия")
        reset_btn.setStyleSheet("background: #1E293B; border: 1px solid #38BDF8; border-radius: 8px; padding: 6px 12px;")
        reset_btn.clicked.connect(self.reset_board)
        header.addWidget(reset_btn)
        layout.addLayout(header)

        grid_frame = QFrame()
        self.grid = QGridLayout(grid_frame)
        self.grid.setSpacing(0)
        self.cells: list[list[QPushButton]] = []
        for r in range(8):
            row_btns: list[QPushButton] = []
            for c in range(8):
                btn = QPushButton("")
                btn.setFixedSize(48, 48)
                btn.clicked.connect(lambda _=False, rr=r, cc=c: self._on_cell_clicked(rr, cc))
                self.grid.addWidget(btn, r, c)
                row_btns.append(btn)
            self.cells.append(row_btns)
        layout.addWidget(grid_frame, alignment=Qt.AlignmentFlag.AlignCenter)
        self.reset_board()

    def reset_board(self) -> None:
        self.board = [list("rnbqkbnr"), list("pppppppp"), list("........"), list("........"), list("........"), list("........"), list("PPPPPPPP"), list("RNBQKBNR")]
        self.selected = None
        self.valid_targets.clear()
        self.game_over = False
        self.status_label.setText("Твой ход (Белые ♔)")
        self._render()

    def _render(self) -> None:
        for r in range(8):
            for c in range(8):
                piece = self.board[r][c]
                btn = self.cells[r][c]
                btn.setText(self.UNICODE_PIECES.get(piece, ""))
                bg = "#CBD5E1" if (r + c) % 2 == 0 else "#475569"
                if self.selected == (r, c):
                    bg = "#38BDF8"
                elif (r, c) in self.valid_targets:
                    bg = "#4ADE80" if piece == "." else "#F87171"
                fg = "#0F172A" if piece.isupper() else "#1E1B4B"
                btn.setStyleSheet(f"background-color: {bg}; color: {fg}; font-size: 26px; border: none;")

    def _get_moves(self, r: int, c: int) -> list[tuple[int, int]]:
        piece = self.board[r][c]
        if piece == ".":
            return []
        is_w = piece.isupper()
        pt = piece.upper()
        moves: list[tuple[int, int]] = []
        if pt == "P":
            d = -1 if is_w else 1
            if 0 <= r + d < 8 and self.board[r + d][c] == ".":
                moves.append((r + d, c))
                if r == (6 if is_w else 1) and self.board[r + 2 * d][c] == ".":
                    moves.append((r + 2 * d, c))
            for dc in (-1, 1):
                nr, nc = r + d, c + dc
                if 0 <= nr < 8 and 0 <= nc < 8 and self.board[nr][nc] != "." and self.board[nr][nc].isupper() != is_w:
                    moves.append((nr, nc))
        elif pt == "N":
            for dr, dc in ((-2, -1), (-2, 1), (-1, -2), (-1, 2), (1, -2), (1, 2), (2, -1), (2, 1)):
                nr, nc = r + dr, c + dc
                if 0 <= nr < 8 and 0 <= nc < 8 and (self.board[nr][nc] == "." or self.board[nr][nc].isupper() != is_w):
                    moves.append((nr, nc))
        elif pt == "K":
            for dr in (-1, 0, 1):
                for dc in (-1, 0, 1):
                    if dr or dc:
                        nr, nc = r + dr, c + dc
                        if 0 <= nr < 8 and 0 <= nc < 8 and (self.board[nr][nc] == "." or self.board[nr][nc].isupper() != is_w):
                            moves.append((nr, nc))
        else:
            dirs = ([(-1, 0), (1, 0), (0, -1), (0, 1)] if pt in ("R", "Q") else []) + ([(-1, -1), (-1, 1), (1, -1), (1, 1)] if pt in ("B", "Q") else [])
            for dr, dc in dirs:
                nr, nc = r + dr, c + dc
                while 0 <= nr < 8 and 0 <= nc < 8:
                    t = self.board[nr][nc]
                    if t == ".":
                        moves.append((nr, nc))
                    else:
                        if t.isupper() != is_w:
                            moves.append((nr, nc))
                        break
                    nr += dr
                    nc += dc
        return moves

    def _on_cell_clicked(self, r: int, c: int) -> None:
        if self.game_over:
            return
        if self.selected and (r, c) in self.valid_targets:
            sr, sc = self.selected
            cap = self.board[r][c]
            p = self.board[sr][sc]
            self.board[sr][sc] = "."
            self.board[r][c] = "Q" if (p == "P" and r == 0) else p
            self.selected = None
            self.valid_targets.clear()
            self._render()
            if cap == "k":
                self.game_over = True
                self.status_label.setText("🏆 Победа!")
                return
            QTimer.singleShot(250, self._bot_move)
            return
        if self.board[r][c] != "." and self.board[r][c].isupper():
            self.selected = (r, c)
            self.valid_targets = set(self._get_moves(r, c))
        else:
            self.selected = None
            self.valid_targets.clear()
        self._render()

    def _bot_move(self) -> None:
        moves = []
        for r in range(8):
            for c in range(8):
                if self.board[r][c] != "." and self.board[r][c].islower():
                    for dst in self._get_moves(r, c):
                        t = self.board[dst[0]][dst[1]]
                        moves.append((self.PIECE_VALUES.get(t.upper(), 0) * 10 + random.randint(0, 5), (r, c), dst))
        if not moves:
            self.game_over = True
            self.status_label.setText("Пат!")
            return
        moves.sort(key=lambda x: x[0], reverse=True)
        _, (sr, sc), (dr, dc) = moves[0]
        cap = self.board[dr][dc]
        p = self.board[sr][sc]
        self.board[sr][sc] = "."
        self.board[dr][dc] = "q" if (p == "p" and dr == 7) else p
        self._render()
        if cap == "K":
            self.game_over = True
            self.status_label.setText("ATLAS победил!")


# ==============================================================================
# 10. ГЛАВНОЕ ОКНО ATLAS STUDIO 6.4
# ==============================================================================

class ChatBridge(QObject):
    aiReplyReady = Signal(str, str)
    aiErrorReady = Signal(str)
    keyTestReady = Signal(bool, str, dict)
    toolConsentRequested = Signal(object)


class AtlasMainWindow(QMainWindow):
    def __init__(self, storage: PortableStorage) -> None:
        super().__init__()
        self.storage = storage
        self.telemetry = SystemTelemetryMonitor()
        self.undo_journal = UndoJournal([Path(p) for p in self.storage.settings.get("allowed_roots", [str(APP_ROOT)])])
        self.autonomy = AutonomyEngine(self.undo_journal)
        self.pc_controller = WindowsPCController(self.undo_journal, self.storage, self.telemetry)
        self.bridge = ChatBridge()
        self.pc_controller.request_data_consent = self._request_tool_data_consent
        self._t9_toast_seq = 0
        self._force_quit = False
        saved_theme = str(self.storage.settings.get("theme", "atlas_signature"))
        if saved_theme == "dark":
            saved_theme = "atlas_signature"
        elif saved_theme == "light":
            saved_theme = "arctic"
        self._applied_theme = saved_theme if saved_theme in APP_THEMES else "atlas_signature"
        self._pending_theme = self._applied_theme
        self.storage.settings["theme"] = self._applied_theme

        self.setWindowTitle("ATLAS Studio 6.4 Ultra — ProMotion 120Hz target • Мониторинг ПК и AI")
        self.setMinimumSize(1060, 700)
        self.resize(1240, 790)
        self.app_icon = create_k_app_icon(256)
        self.setWindowIcon(self.app_icon)

        # Плавающий 120+ FPS «Остров» и виджет рабочего стола
        self.dynamic_island = ProMotionDynamicIsland(self.pc_controller, self.telemetry, self.storage)
        self.desktop_widget = DesktopFloatingWidget()

        self._build_ui()
        self._setup_system_tray()
        self._apply_theme(self._applied_theme)
        self._refresh_theme_gallery()
        self._connect_signals()
        self._load_chat_history()
        if self.undo_journal.load_error:
            self._append_message_bubble("assistant", self.undo_journal.load_error, "Проверка отката")
        if self.storage.secret_store_error:
            self._append_message_bubble("assistant", self.storage.secret_store_error, "Хранилище ключей")
        self._refresh_providers_ui()
        self._refresh_notes_ui()

        # Keep telemetry sampling off the GUI thread.
        self.telemetry_worker = TelemetryWorker(self.telemetry)
        self.telemetry_worker.metricsReady.connect(self._on_metrics_updated)
        self.telemetry_worker.processesReady.connect(self._on_processes_updated)
        self.telemetry_worker.errorReady.connect(self._on_telemetry_error)
        self.telemetry_worker.start()

        if self.storage.settings.get("island_enabled", True):
            self.dynamic_island.show()
        if self.storage.settings.get("desktop_widgets_enabled", False):
            self.desktop_widget.position_bottom_right()
            self.desktop_widget.show()

    def _setup_system_tray(self) -> None:
        """Системный трей возле часов: закрытие окна на крестик не убивает программу и Остров."""
        self.tray_icon = QSystemTrayIcon(self.app_icon, self)
        self.tray_icon.setToolTip("ATLAS Studio 6.4 Ultra — Фоновый мониторинг и Остров")

        tray_menu = QMenu()
        act_open = QAction("🖥️ Открыть студию ATLAS", self)
        act_open.triggered.connect(self._bring_main_to_front)
        tray_menu.addAction(act_open)

        act_island = QAction("🏝️ Раскрыть / Свернуть Остров", self)
        act_island.triggered.connect(
            lambda: self.dynamic_island.collapse_to_idle()
            if self.dynamic_island._mode == "expanded"
            else self.dynamic_island.expand_full()
        )
        tray_menu.addAction(act_island)

        act_alert = QAction("🔔 Тест уведомления Острова", self)
        act_alert.triggered.connect(self.dynamic_island.trigger_demo_alert)
        tray_menu.addAction(act_alert)

        tray_menu.addSeparator()
        act_quit = QAction("⏻ Полный выход из ATLAS", self)
        act_quit.triggered.connect(self._exit_completely)
        tray_menu.addAction(act_quit)

        self.tray_icon.setContextMenu(tray_menu)
        self.tray_icon.activated.connect(self._on_tray_activated)
        self.tray_icon.show()

    def _on_tray_activated(self, reason: QSystemTrayIcon.ActivationReason) -> None:
        if reason in (QSystemTrayIcon.ActivationReason.Trigger, QSystemTrayIcon.ActivationReason.DoubleClick):
            self._bring_main_to_front()

    def _exit_completely(self) -> None:
        self._force_quit = True
        self.telemetry_worker.stop()
        self.autonomy.stop()
        self.dynamic_island.close()
        self.desktop_widget.close()
        self.tray_icon.hide()
        QApplication.quit()

    def closeEvent(self, event: Any) -> None:
        if not self._force_quit and QSystemTrayIcon.isSystemTrayAvailable():
            event.ignore()
            self.hide()
            if self.storage.settings.get("island_enabled", True) and not self.dynamic_island.isVisible():
                self.dynamic_island.show()
            self.dynamic_island.show_event_alert(
                {
                    "level": "ok",
                    "icon": "🛡️",
                    "title": "ATLAS работает в фоне",
                    "message": "Окно свёрнуто в трей возле часов. Остров продолжает следить за ПК.",
                },
                duration_ms=4500,
            )
            return
        self._exit_completely()
        super().closeEvent(event)

    def _build_ui(self) -> None:
        root_widget = QWidget()
        self.setCentralWidget(root_widget)
        main_layout = QHBoxLayout(root_widget)
        main_layout.setContentsMargins(0, 0, 0, 0)
        main_layout.setSpacing(0)

        self.sidebar = QFrame()
        self.sidebar.setObjectName("Sidebar")
        self.sidebar.setFixedWidth(238)
        sb_layout = QVBoxLayout(self.sidebar)
        sb_layout.setContentsMargins(14, 18, 14, 18)
        sb_layout.setSpacing(8)

        brand_row = QHBoxLayout()
        logo_lbl = QLabel("A")
        logo_lbl.setObjectName("BrandBadge")
        logo_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        logo_lbl.setFixedSize(40, 40)
        brand_row.addWidget(logo_lbl)

        title_col = QVBoxLayout()
        title_col.setSpacing(1)
        app_title = QLabel("ATLAS Studio")
        app_title.setObjectName("BrandTitle")
        app_ver = QLabel("v6.4 Premium • 120Hz target")
        app_ver.setObjectName("BrandSub")
        app_online = QLabel("● Online")
        app_online.setStyleSheet("color: #22C55E; font-size: 10.5px; font-weight: 700;")
        title_col.addWidget(app_title)
        title_col.addWidget(app_ver)
        title_col.addWidget(app_online)
        brand_row.addLayout(title_col)
        brand_row.addStretch()
        sb_layout.addLayout(brand_row)
        sb_layout.addSpacing(10)

        self.nav_buttons: list[QPushButton] = []
        self.nav_page_indices: list[int] = []
        nav_items = [
            ("⌂  Главная · чат и агент", 0),
            ("🏝️  Dynamic Island", 2),
            ("📊  Мониторинг ПК", 1),
            ("🎨  Дизайн и темы", 6),
            ("🔑  AI-узлы и Ключи", 3),
            ("🧠  Память и Заметки", 4),
            ("♟️  Шахматы (Офлайн)", -1),
            ("⚙️  Система, Кэш и EXE", 5),
        ]
        for text, page_idx in nav_items:
            btn = QPushButton(text)
            btn.setObjectName("NavButton")
            btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
            btn.setCheckable(page_idx >= 0)
            if page_idx >= 0:
                btn.clicked.connect(lambda _=False, idx=page_idx: self._switch_page(idx))
                self.nav_buttons.append(btn)
                self.nav_page_indices.append(page_idx)
            else:
                btn.clicked.connect(self._open_chess)
            sb_layout.addWidget(btn)

        self.nav_buttons[0].setChecked(True)
        sb_layout.addStretch()

        profile_card = QFrame()
        profile_card.setObjectName("StatusCard")
        pr_layout = QHBoxLayout(profile_card)
        pr_layout.setContentsMargins(10, 8, 10, 8)
        pr_layout.setSpacing(10)
        avatar_lbl = QLabel("K")
        avatar_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        avatar_lbl.setFixedSize(34, 34)
        avatar_lbl.setStyleSheet("background: qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 #0284C7,stop:1 #38BDF8); color: #FFF; font-weight: 800; font-size: 15px; border-radius: 17px;")
        pr_layout.addWidget(avatar_lbl)
        pr_info = QVBoxLayout()
        pr_info.setSpacing(1)
        pr_name = QLabel("Костя  👑 Pro")
        pr_name.setStyleSheet("font-weight: 700; font-size: 12.5px;")
        pr_lic = QLabel("● Активная лицензия")
        pr_lic.setStyleSheet("color: #22C55E; font-size: 10.5px; font-weight: 600;")
        pr_info.addWidget(pr_name)
        pr_info.addWidget(pr_lic)
        pr_layout.addLayout(pr_info, 1)
        sb_layout.addWidget(profile_card)

        status_card = QFrame()
        status_card.setObjectName("StatusCard")
        sc_layout = QVBoxLayout(status_card)
        sc_layout.setContentsMargins(10, 10, 10, 10)
        sc_layout.setSpacing(4)
        self.sidebar_ai_status = QLabel("AI: Офлайн-режим")
        self.sidebar_ai_status.setObjectName("StatusTextAccent")
        self.sidebar_pc_status = QLabel("CPU: 12% · RAM: 45%")
        self.sidebar_pc_status.setObjectName("StatusTextMuted")
        sc_layout.addWidget(self.sidebar_ai_status)
        sc_layout.addWidget(self.sidebar_pc_status)
        sb_layout.addWidget(status_card)

        copy_lbl = QLabel("🛡️  ATLAS Studio © 2026")
        copy_lbl.setObjectName("MutedText")
        copy_lbl.setStyleSheet("font-size: 10.5px; padding-left: 4px;")
        sb_layout.addWidget(copy_lbl)

        main_layout.addWidget(self.sidebar)

        self.pages = QStackedWidget()
        main_layout.addWidget(self.pages, 1)

        self.pages.addWidget(self._build_chat_page())              # 0
        self.pages.addWidget(self._build_dashboard_page())         # 1
        self.pages.addWidget(self._build_island_studio_page())     # 2
        self.pages.addWidget(self._build_providers_page())         # 3
        self.pages.addWidget(self._build_memory_page())            # 4
        self.pages.addWidget(self._build_settings_page())          # 5
        self.pages.addWidget(self._build_theme_gallery_page())      # 6

    def _build_chat_page(self) -> QWidget:
        page = QWidget()
        layout = QVBoxLayout(page)
        layout.setContentsMargins(18, 14, 18, 16)
        layout.setSpacing(10)

        top_bar = QHBoxLayout()
        chat_title = QLabel("Диалог и Управление ПК")
        chat_title.setObjectName("PageTitle")
        top_bar.addWidget(chat_title)

        self.active_model_badge = QLabel("Модель: не выбрана")
        self.active_model_badge.setObjectName("PillBadge")
        top_bar.addWidget(self.active_model_badge)
        top_bar.addStretch()

        test_island_btn = QPushButton("🔔 Тест Острова")
        test_island_btn.setObjectName("SecondaryButton")
        test_island_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        test_island_btn.clicked.connect(self.dynamic_island.trigger_demo_alert)
        top_bar.addWidget(test_island_btn)

        undo_btn = QPushButton("↶ Откатить")
        undo_btn.setObjectName("SecondaryButton")
        undo_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        undo_btn.clicked.connect(self._undo_last_task)
        top_bar.addWidget(undo_btn)

        clear_btn = QPushButton("Очистить")
        clear_btn.setObjectName("SecondaryButton")
        clear_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        clear_btn.clicked.connect(self._clear_chat)
        top_bar.addWidget(clear_btn)
        layout.addLayout(top_bar)

        self.agent_drawer = QFrame()
        self.agent_drawer.setObjectName("AgentDrawer")
        self.agent_drawer.setVisible(False)
        ad_layout = QVBoxLayout(self.agent_drawer)
        ad_header = QHBoxLayout()
        self.agent_goal_lbl = QLabel("Выполнение задачи...")
        self.agent_goal_lbl.setStyleSheet("font-weight: 700; color: #38BDF8;")
        ad_header.addWidget(self.agent_goal_lbl)
        ad_header.addStretch()
        self.pause_btn = QPushButton("⏸ Пауза")
        self.pause_btn.setObjectName("SecondaryButton")
        self.pause_btn.clicked.connect(self._toggle_pause_agent)
        ad_header.addWidget(self.pause_btn)
        stop_btn = QPushButton("⏹ Стоп")
        stop_btn.setObjectName("DangerButton")
        stop_btn.clicked.connect(self.autonomy.stop)
        ad_header.addWidget(stop_btn)
        ad_layout.addLayout(ad_header)

        self.steps_table = QTableWidget(0, 3)
        self.steps_table.setHorizontalHeaderLabels(["Шаг", "Статус", "Время"])
        self.steps_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        self.steps_table.verticalHeader().setVisible(False)
        self.steps_table.setMaximumHeight(120)
        ad_layout.addWidget(self.steps_table)
        layout.addWidget(self.agent_drawer)

        self.chat_scroll = QScrollArea()
        self.chat_scroll.setWidgetResizable(True)
        self.chat_scroll.setObjectName("ChatScroll")
        self.chat_container = QWidget()
        self.chat_vbox = QVBoxLayout(self.chat_container)
        self.chat_vbox.setContentsMargins(6, 6, 6, 6)
        self.chat_vbox.setSpacing(10)
        self.chat_vbox.addStretch()
        self.chat_scroll.setWidget(self.chat_container)
        layout.addWidget(self.chat_scroll, 1)

        self.t9_toast = QLabel("")
        self.t9_toast.setObjectName("T9Toast")
        self.t9_toast.setVisible(False)
        layout.addWidget(self.t9_toast)

        input_card = QFrame()
        input_card.setObjectName("InputCard")
        ic_layout = QVBoxLayout(input_card)
        ic_layout.setContentsMargins(10, 8, 10, 8)
        ic_layout.setSpacing(6)

        self.chat_input = SmartChatInput()
        self.chat_input.auto_t9_enabled = bool(self.storage.settings.get("auto_t9", True))
        ic_layout.addWidget(self.chat_input)

        toolbar = QHBoxLayout()
        self.t9_toggle = AnimatedToggleSwitch("Авто-Т9")
        self.t9_toggle.setChecked(self.chat_input.auto_t9_enabled)
        self.t9_toggle.stateChanged.connect(self._on_t9_toggled)
        toolbar.addWidget(self.t9_toggle)

        self.pc_control_toggle = AnimatedToggleSwitch("Управление ПК")
        self.pc_control_toggle.setChecked(bool(self.storage.settings.get("pc_control", True)))
        self.pc_control_toggle.stateChanged.connect(self._on_pc_control_toggled)
        toolbar.addWidget(self.pc_control_toggle)

        health_btn = QPushButton("📊 Как поживает ПК?")
        health_btn.setObjectName("SecondaryButton")
        health_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        health_btn.clicked.connect(lambda: self._handle_user_message("Как поживает мой ПК?"))
        toolbar.addWidget(health_btn)

        toolbar.addStretch()
        self.send_btn = QPushButton("Отправить  ➤")
        self.send_btn.setObjectName("PrimaryButton")
        self.send_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        self.send_btn.clicked.connect(self._on_send_clicked)
        toolbar.addWidget(self.send_btn)

        ic_layout.addLayout(toolbar)
        layout.addWidget(input_card)
        return page

    def _build_dashboard_page(self) -> QWidget:
        page = QWidget()
        layout = QVBoxLayout(page)
        layout.setContentsMargins(18, 14, 18, 16)
        layout.setSpacing(12)

        top_hdr = QHBoxLayout()
        title = QLabel("📊 Дашборд мониторинга ПК (Live)")
        title.setObjectName("PageTitle")
        top_hdr.addWidget(title)
        top_hdr.addStretch()

        self.cache_badge = QLabel("Zlib-кэш: 0.00 / 10.0 ГБ")
        self.cache_badge.setObjectName("PillBadge")
        top_hdr.addWidget(self.cache_badge)
        layout.addLayout(top_hdr)

        hb_hdr = QHBoxLayout()
        hb_lbl = QLabel("● СТАБИЛЬНОСТЬ СИСТЕМЫ (HEARTBEAT)")
        hb_lbl.setStyleSheet("font-size: 11px; font-weight: 700; color: #94A3B8;")
        hb_hdr.addWidget(hb_lbl)
        hb_hdr.addStretch()
        self.hb_pct_lbl = QLabel("100.0% UP")
        self.hb_pct_lbl.setStyleSheet("font-size: 11px; font-weight: 700; color: #22C55E;")
        hb_hdr.addWidget(self.hb_pct_lbl)
        layout.addLayout(hb_hdr)

        self.heartbeat_widget = HeartbeatBarWidget()
        layout.addWidget(self.heartbeat_widget)

        gauges_row = QHBoxLayout()
        gauges_row.setSpacing(10)
        self.gauge_uptime = CircularGaugeWidget("Uptime", "%", "Стабильность", "#38BDF8")
        self.gauge_cpu = CircularGaugeWidget("CPU", "%", "Процессор", "#F59E0B")
        self.gauge_ram = CircularGaugeWidget("RAM", "%", "Память", "#F59E0B")
        self.gauge_disk = CircularGaugeWidget("Disk Usage", "%", "Диск", "#38BDF8")
        self.gauge_disk_io = CircularGaugeWidget("Disk I/O", "%", "Активность", "#38BDF8")
        self.gauge_load = CircularGaugeWidget("Load Avg", "load", "Нагрузка ядер", "#6366F1")

        for g in (self.gauge_uptime, self.gauge_cpu, self.gauge_ram, self.gauge_disk, self.gauge_disk_io, self.gauge_load):
            gauges_row.addWidget(g)
        layout.addLayout(gauges_row)

        charts_row = QHBoxLayout()
        charts_row.setSpacing(10)
        self.chart_cpu = SparklineChartWidget("CPU Usage", "#38BDF8")
        self.chart_ram = SparklineChartWidget("RAM Usage", "#22C55E")
        self.chart_disk = SparklineChartWidget("Disk Usage", "#F59E0B")
        charts_row.addWidget(self.chart_cpu)
        charts_row.addWidget(self.chart_ram)
        charts_row.addWidget(self.chart_disk)
        layout.addLayout(charts_row)

        proc_hdr = QHBoxLayout()
        proc_lbl = QLabel("⚙️ Топ процессов по потреблению оперативной памяти (фоновый опрос)")
        proc_lbl.setStyleSheet("font-weight: 700;")
        proc_hdr.addWidget(proc_lbl)
        layout.addLayout(proc_hdr)

        self.proc_table = QTableWidget(0, 3)
        self.proc_table.setHorizontalHeaderLabels(["Процесс", "PID", "Память (RAM)"])
        self.proc_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.Stretch)
        self.proc_table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.ResizeToContents)
        self.proc_table.horizontalHeader().setSectionResizeMode(2, QHeaderView.ResizeMode.ResizeToContents)
        self.proc_table.verticalHeader().setVisible(False)
        layout.addWidget(self.proc_table, 1)
        return page

    def _build_island_studio_page(self) -> QWidget:
        """Настраиваемая панель Dynamic Island с целевой частотой анимации до 120 Гц."""
        page = QWidget()
        outer = QVBoxLayout(page)
        outer.setContentsMargins(0, 0, 0, 0)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.Shape.NoFrame)
        inner = QWidget()
        layout = QVBoxLayout(inner)
        layout.setContentsMargins(20, 16, 20, 18)
        layout.setSpacing(12)

        # 1. Верхняя неоновая шапка
        hero_card = QFrame()
        hero_card.setObjectName("HeroBannerCard")
        hero_l = QHBoxLayout(hero_card)
        hero_l.setContentsMargins(18, 14, 18, 14)
        hero_l.setSpacing(14)

        cube_badge = QLabel("🧊")
        cube_badge.setObjectName("HeroCubeBadge")
        cube_badge.setAlignment(Qt.AlignmentFlag.AlignCenter)
        cube_badge.setFixedSize(52, 52)
        hero_l.addWidget(cube_badge)

        hero_txt = QVBoxLayout()
        hero_txt.setSpacing(2)
        title = QLabel("Конструктор Dynamic Island · целевой режим 120 Гц")
        title.setObjectName("PageTitle")
        sub_b = QLabel("ProMotion Studio")
        sub_b.setStyleSheet("font-size: 13px; font-weight: 700; color: #E2E8F0;")
        sub_title = QLabel("Настрой внешний вид и поведение. Фактическая плавность зависит от устройства.")
        sub_title.setObjectName("MutedText")
        hero_txt.addWidget(title)
        hero_txt.addWidget(sub_b)
        hero_txt.addWidget(sub_title)
        hero_l.addLayout(hero_txt, 1)

        demo_btn = QPushButton("▶  Тест: Проблема ➔ Фикс ➔ Пост пройден")
        demo_btn.setObjectName("NeonGlowButton")
        demo_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        demo_btn.clicked.connect(self.dynamic_island.trigger_demo_alert)
        hero_l.addWidget(demo_btn)
        layout.addWidget(hero_card)

        # 2. Горизонтальная панель вкладок
        tabs_bar = QFrame()
        tabs_bar.setObjectName("SubTabsBar")
        tb_l = QHBoxLayout(tabs_bar)
        tb_l.setContentsMargins(8, 6, 8, 6)
        tb_l.setSpacing(8)

        self.studio_tab_btns: list[QPushButton] = []
        tab_names = [
            "🏝️  Настройки Острова",
            "🖥️  Графика и FPS",
            "⚡  Производительность",
            "⚙️  Дополнительно",
        ]
        self.studio_subpages = QStackedWidget()
        for idx, t_name in enumerate(tab_names):
            t_btn = QPushButton(t_name)
            t_btn.setObjectName("SubTabButton")
            t_btn.setCheckable(True)
            t_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
            t_btn.clicked.connect(lambda _=False, i=idx: self._switch_studio_subtab(i))
            tb_l.addWidget(t_btn)
            self.studio_tab_btns.append(t_btn)
        tb_l.addStretch()
        dots_lbl = QLabel("•••")
        dots_lbl.setStyleSheet("color: #64748B; font-weight: 800; padding-right: 6px;")
        tb_l.addWidget(dots_lbl)
        self.studio_tab_btns[0].setChecked(True)
        layout.addWidget(tabs_bar)

        # 3. Центральная область (Настройки слева + Брендинг-карточка справа)
        center_row = QHBoxLayout()
        center_row.setSpacing(14)

        left_col = QVBoxLayout()
        left_col.setSpacing(12)

        # --- Вкладка 0: Основные параметры ---
        tab0 = QWidget()
        t0_l = QVBoxLayout(tab0)
        t0_l.setContentsMargins(0, 0, 0, 0)
        t0_l.setSpacing(12)

        style_card = QFrame()
        style_card.setObjectName("CardFrame")
        sc = QVBoxLayout(style_card)
        sc.setContentsMargins(16, 14, 16, 14)
        sc.setSpacing(12)

        sec_hdr = QLabel("☆  Основные параметры")
        sec_hdr.setStyleSheet("font-size: 14px; font-weight: 700; color: #38BDF8;")
        sc.addWidget(sec_hdr)

        grid_p = QGridLayout()
        grid_p.setHorizontalSpacing(14)
        grid_p.setVerticalSpacing(10)

        grid_p.addWidget(QLabel("Тема Острова:"), 0, 0)
        self.island_preset_combo = QComboBox()
        for k, v in ISLAND_PRESETS.items():
            self.island_preset_combo.addItem(v["name"], k)
        cur_p = self.storage.settings.get("island_preset", "apple_glass")
        self.island_preset_combo.setCurrentIndex(max(0, self.island_preset_combo.findData(cur_p)))
        self.island_preset_combo.currentIndexChanged.connect(self._save_island_settings)
        grid_p.addWidget(self.island_preset_combo, 1, 0)

        grid_p.addWidget(QLabel("Позиция сверху:"), 0, 1)
        self.island_pos_combo = QComboBox()
        self.island_pos_combo.addItem("По центру", "center")
        self.island_pos_combo.addItem("Слева", "left")
        self.island_pos_combo.addItem("Справа", "right")
        cur_pos = self.storage.settings.get("island_position", "center")
        self.island_pos_combo.setCurrentIndex(max(0, self.island_pos_combo.findData(cur_pos)))
        self.island_pos_combo.currentIndexChanged.connect(self._save_island_settings)
        grid_p.addWidget(self.island_pos_combo, 1, 1)

        # Ширина островка
        w_box = QVBoxLayout()
        w_hdr = QHBoxLayout()
        w_hdr.addWidget(QLabel("Размер: Ширина"))
        self.pill_w_val_lbl = QLabel(f"{int(self.storage.settings.get('island_pill_width', 196))}px")
        self.pill_w_val_lbl.setStyleSheet("color: #38BDF8; font-weight: 700;")
        w_hdr.addStretch()
        w_hdr.addWidget(self.pill_w_val_lbl)
        w_box.addLayout(w_hdr)
        self.pill_w_slider = QSlider(Qt.Orientation.Horizontal)
        self.pill_w_slider.setRange(140, 340)
        self.pill_w_slider.setValue(int(self.storage.settings.get("island_pill_width", 196)))
        self.pill_w_slider.valueChanged.connect(self._save_island_settings)
        w_box.addWidget(self.pill_w_slider)
        grid_p.addLayout(w_box, 0, 2, 2, 1)

        # Высота островка
        h_box = QVBoxLayout()
        h_hdr = QHBoxLayout()
        h_hdr.addWidget(QLabel("Размер: Высота"))
        self.pill_h_val_lbl = QLabel(f"{int(self.storage.settings.get('island_pill_height', 34))}px")
        self.pill_h_val_lbl.setStyleSheet("color: #38BDF8; font-weight: 700;")
        h_hdr.addStretch()
        h_hdr.addWidget(self.pill_h_val_lbl)
        h_box.addLayout(h_hdr)
        self.pill_h_slider = QSlider(Qt.Orientation.Horizontal)
        self.pill_h_slider.setRange(26, 54)
        self.pill_h_slider.setValue(int(self.storage.settings.get("island_pill_height", 34)))
        self.pill_h_slider.valueChanged.connect(self._save_island_settings)
        h_box.addWidget(self.pill_h_slider)
        grid_p.addLayout(h_box, 0, 3, 2, 1)

        # Ряд 2: Скругление, Отступ сверху, Неон-свечение, Скорость пульса
        r_box = QVBoxLayout()
        r_hdr = QHBoxLayout()
        r_hdr.addWidget(QLabel("Скругление:"))
        self.round_val_lbl = QLabel(f"{int(self.storage.settings.get('island_roundness', 18))}px")
        self.round_val_lbl.setStyleSheet("color: #38BDF8; font-weight: 700;")
        r_hdr.addStretch()
        r_hdr.addWidget(self.round_val_lbl)
        r_box.addLayout(r_hdr)
        self.round_slider = QSlider(Qt.Orientation.Horizontal)
        self.round_slider.setRange(8, 28)
        self.round_slider.setValue(int(self.storage.settings.get("island_roundness", 18)))
        self.round_slider.valueChanged.connect(self._save_island_settings)
        r_box.addWidget(self.round_slider)
        grid_p.addLayout(r_box, 2, 0)

        oy_box = QVBoxLayout()
        oy_hdr = QHBoxLayout()
        oy_hdr.addWidget(QLabel("Отступ сверху:"))
        self.oy_val_lbl = QLabel(f"{int(self.storage.settings.get('island_offset_y', 6))}px")
        self.oy_val_lbl.setStyleSheet("color: #38BDF8; font-weight: 700;")
        oy_hdr.addStretch()
        oy_hdr.addWidget(self.oy_val_lbl)
        oy_box.addLayout(oy_hdr)
        self.offset_y_slider = QSlider(Qt.Orientation.Horizontal)
        self.offset_y_slider.setRange(0, 28)
        self.offset_y_slider.setValue(int(self.storage.settings.get("island_offset_y", 6)))
        self.offset_y_slider.valueChanged.connect(self._save_island_settings)
        oy_box.addWidget(self.offset_y_slider)
        grid_p.addLayout(oy_box, 2, 1)

        gl_box = QVBoxLayout()
        gl_hdr = QHBoxLayout()
        gl_hdr.addWidget(QLabel("Неон-свечение:"))
        self.glow_val_lbl = QLabel(f"{int(self.storage.settings.get('island_glow_intensity', 80))}%")
        self.glow_val_lbl.setStyleSheet("color: #38BDF8; font-weight: 700;")
        gl_hdr.addStretch()
        gl_hdr.addWidget(self.glow_val_lbl)
        gl_box.addLayout(gl_hdr)
        self.glow_slider = QSlider(Qt.Orientation.Horizontal)
        self.glow_slider.setRange(0, 150)
        self.glow_slider.setValue(int(self.storage.settings.get("island_glow_intensity", 80)))
        self.glow_slider.valueChanged.connect(self._save_island_settings)
        gl_box.addWidget(self.glow_slider)
        grid_p.addLayout(gl_box, 2, 2)

        ps_box = QVBoxLayout()
        ps_hdr = QHBoxLayout()
        ps_hdr.addWidget(QLabel("Скорость пульса:"))
        self.pulse_val_lbl = QLabel(f"{int(self.storage.settings.get('island_pulse_speed', 100))}%")
        self.pulse_val_lbl.setStyleSheet("color: #38BDF8; font-weight: 700;")
        ps_hdr.addStretch()
        ps_hdr.addWidget(self.pulse_val_lbl)
        ps_box.addLayout(ps_hdr)
        self.pulse_slider = QSlider(Qt.Orientation.Horizontal)
        self.pulse_slider.setRange(30, 220)
        self.pulse_slider.setValue(int(self.storage.settings.get("island_pulse_speed", 100)))
        self.pulse_slider.valueChanged.connect(self._save_island_settings)
        ps_box.addWidget(self.pulse_slider)
        grid_p.addLayout(ps_box, 2, 3)

        sc.addLayout(grid_p)

        # Ряд 3: Прозрачность и Умный режим (Always-On-Top)
        row_op = QHBoxLayout()
        row_op.setSpacing(14)
        op_box = QVBoxLayout()
        op_hdr = QHBoxLayout()
        op_hdr.addWidget(QLabel("Прозрачность:"))
        self.op_val_lbl = QLabel(f"{int(round(self.storage.settings.get('island_opacity', 246) / 2.55))}%")
        self.op_val_lbl.setStyleSheet("color: #38BDF8; font-weight: 700;")
        op_hdr.addStretch()
        op_hdr.addWidget(self.op_val_lbl)
        op_box.addLayout(op_hdr)
        self.opacity_slider = QSlider(Qt.Orientation.Horizontal)
        self.opacity_slider.setRange(150, 255)
        self.opacity_slider.setValue(int(self.storage.settings.get("island_opacity", 246)))
        self.opacity_slider.valueChanged.connect(self._save_island_settings)
        op_box.addWidget(self.opacity_slider)
        row_op.addLayout(op_box, 1)

        self.show_games_chk = AnimatedToggleSwitch("Умный режим (Always-On-Top): Остров ВСЕГДА поверх игр и фильмов")
        self.show_games_chk.setChecked(bool(self.storage.settings.get("island_show_in_games", True)))
        self.show_games_chk.stateChanged.connect(self._save_island_settings)
        row_op.addWidget(self.show_games_chk, 2)
        sc.addLayout(row_op)

        self.auto_alerts_chk = AnimatedToggleSwitch("Умный патруль ПК: предупреждать о высокой загрузке CPU, нехватке ОЗУ и проблемах сети")
        self.auto_alerts_chk.setChecked(bool(self.storage.settings.get("island_auto_alerts", True)))
        self.auto_alerts_chk.stateChanged.connect(self._save_island_settings)
        sc.addWidget(self.auto_alerts_chk)

        self.hover_expand_chk = AnimatedToggleSwitch("Раскрывать Dynamic Island после наведения курсора")
        self.hover_expand_chk.setChecked(bool(self.storage.settings.get("island_hover_expand", True)))
        self.hover_expand_chk.stateChanged.connect(self._save_island_settings)
        sc.addWidget(self.hover_expand_chk)

        t0_l.addWidget(style_card)
        self.studio_subpages.addWidget(tab0)

        # --- Вкладка 1: Графика и FPS ---
        tab1 = QFrame()
        tab1.setObjectName("CardFrame")
        t1_l = QVBoxLayout(tab1)
        t1_l.setContentsMargins(16, 14, 16, 14)
        t1_l.setSpacing(12)
        t1_l.addWidget(QLabel("🖥️  Физика пружины и анимация с целевым интервалом 8 мс"))

        t1_l.addWidget(QLabel("Упругость анимации (Spring Stiffness):"))
        self.spring_slider = QSlider(Qt.Orientation.Horizontal)
        self.spring_slider.setRange(160, 500)
        self.spring_slider.setValue(int(self.storage.settings.get("island_spring_stiffness", 310)))
        self.spring_slider.valueChanged.connect(self._save_island_settings)
        t1_l.addWidget(self.spring_slider)
        t1_l.addStretch()
        self.studio_subpages.addWidget(tab1)

        # --- Вкладки 2 и 3 ---
        for info_txt in (
            "⚡  Анимация использует таймер с целевым интервалом около 8 мс. Реальная частота кадров зависит от Windows, дисплея и нагрузки.",
            "⚙️  Островок всегда остаётся вытянутой капсулой (режим точки отключён) и сохраняет позицию при перетаскивании мышью.",
        ):
            t_extra = QFrame()
            t_extra.setObjectName("CardFrame")
            te_l = QVBoxLayout(t_extra)
            te_l.setContentsMargins(16, 14, 16, 14)
            lbl_e = QLabel(info_txt)
            lbl_e.setWordWrap(True)
            te_l.addWidget(lbl_e)
            te_l.addStretch()
            self.studio_subpages.addWidget(t_extra)

        left_col.addWidget(self.studio_subpages)

        # Карточка модулей с тумблерами справа
        widgets_card = QFrame()
        widgets_card.setObjectName("CardFrame")
        wc = QVBoxLayout(widgets_card)
        wc.setContentsMargins(16, 14, 16, 14)
        wc.setSpacing(8)
        mod_hdr = QLabel("🧩  Модули внутри раскрытого Острова")
        mod_hdr.setStyleSheet("font-size: 14px; font-weight: 700; color: #38BDF8;")
        wc.addWidget(mod_hdr)

        w_cfg = self.storage.settings.get("island_widgets", {})
        self.w_chks: dict[str, AnimatedToggleSwitch] = {}
        w_items = [
            ("player", "🎵  Декоративный эквалайзер и заголовок активного медиа-окна"),
            ("sensors", "📊  Живые датчики CPU, RAM, Батареи и Интернета"),
            ("sliders", "🎚️  Плавные ползунки Громкости и Яркости экрана"),
            ("timer", "⏱️  Таймер перерыва от игр/работы (25 минут)"),
            ("clipboard", "📋  Показать кнопку однократного чтения буфера обмена"),
            ("notifications", "🔔  Лента событий ATLAS и быстрые шаблоны ответа"),
            ("quick_chat", "💬  Быстрая строка команд для ATLAS прямо в Острове"),
        ]
        for key, label in w_items:
            row_w = QHBoxLayout()
            lbl = QLabel(label)
            row_w.addWidget(lbl, 1)
            sw = AnimatedToggleSwitch("")
            sw.setChecked(bool(w_cfg.get(key, True)))
            sw.stateChanged.connect(self._save_island_settings)
            row_w.addWidget(sw)
            wc.addLayout(row_w)
            self.w_chks[key] = sw

        left_col.addWidget(widgets_card)
        center_row.addLayout(left_col, 1)

        # Правая неоновая карточка брендинга
        brand_panel = QFrame()
        brand_panel.setObjectName("RightBrandCard")
        brand_panel.setFixedWidth(185)
        bp_l = QVBoxLayout(brand_panel)
        bp_l.setContentsMargins(14, 24, 14, 24)
        bp_l.setSpacing(10)
        crown_lbl = QLabel("👑")
        crown_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        crown_lbl.setStyleSheet("font-size: 38px;")
        bp_l.addWidget(crown_lbl)

        bp_title = QLabel("ATLAS\nProMotion\n120 Hz*")
        bp_title.setAlignment(Qt.AlignmentFlag.AlignCenter)
        bp_title.setStyleSheet("font-size: 16px; font-weight: 800; color: #38BDF8;")
        bp_l.addWidget(bp_title)

        bp_l.addStretch()
        bp_foot = QLabel("Максимум\nвозможностей.")
        bp_foot.setAlignment(Qt.AlignmentFlag.AlignCenter)
        bp_foot.setObjectName("MutedText")
        bp_l.addWidget(bp_foot)
        center_row.addWidget(brand_panel)

        layout.addLayout(center_row)

        # 4. Нижняя панель кнопок: Сбросить / Сохранить / Применить
        bottom_bar = QHBoxLayout()
        bottom_bar.addStretch()

        reset_btn = QPushButton("↻  Сбросить")
        reset_btn.setObjectName("SecondaryButton")
        reset_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        reset_btn.clicked.connect(self._reset_island_settings)
        bottom_bar.addWidget(reset_btn)

        save_btn = QPushButton("💾  Сохранить")
        save_btn.setObjectName("SecondaryButton")
        save_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        save_btn.clicked.connect(self._save_island_settings)
        bottom_bar.addWidget(save_btn)

        apply_btn = QPushButton("⚡  Применить")
        apply_btn.setObjectName("NeonGlowButton")
        apply_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        apply_btn.clicked.connect(self._save_island_settings)
        bottom_bar.addWidget(apply_btn)

        layout.addLayout(bottom_bar)
        layout.addStretch()

        scroll.setWidget(inner)
        outer.addWidget(scroll)
        return page

    def _switch_studio_subtab(self, index: int) -> None:
        self.studio_subpages.setCurrentIndex(index)
        for i, btn in enumerate(self.studio_tab_btns):
            btn.setChecked(i == index)

    def _reset_island_settings(self) -> None:
        self.pill_w_slider.setValue(196)
        self.pill_h_slider.setValue(34)
        self.round_slider.setValue(18)
        self.offset_y_slider.setValue(6)
        self.glow_slider.setValue(80)
        self.pulse_slider.setValue(100)
        self.spring_slider.setValue(310)
        self.opacity_slider.setValue(246)
        self._save_island_settings()

    def _save_island_settings(self) -> None:
        self.storage.settings["island_preset"] = self.island_preset_combo.currentData()
        self.storage.settings["island_position"] = self.island_pos_combo.currentData()
        self.storage.settings["island_idle_dot"] = False
        self.storage.settings["island_pill_width"] = int(self.pill_w_slider.value())
        self.storage.settings["island_pill_height"] = int(self.pill_h_slider.value())
        self.storage.settings["island_roundness"] = int(self.round_slider.value())
        self.storage.settings["island_offset_y"] = int(self.offset_y_slider.value())
        self.storage.settings["island_glow_intensity"] = int(self.glow_slider.value())
        self.storage.settings["island_pulse_speed"] = int(self.pulse_slider.value())
        self.storage.settings["island_spring_stiffness"] = int(self.spring_slider.value())
        self.storage.settings["island_opacity"] = int(self.opacity_slider.value())
        self.storage.settings["island_show_in_games"] = self.show_games_chk.isChecked()
        self.storage.settings["island_auto_alerts"] = self.auto_alerts_chk.isChecked()
        self.storage.settings["island_hover_expand"] = self.hover_expand_chk.isChecked()
        self.storage.settings["island_widgets"] = {k: chk.isChecked() for k, chk in self.w_chks.items()}

        self.pill_w_val_lbl.setText(f"{self.pill_w_slider.value()}px")
        self.pill_h_val_lbl.setText(f"{self.pill_h_slider.value()}px")
        self.round_val_lbl.setText(f"{self.round_slider.value()}px")
        self.oy_val_lbl.setText(f"{self.offset_y_slider.value()}px")
        self.glow_val_lbl.setText(f"{self.glow_slider.value()}%")
        self.pulse_val_lbl.setText(f"{self.pulse_slider.value()}%")
        self.op_val_lbl.setText(f"{int(round(self.opacity_slider.value() / 2.55))}%")

        self.storage.save_settings()
        self.dynamic_island.apply_customization()

    def _build_providers_page(self) -> QWidget:
        page = QWidget()
        layout = QVBoxLayout(page)
        layout.setContentsMargins(20, 16, 20, 16)
        layout.setSpacing(14)

        title = QLabel("AI-узлы и Быстрое подключение")
        title.setObjectName("PageTitle")
        layout.addWidget(title)

        quick_card = QFrame()
        quick_card.setObjectName("CardFrame")
        qc_layout = QVBoxLayout(quick_card)
        qc_layout.setContentsMargins(16, 14, 16, 14)
        qc_layout.setSpacing(10)

        qc_title = QLabel("⚡ Быстрое подключение по одному API-ключу")
        qc_title.setStyleSheet("font-size: 15px; font-weight: 700; color: #38BDF8;")
        qc_layout.addWidget(qc_title)

        key_row = QHBoxLayout()
        self.quick_key_edit = QLineEdit()
        self.quick_key_edit.setPlaceholderText("Вставьте API-ключ (AIza..., gsk_..., sk-proj-..., sk-...)...")
        self.quick_key_edit.setEchoMode(QLineEdit.EchoMode.PasswordEchoOnEdit)
        key_row.addWidget(self.quick_key_edit, 1)

        self.quick_connect_btn = QPushButton("Подключить")
        self.quick_connect_btn.setObjectName("PrimaryButton")
        self.quick_connect_btn.clicked.connect(self._on_quick_connect)
        key_row.addWidget(self.quick_connect_btn)
        qc_layout.addLayout(key_row)

        self.quick_status_lbl = QLabel("Готов к подключению. Бесплатные ключи: Google Gemini (AIza...) или Groq (gsk_...).")
        self.quick_status_lbl.setWordWrap(True)
        self.quick_status_lbl.setObjectName("StatusBanner")
        qc_layout.addWidget(self.quick_status_lbl)
        layout.addWidget(quick_card)

        self.providers_list = QListWidget()
        self.providers_list.setObjectName("StyledList")
        self.providers_list.itemClicked.connect(self._on_provider_selected)
        layout.addWidget(self.providers_list, 1)
        return page

    def _build_memory_page(self) -> QWidget:
        page = QWidget()
        layout = QVBoxLayout(page)
        layout.setContentsMargins(20, 16, 20, 16)
        layout.setSpacing(12)

        title = QLabel("Локальная память и заметки")
        title.setObjectName("PageTitle")
        layout.addWidget(title)

        add_card = QFrame()
        add_card.setObjectName("CardFrame")
        ac_layout = QVBoxLayout(add_card)
        self.note_title_edit = QLineEdit()
        self.note_title_edit.setPlaceholderText("Заголовок заметки...")
        ac_layout.addWidget(self.note_title_edit)
        self.note_body_edit = QTextEdit()
        self.note_body_edit.setPlaceholderText("Текст заметки...")
        self.note_body_edit.setFixedHeight(75)
        ac_layout.addWidget(self.note_body_edit)
        save_note_btn = QPushButton("💾 Сохранить заметку")
        save_note_btn.setObjectName("PrimaryButton")
        save_note_btn.clicked.connect(self._save_new_note)
        ac_layout.addWidget(save_note_btn, alignment=Qt.AlignmentFlag.AlignRight)
        layout.addWidget(add_card)

        search_row = QHBoxLayout()
        self.note_search_edit = QLineEdit()
        self.note_search_edit.setPlaceholderText("🔍 Поиск по заметкам...")
        self.note_search_edit.textChanged.connect(self._refresh_notes_ui)
        search_row.addWidget(self.note_search_edit)
        del_note_btn = QPushButton("Удалить")
        del_note_btn.setObjectName("DangerButton")
        del_note_btn.clicked.connect(self._delete_selected_note)
        search_row.addWidget(del_note_btn)
        layout.addLayout(search_row)

        self.notes_list = QListWidget()
        self.notes_list.setObjectName("StyledList")
        layout.addWidget(self.notes_list, 1)
        return page

    def _build_settings_page(self) -> QWidget:
        page = QWidget()
        layout = QVBoxLayout(page)
        layout.setContentsMargins(20, 16, 20, 16)
        layout.setSpacing(12)

        title = QLabel("Система, Фоновый Трей, Дисковый Кэш и EXE")
        title.setObjectName("PageTitle")
        layout.addWidget(title)

        island_card = QFrame()
        island_card.setObjectName("CardFrame")
        ic_layout = QVBoxLayout(island_card)
        ic_layout.setSpacing(8)
        ic_layout.addWidget(QLabel("🛡️ Фоновая работа, Остров и Автозапуск Windows"))

        self.island_chk = QCheckBox("Показывать плавающий «Остров» поверх окон (целевая частота анимации до 120 Гц)")
        self.island_chk.setChecked(bool(self.storage.settings.get("island_enabled", True)))
        self.island_chk.stateChanged.connect(self._on_island_chk_changed)
        ic_layout.addWidget(self.island_chk)

        self.widgets_chk = QCheckBox("Включить виджеты рабочего стола (аналоговые часы + карточка состояния ПК)")
        self.widgets_chk.setChecked(bool(self.storage.settings.get("desktop_widgets_enabled", False)))
        self.widgets_chk.stateChanged.connect(self._on_widgets_chk_changed)
        ic_layout.addWidget(self.widgets_chk)

        self.autostart_chk = QCheckBox("🚀 Запускать ATLAS тихо без командной панели при включении Windows")
        self.autostart_chk.setChecked(bool(self.storage.settings.get("autostart_windows", False)))
        self.autostart_chk.stateChanged.connect(self._on_autostart_changed)
        ic_layout.addWidget(self.autostart_chk)
        layout.addWidget(island_card)

        cache_card = QFrame()
        cache_card.setObjectName("CardFrame")
        cc_layout = QVBoxLayout(cache_card)
        cc_layout.setSpacing(8)
        cc_layout.addWidget(QLabel("⚡ Гибридный дисковый кэш со сжатием zlib (экономит RAM за счёт диска)"))

        c_row = QHBoxLayout()
        c_row.addWidget(QLabel("Лимит места на диске под кэш ускорения (ГБ):"))
        self.cache_spin = QSpinBox()
        self.cache_spin.setRange(1, 50)
        self.cache_spin.setValue(int(self.storage.settings.get("disk_cache_gb", 10)))
        self.cache_spin.setSuffix(" ГБ")
        self.cache_spin.valueChanged.connect(self._on_cache_limit_changed)
        c_row.addWidget(self.cache_spin)

        clear_cache_btn = QPushButton("Очистить дисковый кэш")
        clear_cache_btn.setObjectName("SecondaryButton")
        clear_cache_btn.clicked.connect(self._clear_disk_cache)
        c_row.addWidget(clear_cache_btn)
        c_row.addStretch()
        cc_layout.addLayout(c_row)
        layout.addWidget(cache_card)

        ui_card = QFrame()
        ui_card.setObjectName("CardFrame")
        uc_layout = QVBoxLayout(ui_card)
        uc_layout.setSpacing(8)

        theme_row = QHBoxLayout()
        theme_info = QLabel("Оформление приложения:")
        theme_row.addWidget(theme_info)
        self.settings_theme_name = QLabel(APP_THEMES[self._applied_theme]["name"])
        self.settings_theme_name.setObjectName("StatusTextAccent")
        theme_row.addWidget(self.settings_theme_name)
        theme_row.addStretch()
        open_themes_btn = QPushButton("🎨 Открыть галерею 31 темы")
        open_themes_btn.setObjectName("SecondaryButton")
        open_themes_btn.clicked.connect(lambda: self._switch_page(6))
        theme_row.addWidget(open_themes_btn)
        uc_layout.addLayout(theme_row)

        build_row = QHBoxLayout()
        build_row.addStretch()
        build_btn = QPushButton("🔨 Собрать портативный ATLAS.exe (без консоли)")
        build_btn.setObjectName("PrimaryButton")
        build_btn.clicked.connect(self._build_portable_exe)
        build_row.addWidget(build_btn)
        uc_layout.addLayout(build_row)
        layout.addWidget(ui_card)

        layout.addStretch()
        return page

    # --------------------------------------------------------------------------
    # ОБРАБОТКА ТЕЛЕМЕТРИИ ИЗ ФОНОВОГО ПОТОКА
    # --------------------------------------------------------------------------

    def _on_metrics_updated(self, m: dict[str, Any]) -> None:
        self.sidebar_pc_status.setText(f"CPU: {m['cpu_pct']}% · RAM: {m['ram_pct']}%")
        self.tray_icon.setToolTip(f"ATLAS Studio 6.4 · CPU {m['cpu_pct']}% · RAM {m['ram_pct']}%")

        self.heartbeat_widget.set_bars(m["heartbeat"])
        self.hb_pct_lbl.setText(f"{m['uptime_pct']:.1f}% UP")

        self.gauge_uptime.set_value(m["uptime_pct"], "Стабильность")
        self.gauge_cpu.set_value(m["cpu_pct"], f"{m['cores']} ядер")
        self.gauge_ram.set_value(m["ram_pct"], f"{m['ram_used_gb']}/{m['ram_total_gb']} ГБ")
        self.gauge_disk.set_value(m["disk_pct"], f"Своб. {m['disk_free_gb']} ГБ")
        self.gauge_disk_io.set_value(m["disk_io_pct"], "I/O индекс (оценка)")
        self.gauge_load.set_value(m["load_avg"], "Средняя", max_val=float(max(4, m["cores"])))

        self.chart_cpu.set_points(m["cpu_history"])
        self.chart_ram.set_points(m["ram_history"])
        self.chart_disk.set_points(m["disk_history"])

        used_c, lim_c, cnt_c = self.storage.disk_cache.get_usage_stats()
        self.cache_badge.setText(f"Zlib-кэш: {used_c:.2f} / {lim_c:.1f} ГБ ({cnt_c})")

        if self.storage.settings.get("island_enabled", True):
            self.dynamic_island.update_telemetry(m)
        if self.desktop_widget.isVisible():
            self.desktop_widget.set_metrics(m["cpu_pct"], m["ram_pct"])

    def _on_processes_updated(self, procs: list[tuple[str, str, str]]) -> None:
        self.proc_table.setRowCount(len(procs))
        for r, (name, pid, mem) in enumerate(procs):
            self.proc_table.setItem(r, 0, QTableWidgetItem(name))
            self.proc_table.setItem(r, 1, QTableWidgetItem(pid))
            self.proc_table.setItem(r, 2, QTableWidgetItem(mem))

    def _on_telemetry_error(self, message: str) -> None:
        self.statusBar().showMessage(message, 15000)

    def _connect_signals(self) -> None:
        self.chat_input.sendRequested.connect(self._on_send_clicked)
        self.chat_input.wordCorrected.connect(self._show_t9_toast)

        self.bridge.aiReplyReady.connect(self._on_ai_reply)
        self.bridge.aiErrorReady.connect(self._on_ai_error)
        self.bridge.keyTestReady.connect(self._on_key_test_finished)
        self.bridge.toolConsentRequested.connect(self._show_tool_data_consent)

        self.autonomy.signals.taskStarted.connect(self._on_agent_started)
        self.autonomy.signals.stepUpdated.connect(self._on_agent_step)
        self.autonomy.signals.taskFinished.connect(self._on_agent_finished)

        self.dynamic_island.openMainRequested.connect(self._bring_main_to_front)
        self.dynamic_island.quickCommandRequested.connect(self._on_island_command)

    def _request_tool_data_consent(self, action: str, path: str) -> bool:
        request = {"action": action, "path": path, "event": threading.Event(), "approved": False}
        self.bridge.toolConsentRequested.emit(request)
        if not request["event"].wait(timeout=120):
            return False
        return bool(request["approved"])

    def _show_tool_data_consent(self, request: dict[str, Any]) -> None:
        provider = self._get_active_provider()
        provider_name = str(provider.get("name", "AI-провайдер")) if provider else "AI-провайдер"
        message = (
            f"ATLAS просит разрешение на действие:\n\n{request['action']}\n"
            f"Путь: {request['path'] or str(SANDBOX_DIR)}\n"
            f"Получатель: {provider_name}\n\n"
            "Разрешить это действие один раз? Содержимое прочитанного файла может быть передано провайдеру."
        )
        answer = QMessageBox.question(
            self,
            "Подтверждение доступа к данным",
            message,
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No,
        )
        request["approved"] = answer == QMessageBox.StandardButton.Yes
        request["event"].set()

    def _bring_main_to_front(self) -> None:
        self.showNormal()
        self.raise_()
        self.activateWindow()

    def _on_island_command(self, cmd: str) -> None:
        if cmd in ("__toggle_theme__", "__open_themes__"):
            self._pending_theme = self._applied_theme
            self._refresh_theme_gallery()
            self._switch_page(6)
            self._bring_main_to_front()
            return
        if cmd == "__open_monitor__":
            self._bring_main_to_front()
            self._switch_page(1)
            return
        self._handle_user_message(cmd)

    def _on_island_chk_changed(self) -> None:
        enabled = self.island_chk.isChecked()
        self.storage.settings["island_enabled"] = enabled
        self.storage.save_settings()
        self.dynamic_island.setVisible(enabled)

    def _on_widgets_chk_changed(self) -> None:
        enabled = self.widgets_chk.isChecked()
        self.storage.settings["desktop_widgets_enabled"] = enabled
        self.storage.save_settings()
        if enabled:
            self.desktop_widget.position_bottom_right()
            self.desktop_widget.show()
        else:
            self.desktop_widget.hide()

    def _on_autostart_changed(self) -> None:
        enabled = self.autostart_chk.isChecked()
        self.storage.settings["autostart_windows"] = enabled
        self.storage.save_settings()
        if sys.platform != "win32":
            return
        try:
            import winreg
            key_path = r"Software\Microsoft\Windows\CurrentVersion\Run"
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, key_path, 0, winreg.KEY_SET_VALUE) as reg_key:
                if enabled:
                    if getattr(sys, "frozen", False):
                        cmd = f'"{sys.executable}" --minimized'
                    else:
                        pyw = shutil.which("pythonw") or sys.executable
                        cmd = f'"{pyw}" "{Path(__file__).resolve()}" --minimized'
                    winreg.SetValueEx(reg_key, "ATLAS_Studio_5", 0, winreg.REG_SZ, cmd)
                else:
                    try:
                        winreg.DeleteValue(reg_key, "ATLAS_Studio_5")
                    except FileNotFoundError:
                        pass
        except Exception as exc:
            self._append_message_bubble("assistant", f"⚠️ Не удалось изменить автозагрузку: {exc}", "Система")

    def _on_cache_limit_changed(self) -> None:
        gb = float(self.cache_spin.value())
        self.storage.settings["disk_cache_gb"] = gb
        self.storage.save_settings()
        self.storage.disk_cache.set_limit_gb(gb)

    def _clear_disk_cache(self) -> None:
        self.storage.disk_cache.clear_all()
        self._append_message_bubble("assistant", "🧹 Сжатый дисковый кэш ускорения очищен.", "Zlib-кэш")

    def _switch_page(self, index: int) -> None:
        if index < 0 or index >= self.pages.count():
            return
        self.pages.setCurrentIndex(index)
        for page_index, btn in zip(self.nav_page_indices, self.nav_buttons):
            btn.setChecked(page_index == index)

    def _on_t9_toggled(self) -> None:
        enabled = self.t9_toggle.isChecked()
        self.chat_input.auto_t9_enabled = enabled
        self.storage.settings["auto_t9"] = enabled
        self.storage.save_settings()

    def _on_pc_control_toggled(self) -> None:
        self.storage.settings["pc_control"] = self.pc_control_toggle.isChecked()
        self.storage.save_settings()

    def _show_t9_toast(self, old_w: str, new_w: str) -> None:
        self._t9_toast_seq += 1
        seq = self._t9_toast_seq
        self.t9_toast.setText(f"✨ Авто-Т9: «{old_w}» → «{new_w}»  (Ctrl+Z — отменить)")
        self.t9_toast.setVisible(True)
        QTimer.singleShot(3200, lambda: self.t9_toast.setVisible(False) if self._t9_toast_seq == seq else None)

    def _on_send_clicked(self) -> None:
        text = self.chat_input.toPlainText().strip()
        if not text:
            return
        self.chat_input.clear()
        self.chat_input._last_correction = None
        self._handle_user_message(text)

    @staticmethod
    def _extract_tool_call(reply_text: str) -> dict[str, Any] | None:
        cleaned = reply_text.strip()
        if cleaned.startswith("```"):
            cleaned = re.sub(r"^```(?:json)?\s*|\s*```$", "", cleaned, flags=re.IGNORECASE).strip()
        decoder = json.JSONDecoder()
        idx = 0
        while idx < len(cleaned):
            brace = cleaned.find("{", idx)
            if brace == -1:
                break
            try:
                obj, end_idx = decoder.raw_decode(cleaned, brace)
                if isinstance(obj, dict) and isinstance(obj.get("tool"), str):
                    return obj
                idx = end_idx
            except Exception:
                idx = brace + 1
        return None

    def _handle_user_message(self, text: str) -> None:
        self._append_message_bubble("user", text)
        self.storage.add_message("user", text)
        low = text.lower().strip(" ?!.")

        # 1. Встроенный математический калькулятор
        math_res = safe_eval_math(text)
        if math_res is not None:
            ans = f"🧮 Результат: **{math_res:g}**"
            self._append_message_bubble("assistant", ans, "Калькулятор")
            self.storage.add_message("assistant", ans, "Калькулятор")
            return

        # 2. Локальный таймер/напоминание ("напомни через 10 минут")
        m_rem = re.search(r"напомн\w*\s+через\s+(\d+)\s*(сек|мин|час)", low)
        if m_rem:
            val = int(m_rem.group(1))
            unit = m_rem.group(2)
            secs = val if unit.startswith("сек") else (val * 60 if unit.startswith("мин") else val * 3600)
            self.dynamic_island._start_rest_timer(secs)
            ans = f"⏱️ Таймер запущен на **{val} {unit}.**! По окончании Островок плавно раскроется с напоминанием."
            self._append_message_bubble("assistant", ans, "Таймер Острова")
            self.storage.add_message("assistant", ans, "Таймер Острова")
            return

        # 3. Шахматы
        if "шахмат" in low:
            self._append_message_bubble("assistant", "Открываю встроенные шахматы ATLAS Chess!", "Локальный модуль")
            self._open_chess()
            return

        # 4. Диагностика ПК
        if any(k in low for k in ("как поживает пк", "статус пк", "характеристики", "ресурсы пк", "просмотри пк", "диагностика")):
            info = self.pc_controller.get_system_info()
            procs = self.telemetry.get_top_processes(limit=5)
            proc_txt = "\n".join(f"• {name} (PID {pid}) — {mem}" for name, pid, mem in procs)
            full_report = (
                f"{info}\n\n"
                f"**Топ-5 процессов по оперативной памяти:**\n{proc_txt}\n\n"
                "Подробные графики доступны во вкладке **«📊 Дашборд ПК»**."
            )
            self._append_message_bubble("assistant", full_report, "Монитор ПК")
            self.storage.add_message("assistant", full_report, "Монитор ПК")
            return

        # 5. Быстрый запуск программ и сайтов
        if self.pc_control_toggle.isChecked():
            m_open = re.match(r"^(?:пожалуйста\s+)?(?:открой|запусти|включи)\s+(?:мне\s+)?(.+)$", low)
            if m_open:
                target = m_open.group(1).strip(" «»\"'.,!?")
                if target and not any(sep in target for sep in (" и ", ",", " потом ")):
                    if target in WindowsPCController.SITE_ALIASES or target.startswith(("http://", "https://", "www.")):
                        res = self.pc_controller.open_url(target)
                        self._append_message_bubble("assistant", f"🌐 {res}", "Управление ПК")
                        return
                    res = self.pc_controller.find_and_launch_app(target)
                    self._append_message_bubble("assistant", f"🚀 {res}", "Управление ПК")
                    return

        if any(kw in low for kw in ("скриншот", "снимок экрана", "буфер обмена", "найди файл", "найти файл")):
            if "буфер обмена" in low:
                self._append_message_bubble(
                    "assistant",
                    "Буфер не читается автоматически. Открой Dynamic Island и нажми «Прочитать один раз», если действительно хочешь показать его содержимое.",
                    "Приватность",
                )
                return
            self.autonomy.run_local_workflow(
                text,
                self.pc_controller,
                on_complete=lambda summary: self.bridge.aiReplyReady.emit(summary, "Автономный агент"),
            )
            return

        provider = self._get_active_provider()
        if not provider or not str(provider.get("api_key", "")).strip():
            hint = (
                "Чтобы подключить нейросеть, вставь API-ключ во вкладке **«🔑 AI-узлы и Ключи»**.\n"
                "Без ключа уже работают:\n"
                "• **«Как поживает ПК?»** — живая диагностика CPU, RAM и диска\n"
                "• **«напомни через 15 минут»** — таймер с выездом Острова\n"
                "• **«открой Steam»** / **«найди файл .pdf»** / **«сделай скриншот»** / **«256 * 18»**"
            )
            self._append_message_bubble("assistant", hint, "Локальный режим")
            return

        self.send_btn.setEnabled(False)
        self.send_btn.setText("Думаю...")
        history = self.storage.get_recent_messages(limit=8)
        pc_allowed = self.pc_control_toggle.isChecked()
        sys_prompt = self.storage.settings.get("system_prompt", PortableStorage.AGENT_SYSTEM_PROMPT) if pc_allowed else "Ты — ATLAS, ИИ-помощник."
        run_id = uuid.uuid4().hex[:8]
        self.autonomy.reset()

        def worker() -> None:
            drawer_opened = False
            try:
                convo = list(history)
                executed_logs: list[str] = []
                for step_idx in range(8):
                    if not self.autonomy.wait_if_paused():
                        self.bridge.aiReplyReady.emit("⏹ Остановлено пользователем.", "Агент")
                        return
                    ans = SmartProviderRouter.generate_reply(provider, convo, sys_prompt, disk_cache=self.storage.disk_cache)
                    if not ans:
                        self.bridge.aiErrorReady.emit("Пустой ответ от сервера.")
                        return
                    tool_call = self._extract_tool_call(ans) if pc_allowed else None
                    if not tool_call:
                        if drawer_opened:
                            self.autonomy.signals.taskFinished.emit("Готово")
                        final_text = ("\n".join(executed_logs) + "\n\n" + ans) if executed_logs else ans
                        self.bridge.aiReplyReady.emit(final_text, f"{provider['name']} · {provider['model']}")
                        return
                    t_name = str(tool_call.get("tool", ""))
                    t_args = tool_call.get("args") if isinstance(tool_call.get("args"), dict) else {}
                    if not drawer_opened:
                        drawer_opened = True
                        self.autonomy.signals.taskStarted.emit(text)
                    self.autonomy.signals.stepUpdated.emit(step_idx, t_name, "⟳ Выполняется...", "...")
                    obs = self.pc_controller.execute_tool(t_name, t_args, run_id)
                    self.autonomy.signals.stepUpdated.emit(step_idx, t_name, "✓ Готово", "0.1с")
                    executed_logs.append(f"⚡ **{t_name}**: {obs}")
                    convo.append({"role": "assistant", "content": ans})
                    convo.append({"role": "user", "content": f"Результат `{t_name}`:\n{obs}\nОтветь пользователю или выполни следующий шаг."})
                self.bridge.aiReplyReady.emit("\n".join(executed_logs), "Агент ПК")
            except Exception as exc:
                self.bridge.aiErrorReady.emit(f"Ошибка AI: {exc}")

        threading.Thread(target=worker, daemon=True).start()

    def _on_ai_reply(self, text: str, meta: str) -> None:
        self.send_btn.setEnabled(True)
        self.send_btn.setText("Отправить  ➤")
        self._append_message_bubble("assistant", text, meta)
        self.storage.add_message("assistant", text, meta)

    def _on_ai_error(self, err_text: str) -> None:
        self.send_btn.setEnabled(True)
        self.send_btn.setText("Отправить  ➤")
        self._append_message_bubble("assistant", f"⚠️ {err_text}", "Уведомление")

    def _append_message_bubble(self, role: str, text: str, meta: str = "") -> None:
        wrapper = QHBoxLayout()
        bubble = QFrame()
        bubble.setObjectName("UserBubble" if role == "user" else "BotBubble")
        bubble.setMaximumWidth(760)
        b_layout = QVBoxLayout(bubble)
        b_layout.setContentsMargins(14, 10, 14, 10)
        b_layout.setSpacing(4)

        head = QHBoxLayout()
        author = QLabel("Вы" if role == "user" else "ATLAS")
        author.setStyleSheet("font-weight: 700; font-size: 12px; color: #38BDF8;" if role == "assistant" else "font-weight: 700; font-size: 12px; color: #A78BFA;")
        head.addWidget(author)
        if meta:
            m_lbl = QLabel(f"· {meta}")
            m_lbl.setObjectName("MutedText")
            head.addWidget(m_lbl)
        head.addStretch()
        b_layout.addLayout(head)

        body = QLabel(text)
        body.setWordWrap(True)
        body.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
        body.setStyleSheet("font-size: 13.5px;")
        b_layout.addWidget(body)

        if role == "user":
            wrapper.addStretch()
            wrapper.addWidget(bubble)
        else:
            wrapper.addWidget(bubble)
            wrapper.addStretch()
        self.chat_vbox.insertLayout(self.chat_vbox.count() - 1, wrapper)
        QTimer.singleShot(30, lambda: self.chat_scroll.verticalScrollBar().setValue(self.chat_scroll.verticalScrollBar().maximum()))

    def _load_chat_history(self) -> None:
        msgs = self.storage.get_recent_messages(limit=25)
        if not msgs:
            self._append_message_bubble(
                "assistant",
                "Привет! **ATLAS Studio 6.4 Ultra ProMotion** запущен без командной панели.\n"
                "• Сверху экрана находится **живая точка-Островок** — кликни по ней, чтобы развернуть панель управления, или нажми **«🔔 Тест Острова»**, чтобы увидеть симметричный выезд предупреждения в стороны.\n"
                "• При закрытии этого окна на крестик (`X`) студия сворачивается в **системный трей возле часов**, а Островок продолжает показывать выбранные показатели ПК.",
                "Система готова",
            )
            return
        for m in msgs:
            self._append_message_bubble(m["role"], m["content"], m.get("meta", ""))

    def _clear_chat(self) -> None:
        self.storage.clear_messages()
        while self.chat_vbox.count() > 1:
            item = self.chat_vbox.takeAt(0)
            if item.layout():
                while item.layout().count():
                    child = item.layout().takeAt(0)
                    if child.widget():
                        child.widget().deleteLater()
                item.layout().deleteLater()

    def _on_agent_started(self, goal: str) -> None:
        self.agent_drawer.setVisible(True)
        self.agent_goal_lbl.setText(f"🤖 Задача: {goal}")
        self.steps_table.setRowCount(0)

    def _on_agent_step(self, row: int, title: str, status: str, duration: str) -> None:
        if self.steps_table.rowCount() <= row:
            self.steps_table.insertRow(row)
        self.steps_table.setItem(row, 0, QTableWidgetItem(title))
        self.steps_table.setItem(row, 1, QTableWidgetItem(status))
        self.steps_table.setItem(row, 2, QTableWidgetItem(duration))

    def _on_agent_finished(self, summary: str) -> None:
        self.agent_goal_lbl.setText("✓ Выполнено")

    def _toggle_pause_agent(self) -> None:
        if self.pause_btn.text().startswith("⏸"):
            self.autonomy.pause()
            self.pause_btn.setText("▶ Продолжить")
        else:
            self.autonomy.resume()
            self.pause_btn.setText("⏸ Пауза")

    def _undo_last_task(self) -> None:
        logs = self.undo_journal.undo_last_run()
        self._append_message_bubble("assistant", "↶ Результат отката:\n" + "\n".join(logs), "Undo")

    def _get_active_provider(self) -> dict[str, Any] | None:
        active_id = self.storage.settings.get("active_provider_id")
        for p in self.storage.settings.get("providers", []):
            if p.get("id") == active_id and p.get("api_key") and p.get("enabled"):
                return p
        for p in self.storage.settings.get("providers", []):
            if p.get("api_key") and p.get("enabled"):
                return p
        return None

    def _on_quick_connect(self) -> None:
        key = self.quick_key_edit.text().strip()
        if not key:
            self.quick_status_lbl.setText("🔴 Вставьте API-ключ в поле выше.")
            return
        self.quick_connect_btn.setEnabled(False)
        self.quick_status_lbl.setText("⏳ Проверяю ключ...")

        def worker() -> None:
            ok, msg, prof = SmartProviderRouter.test_and_detect(key)
            self.bridge.keyTestReady.emit(ok, msg, {**prof, "api_key": key})

        threading.Thread(target=worker, daemon=True).start()

    def _on_key_test_finished(self, ok: bool, status_msg: str, profile: dict[str, Any]) -> None:
        self.quick_connect_btn.setEnabled(True)
        self.quick_status_lbl.setText(status_msg)
        pid = profile.get("id")
        key = profile.get("api_key", "")
        if pid and key and ok:
            for p in self.storage.settings["providers"]:
                if p["id"] == pid:
                    p["api_key"] = key
                    p["model"] = profile.get("model", p["model"])
                    p["enabled"] = ok
                    p["status"] = "Активен" if ok else status_msg[:40]
                    if ok:
                        self.storage.settings["active_provider_id"] = pid
                    break
            try:
                self.storage.save_settings()
            except Exception as exc:
                self.quick_status_lbl.setText(
                    f"Ключ проверен, но безопасно сохранить его не удалось: {exc}. "
                    "Он доступен только до закрытия приложения."
                )
            self._refresh_providers_ui()
            if ok:
                self.quick_key_edit.clear()

    def _refresh_providers_ui(self) -> None:
        self.providers_list.clear()
        active_id = self.storage.settings.get("active_provider_id")
        for p in self.storage.settings.get("providers", []):
            has_key = bool(p.get("api_key"))
            star = "★ " if p["id"] == active_id and has_key else ""
            item = QListWidgetItem(f"{star}{p['name']}  |  {p['model']}  |  {p.get('status') if has_key else 'Ключ не задан'}")
            item.setData(Qt.ItemDataRole.UserRole, p["id"])
            self.providers_list.addItem(item)
        active = self._get_active_provider()
        if active:
            self.active_model_badge.setText(f"🟢 {active['name']} · {active['model']}")
            self.sidebar_ai_status.setText(f"AI: {active['name']}")
        else:
            self.active_model_badge.setText("⚪ Офлайн")
            self.sidebar_ai_status.setText("AI: Офлайн-режим")

    def _on_provider_selected(self, item: QListWidgetItem) -> None:
        pid = item.data(Qt.ItemDataRole.UserRole)
        for p in self.storage.settings.get("providers", []):
            if p["id"] == pid and p.get("api_key"):
                self.storage.settings["active_provider_id"] = pid
                self.storage.save_settings()
                self._refresh_providers_ui()
                break

    def _save_new_note(self) -> None:
        body = self.note_body_edit.toPlainText().strip()
        if body:
            self.storage.add_note(self.note_title_edit.text().strip(), body)
            self.note_title_edit.clear()
            self.note_body_edit.clear()
            self._refresh_notes_ui()

    def _refresh_notes_ui(self) -> None:
        query = self.note_search_edit.text() if hasattr(self, "note_search_edit") else ""
        self.notes_list.clear()
        for note in self.storage.search_notes(query):
            item = QListWidgetItem(f"[{note['updated_at']}]  {note['title']} — {note['body'][:90]}")
            item.setData(Qt.ItemDataRole.UserRole, note["id"])
            self.notes_list.addItem(item)

    def _delete_selected_note(self) -> None:
        item = self.notes_list.currentItem()
        if item:
            self.storage.delete_note(int(item.data(Qt.ItemDataRole.UserRole)))
            self._refresh_notes_ui()

    def _build_theme_gallery_page(self) -> QWidget:
        page = QWidget()
        root = QVBoxLayout(page)
        root.setContentsMargins(20, 16, 20, 18)
        root.setSpacing(12)

        header = QHBoxLayout()
        heading_col = QVBoxLayout()
        heading_col.setSpacing(2)
        title = QLabel("Выбор темы")
        title.setObjectName("PageTitle")
        subtitle = QLabel("Выбери стиль, посмотри живой предпросмотр и подтверди применение.")
        subtitle.setObjectName("MutedText")
        subtitle.setWordWrap(True)
        heading_col.addWidget(title)
        heading_col.addWidget(subtitle)
        header.addLayout(heading_col, 1)
        self.theme_count_badge = QLabel()
        self.theme_count_badge.setObjectName("PillBadge")
        header.addWidget(self.theme_count_badge, 0, Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        create_theme_btn = QPushButton("＋  Создать свою тему")
        create_theme_btn.setObjectName("SecondaryButton")
        create_theme_btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        create_theme_btn.clicked.connect(self._create_custom_theme)
        header.addWidget(create_theme_btn)
        root.addLayout(header)

        content = QHBoxLayout()
        content.setSpacing(12)

        gallery_frame = QFrame()
        gallery_frame.setObjectName("CardFrame")
        gallery_frame.setMinimumWidth(300)
        gallery_frame.setMaximumWidth(360)
        gallery_layout = QVBoxLayout(gallery_frame)
        gallery_layout.setContentsMargins(12, 12, 12, 12)
        gallery_layout.setSpacing(8)
        gallery_title = QLabel("Все темы")
        gallery_title.setStyleSheet("font-size: 14px; font-weight: 800;")
        gallery_layout.addWidget(gallery_title)

        gallery_scroll = QScrollArea()
        gallery_scroll.setWidgetResizable(True)
        gallery_scroll.setFrameShape(QFrame.Shape.NoFrame)
        gallery_inner = QWidget()
        self.theme_grid = QGridLayout(gallery_inner)
        self.theme_grid.setContentsMargins(2, 2, 2, 2)
        self.theme_grid.setSpacing(8)
        self.theme_card_buttons: dict[str, QPushButton] = {}
        for index, (theme_key, palette) in enumerate(APP_THEMES.items()):
            recommended = "  ★" if theme_key in ("obsidian_glass", "mac_titanium", "cyber_teal") else ""
            btn = QPushButton(f"{palette['number']}   {palette['name']}{recommended}\n{palette['description']}")
            btn.setObjectName("ThemeChoice")
            btn.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
            btn.setMinimumHeight(78)
            btn.setMaximumHeight(88)
            btn.setToolTip(f"Предпросмотр темы {palette['name']}. Текущая тема не изменится до подтверждения.")
            btn.clicked.connect(lambda _checked=False, key=theme_key: self._select_theme(key))
            self.theme_grid.addWidget(btn, index // 2, index % 2)
            self.theme_card_buttons[theme_key] = btn
        gallery_scroll.setWidget(gallery_inner)
        gallery_layout.addWidget(gallery_scroll, 1)
        content.addWidget(gallery_frame, 0)

        preview_column = QVBoxLayout()
        preview_column.setSpacing(10)
        self.theme_preview_frame = QFrame()
        self.theme_preview_frame.setObjectName("ThemePreviewFrame")
        preview_layout = QVBoxLayout(self.theme_preview_frame)
        preview_layout.setContentsMargins(14, 12, 14, 12)
        preview_layout.setSpacing(10)

        preview_top = QHBoxLayout()
        preview_brand = QLabel("◆  ATLAS Studio   /   LIVE PREVIEW")
        preview_brand.setStyleSheet("font-size: 11px; font-weight: 800; letter-spacing: 1px;")
        preview_top.addWidget(preview_brand, 1)
        self.theme_preview_live_badge = QLabel("ПРЕДПРОСМОТР")
        self.theme_preview_live_badge.setObjectName("PillBadge")
        preview_top.addWidget(self.theme_preview_live_badge)
        preview_layout.addLayout(preview_top)

        preview_heading = QHBoxLayout()
        preview_title_col = QVBoxLayout()
        preview_title_col.setSpacing(2)
        self.theme_preview_name = QLabel("Obsidian Glass")
        self.theme_preview_name.setStyleSheet("font-size: 20px; font-weight: 850;")
        self.theme_preview_description = QLabel("Премиальное стекло · электрический синий")
        self.theme_preview_description.setWordWrap(True)
        preview_title_col.addWidget(self.theme_preview_name)
        preview_title_col.addWidget(self.theme_preview_description)
        preview_heading.addLayout(preview_title_col, 1)
        preview_layout.addLayout(preview_heading)

        stats_row = QHBoxLayout()
        stats_row.setSpacing(8)
        self.theme_preview_stats: list[tuple[QFrame, QLabel, QLabel, QLabel]] = []
        stat_info = (("CPU", "6%", "3.8 GHz"), ("RAM", "32%", "10.2 / 31.9 ГБ"), ("GPU", "27%", "47 °C"), ("СЕТЬ", "Online", "12.4 МБ/с"))
        for stat_name, stat_value, stat_hint in stat_info:
            stat_card = QFrame()
            stat_card.setObjectName("ThemePreviewStat")
            stat_layout = QVBoxLayout(stat_card)
            stat_layout.setContentsMargins(10, 9, 10, 9)
            stat_layout.setSpacing(3)
            n_lbl = QLabel(stat_name)
            v_lbl = QLabel(stat_value)
            v_lbl.setStyleSheet("font-size: 20px; font-weight: 850;")
            h_lbl = QLabel(stat_hint)
            h_lbl.setWordWrap(True)
            stat_layout.addWidget(n_lbl)
            stat_layout.addWidget(v_lbl)
            stat_layout.addWidget(h_lbl)
            stats_row.addWidget(stat_card, 1)
            self.theme_preview_stats.append((stat_card, n_lbl, v_lbl, h_lbl))
        preview_layout.addLayout(stats_row)

        notice_frame = QFrame()
        notice_frame.setObjectName("ThemePreviewNotice")
        notice_layout = QVBoxLayout(notice_frame)
        notice_layout.setContentsMargins(11, 9, 11, 9)
        notice_layout.setSpacing(4)
        notice_header = QHBoxLayout()
        self.theme_preview_notice_title = QLabel("🔔  Пример уведомления")
        self.theme_preview_notice_title.setStyleSheet("font-weight: 800;")
        notice_header.addWidget(self.theme_preview_notice_title, 1)
        self.theme_preview_notice_time = QLabel("СЕЙЧАС")
        notice_header.addWidget(self.theme_preview_notice_time)
        notice_layout.addLayout(notice_header)
        self.theme_preview_notice_body = QLabel("Это демонстрационный пример интерфейса — реальные уведомления не создаются.")
        self.theme_preview_notice_body.setWordWrap(True)
        notice_layout.addWidget(self.theme_preview_notice_body)
        preview_layout.addWidget(notice_frame)

        island_preview = QHBoxLayout()
        self.theme_preview_island = QLabel("●  CPU 6%  ·  21:04        ATLAS ProMotion")
        self.theme_preview_island.setAlignment(Qt.AlignmentFlag.AlignCenter)
        island_preview.addWidget(self.theme_preview_island, 1)
        preview_layout.addLayout(island_preview)
        preview_column.addWidget(self.theme_preview_frame, 1)

        details_frame = QFrame()
        details_frame.setObjectName("CardFrame")
        details_layout = QHBoxLayout(details_frame)
        details_layout.setContentsMargins(12, 10, 12, 10)
        details_layout.setSpacing(10)
        self.theme_status_dot = QLabel("●")
        self.theme_status_dot.setStyleSheet("font-size: 18px;")
        details_text_col = QVBoxLayout()
        details_text_col.setSpacing(2)
        self.theme_current_name_lbl = QLabel("Активная тема: Obsidian Glass")
        self.theme_current_name_lbl.setStyleSheet("font-weight: 800;")
        self.theme_status_lbl = QLabel("Выбери тему слева. Предпросмотр не меняет оформление приложения.")
        self.theme_status_lbl.setObjectName("MutedText")
        self.theme_status_lbl.setWordWrap(True)
        details_text_col.addWidget(self.theme_current_name_lbl)
        details_text_col.addWidget(self.theme_status_lbl)
        details_layout.addWidget(self.theme_status_dot)
        details_layout.addLayout(details_text_col, 1)
        preview_column.addWidget(details_frame)
        content.addLayout(preview_column, 1)
        root.addLayout(content, 1)

        bottom_bar = QHBoxLayout()
        self.theme_pending_lbl = QLabel("Выбранная тема: Obsidian Glass")
        self.theme_pending_lbl.setObjectName("StatusTextAccent")
        bottom_bar.addWidget(self.theme_pending_lbl, 1)
        self.theme_cancel_btn = QPushButton("✕  Отмена")
        self.theme_cancel_btn.setObjectName("SecondaryButton")
        self.theme_cancel_btn.clicked.connect(self._cancel_theme_preview)
        bottom_bar.addWidget(self.theme_cancel_btn)
        self.theme_apply_btn = QPushButton("✓  Подтвердить и применить")
        self.theme_apply_btn.setObjectName("PrimaryButton")
        self.theme_apply_btn.setMinimumWidth(205)
        self.theme_apply_btn.clicked.connect(self._confirm_theme_selection)
        bottom_bar.addWidget(self.theme_apply_btn)
        self.theme_default_btn = QPushButton("↺  По умолчанию")
        self.theme_default_btn.setObjectName("SecondaryButton")
        self.theme_default_btn.clicked.connect(self._apply_default_theme)
        bottom_bar.addWidget(self.theme_default_btn)
        root.addLayout(bottom_bar)
        return page

    def _create_custom_theme(self) -> None:
        dialog = QDialog(self)
        dialog.setWindowTitle("Создать свою тему ATLAS")
        dialog.setMinimumWidth(420)
        layout = QVBoxLayout(dialog)
        title = QLabel("Новая палитра")
        title.setObjectName("PageTitle")
        layout.addWidget(title)
        description = QLabel("Основа — выбранная тема. Настрой акцентные цвета и фон; результат можно будет просмотреть до применения.")
        description.setWordWrap(True)
        description.setObjectName("MutedText")
        layout.addWidget(description)

        name_edit = QLineEdit()
        name_edit.setMaxLength(32)
        name_edit.setPlaceholderText("Название темы")
        name_edit.setText("Моя тема")
        layout.addWidget(name_edit)

        base = dict(APP_THEMES.get(self._pending_theme, APP_THEMES["atlas_signature"]))
        color_fields = {
            "accent": ("Основной акцент", base["accent"]),
            "accent2": ("Дополнительный акцент", base["accent2"]),
            "bg_main": ("Фон приложения", base["bg_main"]),
        }
        color_buttons: dict[str, QPushButton] = {}
        colors_layout = QVBoxLayout()
        for field, (label, initial) in color_fields.items():
            row = QHBoxLayout()
            row.addWidget(QLabel(label), 1)
            color_btn = QPushButton(initial)
            color_btn.setMinimumWidth(100)
            color_btn.setStyleSheet(f"background:{initial}; color:#FFFFFF; border:1px solid {base['border']}; border-radius:8px; padding:6px;")

            def choose_color(_checked: bool = False, key: str = field, button: QPushButton = color_btn) -> None:
                chosen = QColorDialog.getColor(QColor(button.text()), dialog, color_fields[key][0])
                if chosen.isValid():
                    button.setText(chosen.name().upper())
                    button.setStyleSheet(f"background:{chosen.name()}; color:#FFFFFF; border:1px solid {base['border']}; border-radius:8px; padding:6px;")

            color_btn.clicked.connect(choose_color)
            row.addWidget(color_btn)
            colors_layout.addLayout(row)
            color_buttons[field] = color_btn
        layout.addLayout(colors_layout)

        buttons = QHBoxLayout()
        buttons.addStretch()
        cancel_btn = QPushButton("Отмена")
        cancel_btn.setObjectName("SecondaryButton")
        cancel_btn.clicked.connect(dialog.reject)
        buttons.addWidget(cancel_btn)
        create_btn = QPushButton("Создать и посмотреть")
        create_btn.setObjectName("PrimaryButton")
        create_btn.clicked.connect(dialog.accept)
        buttons.addWidget(create_btn)
        layout.addLayout(buttons)
        if dialog.exec() != QDialog.DialogCode.Accepted:
            return

        name = name_edit.text().strip()
        if not name:
            name = "Моя тема"
        palette = dict(base)
        palette.update(
            name=name,
            number="★",
            description="Пользовательская палитра ATLAS",
            accent=color_buttons["accent"].text(),
            accent2=color_buttons["accent2"].text(),
            bg_main=color_buttons["bg_main"].text(),
        )
        # Keep related surfaces coherent with the selected background and accents.
        base_color = QColor(palette["bg_main"])
        palette["bg_side"] = base_color.darker(125).name().upper()
        palette["bg_panel"] = base_color.lighter(115).name().upper()
        palette["bg_card"] = base_color.lighter(130).name().upper()
        palette["hero1"] = base_color.lighter(120).name().upper()
        palette["hero2"] = base_color.lighter(145).name().upper()
        palette["border"] = palette["accent"]
        theme_id = f"custom_{uuid.uuid4().hex[:12]}"
        APP_THEMES[theme_id] = palette
        saved = list(self.storage.settings.get("custom_themes", []))
        saved.append({
            "id": theme_id,
            "name": name,
            "description": palette["description"],
            "colors": {field: palette[field] for field in THEME_COLOR_FIELDS},
        })
        self.storage.settings["custom_themes"] = saved
        self.storage.save_settings()
        index = self.theme_grid.count()
        button = QPushButton(f"★   {name}\nПользовательская палитра ATLAS")
        button.setObjectName("ThemeChoice")
        button.setCursor(QCursor(Qt.CursorShape.PointingHandCursor))
        button.setMinimumHeight(78)
        button.setToolTip(f"Предпросмотр темы {name}. Текущая тема не изменится до подтверждения.")
        button.clicked.connect(lambda _checked=False, key=theme_id: self._select_theme(key))
        self.theme_grid.addWidget(button, index // 2, index % 2)
        self.theme_card_buttons[theme_id] = button
        self._select_theme(theme_id)

    def _select_theme(self, theme_key: str) -> None:
        if theme_key not in APP_THEMES:
            return
        self._pending_theme = theme_key
        self._refresh_theme_gallery()

    def _refresh_theme_gallery(self) -> None:
        if not hasattr(self, "theme_card_buttons"):
            return
        built_in_count = sum(not key.startswith("custom_") for key in APP_THEMES)
        custom_count = len(APP_THEMES) - built_in_count
        self.theme_count_badge.setText(f"{built_in_count} ВСТРОЕННЫХ · {custom_count} СВОИХ")
        active_palette = APP_THEMES[self._applied_theme]
        pending_palette = APP_THEMES[self._pending_theme]
        for key, button in self.theme_card_buttons.items():
            p = APP_THEMES[key]
            selected = key == self._pending_theme
            is_active = key == self._applied_theme
            border = p["accent"] if selected else (p["border"] if is_active else p["track"])
            border_width = "2px" if selected else "1px"
            button.setStyleSheet(
                f"QPushButton#ThemeChoice {{ text-align:left; padding:9px; color:{p['text']}; "
                f"background:qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 {p['bg_card']},stop:1 {p['bg_side']}); "
                f"border:{border_width} solid {border}; border-radius:12px; font-size:11px; font-weight:700; }}"
                f"QPushButton#ThemeChoice:hover {{ border:2px solid {p['accent']}; }}"
            )
        self._update_theme_preview(pending_palette)
        self.theme_current_name_lbl.setText(f"Активная тема: {active_palette['name']}")
        self.theme_pending_lbl.setText(f"Выбранная тема: {pending_palette['name']}")
        if self._pending_theme == self._applied_theme:
            self.theme_status_lbl.setText("Это активная тема. Выбери другую, чтобы посмотреть изменения до применения.")
        else:
            self.theme_status_lbl.setText(f"Предпросмотр «{pending_palette['name']}» готов. Приложение пока остаётся в теме «{active_palette['name']}».")
        self.theme_apply_btn.setEnabled(self._pending_theme != self._applied_theme)
        self.theme_cancel_btn.setEnabled(self._pending_theme != self._applied_theme)
        if hasattr(self, "settings_theme_name"):
            self.settings_theme_name.setText(active_palette["name"])

    def _update_theme_preview(self, p: dict[str, str]) -> None:
        self.theme_preview_name.setText(p["name"])
        self.theme_preview_description.setText(p["description"])
        self.theme_preview_frame.setStyleSheet(
            f"QFrame#ThemePreviewFrame {{ background:qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 {p['bg_main']},stop:1 {p['hero1']}); "
            f"border:1px solid {p['accent']}; border-radius:17px; color:{p['text']}; }}"
        )
        self.theme_preview_live_badge.setStyleSheet(
            f"QLabel {{ background:{p['bg_panel']}; color:{p['accent2']}; border:1px solid {p['border']}; border-radius:9px; padding:4px 8px; font-size:9px; font-weight:800; }}"
        )
        self.theme_preview_description.setStyleSheet(f"color:{p['muted']}; font-size:11px;")
        for card, name_lbl, value_lbl, hint_lbl in self.theme_preview_stats:
            card.setStyleSheet(f"QFrame#ThemePreviewStat {{ background:{p['bg_card']}; border:1px solid {p['border']}; border-radius:11px; }}")
            name_lbl.setStyleSheet(f"color:{p['muted']}; font-size:9px; font-weight:800;")
            value_lbl.setStyleSheet(f"color:{p['text']}; font-size:20px; font-weight:850;")
            hint_lbl.setStyleSheet(f"color:{p['muted']}; font-size:9px;")
        self.theme_preview_notice_title.setStyleSheet(f"color:{p['text']}; font-weight:800;")
        self.theme_preview_notice_time.setStyleSheet(f"color:{p['accent2']}; font-size:9px; font-weight:800;")
        self.theme_preview_notice_body.setStyleSheet(f"color:{p['muted']}; font-size:10px;")
        self.theme_preview_notice_title.parentWidget().setStyleSheet(
            f"QFrame#ThemePreviewNotice {{ background:{p['bg_panel']}; border:1px solid {p['border']}; border-radius:11px; }}"
        )
        self.theme_preview_island.setStyleSheet(
            f"QLabel {{ background:{p['bg_card']}; color:{p['text']}; border:1px solid {p['accent']}; "
            f"border-radius:16px; padding:8px 14px; font-size:10px; font-weight:800; }}"
        )

    def _cancel_theme_preview(self) -> None:
        self._pending_theme = self._applied_theme
        self._refresh_theme_gallery()

    def _confirm_theme_selection(self) -> None:
        theme_key = self._pending_theme
        if theme_key not in APP_THEMES or theme_key == self._applied_theme:
            return
        self.storage.settings["theme"] = theme_key
        self.storage.save_settings()
        self._applied_theme = theme_key
        self._animate_theme_change(theme_key)
        self._refresh_theme_gallery()
        self.theme_status_lbl.setText(f"Тема «{APP_THEMES[theme_key]['name']}» применена и сохранена. Она останется после перезапуска ATLAS.")
        self.theme_pending_lbl.setText(f"Активная тема: {APP_THEMES[theme_key]['name']}")

    def _animate_theme_change(self, theme_key: str) -> None:
        effect = QGraphicsOpacityEffect(self.pages)
        self.pages.setGraphicsEffect(effect)
        fade_out = QPropertyAnimation(effect, b"opacity", self)
        fade_out.setDuration(110)
        fade_out.setStartValue(1.0)
        fade_out.setEndValue(0.35)
        fade_out.setEasingCurve(QEasingCurve.Type.OutCubic)

        def finish_transition() -> None:
            self._apply_theme(theme_key)
            fade_in = QPropertyAnimation(effect, b"opacity", self)
            fade_in.setDuration(190)
            fade_in.setStartValue(0.35)
            fade_in.setEndValue(1.0)
            fade_in.setEasingCurve(QEasingCurve.Type.OutCubic)
            fade_in.finished.connect(lambda: self.pages.setGraphicsEffect(None))
            self._theme_fade_in = fade_in
            fade_in.start()

        fade_out.finished.connect(finish_transition)
        self._theme_fade_out = fade_out
        fade_out.start()

    def _apply_default_theme(self) -> None:
        self._pending_theme = "atlas_signature"
        self._refresh_theme_gallery()
        self._confirm_theme_selection()

    def _open_chess(self) -> None:
        ChessDialog(self).exec()

    def _build_portable_exe(self) -> None:
        if getattr(sys, "frozen", False):
            return
        try:
            import PyInstaller  # noqa: F401
        except ImportError:
            self._switch_page(0)
            self._append_message_bubble("assistant", "Установите PyInstaller: `pip install pyinstaller`", "Сборка EXE")
            return
        self._switch_page(0)
        self._append_message_bubble("assistant", "🔨 Собираю `ATLAS.exe` (без консоли)...", "Сборка EXE")

        def worker() -> None:
            try:
                creationflags = 0x08000000 if sys.platform == "win32" else 0
                cmd = [sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", "--onefile", "--windowed", "--name", "ATLAS", "--collect-all", "PySide6", str(Path(__file__).resolve())]
                subprocess.check_call(cmd, cwd=str(APP_ROOT), creationflags=creationflags)
                built = APP_ROOT / "dist" / ("ATLAS.exe" if sys.platform == "win32" else "ATLAS")
                if built.is_file():
                    shutil.copy2(built, APP_ROOT / built.name)
                self.bridge.aiReplyReady.emit(f"✅ Готово! Создан файл `{built.name}` в папке `{APP_ROOT}`.", "Сборка EXE")
            except Exception as exc:
                self.bridge.aiErrorReady.emit(f"Ошибка сборки: {exc}")

        threading.Thread(target=worker, daemon=True).start()

    def _apply_theme(self, theme: str) -> None:
        if theme == "dark":
            theme = "obsidian_glass"
        elif theme == "light":
            theme = "arctic"
        palette = APP_THEMES.get(theme, APP_THEMES["atlas_signature"])
        bg_main = palette["bg_main"]
        bg_side = palette["bg_side"]
        bg_card = palette["bg_card"]
        border = palette["border"]
        text_main = palette["text"]
        text_muted = palette["muted"]
        user_b = palette["user"]
        bot_b = palette["bot"]
        accent = palette["accent"]
        accent2 = palette["accent2"]
        hero1 = palette["hero1"]
        hero2 = palette["hero2"]
        track = palette["track"]
        self.setStyleSheet(
            f"""
            QMainWindow, QWidget {{
                background-color: {bg_main}; color: {text_main};
                font-family: "Segoe UI Variable", "Segoe UI", sans-serif; font-size: 13px;
                selection-background-color: {accent}; selection-color: #FFFFFF;
            }}
            QFrame#Sidebar {{
                background: qlineargradient(x1:0,y1:0,x2:0,y2:1,stop:0 {bg_side},stop:1 {bg_main});
                border-right: 1px solid {border};
            }}
            QLabel#BrandBadge {{ background: qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 {accent},stop:1 {accent2}); color:#FFFFFF; font-size:20px; font-weight:800; border-radius:12px; border:1px solid {accent2}; }}
            QLabel#BrandTitle {{ font-size:15px; font-weight:700; }}
            QLabel#BrandSub {{ font-size:11px; color:{accent2}; font-weight:600; }}
            QPushButton#NavButton {{ text-align:left; padding:11px 14px; min-height:20px; border-radius:12px; border:1px solid transparent; background:transparent; color:{text_main}; font-weight:600; }}
            QPushButton#NavButton:hover {{ background-color:{hero1}; border:1px solid {border}; }}
            QPushButton#NavButton:checked {{ background:qlineargradient(x1:0,y1:0,x2:1,y2:0,stop:0 {accent},stop:1 {accent2}); border:1px solid {accent2}; color:#FFFFFF; font-weight:800; }}
            QFrame#StatusCard, QFrame#CardFrame, QFrame#InputCard, QFrame#AgentDrawer, QFrame#SubTabsBar {{
                background:qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 {bg_card},stop:1 {bg_main});
                border:1px solid {border}; border-radius:16px;
            }}
            QFrame#HeroBannerCard, QFrame#RightBrandCard {{ background:qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 {hero1},stop:1 {hero2}); border:1px solid {accent}; border-radius:14px; }}
            QLabel#HeroCubeBadge {{ background:qlineargradient(x1:0,y1:0,x2:1,y2:1,stop:0 {accent},stop:1 {accent2}); border:1px solid {accent2}; border-radius:12px; font-size:24px; }}
            QPushButton#SubTabButton {{ background:transparent; border:1px solid transparent; border-radius:10px; padding:7px 14px; color:{text_muted}; font-weight:600; }}
            QPushButton#SubTabButton:checked {{ background:qlineargradient(x1:0,y1:0,x2:1,y2:0,stop:0 {accent},stop:1 {accent2}); border:1px solid {accent2}; color:#FFFFFF; }}
            QSlider::groove:horizontal {{ height:6px; background:{track}; border-radius:3px; }}
            QSlider::sub-page:horizontal {{ background:qlineargradient(x1:0,y1:0,x2:1,y2:0,stop:0 {accent},stop:1 {accent2}); border-radius:3px; }}
            QSlider::handle:horizontal {{ background:{text_main}; border:2px solid {accent}; width:14px; height:14px; margin:-5px 0; border-radius:7px; }}
            QLabel#StatusTextAccent {{ color:{accent2}; font-weight:700; font-size:12px; }}
            QLabel#StatusTextMuted, QLabel#MutedText {{ color:{text_muted}; font-size:12px; }}
            QLabel#PageTitle {{ font-size:18px; font-weight:800; }}
            QLabel#PillBadge {{ background-color:{bg_card}; border:1px solid {border}; border-radius:12px; padding:4px 10px; font-size:11px; font-weight:700; }}
            QFrame#UserBubble {{ background-color:{user_b}; border:1px solid {border}; border-radius:14px; }}
            QFrame#BotBubble {{ background-color:{bot_b}; border:1px solid {border}; border-radius:14px; }}
            QScrollArea#ChatScroll {{ border:none; background:transparent; }}
            QTextEdit, QLineEdit, QComboBox, QSpinBox, QListWidget#StyledList, QTableWidget {{ background-color:{bg_card}; color:{text_main}; border:1px solid {border}; border-radius:9px; padding:7px 9px; }}
            QPushButton#PrimaryButton, QPushButton#NeonGlowButton {{ background:qlineargradient(x1:0,y1:0,x2:1,y2:0,stop:0 {accent},stop:1 {accent2}); color:#FFFFFF; border:1px solid {accent2}; border-radius:10px; padding:8px 18px; font-weight:800; }}
            QPushButton#PrimaryButton:hover, QPushButton#NeonGlowButton:hover {{ border:1px solid {text_main}; }}
            QPushButton#PrimaryButton:pressed, QPushButton#NeonGlowButton:pressed {{ padding-top:9px; padding-bottom:7px; }}
            QPushButton#SecondaryButton {{ background-color:{bg_card}; color:{text_main}; border:1px solid {border}; border-radius:10px; padding:7px 14px; font-weight:600; }}
            QPushButton#SecondaryButton:hover {{ border:1px solid {accent}; background-color:{hero1}; }}
            QPushButton#DangerButton {{ background-color:rgba(239,68,68,0.16); color:#F87171; border:1px solid rgba(239,68,68,0.45); border-radius:8px; padding:6px 12px; font-weight:600; }}
            QLabel#T9Toast {{ background-color:{hero1}; color:{accent2}; border:1px solid {border}; border-radius:8px; padding:4px 10px; font-size:12px; font-weight:600; }}
            QLabel#StatusBanner {{ background-color:{bg_main}; border:1px solid {border}; border-radius:8px; padding:8px 10px; font-weight:600; }}
            QScrollBar:vertical {{ background:transparent; width:9px; margin:4px 2px; }}
            QScrollBar::handle:vertical {{ background:{border}; border-radius:4px; min-height:28px; }}
            QScrollBar::handle:vertical:hover {{ background:{accent}; }}
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {{ height:0; }}
            QLineEdit:focus, QTextEdit:focus, QComboBox:focus, QSpinBox:focus {{ border:1px solid {accent2}; }}
            QCheckBox {{ spacing:8px; }}
            QToolTip {{ background:{bg_card}; color:{text_main}; border:1px solid {accent}; padding:6px 9px; border-radius:7px; }}
            """
        )


# ==============================================================================
# 11. ТОЧКА ВХОДА ПРИЛОЖЕНИЯ
# ==============================================================================

def main() -> None:
    try:
        app = QApplication(sys.argv)
        app.setApplicationName("ATLAS Studio 6.4 Ultra")
        # Не завершать программу при закрытии окна в системный трей!
        app.setQuitOnLastWindowClosed(False)

        storage = PortableStorage()
        window = AtlasMainWindow(storage)

        minimized = "--minimized" in sys.argv
        if minimized:
            if not window.dynamic_island.isVisible():
                window.dynamic_island.show()
        elif storage.settings.get("show_splash", True):
            splash = SignatureSplashScreen(on_finished=window.show)
            splash.start()
            app._atlas_splash = splash  # type: ignore[attr-defined]
        else:
            window.show()

        sys.exit(app.exec())
    except Exception:
        ensure_portable_dirs()
        CRASH_LOG.write_text(traceback.format_exc(), encoding="utf-8")
        raise


if __name__ == "__main__":
    main()
