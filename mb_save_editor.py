#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Mount & Blade / Warband / With Fire & Sword save editor (experimental, lossless writer).

- Loads module TXT dictionaries (troops, factions, parties, item_kinds1, skills, quests, variables...)
- Parses the Warband WRDR save format described by the public M&B modding wiki.
- Shows decoded structured lists and a raw field editor.
- Saves back to .sav by rebuilding the same binary structure.

Tested on the included WFaS-style save header: WRDR, game_version 1143, module_version 1143.
Make a backup before writing. This editor is intentionally conservative: it edits existing values,
not structural list lengths.
"""
from __future__ import annotations

import os
import re
import sys
import json
import math
import struct
import shutil
import traceback
import csv
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple, Iterable

APP_TITLE = "Mount & Blade Save Editor - eksperymentalny"
SUPPORTED_MAGIC = 0x52445257  # 'WRDR' in little-endian bytes: 57 52 44 52
TF_HERO = 0x00000010

# ----------------------------- tree model -----------------------------

@dataclass
class Node:
    name: str
    kind: str = "group"
    value: Any = None
    offset: int = -1
    size: int = 0
    children: List["Node"] = field(default_factory=list)
    meta: Dict[str, Any] = field(default_factory=dict)

    def add(self, child: "Node") -> "Node":
        self.children.append(child)
        return child

    @property
    def path(self) -> str:
        p = self.meta.get("path")
        return p if p else self.name

    def set_paths(self, base: str = "") -> None:
        p = f"{base}.{self.name}" if base else self.name
        self.meta["path"] = p
        for c in self.children:
            c.set_paths(p)

    def leaves(self) -> Iterable["Node"]:
        if not self.children:
            yield self
        else:
            for c in self.children:
                yield from c.leaves()

    def find_child(self, name: str) -> Optional["Node"]:
        for c in self.children:
            if c.name == name:
                return c
        return None

    def child_value(self, name: str, default: Any = None) -> Any:
        n = self.find_child(name)
        return n.value if n is not None else default


# ----------------------------- binary reader/writer -----------------------------

class SaveReadError(Exception):
    pass

class Reader:
    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0

    def tell(self) -> int:
        return self.pos

    def _need(self, n: int):
        if self.pos + n > len(self.data):
            raise SaveReadError(f"Unexpected EOF at 0x{self.pos:X}, wanted {n} bytes")

    def raw(self, n: int) -> bytes:
        self._need(n)
        b = self.data[self.pos:self.pos+n]
        self.pos += n
        return b

    def i32(self) -> Tuple[int, int, int]:
        off = self.pos; self._need(4)
        v = struct.unpack_from('<i', self.data, self.pos)[0]
        self.pos += 4
        return v, off, 4

    def u32(self) -> Tuple[int, int, int]:
        off = self.pos; self._need(4)
        v = struct.unpack_from('<I', self.data, self.pos)[0]
        self.pos += 4
        return v, off, 4

    def i64(self) -> Tuple[int, int, int]:
        off = self.pos; self._need(8)
        v = struct.unpack_from('<q', self.data, self.pos)[0]
        self.pos += 8
        return v, off, 8

    def u64(self) -> Tuple[int, int, int]:
        off = self.pos; self._need(8)
        v = struct.unpack_from('<Q', self.data, self.pos)[0]
        self.pos += 8
        return v, off, 8

    def f32(self) -> Tuple[float, int, int]:
        off = self.pos; self._need(4)
        v = struct.unpack_from('<f', self.data, self.pos)[0]
        self.pos += 4
        return v, off, 4

    def string(self) -> Tuple[str, int, int, bytes]:
        start = self.pos
        ln, _, _ = self.i32()
        if ln < 0 or ln > len(self.data) - self.pos:
            raise SaveReadError(f"Bad string length {ln} at 0x{start:X}")
        b = self.raw(ln)
        try:
            s = b.decode('utf-8')
        except UnicodeDecodeError:
            try:
                s = b.decode('cp1250')
            except UnicodeDecodeError:
                s = b.decode('latin1', errors='replace')
        return s, start, 4 + ln, b

class Writer:
    def __init__(self):
        self.parts: List[bytes] = []

    def write_node(self, n: Node):
        if n.children:
            for c in n.children:
                self.write_node(c)
            return
        k = n.kind
        v = n.value
        if k == 'i32': self.parts.append(struct.pack('<i', int(v)))
        elif k == 'u32': self.parts.append(struct.pack('<I', int(v) & 0xFFFFFFFF))
        elif k == 'bool': self.parts.append(struct.pack('<i', 1 if bool(v) else 0))
        elif k == 'bool1': self.parts.append(struct.pack('<B', 1 if bool(v) else 0))
        elif k == 'i64': self.parts.append(struct.pack('<q', int(v)))
        elif k == 'u64': self.parts.append(struct.pack('<Q', int(v) & 0xFFFFFFFFFFFFFFFF))
        elif k == 'f32': self.parts.append(struct.pack('<f', float(v)))
        elif k == 'string':
            enc = str(v).encode('utf-8')
            self.parts.append(struct.pack('<i', len(enc)))
            self.parts.append(enc)
        elif k == 'raw': self.parts.append(bytes(v))
        elif k == 'skill4': return
        elif k == 'group': return
        else: raise ValueError(f"Cannot write kind {k} at {n.path}")

    def data(self) -> bytes:
        return b''.join(self.parts)

# ----------------------------- module dictionaries -----------------------------

class ModuleDB:
    def __init__(self):
        self.root = ''
        self.requested_root = ''
        self.troops: List[Dict[str, Any]] = []
        self.factions: List[Dict[str, Any]] = []
        self.faction_relations: List[List[float]] = []
        self.parties: List[Dict[str, Any]] = []
        self.items: List[Dict[str, Any]] = []
        self.skills: List[Dict[str, Any]] = []
        self.quests: List[Dict[str, Any]] = []
        self.variables: List[str] = []
        self.scenes: List[Dict[str, Any]] = []
        self.party_templates: List[Dict[str, Any]] = []
        self.map_icons: List[Dict[str, Any]] = []
        self.translations: Dict[str, str] = {}
        self.translation_sources: List[str] = []
        self.selected_language: str = ''
        self.language_scores: Dict[str, int] = {}

    def load(self, root: str, save_probe: Optional[bytes] = None):
        self.requested_root = root
        root = self._resolve_module_root(root)
        self.root = root
        self.translations = {}
        self.translation_sources = []
        self.selected_language = ''
        self.language_scores = {}
        self.troops = self._load_troops(os.path.join(root, 'troops.txt'))
        self.factions, self.faction_relations = self._load_factions(os.path.join(root, 'factions.txt'))
        self.parties = self._load_parties(os.path.join(root, 'parties.txt'))
        self.items = self._load_items(os.path.join(root, 'item_kinds1.txt'))
        self.skills = self._load_simple_named(os.path.join(root, 'skills.txt'), 'skl_')
        self.quests = self._load_simple_named(os.path.join(root, 'quests.txt'), 'qst_')
        self.variables = self._load_lines(os.path.join(root, 'variables.txt'))
        self.scenes = self._load_simple_named(os.path.join(root, 'scenes.txt'), 'scn_')
        self.party_templates = self._load_simple_named(os.path.join(root, 'party_templates.txt'), 'pt_')
        self.map_icons = self._load_simple_named(os.path.join(root, 'map_icons.txt'), '')
        self._load_translations(root, save_probe=save_probe)
        if self.requested_root != root:
            self._load_translations(self.requested_root, save_probe=save_probe)
        self._apply_translations()

    def _module_score(self, path: str) -> int:
        names = ('module.ini', 'troops.txt', 'factions.txt', 'parties.txt', 'item_kinds1.txt', 'skills.txt', 'quests.txt', 'variables.txt')
        return sum(1 for name in names if os.path.exists(os.path.join(path, name)))

    def _resolve_module_root(self, root: str) -> str:
        # Users often pick the game install directory instead of the concrete module directory.
        # Try to find the folder that actually contains module TXT files, e.g. Modules/Ogniem i Mieczem.
        root = os.path.abspath(root)
        if self._module_score(root) >= 4:
            return root
        candidates: List[str] = []
        modules_dir = os.path.join(root, 'Modules')
        search_roots = [modules_dir, root]
        for base in search_roots:
            if not os.path.isdir(base):
                continue
            try:
                for name in os.listdir(base):
                    path = os.path.join(base, name)
                    if os.path.isdir(path):
                        candidates.append(path)
            except OSError:
                pass
        # One extra shallow recursive pass catches layouts like game/Modules/ModName.
        for base in list(candidates):
            try:
                for name in os.listdir(base):
                    path = os.path.join(base, name)
                    if os.path.isdir(path):
                        candidates.append(path)
            except OSError:
                pass
        scored = sorted(((self._module_score(c), c) for c in candidates), reverse=True)
        if scored and scored[0][0] >= 4:
            return scored[0][1]
        return root

    def _read_text(self, path: str) -> str:
        if not os.path.exists(path):
            return ''
        for enc in ('utf-8-sig', 'cp1250', 'latin1'):
            try:
                with open(path, 'r', encoding=enc) as f:
                    return f.read()
            except UnicodeDecodeError:
                pass
        with open(path, 'r', errors='replace') as f:
            return f.read()

    def _load_lines(self, path: str) -> List[str]:
        return [ln.strip() for ln in self._read_text(path).splitlines() if ln.strip() and not ln.strip().startswith('#')]

    def _load_factions(self, path: str) -> Tuple[List[Dict[str, Any]], List[List[float]]]:
        """Load factions.txt including the static relation/reputation matrix.

        The compiled TXT alternates a faction header with a line of float relations.
        Some mods include an ordinal before the fac_* identifier, some do not.
        """
        lines = [ln.strip() for ln in self._read_text(path).splitlines() if ln.strip() and not ln.strip().startswith('#')]
        out: List[Dict[str, Any]] = []
        rels: List[List[float]] = []
        i = 0
        while i < len(lines):
            parts = lines[i].split()
            fac_pos = next((k for k, tok in enumerate(parts) if tok.startswith('fac_')), -1)
            if fac_pos < 0:
                i += 1
                continue
            ident = parts[fac_pos]
            name = clean_name(parts[fac_pos + 1]) if fac_pos + 1 < len(parts) else ident
            flags = safe_int(parts[fac_pos + 2], 0) if fac_pos + 2 < len(parts) else 0
            color = safe_int(parts[fac_pos + 3], 0) if fac_pos + 3 < len(parts) else 0
            out.append({'id': len(out), 'ident': ident, 'name': name, 'flags': flags, 'color': color, 'raw': lines[i]})
            row: List[float] = []
            if i + 1 < len(lines):
                try:
                    row = [float(x) for x in lines[i + 1].split()]
                    i += 2
                except Exception:
                    i += 1
            else:
                i += 1
            rels.append(row)
        # Normalize rows to square size; missing values stay blank/0.0 in the UI.
        n = len(out)
        for row in rels:
            if len(row) < n:
                row.extend([0.0] * (n - len(row)))
            elif len(row) > n:
                del row[n:]
        return out, rels

    def _load_simple_named(self, path: str, prefix: str) -> List[Dict[str, Any]]:
        out = []
        for ln in self._read_text(path).splitlines():
            s = ln.strip()
            if not s or s[0] == '-' or s.startswith('#'):
                continue
            parts = s.split()
            if not parts:
                continue
            if prefix and not parts[0].startswith(prefix) and len(parts) > 1 and parts[1].startswith(prefix):
                parts = parts[1:]
            ident = parts[0]
            if prefix and not ident.startswith(prefix):
                continue
            if prefix == '' and (ident.replace('_','').isalnum() is False):
                continue
            name = parts[1] if len(parts) > 1 else ident
            if ident in ('factionsfile','partytemplatesfile','itemsfile','skins_file','map_icons_file'):
                continue
            out.append({'id': len(out), 'ident': ident, 'name': clean_name(name), 'raw': s})
        return out

    def _load_troops(self, path: str) -> List[Dict[str, Any]]:
        text = self._read_text(path)
        out = []
        for ln in text.splitlines():
            s = ln.strip()
            if not s.startswith('trp_'):
                continue
            p = s.split()
            ident = p[0]
            name = clean_name(p[1]) if len(p) > 1 else ident
            plural = clean_name(p[2]) if len(p) > 2 else name
            flags = safe_int(p[4], 0) if len(p) > 4 else 0
            out.append({'id': len(out), 'ident': ident, 'name': name, 'plural': plural, 'flags': flags, 'hero': bool(flags & TF_HERO), 'raw': s})
        return out

    def _load_items(self, path: str) -> List[Dict[str, Any]]:
        out = []
        for ln in self._read_text(path).splitlines():
            s = ln.strip()
            if not s.startswith('itm_'):
                continue
            p = s.split()
            out.append({'id': len(out), 'ident': p[0], 'name': clean_name(p[1]) if len(p)>1 else p[0], 'plural': clean_name(p[2]) if len(p)>2 else '', 'raw': s})
        return out

    def _load_parties(self, path: str) -> List[Dict[str, Any]]:
        out = []
        for ln in self._read_text(path).splitlines():
            s = ln.strip()
            # parties lines begin with: 1 id id p_x Name ...
            p = s.split()
            if len(p) >= 5 and p[3].startswith('p_'):
                pid = safe_int(p[1], len(out))
                out.append({'id': pid, 'ident': p[3], 'name': clean_name(p[4]), 'raw': s})
        out.sort(key=lambda x: x['id'])
        return out

    def _candidate_translation_dirs(self, root: str) -> List[str]:
        dirs: List[str] = []
        for d in (root, os.path.dirname(os.path.abspath(sys.argv[0])), os.getcwd(), os.path.dirname(__file__)):
            if d and d not in dirs:
                dirs.append(d)
        return dirs

    def _known_translation_files(self) -> Tuple[str, ...]:
        # The game normally uses CSV files, but a few mod packs / user notes typo them as .scv.
        base = ('troops','factions','parties','item_kinds','skills','game_strings')
        return tuple(f'{name}.{ext}' for name in base for ext in ('csv', 'scv'))

    def _read_translation_file(self, path: str) -> Dict[str, str]:
        out: Dict[str, str] = {}
        if not os.path.exists(path):
            return out
        # Warband language files are usually UTF-8 or Windows-1250 and use key|value.
        # Accept key,value too, because some community CSV exports are comma-separated.
        for enc in ('utf-8-sig', 'cp1250', 'latin1'):
            try:
                with open(path, 'r', encoding=enc, newline='') as f:
                    for raw in f:
                        raw = raw.strip('\r\n')
                        if not raw or raw.startswith('#'):
                            continue
                        if '|' in raw:
                            key, val = raw.split('|', 1)
                        elif ',' in raw:
                            row = next(csv.reader([raw]))
                            if len(row) < 2:
                                continue
                            key, val = row[0], row[1]
                        else:
                            continue
                        key = key.strip().lstrip('\ufeff')
                        val = clean_name(val.strip())
                        if key and val:
                            out[key] = val
                return out
            except UnicodeDecodeError:
                continue
            except Exception:
                return out
        return out

    def _merge_translations(self, mapping: Dict[str, str], source: str) -> None:
        if not mapping:
            return
        self.translations.update(mapping)
        self.translation_sources.append(source)

    def _language_dirs(self, root: str) -> List[Tuple[str, str]]:
        dirs: List[Tuple[str, str]] = []
        candidates = [root, self.root, self.requested_root]
        # If user picked the game root and module root was auto-detected, check both locations.
        for base in list(candidates):
            if not base:
                continue
            candidates.append(os.path.join(base, 'Modules'))
        seen = set()
        for base in candidates:
            lang_root = os.path.join(base, 'languages')
            if not os.path.isdir(lang_root):
                continue
            try:
                for lng in os.listdir(lang_root):
                    path = os.path.join(lang_root, lng)
                    if os.path.isdir(path):
                        key = os.path.abspath(path)
                        if key not in seen:
                            seen.add(key)
                            dirs.append((lng, path))
            except OSError:
                pass
        return dirs

    def _load_language_dir(self, path: str) -> Dict[str, str]:
        merged: Dict[str, str] = {}
        for fname in self._known_translation_files():
            merged.update(self._read_translation_file(os.path.join(path, fname)))
        return merged

    def _save_probe_text(self, save_probe: Optional[bytes]) -> str:
        if not save_probe:
            return ''
        # Extract visible strings from .sav. This is used only to choose the most likely language.
        chunks: List[str] = []
        pat = re.compile(rb'[\x20-\x7E\x80-\xFF]{4,}')
        for m in pat.finditer(save_probe[: min(len(save_probe), 2_000_000)]):
            b = m.group(0)
            for enc in ('utf-8', 'cp1250', 'latin1'):
                try:
                    chunks.append(b.decode(enc))
                    break
                except UnicodeDecodeError:
                    continue
        return normalize_for_match(' '.join(chunks))

    def _score_language(self, mapping: Dict[str, str], save_text: str) -> int:
        if not mapping or not save_text:
            return 0
        score = 0
        # Names that are likely to occur in save strings: settlements, factions, named troops/NPC.
        interesting_prefixes = ('p_', 'fac_', 'trp_', 'itm_', 'skl_', 'str_')
        for key, val in mapping.items():
            if not key.startswith(interesting_prefixes):
                continue
            norm = normalize_for_match(val)
            if len(norm) < 4:
                continue
            if norm in save_text:
                score += min(len(norm), 60)
        return score

    def _load_translations(self, root: str, save_probe: Optional[bytes] = None) -> None:
        # 1) Choose the best official module language from Modules/<mod>/languages/{lng}/*.csv.
        #    If save contains Polish names, Polish language files should score best.
        save_text = self._save_probe_text(save_probe)
        language_candidates: List[Tuple[int, str, str, Dict[str, str]]] = []
        for lng, lang_dir in self._language_dirs(root):
            mapping = self._load_language_dir(lang_dir)
            if not mapping:
                continue
            score = self._score_language(mapping, save_text)
            # Soft preference for Polish when the save does not expose enough strings to score.
            if score == 0 and lng.lower() in ('pl', 'pl_pl', 'polish', 'polski'):
                score = 1
            language_candidates.append((score, lng, lang_dir, mapping))
            self.language_scores[lng] = max(self.language_scores.get(lng, 0), score)
        if language_candidates:
            language_candidates.sort(key=lambda x: (x[0], x[1].lower()), reverse=True)
            score, lng, lang_dir, mapping = language_candidates[0]
            self.selected_language = lng
            self._merge_translations(mapping, f'language:{lng}:{lang_dir} (score={score})')

        # 2) Apply loose CSV files from the module/editor/current directory as overrides.
        #    This keeps user-provided fixes above the auto-selected language.
        for base in self._candidate_translation_dirs(root):
            for fname in self._known_translation_files():
                path = os.path.join(base, fname)
                mapping = self._read_translation_file(path)
                if mapping:
                    self._merge_translations(mapping, path)

    def translate_ident(self, ident: str, fallback: str = '') -> str:
        if not ident:
            return fallback
        return self.translations.get(ident) or fallback or ident

    def _apply_translations(self) -> None:
        for arr_name in ('troops','factions','parties','items','skills','quests','scenes','party_templates','map_icons'):
            for obj in getattr(self, arr_name, []):
                ident = obj.get('ident','')
                if ident in self.translations:
                    obj['native_name'] = obj.get('name','')
                    obj['name'] = self.translations[ident]
                pl_key = ident + '_pl'
                if pl_key in self.translations:
                    obj['plural_native'] = obj.get('plural','')
                    obj['plural'] = self.translations[pl_key]

    def get(self, kind: str, idx: int) -> str:
        arr = getattr(self, kind, [])
        if 0 <= idx < len(arr):
            obj = arr[idx]
            name = obj.get('name') or obj.get('ident')
            ident = obj.get('ident')
            return f"{idx}: {name} ({ident})"
        return str(idx)

    def troop_name(self, idx: int) -> str:
        if 0 <= idx < len(self.troops):
            t = self.troops[idx]
            return f"{t.get('name') or t.get('ident')} [{idx}]"
        # Sometimes module ids are stored with the hardcoded trp_ base in script/log fields.
        base = 360287970189639680
        if base <= idx < base + len(self.troops):
            return self.troop_name(idx - base)
        return f"nieznany troop_id={idx}"

    def party_name(self, idx: int) -> str:
        if 0 <= idx < len(self.parties):
            p = self.parties[idx]
            return f"{p.get('name') or p.get('ident')} [{idx}]"
        return f"nieznana party={idx}"

    def faction_name(self, idx: int) -> str:
        if 0 <= idx < len(self.factions):
            f = self.factions[idx]
            return f"{f.get('name') or f.get('ident')} [{idx}]"
        return f"nieznana faction={idx}"


def clean_name(s: str) -> str:
    return s.replace('_', ' ').replace('{!}', '').strip()

def safe_int(s: Any, default: int=0) -> int:
    try:
        return int(str(s), 0)
    except Exception:
        return default

def normalize_for_match(s: str) -> str:
    s = clean_name(str(s)).lower()
    s = re.sub(r'\s+', ' ', s)
    return s.strip()

# ----------------------------- parser -----------------------------

class SaveParser:
    def __init__(self, db: ModuleDB):
        self.db = db
        self.r: Optional[Reader] = None
        self.root: Optional[Node] = None
        self.game_version = 0
        self.module_version = 0
        self.dont_load_regular_troop_inventories = False

    def parse(self, data: bytes) -> Node:
        self.r = Reader(data)
        self.root = Node('game')
        self.dont_load_regular_troop_inventories = self._read_module_bool('dont_load_regular_troop_inventories', False)
        self.root.add(self.header())
        self.game_version = self.root.find_child('header').child_value('game_version', 0)
        self.module_version = self.root.find_child('header').child_value('module_version', 0)
        try:
            self.fields_after_header(self.root)
            self.root.meta['parse_complete'] = True
        except Exception as e:
            # WFaS mods differ from the public Warband layout in a few blocks. Keep the parsed
            # prefix and preserve the rest byte-for-byte so the editor still opens and can use
            # raw/heuristic views without data loss.
            self.root.meta['parse_complete'] = False
            self.root.meta['parse_error'] = f'{type(e).__name__}: {e}'
            self.root.meta['parse_error_offset'] = self.r.tell()
            # WFaS can stop before party_records because its faction/note block differs from
            # public Warband. Still recover towns, player party and garrisons by scanning for
            # length-prefixed party identifiers (p_town_*, p_castle_*, p_main_party, ...).
            if self.root.find_child('party_records') is None:
                heur = self.heuristic_party_records(data)
                if heur.children:
                    self.root.add(heur)
                    self.root.meta['heuristic_party_records'] = len(heur.children)
        # Deep WFaS/OiM scanner adds conservative, offset-backed leaves for sections
        # that the strict public-Warband parser cannot fully reach. These leaves are
        # patchable in partial mode because they point to original byte offsets.
        try:
            self._add_deep_scanned_player_items(data)
        except Exception:
            pass

        # Preserve any trailing/unknown bytes to avoid data loss on unknown variants.
        if self.r.tell() < len(data):
            trailing = data[self.r.tell():]
            self.root.add(Node('trailing_unknown_bytes', 'raw', trailing, self.r.tell(), len(trailing), meta={'hex': trailing[:64].hex()}))
        self.root.set_paths()
        for leaf in self.root.leaves():
            if leaf.kind != 'raw':
                leaf.meta['original_value'] = leaf.value
        return self.root

    def _add_deep_scanned_player_items(self, data: bytes) -> None:
        """Add offset-backed deep-scanned player troop fields to the normal node tree.

        These nodes are intentionally conservative: every leaf has a real byte offset in
        the original .sav and can be patched in partial-parser mode. Unknown note bodies
        and post-equipment bytes stay outside this synthetic group.
        """
        sc = DeepScanner(data, self.db)
        off_count = sc.find_troop_section()
        player = sc.parse_player_troop_record()
        if off_count is None or not player or not player.inventory:
            return
        p = off_count + 4
        grp = Node('deep_scanned_player_troop')
        grp.meta['scan_note'] = player.note
        grp.add(Node('num_slots', 'i32', player.slots_count, p, 4)); p += 4
        slots = Node('slots')
        for i in range(player.slots_count):
            try:
                slots.add(Node(f'{i:03d}_slot', 'i64', struct.unpack_from('<q', data, p)[0], p, 8))
            except Exception:
                break
            p += 8
        grp.add(slots)
        attrs = Node('attributes')
        for name, val in zip(['strength','agility','intelligence','charisma'], player.attrs):
            attrs.add(Node(name, 'i32', val, p, 4)); p += 4
        grp.add(attrs)
        profs = Node('proficiencies')
        for name, val in zip(['one_handed','two_handed','polearms','archery','crossbows','throwing','firearms'], player.profs):
            profs.add(Node(name, 'f32', val, p, 4)); p += 4
        grp.add(profs)
        skills = Node('skills_raw_uint32')
        skill_word_nodes = []
        for i, val in enumerate(player.skills_raw):
            wn = Node(f'{i:03d}_skills_word', 'u32', val, p, 4)
            skills.add(wn)
            skill_word_nodes.append(wn)
            p += 4
        grp.add(skills)
        decoded_skills = Node('skills_decoded')
        for si, skill in enumerate(self.db.skills[:42]):
            wi = si // 8
            shift = (si % 8) * 4
            if wi < len(skill_word_nodes):
                val = (int(skill_word_nodes[wi].value) >> shift) & 0xF
                sn = Node(f'{si:02d}_{skill.get("ident", "skill")}', 'skill4', val, skill_word_nodes[wi].offset, 4, meta={'word_node': skill_word_nodes[wi], 'bit_shift': shift, 'skill_index': si})
                decoded_skills.add(sn)
        grp.add(decoded_skills)
        notes = Node('notes16_raw_layout')
        for i in range(16):
            note = Node(f'{i:02d}_note')
            ln = sc.i32(p); note.add(Node('text_length', 'i32', ln, p, 4)); p += 4
            if 0 <= ln <= 10000:
                text_start = p
                raw_text = data[p:p+ln]
                try:
                    text_val = raw_text.decode('utf-8')
                except Exception:
                    try:
                        text_val = raw_text.decode('cp1250')
                    except Exception:
                        text_val = raw_text.decode('latin1', errors='replace')
                note.add(Node('text', 'string', text_val, text_start-4, 4+ln))
                p += ln
            note.add(Node('value', 'i32', sc.i32(p), p, 4)); p += 4
            note.add(Node('tableau_material_id', 'i32', sc.i32(p), p, 4)); p += 4
            note.add(Node('available', 'bool1', bool(data[p]), p, 1)); p += 1
            notes.add(note)
        grp.add(notes)
        grp.add(Node('flags', 'u64', struct.unpack_from('<Q', data, p)[0], p, 8)); p += 8
        grp.add(Node('site_id_and_entry_no', 'i32', sc.i32(p), p, 4)); p += 4
        for name in ['skill_points','attribute_points','proficiency_points','level']:
            grp.add(Node(name, 'i32', sc.i32(p), p, 4)); p += 4
        grp.add(Node('gold', 'u32', sc.u32(p), p, 4)); p += 4
        grp.add(Node('experience', 'i32', sc.i32(p), p, 4)); p += 4
        grp.add(Node('health', 'f32', sc.f32(p), p, 4)); p += 4
        grp.add(Node('faction_id', 'i32', sc.i32(p), p, 4)); p += 4
        inv = Node('inventory_items')
        for i, it in enumerate(player.inventory):
            item = Node(f'{i:03d}_item')
            item.add(Node('item_kind_id', 'i32', it.kind_id, it.offset, 4))
            item.add(Node('item_flags', 'i32', it.flags, it.offset + 4, 4))
            inv.add(item)
        grp.add(inv)
        equip = Node('equipped_items')
        for i, it in enumerate(player.equipped):
            item = Node(f'{i:03d}_item')
            item.add(Node('item_kind_id', 'i32', it.kind_id, it.offset, 4))
            item.add(Node('item_flags', 'i32', it.flags, it.offset + 4, 4))
            equip.add(item)
        grp.add(equip)
        # Continue after equipment with the remaining stable player-tail fields. These were
        # omitted in earlier builds, which made the player record look shorter than it is.
        tail_p = player.equipped[-1].offset + 8 if player.equipped else p
        face_keys = Node('face_keys')
        try:
            for i in range(4):
                face_keys.add(Node(str(i), 'u64', struct.unpack_from('<Q', data, tail_p)[0], tail_p, 8)); tail_p += 8
            grp.add(face_keys)
            renamed_val = sc.i32(tail_p)
            renamed = Node('renamed', 'bool', bool(renamed_val), tail_p, 4, meta={'raw': renamed_val}); tail_p += 4
            grp.add(renamed)
            if renamed.value:
                for nm in ['name','name_plural']:
                    ln = sc.i32(tail_p)
                    raw = data[tail_p+4:tail_p+4+ln]
                    try:
                        txt = raw.decode('utf-8')
                    except Exception:
                        try:
                            txt = raw.decode('cp1250')
                        except Exception:
                            txt = raw.decode('latin1', errors='replace')
                    grp.add(Node(nm, 'string', txt, tail_p, 4+ln)); tail_p += 4+ln
            grp.add(Node('class_no', 'i32', sc.i32(tail_p), tail_p, 4)); tail_p += 4
            # WFaS/OiM often has one or more padding bytes before the next troop. Keep visible.
            next_probe = sc.find_next_troop_prefix(tail_p, tail_p + 32)
            if next_probe and next_probe > tail_p:
                raw = data[tail_p:next_probe]
                grp.add(Node('post_troop_padding_raw', 'raw', raw, tail_p, len(raw)))
        except Exception as e:
            grp.meta['tail_parse_warning'] = str(e)
        self.root.add(grp)

    def _read_module_bool(self, key: str, default: bool) -> bool:
        path = os.path.join(self.db.root, 'module.ini') if self.db.root else ''
        if not os.path.exists(path): return default
        txt = ModuleDB()._read_text(path)
        m = re.search(rf'^\s*{re.escape(key)}\s*=\s*(\d+)', txt, re.M)
        return bool(int(m.group(1))) if m else default


    def _next_is_sane_string(self) -> bool:
        if self.r.tell() + 4 > len(self.r.data):
            return False
        ln = struct.unpack_from('<i', self.r.data, self.r.tell())[0]
        if ln < 0 or ln > len(self.r.data) - self.r.tell() - 4:
            return False
        sample = self.r.data[self.r.tell()+4:self.r.tell()+4+min(ln, 32)]
        if ln == 0:
            return True
        # Save strings are usually UTF-8/cp1250 textual data; allow tabs/newlines and high bytes.
        return all((b >= 9 and b != 0) for b in sample)


    def _int32_after_next_is_sane_string(self) -> bool:
        if self.r.tell() + 8 > len(self.r.data):
            return False
        ln = struct.unpack_from('<i', self.r.data, self.r.tell()+4)[0]
        if ln < 0 or ln > len(self.r.data) - self.r.tell() - 8:
            return False
        sample = self.r.data[self.r.tell()+8:self.r.tell()+8+min(ln, 32)]
        if ln == 0:
            return True
        return all((b >= 9 and b != 0) for b in sample)

    def node_i32(self, name):
        v,o,s = self.r.i32(); return Node(name,'i32',v,o,s)
    def node_u32(self, name):
        v,o,s = self.r.u32(); return Node(name,'u32',v,o,s)
    def node_i64(self, name):
        v,o,s = self.r.i64(); return Node(name,'i64',v,o,s)
    def node_u64(self, name):
        v,o,s = self.r.u64(); return Node(name,'u64',v,o,s)
    def node_f32(self, name):
        v,o,s = self.r.f32(); return Node(name,'f32',v,o,s)
    def node_bool(self, name):
        v,o,s = self.r.i32()
        return Node(name,'bool',bool(v),o,s, meta={'raw': v})

    def node_bool1(self, name):
        o = self.r.tell()
        b = self.r.raw(1)[0]
        return Node(name,'bool1',bool(b),o,1, meta={'raw': b})
    def node_string(self, name):
        v,o,s,b = self.r.string(); return Node(name,'string',v,o,s, meta={'bytes_hex': b[:64].hex()})

    def header(self) -> Node:
        n = Node('header')
        n.add(self.node_u32('magic_number'))
        n.add(self.node_i32('game_version'))
        n.add(self.node_i32('module_version'))
        n.add(self.node_string('savegame_name'))
        n.add(self.node_string('player_name'))
        n.add(self.node_i32('player_level'))
        n.add(self.node_f32('date'))
        magic = n.child_value('magic_number')
        if magic != SUPPORTED_MAGIC:
            raise SaveReadError(f"Magic 0x{magic:X} is not WRDR / 0x{SUPPORTED_MAGIC:X}")
        return n

    def fields_after_header(self, root: Node):
        root.add(self.node_u64('game_time'))
        root.add(self.node_i32('random_seed'))
        root.add(self.node_i32('save_mode'))
        if self.game_version > 1136:
            for name in ['combat_difficulty','combat_difficulty_friendlies','reduce_combat_ai','reduce_campaign_ai','combat_speed']:
                root.add(self.node_i32(name))
        root.add(self.node_i64('date_timer'))
        for name in ['hour','day','week','month','year','unused_calendar']:
            root.add(self.node_i32(name))
        for name in ['global_cloud_amount','global_haze_amount','average_difficulty','average_difficulty_period']:
            root.add(self.node_f32(name))
        root.add(self.node_string('unused_string'))
        root.add(self.node_bool1('unused_bool'))
        root.add(self.node_i32('unused_i32'))
        root.add(self.node_i32('tutorial_flags'))
        root.add(self.node_i32('default_prisoner_price'))
        # Warband wiki lists 8 int32 fields here, but WFaS saves often store 6 before game_log.
        # Read 6, then only read party_creation_min/max if the next bytes are not a sane string.
        for name in ['encountered_party_1_id','encountered_party_2_id','current_menu_id','current_site_id','current_entry_no','current_mission_template_id']:
            root.add(self.node_i32(name))
        # WFaS has an int32 log counter/visible line count immediately before the log string.
        # If next int32 is not a string length but the following one is, capture it.
        if not self._next_is_sane_string() and self._int32_after_next_is_sane_string():
            root.add(self.node_i32('game_log_entry_count'))
        elif not self._next_is_sane_string():
            root.add(self.node_i32('party_creation_min_random_value'))
            root.add(self.node_i32('party_creation_max_random_value'))
        root.add(self.node_string('game_log'))
        unused6 = Node('unused_6_int32')
        for i in range(6): unused6.add(self.node_i32(str(i)))
        root.add(unused6)
        root.add(self.node_i64('unused_i64'))
        root.add(self.node_f32('rest_period'))
        for name in ['rest_time_speed','rest_is_interactive','rest_remain_attackable']:
            root.add(self.node_i32(name))
        classes = Node('class_names')
        for i in range(9): classes.add(self.node_string(str(i)))
        root.add(classes)

        count = self.node_i32('num_global_variables'); root.add(count)
        gv = Node('global_variables')
        for i in range(count.value):
            nm = self.db.variables[i] if i < len(self.db.variables) else str(i)
            child = self.node_i64(f"{i:04d}_{nm}")
            child.meta['var_index'] = i
            gv.add(child)
        root.add(gv)

        for section_name, parse_func in [
            ('triggers', self.trigger), ('simple_triggers', self.simple_trigger), ('quests', self.quest),
            ('info_pages', self.info_page), ('sites', self.site), ('factions', self.faction), ('map_tracks', self.map_track),
            ('party_templates', self.party_template)]:
            cnt = self.node_i32('num_' + section_name); root.add(cnt)
            group = Node(section_name)
            for i in range(cnt.value): group.add(parse_func(i))
            root.add(group)

        cnt_pr = self.node_i32('num_party_records'); root.add(cnt_pr)
        root.add(self.node_i32('num_parties_created'))
        prs = Node('party_records')
        for i in range(cnt_pr.value): prs.add(self.party_record(i))
        root.add(prs)

        # The player_party extra stack info follows party records and its count is main party stack count.
        stack_count = 0
        main_party = self._find_party_record_party(prs, 0)
        if main_party:
            stack_count = main_party.child_value('num_stacks', 0)
        pp = Node('player_party_stack_additional_info')
        for i in range(stack_count): pp.add(self.player_party_stack(i, main_party))
        root.add(pp)

        cnt_me = self.node_i32('num_map_event_records'); root.add(cnt_me)
        root.add(self.node_i32('num_map_events_created'))
        mes = Node('map_event_records')
        for i in range(cnt_me.value): mes.add(self.map_event_record(i))
        root.add(mes)

        cnt_tr = self.node_i32('num_troops'); root.add(cnt_tr)
        troops = Node('troops')
        for i in range(cnt_tr.value): troops.add(self.troop(i))
        root.add(troops)

        unused42 = Node('unused_42_int32')
        for i in range(42): unused42.add(self.node_i32(str(i)))
        root.add(unused42)

        cnt_it = self.node_i32('num_item_kinds'); root.add(cnt_it)
        kinds = Node('item_kinds')
        for i in range(cnt_it.value): kinds.add(self.item_kind(i))
        root.add(kinds)

        pfk = Node('player_face_keys')
        pfk.add(self.node_u64('0')); pfk.add(self.node_u64('1'))
        root.add(pfk)
        for name in ['player_kill_count','player_wounded_count','player_own_troop_kill_count','player_own_troop_wounded_count']:
            root.add(self.node_i32(name))

    def _find_party_record_party(self, prs: Node, party_id: int) -> Optional[Node]:
        for rec in prs.children:
            if rec.child_value('id', None) == party_id:
                return rec.find_child('party')
        return None

    def note(self, idx: int) -> Node:
        n = Node(f'note_{idx:02d}')
        n.add(self.node_string('text'))
        n.add(self.node_i32('value'))
        n.add(self.node_i32('tableau_material_id'))
        n.add(self.node_bool1('available'))
        return n

    def notes16(self) -> Node:
        notes = Node('notes')
        for i in range(16): notes.add(self.note(i))
        return notes

    def slots(self) -> Node:
        cnt = self.node_i32('num_slots')
        n = Node('slots_block'); n.add(cnt)
        vals = Node('slots')
        for i in range(cnt.value): vals.add(self.node_i64(str(i)))
        n.add(vals)
        return n

    def trigger(self, i):
        n = Node(f'{i:04d}_trigger')
        n.add(self.node_i32('status'))
        n.add(self.node_i64('check_timer'))
        n.add(self.node_i64('delay_timer'))
        n.add(self.node_i64('rearm_timer'))
        return n

    def simple_trigger(self, i):
        n = Node(f'{i:04d}_simple_trigger')
        n.add(self.node_i64('check_timer'))
        return n

    def quest(self, i):
        name = self.db.quests[i]['ident'] if i < len(self.db.quests) else 'quest'
        n = Node(f'{i:04d}_{name}')
        for fld in ['progression','giver_troop_id','number']:
            n.add(self.node_i32(fld))
        n.add(self.node_f32('start_date'))
        n.add(self.node_string('title'))
        n.add(self.node_string('text'))
        n.add(self.node_string('giver'))
        n.add(self.notes16())
        n.add(self.slots())
        return n

    def info_page(self, i):
        n = Node(f'{i:04d}_info_page')
        n.add(self.notes16())
        return n

    def site(self, i):
        name = self.db.scenes[i]['ident'] if i < len(self.db.scenes) else 'site'
        n = Node(f'{i:04d}_{name}')
        n.add(self.slots())
        return n

    def _faction_expected_names(self, idx: int) -> List[str]:
        if not (0 <= idx < len(self.db.factions)):
            return []
        obj = self.db.factions[idx]
        names = []
        for key in ('native_name', 'name'):
            val = obj.get(key, '')
            if val and val not in names:
                names.append(str(val))
        raw = obj.get('raw', '')
        parts = raw.split()
        fac_pos = next((k for k, tok in enumerate(parts) if tok.startswith('fac_')), -1)
        if fac_pos >= 0 and fac_pos + 1 < len(parts):
            val = clean_name(parts[fac_pos + 1])
            if val and val not in names:
                names.append(val)
            val2 = parts[fac_pos + 1].replace('_', ' ')
            if val2 and val2 not in names:
                names.append(val2)
        # Some TXT names are marked {!}; saves can keep or strip it depending on the engine path.
        for val in list(names):
            stripped = val.replace('{!}', '')
            if stripped and stripped not in names:
                names.append(stripped)
        return names

    def _peek_string_at(self, off: int, max_len: int = 256) -> Tuple[Optional[str], int]:
        data = self.r.data
        if off < 0 or off + 4 > len(data):
            return None, off
        ln = struct.unpack_from('<i', data, off)[0]
        if ln < 0 or ln > max_len or off + 4 + ln > len(data):
            return None, off
        b = data[off + 4:off + 4 + ln]
        for enc in ('utf-8', 'cp1250', 'latin1'):
            try:
                s = b.decode(enc)
                break
            except UnicodeDecodeError:
                continue
        else:
            return None, off
        if any((ord(ch) < 32 and ch not in '\t\n\r') for ch in s):
            return None, off
        return s, off + 4 + ln

    def _valid_faction_start_at(self, off: int, expected_idx: Optional[int] = None) -> Optional[Tuple[int, str, int]]:
        data = self.r.data
        nf = self.root.child_value('num_factions', len(self.db.factions)) if self.root else len(self.db.factions)
        if off < 0 or off + 4 > len(data) or nf <= 0 or nf > 512:
            return None
        try:
            slot_count = struct.unpack_from('<i', data, off)[0]
        except Exception:
            return None
        if slot_count < 0 or slot_count > 512:
            return None
        pos = off + 4 + slot_count * 8
        if pos + nf * 4 + 4 > len(data):
            return None
        for j in range(nf):
            f = struct.unpack_from('<f', data, pos + j * 4)[0]
            if not math.isfinite(f) or f < -2.5 or f > 2.5:
                return None
        name, end = self._peek_string_at(pos + nf * 4)
        if name is None:
            return None
        if expected_idx is not None:
            if name not in self._faction_expected_names(expected_idx):
                return None
        return slot_count, name, end

    def _find_next_faction_start(self, start_pos: int, expected_idx: int) -> Optional[int]:
        # Scan forward until a structurally valid faction record with the expected next name.
        # This lets WFaS/OiM faction notes stay raw while relations/names remain editable.
        limit = min(len(self.r.data) - 4, start_pos + 10000)
        for off in range(max(0, start_pos), limit):
            if self._valid_faction_start_at(off, expected_idx) is not None:
                return off
        return None

    def _find_after_last_faction(self, start_pos: int) -> Optional[int]:
        # After the last faction comes map_tracks: int count + count * 24 bytes, then
        # party_templates count. Validate this using party_templates.txt length when possible.
        expected_pt = len(self.db.party_templates)
        data = self.r.data
        limit = min(len(data) - 8, start_pos + 50000)
        for off in range(max(0, start_pos), limit):
            cnt = struct.unpack_from('<i', data, off)[0]
            if cnt < 0 or cnt > 20000:
                continue
            pt_off = off + 4 + cnt * 24
            if pt_off + 4 > len(data):
                continue
            pt_count = struct.unpack_from('<i', data, pt_off)[0]
            if expected_pt and pt_count == expected_pt:
                return off
            if not expected_pt and 0 <= pt_count < 10000:
                return off
        return None

    def faction(self, i):
        name = self.db.factions[i]['ident'] if i < len(self.db.factions) else 'faction'
        n = Node(f'{i:04d}_{name}')
        n.add(self.slots())
        rels = Node('relations')
        # Faction relation matrix is square: game.num_factions floats.
        nf = self.root.child_value('num_factions', len(self.db.factions)) if self.root else len(self.db.factions)
        for j in range(nf):
            label = self.db.factions[j]['ident'] if j < len(self.db.factions) else str(j)
            rels.add(self.node_f32(f'{j:04d}_{label}'))
        n.add(rels)
        n.add(self.node_string('name'))

        # Warband public format stores renamed/color/unused/notes16 here.
        # With Fire & Sword / Ogniem i Mieczem stores color + two i32 fields and a
        # variant note/text block. Decode stable fields and preserve the variant block as raw.
        variant_start = self.r.tell()
        boundary = None
        if i + 1 < nf:
            boundary = self._find_next_faction_start(variant_start + 12, i + 1)
        else:
            boundary = self._find_after_last_faction(variant_start + 12)
        if boundary is not None and boundary >= variant_start + 12:
            n.add(self.node_u32('color'))
            n.add(self.node_i32('unknown_wfas_1'))
            n.add(self.node_i32('unknown_wfas_2'))
            extra_len = boundary - self.r.tell()
            if extra_len > 0:
                extra_off = self.r.tell()
                extra = self.r.raw(extra_len)
                n.add(Node('wfas_faction_extra_raw', 'raw', extra, extra_off, extra_len, meta={'hex': extra[:64].hex()}))
            self.r.pos = boundary
            n.meta['layout'] = 'wfas_adaptive_raw_extra'
            return n

        # Fallback for ordinary Warband-compatible saves.
        self.r.pos = variant_start
        n.add(self.node_bool('renamed'))
        n.add(self.node_u32('color'))
        n.add(self.node_i32('unused'))
        n.add(self.notes16())
        n.meta['layout'] = 'warband_standard'
        return n

    def map_track(self, i):
        n = Node(f'{i:04d}_map_track')
        for fld in ['position_x','position_y','position_z','rotation','age']:
            n.add(self.node_f32(fld))
        n.add(self.node_i32('flags'))
        return n

    def party_template(self, i):
        name = self.db.party_templates[i]['ident'] if i < len(self.db.party_templates) else 'party_template'
        n = Node(f'{i:04d}_{name}')
        for fld in ['num_parties_created','num_parties_destroyed','num_parties_destroyed_by_player']:
            n.add(self.node_i32(fld))
        n.add(self.slots())
        return n

    def heuristic_party_records(self, data: bytes) -> Node:
        """Best-effort WFaS party scanner.

        It only decodes the stable prefix of a party record up to party stacks. This is enough
        for towns/castles/player party: owner faction, map position and garrison stack list.
        All offsets point into the original save, so editing existing stack counts can still be
        patched byte-for-byte by the safe writer.
        """
        grp = Node('party_records')
        seen_offsets = set()
        # Build longer idents first so p_town_1 never catches p_town_10 by accident.
        parties = sorted(self.db.parties, key=lambda p: len(p.get('ident','')), reverse=True)
        for pinfo in parties:
            ident = pinfo.get('ident','')
            if not ident.startswith('p_'):
                continue
            bident = ident.encode('utf-8')
            pattern = struct.pack('<i', len(bident)) + bident
            start = 0
            best = None
            while True:
                pos = data.find(pattern, start)
                if pos < 0:
                    break
                start = pos + 1
                if pos in seen_offsets:
                    continue
                try:
                    rec = self._parse_heuristic_party_at(data, pos, int(pinfo.get('id', len(grp.children))))
                    if rec is not None:
                        best = rec
                        seen_offsets.add(pos)
                        break
                except Exception:
                    continue
            if best is not None:
                grp.add(best)
        grp.children.sort(key=lambda r: r.child_value('id', 10**9))
        return grp

    def _parse_heuristic_party_at(self, data: bytes, pos: int, pid: int) -> Optional[Node]:
        old_r = self.r
        self.r = Reader(data)
        self.r.pos = pos
        try:
            party = Node('party')
            party.add(self.node_string('id'))
            ident = party.child_value('id','')
            if not str(ident).startswith('p_'):
                return None
            party.add(self.node_string('name'))
            party.add(self.node_u64('flags'))
            for fld in ['menu_id','party_template_id','faction_id','personality','default_behavior','current_behavior','default_behavior_object_id','current_behavior_object_id']:
                party.add(self.node_i32(fld))
            for fld in ['initial_position_x','initial_position_y','target_position_x','target_position_y','position_x','position_y','position_z']:
                party.add(self.node_f32(fld))
            cnt = self.node_i32('num_stacks')
            if cnt.value < 0 or cnt.value > 1000:
                return None
            party.add(cnt)
            stacks = Node('stacks')
            for i in range(cnt.value):
                st = self.party_stack(i)
                tid = st.child_value('troop_id', -1)
                num = st.child_value('num_troops', 0)
                wounded = st.child_value('num_wounded_troops', 0)
                if tid < -1 or tid > max(1000000, len(self.db.troops) + 1000):
                    return None
                if num < 0 or num > 100000 or wounded < 0 or wounded > 100000:
                    return None
                stacks.add(st)
            party.add(stacks)
            # Optional fields after stacks differ in WFaS. Do not consume them heuristically.
            rec = Node(f'{pid:04d}_party_record')
            rec.add(Node('valid','i32',1,pos-12 if pos>=12 else -1,4))
            rec.add(Node('raw_id','i32',pid,pos-8 if pos>=8 else -1,4))
            rec.add(Node('id','i32',pid,pos-4 if pos>=4 else -1,4))
            rec.add(party)
            return rec
        finally:
            self.r = old_r

    def party_record(self, i):
        n = Node(f'{i:04d}_party_record')
        n.add(self.node_i32('valid'))
        if n.child_value('valid') == 1:
            n.add(self.node_i32('raw_id'))
            n.add(self.node_i32('id'))
            n.add(self.party())
        return n

    def party(self):
        n = Node('party')
        n.add(self.node_string('id'))
        n.add(self.node_string('name'))
        n.add(self.node_u64('flags'))
        for fld in ['menu_id','party_template_id','faction_id','personality','default_behavior','current_behavior','default_behavior_object_id','current_behavior_object_id']:
            n.add(self.node_i32(fld))
        for fld in ['initial_position_x','initial_position_y','target_position_x','target_position_y','position_x','position_y','position_z']:
            n.add(self.node_f32(fld))
        cnt = self.node_i32('num_stacks'); n.add(cnt)
        stacks = Node('stacks')
        for i in range(cnt.value): stacks.add(self.party_stack(i))
        n.add(stacks)
        for fld in ['bearing']:
            n.add(self.node_f32(fld))
        n.add(self.node_bool('renamed'))
        n.add(self.node_string('extra_text'))
        for fld in ['morale','hunger','unused','patrol_radius','initiative','helpfulness']:
            n.add(self.node_f32(fld))
        n.add(self.node_i32('label_visible'))
        n.add(self.node_f32('bandit_attraction'))
        if (self.game_version >= 900 and self.game_version < 1000) or self.game_version >= 1020:
            n.add(self.node_i32('marshall'))
        n.add(self.node_i64('ignore_player_timer'))
        n.add(self.node_i32('banner_map_icon_id'))
        if self.game_version > 1136:
            n.add(self.node_i32('extra_map_icon_id'))
            for fld in ['extra_map_icon_up_down_distance','extra_map_icon_up_down_frequency','extra_map_icon_rotate_frequency','extra_map_icon_fade_frequency']:
                n.add(self.node_f32(fld))
        n.add(self.node_i32('attached_to_party_id'))
        n.add(self.node_bool('is_attached'))
        cnta = self.node_i32('num_attached_party_ids'); n.add(cnta)
        ag = Node('attached_party_ids')
        for i in range(cnta.value): ag.add(self.node_i32(str(i)))
        n.add(ag)
        cntp = self.node_i32('num_particle_system_ids'); n.add(cntp)
        pg = Node('particle_system_ids')
        for i in range(cntp.value): pg.add(self.node_i32(str(i)))
        n.add(pg)
        n.add(self.notes16())
        n.add(self.slots())
        return n

    def party_stack(self, i):
        n = Node(f'{i:03d}_stack')
        n.add(self.node_i32('troop_id'))
        n.add(self.node_i32('num_troops'))
        n.add(self.node_i32('num_wounded_troops'))
        n.add(self.node_i32('flags'))
        return n

    def player_party_stack(self, i, main_party: Optional[Node]):
        n = Node(f'{i:03d}_player_stack_info')
        troop_id = -1
        if main_party:
            stacks = main_party.find_child('stacks')
            if stacks and i < len(stacks.children):
                troop_id = stacks.children[i].child_value('troop_id', -1)
        troop_flags = self.db.troops[troop_id]['flags'] if 0 <= troop_id < len(self.db.troops) else 0
        if not (troop_flags & TF_HERO):
            n.add(self.node_f32('experience'))
            n.add(self.node_i32('num_upgradeable'))
            if i < 32:
                dnas = Node('troop_dnas')
                for j in range(32): dnas.add(self.node_i32(str(j)))
                n.add(dnas)
        return n

    def map_event_record(self, i):
        n = Node(f'{i:04d}_map_event_record')
        n.add(self.node_i32('valid'))
        if n.child_value('valid') == 1:
            n.add(self.node_i32('id'))
            n.add(self.map_event())
        return n

    def map_event(self):
        n = Node('map_event')
        n.add(self.node_string('unused'))
        n.add(self.node_i32('type'))
        for fld in ['position_x','position_y','land_position_x','land_position_y','unused_f0','unused_f1']:
            n.add(self.node_f32(fld))
        n.add(self.node_i32('attacker_party_id'))
        n.add(self.node_i32('defender_party_id'))
        n.add(self.node_i64('battle_simulation_timer'))
        n.add(self.node_f32('next_battle_simulation'))
        return n

    def troop(self, i):
        name = self.db.troops[i]['ident'] if i < len(self.db.troops) else 'troop'
        n = Node(f'{i:04d}_{name}')
        n.add(self.slots())
        attrs = Node('attributes')
        for fld in ['strength','agility','intelligence','charisma']:
            attrs.add(self.node_i32(fld))
        n.add(attrs)
        prof = Node('proficiencies')
        for fld in ['one_handed','two_handed','polearms','archery','crossbows','throwing','firearms']:
            prof.add(self.node_f32(fld))
        n.add(prof)
        skills = Node('skills_raw_uint32')
        for j in range(6): skills.add(self.node_u32(str(j)))
        n.add(skills)
        n.add(self.notes16())
        n.add(self.node_u64('flags'))
        n.add(self.node_i32('site_id_and_entry_no'))
        for fld in ['skill_points','attribute_points','proficiency_points','level']:
            n.add(self.node_i32(fld))
        static_flags = self.db.troops[i]['flags'] if i < len(self.db.troops) else 0
        has_inv = (static_flags & TF_HERO) or (not self.dont_load_regular_troop_inventories)
        if has_inv:
            n.add(self.node_u32('gold'))
            n.add(self.node_i32('experience'))
            n.add(self.node_f32('health'))
            n.add(self.node_i32('faction_id'))
            inv = Node('inventory_items')
            for j in range(96): inv.add(self.item(j))
            n.add(inv)
            eq = Node('equipped_items')
            for j in range(10): eq.add(self.item(j))
            n.add(eq)
            faces = Node('face_keys')
            for j in range(4): faces.add(self.node_u64(str(j)))
            n.add(faces)
            renamed = self.node_bool('renamed')
            n.add(renamed)
            if renamed.value:
                n.add(self.node_string('name'))
                n.add(self.node_string('name_plural'))
        n.add(self.node_i32('class_no'))
        return n

    def item(self, i):
        n = Node(f'{i:03d}_item')
        n.add(self.node_i32('item_kind_id'))
        n.add(self.node_i32('item_flags'))
        return n

    def item_kind(self, i):
        name = self.db.items[i]['ident'] if i < len(self.db.items) else 'item_kind'
        n = Node(f'{i:04d}_{name}')
        n.add(self.slots())
        return n

# ----------------------------- formatting / decoding -----------------------------

def render_value(n: Node, db: ModuleDB) -> str:
    if n.kind == 'f32': return f"{n.value:.6g}"
    if n.kind == 'skill4': return str(n.value)
    if n.kind in ('bool','bool1'): return '1 / true' if n.value else '0 / false'
    if n.kind == 'string': return str(n.value)
    if n.kind == 'raw': return f"<{len(n.value)} bytes>"
    return str(n.value)

def decode_hint(n: Node, db: ModuleDB) -> str:
    path = n.path.lower()
    val = n.value
    try:
        iv = int(val)
    except Exception:
        iv = None
    if iv is not None:
        if 'troop_id' in path or 'giver_troop_id' in path:
            return db.get('troops', iv)
        if 'faction_id' in path or path.endswith('.faction_id'):
            return db.get('factions', iv)
        if 'party_template_id' in path:
            return db.get('party_templates', iv)
        if 'party_id' in path or 'party_1_id' in path or 'party_2_id' in path or 'attached_to_party_id' in path:
            return db.get('parties', iv)
        if 'item_kind_id' in path:
            return db.get('items', iv)
        if 'banner_map_icon_id' in path or 'map_icon_id' in path:
            return db.get('map_icons', iv)
    if n.kind == 'string':
        return decode_markup(str(val), db)[:500]
    return ''

def decode_markup(s: str, db: ModuleDB) -> str:
    def repl(m):
        kind, idx = m.group(1), int(m.group(2))
        mp = {'trp': 'troops', 'fac': 'factions', 'p': 'parties', 'itm':'items'}
        if kind == 'trp':
            return db.troop_name(idx)
        if kind == 'fac':
            return db.faction_name(idx)
        if kind == 'p':
            return db.party_name(idx)
        if kind == 'itm':
            arr = db.items
            if 0 <= idx < len(arr): return arr[idx].get('name') or arr[idx].get('ident')
        return m.group(0)
    return re.sub(r'<(trp|fac|p|itm)=(\d+)>', repl, s).replace('_', ' ')

def edit_parse(kind: str, text: str) -> Any:
    if kind == 'string': return text
    if kind in ('bool','bool1'):
        return text.strip().lower() in ('1','true','tak','yes','y')
    if kind == 'skill4': return int(text.strip(), 0)
    if kind in ('i32','u32','i64','u64'):
        return int(text.strip(), 0)
    if kind == 'f32': return float(text.strip().replace(',', '.'))
    raise ValueError(f"Pole typu {kind} nie jest edytowalne")



# ----------------------------- deep WFaS/OiM scanners -----------------------------

@dataclass
class DeepItem:
    kind_id: int
    flags: int
    offset: int

@dataclass
class DeepTroopRecord:
    index: int
    offset: int
    name: str
    slots_width: int
    slots_count: int
    attrs: List[int]
    profs: List[float]
    skills_raw: List[int]
    level: Optional[int] = None
    gold: Optional[int] = None
    experience: Optional[int] = None
    health: Optional[float] = None
    faction_id: Optional[int] = None
    inventory: List[DeepItem] = field(default_factory=list)
    equipped: List[DeepItem] = field(default_factory=list)
    reliable: bool = False
    note: str = ''

class DeepScanner:
    """Best-effort scanner for WFaS/OiM sections whose binary layout differs from public Warband.

    It does not pretend unknown bytes are known. It exposes stable values with original offsets
    and reports uncertain parts as scan notes. This is deliberately conservative for save safety.
    """
    def __init__(self, data: bytes, db: ModuleDB):
        self.data = data
        self.db = db

    def i32(self, off: int) -> int:
        return struct.unpack_from('<i', self.data, off)[0]
    def u32(self, off: int) -> int:
        return struct.unpack_from('<I', self.data, off)[0]
    def f32(self, off: int) -> float:
        return struct.unpack_from('<f', self.data, off)[0]

    def find_i32_offsets(self, value: int, start: int = 0, limit: Optional[int] = None) -> List[int]:
        pat = struct.pack('<i', value)
        end = len(self.data) if limit is None else min(len(self.data), limit)
        out: List[int] = []
        pos = start
        while pos < end:
            p = self.data.find(pat, pos, end)
            if p < 0:
                break
            out.append(p)
            pos = p + 1
        return out

    def score_troop_section(self, off: int) -> int:
        # off points at num_troops. Validate trp_player-like first record using the standard
        # WFaS prefix: slots, attributes, proficiencies and skills. The player has recognizable
        # attributes and proficiencies in normal ranges.
        try:
            if self.i32(off) != len(self.db.troops):
                return 0
            p = off + 4
            slots = self.i32(p)
            if not (0 <= slots <= 2048):
                return 0
            p8 = p + 4 + slots * 8
            attrs = [self.i32(p8 + i*4) for i in range(4)]
            profs = [self.f32(p8 + 16 + i*4) for i in range(7)]
            score = 1
            if all(0 <= a <= 100 for a in attrs): score += 10
            if all(math.isfinite(x) and 0 <= x <= 1000 for x in profs): score += 10
            if slots in (0, 1, 2, 7, 16, 256): score += 2
            return score
        except Exception:
            return 0

    def find_troop_section(self) -> Optional[int]:
        best = (0, None)
        for off in self.find_i32_offsets(len(self.db.troops), start=0x100000):
            sc = self.score_troop_section(off)
            if sc > best[0]:
                best = (sc, off)
        return best[1]

    def parse_player_troop_record(self) -> Optional[DeepTroopRecord]:
        off_count = self.find_troop_section()
        if off_count is None or not self.db.troops:
            return None
        off = off_count + 4
        try:
            p = off
            slots_count = self.i32(p); p += 4
            slots_width = 8
            p += slots_count * slots_width
            attrs = [self.i32(p+i*4) for i in range(4)]; p += 16
            profs = [self.f32(p+i*4) for i in range(7)]; p += 28
            skills = [self.u32(p+i*4) for i in range(6)]; p += 24
            # notes16 are standard here in the observed save: string, i32, i32, bool1
            for _ in range(16):
                ln = self.i32(p); p += 4
                if ln < 0 or ln > 10000: raise ValueError('bad troop note length')
                p += ln + 4 + 4 + 1
            # stable hero fields
            flags_off = p; p += 8
            site_off = p; p += 4
            skill_points_off = p; p += 4
            attr_points_off = p; p += 4
            prof_points_off = p; p += 4
            level = self.i32(p); p += 4
            gold = self.u32(p); p += 4
            xp = self.i32(p); p += 4
            hp = self.f32(p); p += 4
            fac = self.i32(p); p += 4
            inv: List[DeepItem] = []
            for _ in range(96):
                inv.append(DeepItem(self.i32(p), self.i32(p+4), p)); p += 8
            eq: List[DeepItem] = []
            for _ in range(10):
                eq.append(DeepItem(self.i32(p), self.i32(p+4), p)); p += 8
            name = self.db.troops[0].get('name') or self.db.troops[0].get('ident') or 'trp_player'
            return DeepTroopRecord(0, off, name, slots_width, slots_count, attrs, profs, skills, level, gold, xp, hp, fac, inv, eq, True, f'num_troops offset=0x{off_count:X}')
        except Exception as e:
            return DeepTroopRecord(0, off, self.db.troops[0].get('name','trp_player'), 8, 0, [], [], [], reliable=False, note=f'Nie udało się bezpiecznie sparsować gracza: {e}')

    def parse_multiplayer_troop_probe(self) -> Optional[DeepTroopRecord]:
        # In the tested OiM save the second troop begins after a 1-byte pad; it appears to use
        # 32-bit slot values. Decode only prefix/statistics and mark as probe.
        player = self.parse_player_troop_record()
        if not player:
            return None
        # find a nearby offset where slot_count=7 and next values look like the static MP profile.
        start = player.offset + 1000
        end = player.offset + 4000
        for off in range(start, min(end, len(self.data)-128)):
            try:
                slots = self.i32(off)
                if slots != 7:
                    continue
                p = off + 4 + slots * 4
                attrs = [self.i32(p+i*4) for i in range(4)]
                profs = [self.f32(p+16+i*4) for i in range(7)]
                if all(-1 <= a <= 100 for a in attrs) and all(math.isfinite(x) and -1e6 < x < 1e6 for x in profs):
                    name = self.db.troops[1].get('name') if len(self.db.troops) > 1 else 'troop 1'
                    return DeepTroopRecord(1, off, name, 4, slots, attrs, profs, [], reliable=False, note='Wykryty wariant 32-bitowych slotów/paddingu; prefix tylko informacyjnie')
            except Exception:
                pass
        return None


    def find_next_troop_prefix(self, start: int, end: int) -> Optional[int]:
        """Find the next plausible troop record prefix near a known boundary.

        Used only for padding/diagnostics. It accepts both the observed WFaS 32-bit-slot
        probe layout and the normal 64-bit-slot layout, and returns the first sane offset.
        """
        end = min(end, len(self.data) - 128)
        for off in range(max(0, start), max(0, end)):
            for width in (8, 4):
                try:
                    slots = self.i32(off)
                    if not (0 <= slots <= 4096):
                        continue
                    p = off + 4 + slots * width
                    attrs = [self.i32(p+i*4) for i in range(4)]
                    profs = [self.f32(p+16+i*4) for i in range(7)]
                    if all(-100 <= a <= 1000 for a in attrs) and all(math.isfinite(x) and -1000 <= x <= 5000 for x in profs):
                        return off
                except Exception:
                    pass
        return None

    def parse_troop_prefix_probes(self, max_probes: int = 80) -> List[DeepTroopRecord]:
        """Collect conservative troop prefix probes after the player record.

        Full troop records after trp_player use at least one WFaS/OiM variant. Instead of
        inventing full lengths, this exposes stable prefix statistics at plausible starts.
        These probes are intentionally read-only unless promoted to offset-backed nodes.
        """
        player = self.parse_player_troop_record()
        if not player:
            return []
        # Full player end: inventory/equipment plus face keys, renamed, optional names, class_no.
        p = player.equipped[-1].offset + 8 if player.equipped else player.offset
        try:
            p += 32
            renamed = self.i32(p); p += 4
            if renamed:
                for _ in range(2):
                    ln = self.i32(p)
                    if ln < 0 or ln > 10000:
                        raise ValueError('bad renamed player string')
                    p += 4 + ln
            p += 4
        except Exception:
            pass
        out: List[DeepTroopRecord] = []
        idx = 1
        scan_pos = p
        while idx < len(self.db.troops) and len(out) < max_probes and scan_pos < len(self.data) - 128:
            start = self.find_next_troop_prefix(scan_pos, scan_pos + 512)
            if start is None:
                break
            best = None
            for width in (8, 4):
                try:
                    slots = self.i32(start)
                    pp = start + 4 + slots * width
                    attrs = [self.i32(pp+i*4) for i in range(4)]; pp += 16
                    profs = [self.f32(pp+i*4) for i in range(7)]; pp += 28
                    if all(-100 <= a <= 1000 for a in attrs) and all(math.isfinite(x) and -1000 <= x <= 5000 for x in profs):
                        name = self.db.troops[idx].get('name') if idx < len(self.db.troops) else f'troop {idx}'
                        best = DeepTroopRecord(idx, start, name, width, slots, attrs, profs, [], reliable=False, note='prefix probe: slots/attrs/proficiencies only; full WFaS record length not assumed')
                        break
                except Exception:
                    pass
            if not best:
                scan_pos = start + 1
                continue
            out.append(best)
            # Move forward by a conservative prefix size, not by guessed full record length.
            scan_pos = start + 4 + max(0, best.slots_count) * best.slots_width + 16 + 28
            idx += 1
        return out

    def item_name(self, kind_id: int) -> str:
        if 0 <= kind_id < len(self.db.items):
            it = self.db.items[kind_id]
            return f"{it.get('name') or it.get('ident')} [{kind_id}]"
        if kind_id < 0:
            return '<pusty slot>'
        return f'item_kind_id={kind_id}'

    def scan_summary(self) -> Dict[str, Any]:
        troop_off = self.find_troop_section()
        item_candidates = self.find_i32_offsets(len(self.db.items), start=0x100000) if self.db.items else []
        return {
            'troop_section_offset': troop_off,
            'item_count_candidates': item_candidates[:20],
            'num_troops_expected': len(self.db.troops),
            'num_items_expected': len(self.db.items),
        }

# ----------------------------- GUI -----------------------------

class SaveEditorApp(tk.Tk):
    TAB_NAMES = [
        'Header', 'Factions', 'Settlements', 'Oddziały (NPC)', 'Player Party',
        'Global Variables', 'Quests', 'Game Log', 'Deep Scan', 'Raw Fields'
    ]

    def __init__(self):
        super().__init__()
        self.title(APP_TITLE)
        self.geometry('1500x900')
        self.minsize(1100, 650)
        self.db = ModuleDB()
        self.root_node: Optional[Node] = None
        self.save_path = ''
        self.module_path = ''
        self.raw_data = b''
        self.iid_to_node: Dict[str, Node] = {}
        self.iid_to_action: Dict[str, Tuple[str, Any]] = {}
        self.trees: Dict[str, ttk.Treeview] = {}
        self.search_var = tk.StringVar()
        self._build_ui()
        self.after(150, self.startup_dialog)

    # ---------- UI helpers ----------

    def _build_ui(self):
        top = ttk.Frame(self)
        top.pack(fill='x', padx=8, pady=6)
        ttk.Button(top, text='Otwórz folder gry/modułu + .sav', command=self.startup_dialog).pack(side='left')
        ttk.Button(top, text='Zapisz jako...', command=self.save_as).pack(side='left', padx=4)
        ttk.Button(top, text='Nadpisz .sav (z kopią .bak)', command=self.save_overwrite).pack(side='left')
        ttk.Button(top, text='Eksportuj JSON', command=self.export_json).pack(side='left', padx=4)
        ttk.Button(top, text='Raport dekodowania', command=self.show_report).pack(side='left')
        self.status = ttk.Label(top, text='Nie załadowano')
        self.status.pack(side='right')

        self.nb = ttk.Notebook(self)
        self.nb.pack(fill='both', expand=True, padx=6, pady=(0, 6))

        for tab in self.TAB_NAMES:
            frame = ttk.Frame(self.nb)
            self.nb.add(frame, text=tab)
            if tab == 'Raw Fields':
                self._build_raw_fields_tab(frame)
            elif tab == 'Game Log':
                self._build_game_log_tab(frame)
            else:
                cols = self._columns_for_tab(tab)
                self.trees[tab] = self._make_tree(frame, cols)
                self.trees[tab].bind('<Double-1>', self.on_tree_double_click)
                self.trees[tab].bind('<Return>', self.on_tree_double_click)

        self.nb.bind('<<NotebookTabChanged>>', lambda e: self.populate_current_tab())

    def _columns_for_tab(self, tab: str) -> List[Tuple[str, str, int]]:
        if tab == 'Header':
            return [('value','Wartość',300), ('type','Typ',90), ('offset','Offset',100), ('hint','Opis / dekodowanie',600)]
        if tab == 'Factions':
            return [('value','Wartość',180), ('offset','Offset',100), ('details','Szczegóły',720)]
        if tab == 'Settlements':
            return [('owner','Właściciel',260), ('position','Pozycja',170), ('count','Liczba',100), ('wounded','Ranni',100), ('details','Szczegóły',650)]
        if tab == 'Oddziały (NPC)':
            return [('owner','Frakcja / właściciel',260), ('position','Pozycja',170), ('count','Liczba',100), ('wounded','Ranni',100), ('details','Szczegóły',650)]
        if tab == 'Player Party':
            return [('type','Typ',170), ('count','Liczba',100), ('wounded','Ranni',100), ('details','Szczegóły',850)]
        if tab == 'Global Variables':
            return [('value','Wartość',220), ('offset','Offset',100), ('details','Szczegóły',800)]
        if tab == 'Quests':
            return [('status','Status',140), ('giver','Zleceniodawca',260), ('offset','Offset',100), ('details','Opis',820)]
        if tab == 'Deep Scan':
            return [('value','Wartość',260), ('offset','Offset',110), ('details','Szczegóły / pewność',900)]
        return [('value','Wartość',300), ('details','Szczegóły',700)]

    def _make_tree(self, parent: ttk.Frame, columns: List[Tuple[str, str, int]]) -> ttk.Treeview:
        wrapper = ttk.Frame(parent)
        wrapper.pack(fill='both', expand=True)
        tree = ttk.Treeview(wrapper, columns=[c[0] for c in columns], show='tree headings')
        tree.heading('#0', text='Nazwa / element')
        tree.column('#0', width=360, anchor='w', stretch=True)
        for key, title, width in columns:
            tree.heading(key, text=title)
            tree.column(key, width=width, anchor='w', stretch=True)
        y = ttk.Scrollbar(wrapper, orient='vertical', command=tree.yview)
        x = ttk.Scrollbar(wrapper, orient='horizontal', command=tree.xview)
        tree.configure(yscrollcommand=y.set, xscrollcommand=x.set)
        tree.grid(row=0, column=0, sticky='nsew')
        y.grid(row=0, column=1, sticky='ns')
        x.grid(row=1, column=0, sticky='ew')
        wrapper.columnconfigure(0, weight=1)
        wrapper.rowconfigure(0, weight=1)
        return tree

    def _build_game_log_tab(self, parent: ttk.Frame):
        info = ttk.Frame(parent)
        info.pack(fill='x')
        ttk.Label(info, text='Dwuklik edytuje cały game_log jako string. Poniżej lista odczytanych wpisów z tłumaczeniem tagów <trp>, <fac>, <p>, <itm>.').pack(side='left', padx=4, pady=4)
        self.trees['Game Log'] = self._make_tree(parent, [('raw','Surowy tekst',560), ('decoded','Po dekodowaniu ID',820)])
        self.trees['Game Log'].bind('<Double-1>', self.on_tree_double_click)

    def _build_raw_fields_tab(self, parent: ttk.Frame):
        bar = ttk.Frame(parent)
        bar.pack(fill='x', padx=4, pady=4)
        ttk.Label(bar, text='Szukaj pola/offsetu/wartości:').pack(side='left')
        ent = ttk.Entry(bar, textvariable=self.search_var)
        ent.pack(side='left', fill='x', expand=True, padx=4)
        ent.bind('<Return>', lambda e: self.populate_raw_fields())
        ttk.Button(bar, text='Filtruj', command=self.populate_raw_fields).pack(side='left')
        ttk.Button(bar, text='Pokaż stringi/hex', command=self.show_hex_window).pack(side='left', padx=4)
        self.trees['Raw Fields'] = self._make_tree(parent, [('kind','Typ',70), ('value','Wartość',260), ('offset','Offset',100), ('hint','Dekodowanie',650)])
        self.trees['Raw Fields'].bind('<Double-1>', self.on_tree_double_click)

    def _clear_tree(self, tab: str):
        tree = self.trees[tab]
        # Remove old mappings for this widget only. Treeview item IDs can repeat across tabs.
        prefix = f'{id(tree)}:'
        for key in list(self.iid_to_node):
            if key.startswith(prefix):
                del self.iid_to_node[key]
        for key in list(self.iid_to_action):
            if key.startswith(prefix):
                del self.iid_to_action[key]
        tree.delete(*tree.get_children())
        return tree

    def _tree_key(self, tree: ttk.Treeview, iid: str) -> str:
        return f'{id(tree)}:{iid}'

    def _insert(self, tree: ttk.Treeview, parent: str, text: str, values: Tuple[Any, ...], node: Optional[Node] = None, action: Optional[Tuple[str, Any]] = None, open: bool = False) -> str:
        iid = tree.insert(parent, 'end', text=text, values=values, open=open)
        key = self._tree_key(tree, iid)
        if node is not None:
            self.iid_to_node[key] = node
        if action is not None:
            self.iid_to_action[key] = action
        return iid

    # ---------- loading ----------

    def startup_dialog(self):
        module_path = filedialog.askdirectory(title='Wybierz główny folder gry/modułu z plikami TXT')
        if not module_path:
            return
        save_path = filedialog.askopenfilename(title='Wybierz plik .sav', filetypes=[('Mount & Blade save','*.sav'),('All files','*.*')])
        if not save_path:
            return
        self.load_all(module_path, save_path)

    def load_all(self, module_path: str, save_path: str):
        try:
            with open(save_path, 'rb') as f:
                self.raw_data = f.read()
            self.db.load(module_path, save_probe=self.raw_data)
            parser = SaveParser(self.db)
            self.root_node = parser.parse(self.raw_data)
            self.module_path, self.save_path = self.db.root, save_path
            extra = ''
            if self.root_node and not self.root_node.meta.get('parse_complete', False):
                extra = f" | częściowy parser, offset 0x{self.root_node.meta.get('parse_error_offset', 0):X}"
            resolved = '' if os.path.abspath(module_path) == os.path.abspath(self.db.root) else f" | moduł: {os.path.basename(self.db.root)}"
            self.status.config(text=f"{os.path.basename(save_path)} | {len(self.raw_data):,} B | troops {len(self.db.troops)} | factions {len(self.db.factions)} | parties {len(self.db.parties)} | CSV {len(self.db.translation_sources)} | lang {self.db.selected_language or '-'}{resolved}{extra}")
            if not (self.db.troops and self.db.factions and self.db.parties):
                messagebox.showwarning('Nie znaleziono pełnych plików modułu',
                    'Wybrany folder nie zawiera kompletu troops.txt / factions.txt / parties.txt, a autodetekcja nie znalazła właściwego modułu.\n\n'
                    'Zakładki Factions, Settlements, Oddziały i Player Party mogą być puste. Wybierz folder konkretnego modułu, np. .../Modules/Ogniem i Mieczem, nie sam folder gry.', parent=self)
            self.populate_all_tabs()
        except Exception as e:
            traceback.print_exc()
            messagebox.showerror('Błąd ładowania', f'{e}\n\nSzczegóły w konsoli.')

    def populate_all_tabs(self):
        for tab in self.TAB_NAMES:
            self.populate_tab(tab)

    def populate_current_tab(self):
        if not self.root_node:
            return
        tab = self.nb.tab(self.nb.select(), 'text')
        self.populate_tab(tab)

    def populate_tab(self, tab: str):
        if not self.root_node or tab not in self.trees:
            return
        if tab == 'Header':
            self.populate_header()
        elif tab == 'Factions':
            self.populate_factions()
        elif tab == 'Settlements':
            self.populate_settlements()
        elif tab == 'Oddziały (NPC)':
            self.populate_npc_parties()
        elif tab == 'Player Party':
            self.populate_player_party()
        elif tab == 'Global Variables':
            self.populate_globals()
        elif tab == 'Quests':
            self.populate_quests()
        elif tab == 'Game Log':
            self.populate_game_log()
        elif tab == 'Deep Scan':
            self.populate_deep_scan()
        elif tab == 'Raw Fields':
            self.populate_raw_fields()

    # ---------- lookup helpers ----------

    def _party_records(self) -> List[Node]:
        prs = self.root_node.find_child('party_records') if self.root_node else None
        return prs.children if prs else []

    def _party_node(self, rec: Node) -> Optional[Node]:
        return rec.find_child('party')

    def _party_id(self, rec: Node) -> int:
        return int(rec.child_value('id', -1))

    def _party_ident(self, p: Node, pid: int) -> str:
        ident = p.child_value('id', '') if p else ''
        if ident:
            return str(ident)
        if 0 <= pid < len(self.db.parties):
            return self.db.parties[pid].get('ident', '')
        return ''

    def _is_settlement_ident(self, ident: str) -> bool:
        return ident.startswith(('p_town_', 'p_castle_', 'p_village_'))

    def _party_owner_name(self, p: Node) -> str:
        fid = p.child_value('faction_id', -1)
        return self.db.faction_name(fid) if isinstance(fid, int) else str(fid)

    def _party_display_name(self, pid: int, save_name: str, party_ident: str = '') -> str:
        if 0 <= pid < len(self.db.parties):
            ident = self.db.parties[pid].get('ident','')
            static = self.db.parties[pid].get('name') or ident
            if ident.startswith(('p_town_', 'p_castle_', 'p_village_')):
                return static
        return save_name or party_ident or str(pid)

    def _stack_values(self, st: Node) -> Tuple[int, str, int, int, int]:
        tid = int(st.child_value('troop_id', -1))
        return tid, self.db.troop_name(tid), int(st.child_value('num_troops', 0)), int(st.child_value('num_wounded_troops', 0)), int(st.child_value('flags', 0))

    def _stack_summary(self, stacks: Optional[Node], limit: int = 6) -> str:
        if not stacks:
            return ''
        parts = []
        for st in stacks.children[:limit]:
            _, name, count, wounded, _ = self._stack_values(st)
            parts.append(f'{name}: {count}' + (f' ({wounded} rannych)' if wounded else ''))
        if len(stacks.children) > limit:
            parts.append(f'... +{len(stacks.children)-limit}')
        return '; '.join(parts)

    def _party_type_label(self, ident: str) -> str:
        if ident.startswith('p_town_'):
            return 'miasto'
        if ident.startswith('p_castle_'):
            return 'zamek/twierdza'
        if ident.startswith('p_village_'):
            return 'wieś'
        if ident == 'p_main_party':
            return 'drużyna gracza'
        return 'oddział'

    # ---------- tab population ----------

    def populate_header(self):
        tree = self._clear_tree('Header')
        h = self.root_node.find_child('header')
        if h:
            for c in h.children:
                self._insert(tree, '', c.name, (render_value(c, self.db), c.kind, f'0x{c.offset:X}', decode_hint(c, self.db)), c)
        for name in ['game_time','hour','day','week','month','year','num_global_variables','num_factions','num_party_records','num_troops','num_item_kinds']:
            n = self.root_node.find_child(name)
            if n:
                self._insert(tree, '', n.name, (render_value(n, self.db), n.kind, f'0x{n.offset:X}', decode_hint(n, self.db)), n)
        if not self.root_node.meta.get('parse_complete', False):
            self._insert(tree, '', 'UWAGA: parser częściowy', ('', '', '', self.root_node.meta.get('parse_error','')), None)

    def populate_factions(self):
        tree = self._clear_tree('Factions')
        fgrp = self.root_node.find_child('factions')
        parsed_by_index: Dict[int, Node] = {}
        if fgrp and fgrp.children:
            for i, f in enumerate(fgrp.children):
                parsed_by_index[i] = f

        if not self.db.factions and not parsed_by_index:
            self._insert(tree, '', 'Brak factions.txt i brak rozpoznanego bloku frakcji', ('', '', 'Wybierz folder modułu z factions.txt.'), None)
            return

        # Root 1: actual/static faction records.
        list_root = self._insert(tree, '', 'Frakcje', ('lista frakcji', '', 'rozwiń frakcję, aby zobaczyć pola i reputacje'), None, open=True)
        count = max(len(self.db.factions), len(parsed_by_index))
        for i in range(count):
            parsed = parsed_by_index.get(i)
            static = self.db.factions[i] if i < len(self.db.factions) else {'name': f'fac_{i}', 'ident': f'fac_{i}', 'color': ''}
            name = (parsed.child_value('name','') if parsed else '') or static.get('name') or static.get('ident')
            color = parsed.child_value('color', static.get('color','')) if parsed else static.get('color','')
            source = 'save + TXT/CSV' if parsed else 'TXT/CSV'
            fid = self._insert(tree, list_root, f'{i}: {name}', (source, f'kolor={color}', static.get('ident','')), parsed)
            if parsed:
                for field in ['name','renamed','color','unused']:
                    n = parsed.find_child(field)
                    if n:
                        self._insert(tree, fid, field, (render_value(n, self.db), f'0x{n.offset:X}', decode_hint(n, self.db) or 'dwuklik edytuje'), n)

        # Root 2: full relation/reputation matrix. Prefer save values when parsed,
        # otherwise show the static base relations from factions.txt.
        matrix_root = self._insert(tree, '', 'Wzajemna reputacja / relacje frakcja-frakcja', ('pełna macierz', '', 'wartości zwykle od -1.0 do +1.0; save edytowalny, TXT tylko informacyjny'), None, open=True)
        for i in range(count):
            src_name = self.db.faction_name(i) if i < len(self.db.factions) else f'frakcja {i}'
            parsed = parsed_by_index.get(i)
            rels_node = parsed.find_child('relations') if parsed else None
            row_root = self._insert(tree, matrix_root, f'{src_name}', ('wiersz reputacji', '', ''), rels_node, open=False)
            for j in range(count):
                dst_name = self.db.faction_name(j) if j < len(self.db.factions) else f'frakcja {j}'
                if rels_node and j < len(rels_node.children):
                    r = rels_node.children[j]
                    self._insert(tree, row_root, f'→ {dst_name}', (f'{float(r.value):.3f}', f'0x{r.offset:X}', 'z save; dwuklik edytuje'), r)
                else:
                    val = None
                    if i < len(self.db.faction_relations) and j < len(self.db.faction_relations[i]):
                        val = self.db.faction_relations[i][j]
                    shown = '' if val is None else f'{val:.3f}'
                    self._insert(tree, row_root, f'→ {dst_name}', (shown, 'TXT', 'bazowa relacja z factions.txt; informacyjnie'), None)

    def populate_settlements(self):
        tree = self._clear_tree('Settlements')
        if not self.db.parties:
            self._insert(tree, '', 'Brak parties.txt', ('', '', '', '', 'Wybierz folder modułu zawierający parties.txt; bez tego nie da się zmapować settlementów.'), None)
            return
        seen = set()
        for rec in self._party_records():
            if rec.child_value('valid', 1) != 1:
                continue
            pid = self._party_id(rec)
            p = self._party_node(rec)
            if not p:
                continue
            ident = self._party_ident(p, pid)
            if not self._is_settlement_ident(ident):
                continue
            seen.add(pid)
            name = self._party_display_name(pid, p.child_value('name',''), ident)
            stacks = p.find_child('stacks')
            total = sum(int(st.child_value('num_troops', 0)) for st in stacks.children) if stacks else 0
            wounded_total = sum(int(st.child_value('num_wounded_troops', 0)) for st in stacks.children) if stacks else 0
            pos = f"x={p.child_value('position_x', 0):.2f}, y={p.child_value('position_y', 0):.2f}"
            parent = self._insert(tree, '', f'{pid}: {name}', (self._party_owner_name(p), pos, total, wounded_total, f'{self._party_type_label(ident)} | {ident} | stacków={p.child_value("num_stacks",0)}'), p, open=False)
            # Details under settlement
            for field in ['faction_id','position_x','position_y','initial_position_x','initial_position_y','morale','hunger','attached_to_party_id','banner_map_icon_id']:
                n = p.find_child(field)
                if n:
                    self._insert(tree, parent, field, ('', '', render_value(n, self.db), '', decode_hint(n, self.db)), n)
            if stacks:
                gpar = self._insert(tree, parent, 'Garnizon / lista jednostek', ('', '', total, wounded_total, 'rozwiń, dwuklik edytuje liczby stacka'), stacks, open=False)
                for st in stacks.children:
                    tid, tname, count, wounded, flags = self._stack_values(st)
                    self._insert(tree, gpar, tname, ('jednostka', f'troop_id={tid}', count, wounded, f'flags={flags} | {st.path}'), st, ('edit_stack', st))
        # Static fallback for settlements not found in save scan.
        for pinfo in self.db.parties:
            pid = int(pinfo.get('id', -1))
            ident = pinfo.get('ident','')
            if pid in seen or not self._is_settlement_ident(ident):
                continue
            self._insert(tree, '', f'{pid}: {pinfo.get("name", ident)}', ('brak w rozpoznanym party_records', '', '', '', f'statycznie z parties.txt/CSV | {ident}'), None)

    def _is_probably_npc_party(self, p: Node, ident: str, stacks: Optional[Node]) -> bool:
        if not stacks or not stacks.children:
            return False
        # Lord/companion/NPC parties usually contain at least one hero stack.
        for st in stacks.children:
            tid = int(st.child_value('troop_id', -1))
            if 0 <= tid < len(self.db.troops) and self.db.troops[tid].get('hero'):
                return True
        # Keep named non-template parties, but avoid temp bookkeeping parties and cattle/bandits.
        bad_prefixes = ('p_temp', 'p_spawn', 'p_cattle', 'p_zendar', 'p_bridge')
        if ident.startswith(bad_prefixes):
            return False
        return bool(p.child_value('name', '').strip()) and not ident.startswith(('p_looters','p_bandit','p_deserters'))

    def populate_npc_parties(self):
        tree = self._clear_tree('Oddziały (NPC)')
        if not self.db.troops:
            self._insert(tree, '', 'Brak troops.txt', ('', '', '', '', 'Wybierz folder modułu zawierający troops.txt; bez tego nie da się przetłumaczyć NPC/jednostek.'), None)
            return

        npc_root = self._insert(tree, '', 'Dynamiczne oddziały NPC/lordów na mapie', ('z party_records save’a', '', '', '', 'rozwiń oddział; stacki są edytowalne dwuklikiem'), None, open=True)
        other_root = self._insert(tree, '', 'Inne dynamiczne oddziały z mapy', ('karawany/bandyci/techniczne', '', '', '', 'pokazywane osobno, żeby nie mieszać z lordami/NPC'), None, open=False)
        npc_count = 0
        other_count = 0
        for rec in self._party_records():
            if rec.child_value('valid', 1) != 1:
                continue
            pid = self._party_id(rec)
            p = self._party_node(rec)
            if not p:
                continue
            ident = self._party_ident(p, pid)
            if self._is_settlement_ident(ident) or ident == 'p_main_party':
                continue
            stacks = p.find_child('stacks')
            if not stacks or not stacks.children:
                continue
            is_npc = self._is_probably_npc_party(p, ident, stacks)
            parent_root = npc_root if is_npc else other_root
            if is_npc:
                npc_count += 1
            else:
                other_count += 1
            name = self._party_display_name(pid, p.child_value('name',''), ident)
            total = sum(int(st.child_value('num_troops', 0)) for st in stacks.children)
            wounded_total = sum(int(st.child_value('num_wounded_troops', 0)) for st in stacks.children)
            pos = f"x={p.child_value('position_x', 0):.2f}, y={p.child_value('position_y', 0):.2f}"
            hero_names = []
            for st in stacks.children:
                tid = int(st.child_value('troop_id', -1))
                if 0 <= tid < len(self.db.troops) and self.db.troops[tid].get('hero'):
                    hero_names.append(self.db.troop_name(tid))
            details = f'{ident} | stacków={len(stacks.children)}'
            if hero_names:
                details += ' | hero: ' + ', '.join(hero_names[:3])
            parent = self._insert(tree, parent_root, f'{pid}: {name}', (self._party_owner_name(p), pos, total, wounded_total, details), p, open=False)
            for field in ['faction_id','position_x','position_y','morale','hunger','attached_to_party_id','banner_map_icon_id']:
                n = p.find_child(field)
                if n:
                    self._insert(tree, parent, field, ('pole', '', render_value(n, self.db), '', decode_hint(n, self.db)), n)
            stacks_parent = self._insert(tree, parent, 'Jednostki w oddziale', ('lista stacków', '', total, wounded_total, 'dwuklik na jednostkę edytuje liczby'), stacks, open=False)
            for st in stacks.children:
                tid, tname, count, wounded, flags = self._stack_values(st)
                self._insert(tree, stacks_parent, tname, ('stack', f'troop_id={tid}', count, wounded, f'flags={flags} | {st.path}'), st, ('edit_stack', st))

        # Update group labels with counts for readability.
        tree.item(npc_root, values=(f'{npc_count} oddziałów', '', '', '', 'NPC/lordowie rozpoznani po hero stackach albo nazwie'))
        tree.item(other_root, values=(f'{other_count} oddziałów', '', '', '', 'pozostałe party z mapy'))

        # Static hero/NPC troop fallback, useful if dynamic party scanner is incomplete.
        tg = self.root_node.find_child('troops')
        static_parent = self._insert(tree, '', 'Postacie hero/NPC z troops.txt/save', ('lista statyczna + zapisane statystyki', '', '', '', 'osobno od oddziałów mapowych'), None, open=False)
        heroes = [i for i,t in enumerate(self.db.troops) if t.get('hero')]
        for i in heroes[:500]:
            trp_node = tg.children[i] if tg and i < len(tg.children) else None
            tinfo = self.db.troops[i]
            details = ''
            if trp_node:
                fac = trp_node.child_value('faction_id', None)
                details = f"lvl={trp_node.child_value('level','?')} hp={trp_node.child_value('health','?')}"
                if fac is not None:
                    details += f" | faction={self.db.faction_name(fac)}"
            hero_row = self._insert(tree, static_parent, f'{i}: {tinfo.get("name")}', ('hero/NPC', '', '', '', details), trp_node, open=False)
            if trp_node:
                for fld in ['level','health','gold','experience','faction_id','skill_points','attribute_points','proficiency_points']:
                    n = trp_node.find_child(fld)
                    if n:
                        self._insert(tree, hero_row, fld, ('pole', '', render_value(n,self.db), '', decode_hint(n,self.db)), n)
                eq = trp_node.find_child('equipped_items')
                if eq:
                    eq_root = self._insert(tree, hero_row, 'Założone / equipped', ('ekwipunek', '', '', '', 'itemy aktualnie założone; rozwiń'), eq, open=False)
                    self._insert_items_under(tree, eq_root, eq)
                inv = trp_node.find_child('inventory_items')
                if inv:
                    inv_root = self._insert(tree, hero_row, 'Ekwipunek / inventory', ('ekwipunek', '', '', '', 'ekwipunek z save; puste sloty pominięte'), inv, open=False)
                    self._insert_items_under(tree, inv_root, inv)

    def _item_display_name(self, item_node: Node) -> str:
        item_id = int(item_node.child_value('item_kind_id', -1))
        if item_id < 0:
            return 'pusty slot'
        if 0 <= item_id < len(self.db.items):
            obj = self.db.items[item_id]
            return f"{obj.get('name') or obj.get('ident')} [{item_id}]"
        return f'nieznany item_kind_id={item_id}'

    def _insert_items_under(self, tree: ttk.Treeview, parent: str, items_node: Node):
        for item in items_node.children:
            item_id = int(item.child_value('item_kind_id', -1))
            if item_id < 0:
                continue
            flags = item.child_value('item_flags', 0)
            row = self._insert(tree, parent, self._item_display_name(item), ('item', f'item_kind_id={item_id}', '', '', f'flags={flags} | {item.path}'), item, open=False)
            for fld in ['item_kind_id', 'item_flags']:
                n = item.find_child(fld)
                if n:
                    self._insert(tree, row, fld, ('pole', '', render_value(n,self.db), '', decode_hint(n,self.db)), n)

    def populate_player_party(self):
        tree = self._clear_tree('Player Party')
        if not self.db.parties:
            self._insert(tree, '', 'Brak parties.txt', ('info', '', '', 'Wybierz właściwy folder modułu z plikami TXT.'), None)
            return
        main = None
        for rec in self._party_records():
            if self._party_id(rec) == 0:
                main = self._party_node(rec)
                break
        if not main:
            self._insert(tree, '', 'Nie znaleziono p_main_party', ('info', '', '', 'Parser/scanner nie znalazł drużyny gracza'), None)
            return
        stacks = main.find_child('stacks')
        name = main.child_value('name','Main Party')
        pos = f"x={main.child_value('position_x', 0):.2f}, y={main.child_value('position_y', 0):.2f}"
        total = sum(int(st.child_value('num_troops', 0)) for st in stacks.children) if stacks else 0
        wounded_total = sum(int(st.child_value('num_wounded_troops', 0)) for st in stacks.children) if stacks else 0
        parent = self._insert(tree, '', name, ('drużyna gracza', total, wounded_total, f'{pos} | {self._party_owner_name(main)}'), main, open=True)
        for field in ['faction_id','position_x','position_y','morale','hunger','extra_text']:
            n = main.find_child(field)
            if n:
                self._insert(tree, parent, field, ('pole', render_value(n,self.db), '', decode_hint(n,self.db)), n)
        if stacks:
            for st in stacks.children:
                tid, tname, count, wounded, flags = self._stack_values(st)
                self._insert(tree, parent, tname, ('stack', count, wounded, f'troop_id={tid} | flags={flags} | dwuklik edytuje liczby'), st, ('edit_stack', st))

    def populate_globals(self):
        tree = self._clear_tree('Global Variables')
        gv = self.root_node.find_child('global_variables')
        if not gv:
            return
        for n in gv.children:
            self._insert(tree, '', n.name, (render_value(n, self.db), f'0x{n.offset:X}', 'i64 global variable, dwuklik edytuje'), n)

    def populate_quests(self):
        tree = self._clear_tree('Quests')
        qs = self.root_node.find_child('quests')
        if not qs:
            # static fallback
            for q in self.db.quests:
                self._insert(tree, '', f"{q['id']}: {q['name']}", ('statyczne TXT/CSV', '', '', q.get('ident','')), None)
            return
        for i,q in enumerate(qs.children):
            static = self.db.quests[i]['name'] if i < len(self.db.quests) else q.name
            title = q.child_value('title','') or static
            status = q.child_value('progression','')
            giver = q.child_value('giver','') or self.db.troop_name(q.child_value('giver_troop_id', -1))
            parent = self._insert(tree, '', f'{i}: {title}', (status, giver, '', q.child_value('text','')), q, open=False)
            for fld in ['progression','giver_troop_id','number','start_date','title','text','giver']:
                n = q.find_child(fld)
                if n:
                    self._insert(tree, parent, fld, (render_value(n,self.db), decode_hint(n,self.db), f'0x{n.offset:X}', 'dwuklik edytuje'), n)

    def populate_game_log(self):
        tree = self._clear_tree('Game Log')
        gl = self.root_node.find_child('game_log')
        if not gl:
            return
        self._insert(tree, '', 'game_log - cały string', (gl.value[:500], decode_markup(str(gl.value), self.db)[:700]), gl)
        text = str(gl.value)
        # W save log often uses | separators and markup tags.
        tokens = [x for x in re.split(r'[|\n]+', text) if x.strip()]
        for k, token in enumerate(tokens[:2000]):
            self._insert(tree, '', f'{k:04d}', (token[:560], decode_markup(token, self.db)[:820]), None)

    def populate_raw_fields(self):
        tree = self._clear_tree('Raw Fields')
        if not self.root_node:
            return
        q = self.search_var.get().strip().lower()
        for n in self.root_node.leaves():
            dec = decode_hint(n, self.db)
            path = n.path
            off = f'0x{n.offset:X}' if n.offset >= 0 else ''
            if q and q not in path.lower() and q not in str(n.value).lower() and q not in dec.lower() and q not in off.lower():
                continue
            self._insert(tree, '', path, (n.kind, render_value(n,self.db), off, dec), n)



    def populate_deep_scan(self):
        tree = self._clear_tree('Deep Scan')
        scanner = DeepScanner(self.raw_data, self.db)
        summary = scanner.scan_summary()
        root = self._insert(tree, '', 'Status reverse engineeringu', ('', '', 'Sekcje pewne mają offsety; sekcje niepewne są oznaczone jako probe/raw.'), None, open=True)
        err = self.root_node.meta.get('parse_error','') if self.root_node else ''
        self._insert(tree, root, 'Pełny parser', ('OK' if self.root_node and self.root_node.meta.get('parse_complete') else 'częściowy', f"0x{self.root_node.meta.get('parse_error_offset', 0):X}" if self.root_node else '', err), None)
        toff = summary.get('troop_section_offset')
        self._insert(tree, root, 'Kandydat sekcji troops', (summary.get('num_troops_expected'), f"0x{toff:X}" if toff else '-', 'wykryty przez num_troops + walidację trp_player'), None)
        self._insert(tree, root, 'Kandydaci num_item_kinds', (summary.get('num_items_expected'), ', '.join(f"0x{x:X}" for x in summary.get('item_count_candidates', [])[:8]), 'kilka wystąpień liczby itemów; pełna granica wymaga dalszej walidacji po troops'), None)

        player = scanner.parse_player_troop_record()
        deep_grp = self.root_node.find_child('deep_scanned_player_troop') if self.root_node else None
        if player:
            pnode = self._insert(tree, '', f'Troop 0 / gracz: {player.name}', (f'lvl={player.level} hp={player.health} gold={player.gold}', f'0x{player.offset:X}', player.note or 'pewny prefix + inventory/equipped'), deep_grp, open=True)
            # Offset-backed stat leaves from the synthetic deep scan group are editable here.
            for group_name, label, hint in [
                ('attributes', 'Atrybuty', 'STR/AGI/INT/CHA; dwuklik na konkretnym polu edytuje'),
                ('proficiencies', 'Proficiencies', 'one/two/pole/bow/crossbow/throw/firearms; dwuklik edytuje'),
                ('skills_raw_uint32', 'Skills raw uint32', 'surowe słowa skill bits; edytuj tylko jeśli wiesz co robisz'),
                ('skills_decoded', 'Skills decoded', 'rozpakowane skille 0..15; edycja zmienia właściwe 4 bity w skills_raw_uint32'),
            ]:
                g = deep_grp.find_child(group_name) if deep_grp else None
                groot = self._insert(tree, pnode, label, ('', '', hint), g, open=False)
                if g:
                    for leaf in g.children:
                        self._insert(tree, groot, leaf.name, (render_value(leaf,self.db), f'0x{leaf.offset:X}', 'edytowalne'), leaf)
            for fld in ['skill_points','attribute_points','proficiency_points','level','gold','experience','health','faction_id','renamed','class_no']:
                n = deep_grp.find_child(fld) if deep_grp else None
                if n:
                    self._insert(tree, pnode, fld, (render_value(n,self.db), f'0x{n.offset:X}', decode_hint(n,self.db) or 'edytowalne'), n)

            face_nodes = deep_grp.find_child('face_keys') if deep_grp else None
            if face_nodes:
                froot = self._insert(tree, pnode, 'Face keys', ('4 x u64', '', 'wygląd twarzy gracza; edytowalne jako surowe u64'), face_nodes, open=False)
                for leaf in face_nodes.children:
                    self._insert(tree, froot, leaf.name, (render_value(leaf,self.db), f'0x{leaf.offset:X}', 'edytowalne'), leaf)

            eq_nodes = deep_grp.find_child('equipped_items') if deep_grp else None
            eqroot = self._insert(tree, pnode, 'Założone / equipped', ('10 slotów', '', 'dwuklik na item edytuje item_kind_id i flags'), eq_nodes, open=False)
            for i, it in enumerate(player.equipped):
                item_node = eq_nodes.children[i] if eq_nodes and i < len(eq_nodes.children) else None
                if it.kind_id >= 0 or i < 10:
                    row = self._insert(tree, eqroot, f'{i:02d}: {scanner.item_name(it.kind_id)}', (f'flags={it.flags}', f'0x{it.offset:X}', 'dwuklik edytuje; rozwiń, aby edytować osobne pola'), item_node, ('edit_item', item_node) if item_node else None, open=False)
                    if item_node:
                        for fld in ['item_kind_id','item_flags']:
                            n = item_node.find_child(fld)
                            if n:
                                self._insert(tree, row, fld, (render_value(n,self.db), f'0x{n.offset:X}', decode_hint(n,self.db) or 'edytowalne'), n)
            inv_nodes = deep_grp.find_child('inventory_items') if deep_grp else None
            invroot = self._insert(tree, pnode, 'Ekwipunek / inventory', ('96 slotów', '', 'dwuklik na item edytuje; pokazuję niepuste oraz pierwsze puste sloty'), inv_nodes, open=False)
            shown = 0
            for i, it in enumerate(player.inventory):
                if it.kind_id >= 0 or shown < 12:
                    item_node = inv_nodes.children[i] if inv_nodes and i < len(inv_nodes.children) else None
                    row = self._insert(tree, invroot, f'{i:02d}: {scanner.item_name(it.kind_id)}', (f'flags={it.flags}', f'0x{it.offset:X}', 'dwuklik edytuje; rozwiń, aby edytować osobne pola'), item_node, ('edit_item', item_node) if item_node else None, open=False)
                    if item_node:
                        for fld in ['item_kind_id','item_flags']:
                            n = item_node.find_child(fld)
                            if n:
                                self._insert(tree, row, fld, (render_value(n,self.db), f'0x{n.offset:X}', decode_hint(n,self.db) or 'edytowalne'), n)
                    shown += 1
            if shown < len(player.inventory):
                self._insert(tree, invroot, '...', ('', '', f'ukryto {len(player.inventory)-shown} pustych/nieistotnych slotów'), None)

        probes = scanner.parse_troop_prefix_probes(max_probes=80)
        if probes:
            pr_root = self._insert(tree, '', 'Troop prefix probes po graczu', (len(probes), '', 'read-only: wykryte początki/prefixy, bez pewnego końca rekordu'), None, open=False)
            for probe in probes:
                q = self._insert(tree, pr_root, f'{probe.index}: {probe.name}', (f'slots={probe.slots_count}, slot_width={probe.slots_width}', f'0x{probe.offset:X}', probe.note), None, open=False)
                self._insert(tree, q, 'Atrybuty', (', '.join(map(str, probe.attrs)), '', 'STR/AGI/INT/CHA z prefixu'), None)
                self._insert(tree, q, 'Proficiencies', (', '.join(f'{x:.1f}' for x in probe.profs), '', 'prefix probe'), None)

        prs = self.root_node.find_child('party_records') if self.root_node else None
        if prs:
            pr = self._insert(tree, '', 'Party records', (len(prs.children), '', 'odzyskane po identyfikatorach p_*; stacki mają prawdziwe offsety i są edytowalne'), prs, open=False)
            known = sum(1 for r in prs.children if r.find_child('party'))
            self._insert(tree, pr, 'Rozpoznane rekordy party', (known, '', 'settlements/player party/oddziały korzystają z tej grupy'), None)


    # ---------- editing ----------

    def on_tree_double_click(self, event=None):
        widget = event.widget if event is not None else self.focus_get()
        if not isinstance(widget, ttk.Treeview):
            return
        sel = widget.selection()
        if not sel:
            return
        iid = sel[0]
        key = self._tree_key(widget, iid)
        action = self.iid_to_action.get(key)
        if action and action[0] == 'edit_stack':
            self.edit_stack(action[1])
            self.populate_current_tab()
            return
        if action and action[0] == 'edit_item':
            self.edit_item(action[1])
            self.populate_current_tab()
            return
        n = self.iid_to_node.get(key)
        if not n:
            return
        if n.children:
            # Expand/collapse groups rather than silently doing nothing.
            widget.item(iid, open=not widget.item(iid, 'open'))
            return
        if self.edit_node(n):
            self.populate_current_tab()

    def edit_stack(self, st: Node):
        tid, tname, count, wounded, flags = self._stack_values(st)
        top = tk.Toplevel(self)
        top.title(f'Edytuj stack: {tname}')
        top.transient(self)
        top.grab_set()
        ttk.Label(top, text=f'{tname}\ntroop_id={tid}').grid(row=0, column=0, columnspan=2, padx=10, pady=8, sticky='w')
        ttk.Label(top, text='Liczba:').grid(row=1, column=0, padx=10, pady=4, sticky='e')
        e_count = ttk.Entry(top, width=14); e_count.insert(0, str(count)); e_count.grid(row=1, column=1, padx=10, pady=4, sticky='w')
        ttk.Label(top, text='Ranni:').grid(row=2, column=0, padx=10, pady=4, sticky='e')
        e_wounded = ttk.Entry(top, width=14); e_wounded.insert(0, str(wounded)); e_wounded.grid(row=2, column=1, padx=10, pady=4, sticky='w')
        def ok():
            try:
                new_count = int(e_count.get().strip(), 0)
                new_wounded = int(e_wounded.get().strip(), 0)
                if new_count < 0 or new_wounded < 0:
                    raise ValueError('Liczby nie mogą być ujemne')
                st.find_child('num_troops').value = new_count
                st.find_child('num_wounded_troops').value = new_wounded
                top.destroy()
            except Exception as e:
                messagebox.showerror('Błąd', str(e), parent=top)
        btns = ttk.Frame(top); btns.grid(row=3, column=0, columnspan=2, pady=10)
        ttk.Button(btns, text='OK', command=ok).pack(side='left', padx=4)
        ttk.Button(btns, text='Anuluj', command=top.destroy).pack(side='left', padx=4)
        e_count.focus_set()
        self.wait_window(top)

    def edit_item(self, item_node: Node):
        if not item_node:
            return
        kind_n = item_node.find_child('item_kind_id')
        flags_n = item_node.find_child('item_flags')
        if not kind_n or not flags_n:
            messagebox.showinfo('Nieedytowalne', 'Ten item nie ma pewnych offsetów item_kind_id/item_flags.')
            return
        kind_id = int(kind_n.value)
        top = tk.Toplevel(self)
        top.title(f'Edytuj item: {self._item_display_name(item_node)}')
        top.transient(self)
        top.grab_set()
        ttk.Label(top, text=f'{self._item_display_name(item_node)}\nOffset: 0x{kind_n.offset:X}').grid(row=0, column=0, columnspan=2, padx=10, pady=8, sticky='w')
        ttk.Label(top, text='item_kind_id:').grid(row=1, column=0, padx=10, pady=4, sticky='e')
        e_kind = ttk.Entry(top, width=18); e_kind.insert(0, str(kind_n.value)); e_kind.grid(row=1, column=1, padx=10, pady=4, sticky='w')
        ttk.Label(top, text='item_flags:').grid(row=2, column=0, padx=10, pady=4, sticky='e')
        e_flags = ttk.Entry(top, width=18); e_flags.insert(0, str(flags_n.value)); e_flags.grid(row=2, column=1, padx=10, pady=4, sticky='w')
        def ok():
            try:
                new_kind = int(e_kind.get().strip(), 0)
                new_flags = int(e_flags.get().strip(), 0)
                if new_kind < -1 or new_kind >= max(len(self.db.items) + 1000, 1000):
                    raise ValueError('item_kind_id wygląda poza zakresem modułu')
                kind_n.value = new_kind
                flags_n.value = new_flags
                top.destroy()
            except Exception as e:
                messagebox.showerror('Błąd', str(e), parent=top)
        btns = ttk.Frame(top); btns.grid(row=3, column=0, columnspan=2, pady=10)
        ttk.Button(btns, text='OK', command=ok).pack(side='left', padx=4)
        ttk.Button(btns, text='Anuluj', command=top.destroy).pack(side='left', padx=4)
        e_kind.focus_set()
        self.wait_window(top)

    def edit_node(self, n: Node) -> bool:
        if n.children or n.kind == 'raw':
            messagebox.showinfo('Nieedytowalne', 'To pole jest grupą albo surowym blokiem.')
            return False
        old = str(n.value)
        txt = simpledialog.askstring('Edytuj pole', f'{n.path}\nTyp: {n.kind}\nOffset: {f"0x{n.offset:X}" if n.offset >= 0 else "?"}\nObecnie: {render_value(n, self.db)}', initialvalue=old, parent=self)
        if txt is None:
            return False
        try:
            new_value = edit_parse(n.kind, txt)
            if new_value == n.value:
                return False
            if n.kind == 'skill4':
                if not (0 <= int(new_value) <= 15):
                    raise ValueError('Skill w save jest spakowany w 4 bitach, zakres 0..15')
                word_node = n.meta.get('word_node')
                shift = int(n.meta.get('bit_shift', 0))
                if word_node is None:
                    raise ValueError('Brak powiązanego słowa skills_raw_uint32')
                mask = 0xF << shift
                word_node.value = (int(word_node.value) & ~mask) | ((int(new_value) & 0xF) << shift)
                n.value = int(new_value)
                return True
            n.value = new_value
            return True
        except Exception as e:
            messagebox.showerror('Błąd wartości', str(e))
            return False

    # ---------- writing ----------

    def rebuild_bytes(self) -> bytes:
        if not self.root_node:
            raise ValueError('No save loaded')
        # In complete parse mode, rebuild the complete tree. In partial WFaS mode, splice changed
        # values into the original bytes. Splicing supports changed string length and shifts later
        # bytes/offsets accordingly.
        if self.root_node.meta.get('parse_complete', False):
            w = Writer(); w.write_node(self.root_node)
            return w.data()
        return self.patch_original_bytes_flexible()

    def _leaf_to_bytes(self, n: Node) -> bytes:
        if n.kind == 'i32': return struct.pack('<i', int(n.value))
        if n.kind == 'u32': return struct.pack('<I', int(n.value) & 0xFFFFFFFF)
        if n.kind == 'i64': return struct.pack('<q', int(n.value))
        if n.kind == 'u64': return struct.pack('<Q', int(n.value) & 0xFFFFFFFFFFFFFFFF)
        if n.kind == 'f32': return struct.pack('<f', float(n.value))
        if n.kind == 'bool': return struct.pack('<i', 1 if bool(n.value) else 0)
        if n.kind == 'bool1': return struct.pack('<B', 1 if bool(n.value) else 0)
        if n.kind == 'string':
            enc = str(n.value).encode('utf-8')
            return struct.pack('<i', len(enc)) + enc
        raise ValueError(f'Pole typu {n.kind} nie jest obsługiwane w patcherze: {n.path}')

    def patch_original_bytes_flexible(self) -> bytes:
        if not self.root_node:
            return self.raw_data
        modified: List[Node] = []
        by_offset: Dict[int, Node] = {}
        for n in self.root_node.leaves():
            if n.kind in ('raw','group','skill4') or n.offset < 0:
                continue
            if n.meta.get('original_value') != n.value:
                # Avoid duplicate heuristic/parsed aliases at same offset. The last chosen value wins.
                by_offset[n.offset] = n
        modified = [by_offset[k] for k in sorted(by_offset)]
        data = bytearray(self.raw_data)
        delta = 0
        shifts: List[Tuple[int, int]] = []
        for n in modified:
            new_b = self._leaf_to_bytes(n)
            if n.kind != 'string' and len(new_b) != n.size:
                raise ValueError(f'Zmiana rozmiaru pola niedozwolona dla typu {n.kind}: {n.path}')
            start = n.offset + delta
            end = start + n.size
            data[start:end] = new_b
            d = len(new_b) - n.size
            if d:
                shifts.append((n.offset + n.size, d))
                delta += d
                n.size = len(new_b)
        # Update offsets for current session after variable-length edits, so visible offsets are not stale.
        if shifts:
            for leaf in self.root_node.leaves():
                if leaf.offset < 0:
                    continue
                shift = sum(d for boundary, d in shifts if leaf.offset >= boundary)
                if shift:
                    leaf.offset += shift
        return bytes(data)


    def _mark_current_data_committed(self, data: bytes) -> None:
        # After saving, make subsequent saves relative to the new byte stream. This prevents
        # applying the same splice twice and keeps offsets stable after variable-length strings.
        self.raw_data = data
        if self.root_node:
            for leaf in self.root_node.leaves():
                if leaf.kind not in ('raw','group'):
                    leaf.meta['original_value'] = leaf.value

    def save_as(self):
        if not self.root_node:
            return
        path = filedialog.asksaveasfilename(title='Zapisz save jako', defaultextension='.sav', filetypes=[('Mount & Blade save','*.sav'),('All files','*.*')])
        if not path:
            return
        try:
            data = self.rebuild_bytes()
            with open(path, 'wb') as f:
                f.write(data)
            self._mark_current_data_committed(data)
            messagebox.showinfo('Zapisano', f'Zapisano {len(data):,} bajtów do:\n{path}')
        except Exception as e:
            messagebox.showerror('Błąd zapisu', str(e))

    def save_overwrite(self):
        if not self.root_node or not self.save_path:
            return
        if not messagebox.askyesno('Nadpisać?', 'Program zrobi kopię .bak i nadpisze oryginalny save. Kontynuować?'):
            return
        try:
            bak = self.save_path + '.bak'
            if not os.path.exists(bak):
                shutil.copy2(self.save_path, bak)
            data = self.rebuild_bytes()
            with open(self.save_path, 'wb') as f:
                f.write(data)
            self._mark_current_data_committed(data)
            messagebox.showinfo('Zapisano', f'Nadpisano save. Kopia: {bak}')
        except Exception as e:
            messagebox.showerror('Błąd zapisu', str(e))

    def export_json(self):
        if not self.root_node:
            return
        path = filedialog.asksaveasfilename(title='Eksportuj JSON', defaultextension='.json')
        if not path:
            return
        def conv(n: Node):
            if n.children:
                return {c.name: conv(c) for c in n.children}
            if n.kind == 'raw':
                return {'raw_hex': bytes(n.value).hex(), 'size': len(n.value)}
            return n.value
        with open(path, 'w', encoding='utf-8') as f:
            json.dump(conv(self.root_node), f, ensure_ascii=False, indent=2)
        messagebox.showinfo('Eksport', path)

    def show_report(self):
        messagebox.showinfo('Raport dekodowania', DECODE_REPORT)

    def show_hex_window(self):
        win = tk.Toplevel(self)
        win.title('Raw / hex / stringi')
        win.geometry('1100x750')
        bar = ttk.Frame(win); bar.pack(fill='x')
        text = tk.Text(win, wrap='none')
        y = ttk.Scrollbar(win, orient='vertical', command=text.yview)
        x = ttk.Scrollbar(win, orient='horizontal', command=text.xview)
        text.configure(yscrollcommand=y.set, xscrollcommand=x.set)
        text.pack(side='left', fill='both', expand=True)
        y.pack(side='right', fill='y')
        x.pack(side='bottom', fill='x')
        def put_hex():
            text.delete('1.0','end')
            data = self.raw_data[:65536]
            lines=[]
            for off in range(0, len(data), 16):
                chunk = data[off:off+16]
                hx = ' '.join(f'{b:02X}' for b in chunk)
                asc = ''.join(chr(b) if 32 <= b < 127 else '.' for b in chunk)
                lines.append(f'{off:08X}  {hx:<47}  {asc}')
            text.insert('1.0', '\n'.join(lines))
        def put_strings():
            text.delete('1.0','end')
            pat = re.compile(rb'[\x20-\x7E\x80-\xFF]{4,}')
            out=[]
            for m in pat.finditer(self.raw_data):
                b = m.group(0)
                try: s = b.decode('utf-8')
                except Exception:
                    try: s = b.decode('cp1250')
                    except Exception: s = b.decode('latin1', errors='replace')
                out.append(f'0x{m.start():08X}: {decode_markup(s, self.db)}')
                if len(out) > 5000:
                    out.append('... ucięto po 5000 stringach ...')
                    break
            text.insert('1.0', '\n'.join(out))
        ttk.Button(bar, text='Hex 64 KB', command=put_hex).pack(side='left', padx=4, pady=4)
        ttk.Button(bar, text='Stringi', command=put_strings).pack(side='left', padx=4, pady=4)
        put_hex()

DECODE_REPORT = """Co ten edytor dekoduje:
- nagłówek WRDR: wersja gry, wersja modułu, nazwa save'a, imię gracza, poziom, data;
- globalny stan gry: czas, data, trudność, seed, bieżące menu/misja, log gry;
- global variables z nazwami z variables.txt;
- triggery, simple_triggers, questy, info_pages, sites/scenes, map_tracks;
- frakcje: sloty, macierz relacji frakcja-frakcja, nazwa, kolor; w WFaS/OiM wariantowy ogon frakcji jest zachowywany jako raw;
- party_templates;
- party_records i party: ID, nazwa, frakcja/właściciel, koordynaty, morale, zachowanie, ikony, listy dołączonych party, notatki, sloty;
- stacki oddziałów/garnizonów: troop_id -> nazwa z troops.txt, liczba, ranni, flagi;
- dodatkowe informacje stacków gracza;
- map_event_records;
- troops/NPC/gracz: sloty, atrybuty, proficiency, surowe bloki skill bits, notatki, flags, level, punkty, złoto, XP, HP, faction, inventory/equipment, face keys;
- item kinds: sloty;
- raw/hex/stringi: cały plik pozostaje dostępny przez offsety i widok heksowy.

Czego nie dekoduje w pełni semantycznie:
- WFaS/OiM ma warianty party_records i troops; edytor pokazuje pewne pola z offsetami, a niepewne ogony jako raw/probe;
- znaczenia wszystkich slotów frakcji/party/troop/quest, bo są zależne od skryptów modułu;
- bitowego rozpakowania skill bits do 42 skillów w stu procentach bez dodatkowej walidacji silnika;
- dodawania/usuwania elementów list. Edytor zapisuje istniejącą strukturę i wartości, aby nie popsuć liczników;
- wszystkich niestandardowych modyfikacji save format, ale nieznany trailing bytes jest zachowywany jako raw.
"""


def main():
    app = SaveEditorApp()
    app.mainloop()

if __name__ == '__main__':
    main()
