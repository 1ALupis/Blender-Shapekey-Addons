bl_info = {
    "name": "Blender Shapekey Add-Ons",
    "author": "1ALupis",
    "version": (1, 7, 0),
    "blender": (3, 6, 0),
    "location": "Object Data Properties > Shape Keys",
    "description": "Organize, search/filter, group-tag, batch-rename, sort, and bulk-edit shapekeys.",
    "warning": "",
    "doc_url": "https://github.com/1ALupis/Blender-Shapekey-Addons",
    "tracker_url": "https://github.com/1ALupis/Blender-Shapekey-Addons/issues",
    "support": "COMMUNITY",
    "category": "Object",
}

__version__ = ".".join(map(str, bl_info.get("version", (0, 0, 0))))

import bpy
import json
import urllib.request
from urllib.parse import quote
import hashlib
import io
from pathlib import Path
import shutil
import tempfile
from threading import Thread
from queue import Empty, Queue
from zipfile import ZipFile
from contextlib import contextmanager
from array import array
from bpy.app.handlers import persistent
from bpy.types import Operator, Panel, PropertyGroup, UIList, AddonPreferences
import os, re
import time
from mathutils import Vector
from mathutils.kdtree import KDTree
from mathutils.bvhtree import BVHTree
from bpy.props import (
    BoolProperty,
    StringProperty,
    IntProperty,
    EnumProperty,
    FloatProperty,
    CollectionProperty,
    PointerProperty,
)

try:
    import tomllib as _toml
except Exception:
    _toml = None

_DBL_CLICK = {"object": 0, "name": "", "t": 0.0}
_DBL_THRESHOLD = 0.30

# =====================================================
# Helpers & state
# =====================================================

GITHUB_REPO = "1ALupis/Blender-Shapekey-Addons"
GITHUB_LATEST_API = f"https://api.github.com/repos/{GITHUB_REPO}/releases/latest"
GITHUB_RELEASES_URL = f"https://github.com/{GITHUB_REPO}/releases"
_UPDATE_MODULE = "Blender_Shapekey_Addons"
_UPDATE_EXTENSION_ID = "blender_shapekey_addons"
_UPDATE_LIMIT = 16 * 1024 * 1024
_UPDATE_RELEASE = None
_UPDATE_TIMER = None
_UPDATE_STATUS = ""

_ADDON_ID = __package__ or __name__.split(".", 1)[0]

_MANIFEST_VERSION_CACHE_STR = None

_FACE_TEMPLATE_KEYS = {
    "UE": [
        "EyeLookOut", "EyeLookIn", "EyeLookUp", "EyeLookDown",
        "EyeClosed",
        "EyeSquint",
        "EyeWide",
        "EyeDilation",
        "EyeConstrict",
        "BrowPinch",
        "BrowLowerer",
        "BrowInnerUp",
        "BrowOuterUp",
        "NoseSneer",
        "NasalDilation",
        "NasalConstrict",
        "CheekSquint",
        "CheekPuff",
        "CheekSuck",
        "JawOpen", "MouthClosed",
        "JawRight", "JawLeft", "JawForward", "JawBackward",
        "JawClench", "JawMandibleRaise",
        "LipSuckUpper",
        "LipSuckLower",
        "LipSuckCorner",
        "LipFunnelUpper",
        "LipFunnelLower",
        "LipPuckerUpper",
        "LipPuckerLower",
        "MouthUpperUp",
        "MouthLowerDown",
        "MouthUpperDeepen",
        "MouthUpper",
        "MouthLower",
        "MouthCornerPull",
        "MouthCornerSlant",
        "MouthFrown",
        "MouthStretch",
        "MouthDimple",
        "MouthRaiserUpper", "MouthRaiserLower",
        "MouthPress",
        "MouthTightener",
        "TongueOut",
        "TongueUp", "TongueDown", "TongueRight", "TongueLeft",
        "TongueRoll", "TongueBendDown", "TongueCurlUp",
        "TongueSquish", "TongueFlat",
        "TongueTwist",
    ],

    "ARKit": [
        "eyeBlinkLeft", "eyeLookDownLeft", "eyeLookInLeft", "eyeLookOutLeft",
        "eyeLookUpLeft", "eyeSquintLeft", "eyeWideLeft",
        "eyeBlinkRight", "eyeLookDownRight", "eyeLookInRight", "eyeLookOutRight",
        "eyeLookUpRight", "eyeSquintRight", "eyeWideRight",
        "jawForward", "jawLeft", "jawRight", "jawOpen",
        "mouthClose", "mouthFunnel", "mouthPucker",
        "mouthLeft", "mouthRight",
        "mouthSmileLeft", "mouthSmileRight",
        "mouthFrownLeft", "mouthFrownRight",
        "mouthDimpleLeft", "mouthDimpleRight",
        "mouthStretchLeft", "mouthStretchRight",
        "mouthRollLower", "mouthRollUpper",
        "mouthShrugLower", "mouthShrugUpper",
        "mouthPressLeft", "mouthPressRight",
        "mouthLowerDownLeft", "mouthLowerDownRight",
        "mouthUpperUpLeft", "mouthUpperUpRight",
        "browDownLeft", "browDownRight", "browInnerUp", "browOuterUpLeft", "browOuterUpRight",
        "cheekPuff", "cheekSquintLeft", "cheekSquintRight",
        "noseSneerLeft", "noseSneerRight",
        "tongueOut",
    ],

    "SRanipal": [
        "Eye_Left_Blink", "Eye_Left_Wide", "Eye_Left_squeeze",
        "Eye_Left_Down", "Eye_Left_Up", "Eye_Left_Left", "Eye_Left_Right",
        "Eye_Left_Look_Down", "Eye_Left_Look_Up",
        "Eye_Left_Dilation", "Eye_Left_Constrict",
        "Eye_Right_Blink", "Eye_Right_Wide", "Eye_Right_squeeze",
        "Eye_Right_Down", "Eye_Right_Up", "Eye_Right_Left", "Eye_Right_Right",
        "Eye_Right_Look_Down", "Eye_Right_Look_Up",
        "Eye_Right_Dilation", "Eye_Right_Constrict",
        "Cheek_Puff_Right", "Cheek_Puff_Left", "Cheek_Suck",
        "Jaw_Open", "Jaw_Forward", "Jaw_Left", "Jaw_Right",
        "Mouth_Ape_Shape",
        "Mouth_Upper_Up_Right", "Mouth_Upper_Up_Left",
        "Mouth_Lower_Down_Right", "Mouth_Lower_Down_Left",
        "Mouth_Upper_Inside", "Mouth_Lower_Inside",
        "Mouth_Upper_Overturn", "Mouth_Lower_Overturn",
        "Mouth_Pout",
        "Mouth_Smile_Right", "Mouth_Smile_Left",
        "Mouth_Sad_Right", "Mouth_Sad_Left",
        "Mouth_Lower_Overlay",
        "Tongue_LongStep1", "Tongue_LongStep2",
        "Tongue_Down", "Tongue_Up",
        "Tongue_Left", "Tongue_Right",
        "Tongue_Roll",
    ],

    "VRChatVisemes": [
        "vrc.v_sil", "vrc.v_pp", "vrc.v_ff", "vrc.v_th", "vrc.v_dd",
        "vrc.v_kk", "vrc.v_ch", "vrc.v_ss", "vrc.v_nn", "vrc.v_rr",
        "vrc.v_aa", "vrc.v_e", "vrc.v_ih", "vrc.v_oh", "vrc.v_ou",
    ],

    "MMDSimple": [
        "あ - a (Mouth)",
        "い - i (Mouth)",
        "う - u (Mouth)",
        "え - e (Mouth)",
        "お - o (Mouth)",
        "まばたき - Blink (Eyes)",
        "笑い - Happy Blink (Eyes)",
        "ウィンク - Wink Left (Eyes)",
        "ウィンク右 - Wink Right (Eyes)",
        "ウィンク２ - Wink Left 2 (Eyes)",
        "ｳｨﾝｸ２右 - Wink Right 2 (Eyes)",
        "真面目 - Serious (Brows)",
        "困る - Trouble (Brows)",
        "にこり - Happy (Brows)",
        "怒り - Angry (Brows)",
        "上 - Up (Brows)",
        "下 - Down (Brows)",
    ],

    "MMDFull": [
        "まばたき - Blink",
        "笑い - Smile",
        "ウィンク - Wink",
        "ウィンク右 - Wink-a",
        "ウィンク２ - Wink-b",
        "ｳｨﾝｸ２右 - Wink-c",
        "なごみ - Howawa",
        "はぅ - > <",
        "びっくり - Ha!!!",
        "じと目 - Jito-eye",
        "ｷﾘｯ - Kiri-eye",
        "はちゅ目 - O O",
        "星目 - EyeStar",
        "はぁと - EyeHeart",
        "瞳小 - EyeSmall",
        "瞳縦潰れ - EyeSmall-v",
        "光下 - EyeUnderli",
        "恐ろしい子！ - EyeFunky",
        "ハイライト消 - EyeHi-off",
        "映り込み消 - EyeRef-off",
        "喜び - Joy",
        "わぉ?! - Wao?!",
        "なごみω - Howawa ω",
        "悲しむ - Wail",
        "敵意 - Hostility",
        "あ - a",
        "い - i",
        "う - u",
        "え - e",
        "お - o",
        "あ２ - a 2",
        "ん - n",
        "▲ - Mouse_1",
        "∧ - Mouse_2",
        "□ - □",
        "ワ - Wa",
        "ω - Omega",
        "ω□ - ω□",
        "にやり - Niyari",
        "にやり２ - Niyari2",
        "にっこり - Smile",
        "ぺろっ - Pero",
        "てへぺろ - Bero-tehe",
        "てへぺろ２ - Bero-tehe2",
        "口角上げ - MouseUP",
        "口角下げ - MouseDW",
        "口横広げ - MouseWD",
        "歯無し上 - ToothAnon",
        "歯無し下 - ToothBnon",
        "真面目 - Serious",
        "困る - Trouble",
        "にこり - Smily",
        "怒り - Get angry",
        "上 - UP",
        "下 - Down",
    ],
}

def _manifest_path():
    pkg_dir = os.path.dirname(os.path.abspath(__file__))
    p = os.path.join(pkg_dir, "blender_manifest.toml")
    return p if os.path.isfile(p) else None

def _manifest_version_str():
    """Return exact version string from blender_manifest.toml (e.g. '1.3.0-pre1'), or ''."""
    global _MANIFEST_VERSION_CACHE_STR
    if _MANIFEST_VERSION_CACHE_STR is not None:
        return _MANIFEST_VERSION_CACHE_STR

    path = _manifest_path()
    if not path:
        _MANIFEST_VERSION_CACHE_STR = ""
        return _MANIFEST_VERSION_CACHE_STR

    try:
        with open(path, "rb") as f:
            if _toml:
                data = _toml.load(f)
                v = (data.get("version")
                     or (data.get("addon") or {}).get("version")
                )
                _MANIFEST_VERSION_CACHE_STR = str(v or "").strip()
            else:
                raw = f.read().decode("utf-8", "ignore")
                m = re.search(r'^\s*version\s*=\s*"([^"]+)"\s*$', raw, flags=re.M)
                _MANIFEST_VERSION_CACHE_STR = (m.group(1).strip() if m else "")
    except Exception:
        _MANIFEST_VERSION_CACHE_STR = ""
    return _MANIFEST_VERSION_CACHE_STR

def _parse_semver_to_tuple(vstr: str):
    """
    Convert '1.3.0-pre1' -> (1,3,0, 'pre1') and comparison tuple (1,3,0,-1)
    """
    if not vstr:
        return (0, 0, 0, ""), (0, 0, 0, 0)
    t = vstr[1:] if vstr[:1].lower() == "v" else vstr
    core = re.split(r'[-+]', t, maxsplit=1)[0]
    parts = core.split(".")[:3]
    nums = [int(p) if p.isdigit() else 0 for p in parts] + [0, 0, 0]
    major, minor, patch = nums[:3]
    suffix = ""
    m = re.search(r'-(.+)$', t)
    if m: suffix = m.group(1)
    cmp = (major, minor, patch, -1 if suffix else 0)
    return (major, minor, patch, suffix), cmp


def current_version_display():
    """Human-readable version for UI—shows prerelease if present."""
    vstr = _manifest_version_str()
    if vstr:
        return vstr
    v = bl_info.get("version", (0, 0, 0))
    return ".".join(map(str, v))


def _parse_version_tag(tag: str):
    """Parse GitHub tags like 'v1.3.0-pre1' into a comparison tuple."""
    if not tag:
        return (0, 0, 0, 0)
    return _parse_semver_to_tuple(tag)[1]


def _fetch_latest_release():
    """Return release information from GitHub, or None on failure."""
    if not getattr(bpy.app, "online_access", True):
        return None
    ua = f"Blender-Shapekey-Add-Ons/{_manifest_version_str() or '0.0.0'}"
    req = urllib.request.Request(GITHUB_LATEST_API, headers={"User-Agent": ua})
    try:
        with urllib.request.urlopen(req, timeout=6) as resp:
            data = json.loads(resp.read().decode("utf-8", "ignore"))
            return data if isinstance(data, dict) else None
    except Exception:
        return None


def _github_update_asset(release, tag):
    version = tag.removeprefix("v")
    assets = release.get("assets") or ()
    release_url = f"{GITHUB_RELEASES_URL}/download/{quote(tag, safe='')}"
    for name in (f"blender_shapekey_addons-{version}.zip", f"{_UPDATE_MODULE}.zip"):
        url = f"{release_url}/{name}"
        for asset in assets:
            if asset.get("name") == name and asset.get("browser_download_url") == url:
                size = asset.get("size")
                if type(size) is int and 0 < size <= _UPDATE_LIMIT:
                    return version, url, size, asset.get("digest")
    return None


def _github_update_destination():
    """Find the running BSA install in a user add-on folder or a local repository."""
    if _ADDON_ID == _UPDATE_MODULE:
        addons = bpy.utils.user_resource('SCRIPTS', path="addons")
        if not addons:
            return None
        target = Path(addons) / _UPDATE_MODULE
    elif _ADDON_ID.startswith("bl_ext."):
        repo = next((
            repo for repo in bpy.context.preferences.extensions.repos
            if repo.enabled and not repo.use_remote_url and repo.directory
            and _ADDON_ID == f"bl_ext.{repo.module}.{_UPDATE_EXTENSION_ID}"
        ), None)
        if repo is None:
            return None
        target = Path(repo.directory) / _UPDATE_EXTENSION_ID
    else:
        return None
    if (not target.is_dir() or target.resolve() != target.parent.resolve() / target.name
            or Path(__file__).absolute() != (target / "__init__.py").absolute()):
        return None
    return target


def _github_download_update(asset, results, report_progress=None):
    """Download and validate in a worker without calling Blender's API."""
    version, url, size, digest = asset
    try:
        with urllib.request.urlopen(url, timeout=10) as response:
            if not response.geturl().startswith("https://"):
                raise ValueError("GitHub did not provide a secure download.")
            download = bytearray()
            while len(download) <= size:
                chunk = response.read(min(16 * 1024, size + 1 - len(download)))
                if not chunk:
                    break
                download.extend(chunk)
                if report_progress is not None:
                    report_progress(min(len(download) / size, 1.0))
            data = bytes(download)
        if len(data) != size:
            raise ValueError("The download size does not match the GitHub asset.")
        if digest and digest != "sha256:" + hashlib.sha256(data).hexdigest():
            raise ValueError("The download checksum does not match GitHub.")
        install_zip = io.BytesIO()
        with ZipFile(io.BytesIO(data)) as archive:
            package_files = {f"{_UPDATE_MODULE}/{name}" for name in
                             ("__init__.py", "blender_manifest.toml", "LICENSE", "README.md")}
            entries = [item for item in archive.infolist() if item.filename in package_files]
            if (len(entries) != len(package_files)
                    or {item.filename for item in entries} != package_files
                    or sum(item.file_size for item in entries) > _UPDATE_LIMIT):
                raise ValueError("The ZIP is not a supported BSA package.")
            manifest = archive.read(f"{_UPDATE_MODULE}/blender_manifest.toml").decode("utf-8")
            expected = {"id": _UPDATE_EXTENSION_ID, "version": version}
            for field, value in expected.items():
                if not re.search(rf'(?m)^\s*{field}\s*=\s*"{re.escape(value)}"\s*$', manifest):
                    raise ValueError("The ZIP manifest does not match the requested BSA release.")

            with ZipFile(install_zip, "w") as package:
                for entry in entries:
                    package.writestr(entry.filename, archive.read(entry))
        results.put((install_zip.getvalue(), None))
    except Exception as exc:
        results.put((None, str(exc)))


def _github_install_update(data, target):
    if _ADDON_ID.startswith("bl_ext."):
        _github_replace_local_extension(data, target)
        return

    staging = Path(tempfile.mkdtemp(prefix="bsa-update-", dir=target.parent.parent))
    keep_backup = False
    try:
        backup = staging / "backup"
        archive = staging / "update.zip"
        _ = archive.write_bytes(data)
        _ = shutil.copytree(target, backup)
        try:
            result = bpy.ops.preferences.addon_install(filepath=str(archive), overwrite=True)
            if 'FINISHED' not in result:
                raise RuntimeError("Blender could not install the update.")
            with ZipFile(archive) as package:
                for entry in package.namelist():
                    installed = target.parent / entry
                    if installed.read_bytes() != package.read(entry):
                        raise RuntimeError("Blender did not install the expected update files.")
        except Exception:
            try:
                if target.exists():
                    target.rename(staging / "failed")
                _ = backup.rename(target)
            except OSError as exc:
                keep_backup = True
                raise RuntimeError(f"Could not restore BSA. The backup is at {backup}.") from exc
            raise
    finally:
        if not keep_backup:
            shutil.rmtree(staging, ignore_errors=True)


def _github_replace_local_extension(data, target):
    staging = Path(tempfile.mkdtemp(prefix=".bsa-", dir=target.parent))
    backup = staging / "old"
    keep_backup = False
    try:
        replacement = staging / "new"
        replacement.mkdir()
        with ZipFile(io.BytesIO(data)) as package:
            if _toml is None:
                raise RuntimeError("Blender could not read the extension manifest.")
            manifest_entry = f"{_UPDATE_MODULE}/blender_manifest.toml"
            manifest = _toml.loads(package.read(manifest_entry).decode("utf-8"))
            minimum = _parse_version_tag(manifest["blender_version_min"])[:3]
            maximum = manifest.get("blender_version_max")
            if (manifest["type"] != "add-on" or bpy.app.version < minimum
                    or (maximum and bpy.app.version >= _parse_version_tag(maximum)[:3])):
                raise ValueError("This update is incompatible with your Blender version.")
            for entry in package.infolist():
                _ = (replacement / Path(entry.filename).name).write_bytes(package.read(entry))

        _ = target.rename(backup)
        try:
            _ = replacement.rename(target)
        except OSError:
            try:
                _ = backup.rename(target)
            except OSError as exc:
                keep_backup = True
                raise RuntimeError(f"Could not restore BSA. The backup is at {backup}.") from exc
            raise
    finally:
        if not keep_backup:
            shutil.rmtree(staging, ignore_errors=True)


def _sko_clear_native_key_selection(obj, active_index=None):
    """Change the add-on's active row and clear Blender's temporary key highlights."""
    if not obj or obj.type != 'MESH' or not obj.data.shape_keys:
        return

    if active_index is not None:
        obj.active_shape_key_index = active_index
    for key in obj.data.shape_keys.key_blocks:
        try:
            key.select = False
        except Exception:
            pass


def _sko_get_active_shape_key_index(obj):
    return int(getattr(obj, "active_shape_key_index", 0))


def _sko_set_active_shape_key_index(obj, value):
    try:
        value = int(value)
    except Exception:
        value = 0
    _sko_clear_native_key_selection(obj, active_index=value)


def shapekey_max_delta(obj, key, *, relative=False):
    """
    Return the maximum distance any vertex in this key
    has from the Basis key.
    """
    sk = getattr(obj.data, "shape_keys", None)
    if not sk or not key:
        return 0.0

    if key == sk.reference_key:
        return 0.0
    basis = (key.relative_key if relative and sk.use_relative else None) or sk.reference_key

    kd = key.data
    bd = basis.data

    if len(kd) != len(bd):
        return 1e9

    max_d = 0.0
    for i in range(len(kd)):
        d = (kd[i].co - bd[i].co).length
        if d > max_d:
            max_d = d

    return max_d


def obj_world_size(obj):
    """Rough scale of object based on bounding box diagonal in world space."""
    if not obj or not obj.type == 'MESH':
        return 1.0
    mw = obj.matrix_world
    bb = [mw @ Vector(corner) for corner in obj.bound_box]
    diag = (bb[6] - bb[0]).length
    return diag if diag > 0.0 else 1.0


def build_basis_bvh(obj):
    """
    Build a BVHTree from the Basis shapekey (or mesh vertices if no keys),
    returning (bvh, triangles, basis_world_coords).
    """
    me = obj.data
    sk = getattr(me, "shape_keys", None)
    if sk and sk.key_blocks:
        basis = sk.key_blocks[0]
        coords_local = [kd.co.copy() for kd in basis.data]
    else:
        coords_local = [v.co.copy() for v in me.vertices]

    mw = obj.matrix_world
    verts_world = [mw @ co for co in coords_local]

    triangles = []
    for poly in me.polygons:
        v_idx = poly.vertices
        if len(v_idx) == 3:
            triangles.append([v_idx[0], v_idx[1], v_idx[2]])
        elif len(v_idx) > 3:
            for i in range(1, len(v_idx) - 1):
                triangles.append([v_idx[0], v_idx[i], v_idx[i + 1]])

    if not triangles:
        return None, [], verts_world

    bvh = BVHTree.FromPolygons(verts_world, triangles, all_triangles=False)
    return bvh, triangles, verts_world


def _sko_mesh_topology_signature(obj):
    """Describe indexed connectivity for topology-dependent transfers."""
    mesh = obj.data
    return (
        len(mesh.vertices),
        tuple(sorted(tuple(sorted(edge.vertices)) for edge in mesh.edges)),
        tuple(sorted(tuple(sorted(poly.vertices)) for poly in mesh.polygons)),
    )


def barycentric_coords(p, a, b, c):
    """
    Return barycentric coords (u, v, w) of point p in triangle (a, b, c).
    Returns None if triangle is degenerate.
    """
    v0 = b - a
    v1 = c - a
    v2 = p - a
    
    d00 = v0.dot(v0)
    d01 = v0.dot(v1)
    d11 = v1.dot(v1)
    d20 = v2.dot(v0)
    d21 = v2.dot(v1)
    
    denom = d00 * d11 - d01 * d01
    
    if abs(denom) < 1e-12:
        return None
    
    v = (d11 * d20 - d01 * d21) / denom
    w = (d00 * d21 - d01 * d20) / denom
    u = 1.0 - v - w
    
    return u, v, w


def sko_set_status_text(context, text: str | None):
    """
    Set status text in a Blender-version-safe way.
    - Blender 4.x: context.workspace.status_text_set(...)
    - Blender 3.x: context.window_manager.status_text_set(...)
    """
    # New API (4.0+)
    ws = getattr(context, "workspace", None)
    if ws and hasattr(ws, "status_text_set"):
        ws.status_text_set(text)
        return

    # Older API (3.x)
    wm = getattr(context, "window_manager", None)
    if wm and hasattr(wm, "status_text_set"):
        wm.status_text_set(text)


def _sko_split_keyblock_half(obj, src_key, axis='X', eps=1e-4, keep_side='LEFT', use_median_plane=False):
    """
    Zero out the opposite half of src_key (relative to Basis), by copying Basis coords.
    keep_side: 'LEFT' or 'RIGHT' (negative vs positive side along the X axis).
    If use_median_plane is True, split around the median coordinate of Basis on that axis.
    """
    sk = obj.data.shape_keys
    if not sk or not src_key or src_key == sk.key_blocks[0]:
        return 0

    basis = sk.key_blocks[0]
    kd = src_key.data
    bd = basis.data
    n = len(kd)

    comp_idx = {'X': 0, 'Y': 1, 'Z': 2}.get(axis.upper(), 0)

    if use_median_plane:
        coords = [bd[i].co[comp_idx] for i in range(n)]
        coords.sort()
        mid = len(coords) // 2
        plane = (coords[mid] if (len(coords) % 2 == 1) else 0.5 * (coords[mid - 1] + coords[mid]))
    else:
        plane = 0.0

    changed = 0
    for i in range(n):
        v = bd[i].co[comp_idx] - plane
        if keep_side == 'LEFT':
            kill = (v > eps)
        else:
            kill = (v < -eps)

        if kill:
            kd[i].co = bd[i].co
            changed += 1

    return changed


def get_target_keys(context, *, require_selected=True, visible_only=True,
                    fallback_to_active=True, exclude_basis=True):
    obj = context.object
    if not obj or obj.type != 'MESH':
        return []

    pool = filtered_keys(context, obj) if visible_only else list(iter_keyblocks(obj))
    targets = [k for k in pool if get_sel(k, obj)] if require_selected else list(pool)

    if fallback_to_active and not targets:
        ak = getattr(obj, "active_shape_key", None)
        if ak and ((not exclude_basis) or not is_basis_key(obj, ak)):
            if (not visible_only) or (ak in pool):
                targets = [ak]

    if exclude_basis:
        targets = [k for k in targets if not is_basis_key(context.object, k)]
    return targets


def get_priority_targets(context, *, respect_only_selected=True):
    """Resolve operation targets in checkbox, native-highlight, active-key order."""
    obj = context.object
    if not obj or obj.type != 'MESH':
        return [], "active"

    pool = [key for key in filtered_keys(context, obj) if not is_basis_key(obj, key)]
    props = context.scene.shapekey_organizer
    if respect_only_selected and not props.affect_only_selected:
        return pool, "all"

    checked = [key for key in pool if get_sel(key, obj)]
    if checked:
        return checked, "checked"

    highlighted = [key for key in pool if bool(getattr(key, "select", False))]
    if highlighted:
        return highlighted, "highlighted"

    active = getattr(obj, "active_shape_key", None)
    if active in pool:
        return [active], "active"
    return [], "none"


def get_duplicate_targets(context):
    targets, selection = get_priority_targets(context)
    messages = {
        "all": f"This will affect all {len(targets)} visible key(s).",
        "checked": f"This will affect {len(targets)} selected key(s).",
        "highlighted": f"This will affect {len(targets)} highlighted key(s).",
        "active": "This will affect the active key.",
        "none": "This will affect 0 keys.",
    }
    return targets, messages[selection]


def _sko_duplicate_action_summary(context, action):
    targets, selection = get_priority_targets(context)
    if selection == "active":
        return f"This will {action} the active shapekey."
    if selection == "none":
        return f"This will {action} 0 shapekeys."

    source = {
        "all": "visible",
        "checked": "selected",
        "highlighted": "highlighted",
    }.get(selection, "selected")
    count = len(targets)
    key_label = "shapekey" if count == 1 else "shapekeys"
    return f"This will {action} {count} {source} {key_label}."


class SKO_OT_CheckUpdates(bpy.types.Operator):
    bl_idname = "shapekey_organizer.check_updates"
    bl_label = "Check for Updates"
    bl_description = "Check GitHub for a newer version of this add-on"
    bl_options = {'INTERNAL'}

    silent_if_latest: bpy.props.BoolProperty(
        name="Silent If Latest",
        description="If enabled, do not show a popup unless a newer version is available",
        default=False,
        options={'SKIP_SAVE'},
    )

    def execute(self, context):
        global _UPDATE_RELEASE
        if not getattr(bpy.app, "online_access", True):
            if not self.silent_if_latest:
                self.report({'WARNING'}, "Enable Online Access to check for updates.")
            return {'CANCELLED'}
        if _UPDATE_STATUS == 'INSTALLED':
            return {'FINISHED'}
        if _UPDATE_TIMER is not None:
            self.report({'INFO'}, "An update is already downloading.")
            return {'CANCELLED'}
        current_str = current_version_display()
        current_cmp = _parse_version_tag(current_str)
        release = _fetch_latest_release()
        latest_tag = (release or {}).get("tag_name", "")
        _UPDATE_RELEASE = None

        if not isinstance(latest_tag, str) or not re.fullmatch(r'v?\d+\.\d+\.\d+', latest_tag):
            msg = "Could not determine latest version (GitHub API unavailable)."
            if not self.silent_if_latest:
                self._popup(context, msg, show_open=True)
            return {'CANCELLED'}

        if _parse_version_tag(latest_tag) > current_cmp:
            _UPDATE_RELEASE = _github_update_asset(release, latest_tag)
            msg = f"New version available: {latest_tag} (current v{current_str})."
            destination = _github_update_destination()
            install_notice = ""
            if destination is None:
                if _ADDON_ID.startswith("bl_ext."):
                    install_notice = "Manage this extension in Blender Preferences."
                else:
                    install_notice = "In-app updates require Blender's default add-ons folder."
            elif _UPDATE_RELEASE is None:
                install_notice = "No compatible ZIP is available for in-app installation."
            self._popup(
                context, msg,
                release_url=f"{GITHUB_RELEASES_URL}/tag/{quote(latest_tag, safe='')}",
                install_version=(_UPDATE_RELEASE[0]
                                 if _UPDATE_RELEASE and destination is not None
                                 else ""),
                install_notice=install_notice,
            )
        else:
            msg = f"You are on the latest version (v{current_str})."
            if not self.silent_if_latest:
                self._popup(context, msg, show_open=False)
        return {'FINISHED'}

    def _popup(self, context, message, show_open=True, release_url=GITHUB_RELEASES_URL,
               install_version="", install_notice=""):
        def draw(self, _ctx):
            self.layout.label(text=message)
            if install_notice:
                self.layout.label(text=install_notice)
            if show_open:
                self.layout.separator()
                self.layout.operator("wm.url_open", text="Release Notes").url = release_url
            if install_version:
                self.layout.separator()
                install = self.layout.operator("shapekey_organizer.install_update", icon='IMPORT')
                install.version = install_version
        context.window_manager.popup_menu(draw, title="Blender Shapekey Add-Ons - Update", icon='INFO')


class SKO_OT_InstallUpdate(Operator):
    bl_idname = "shapekey_organizer.install_update"
    bl_label = "Download & Install"
    bl_description = "Install the update via GitHub and restart Blender to finish"
    bl_options = {'INTERNAL'}

    version: StringProperty(options={'HIDDEN', 'SKIP_SAVE'})

    def execute(self, context):
        global _UPDATE_TIMER, _UPDATE_STATUS
        asset = _UPDATE_RELEASE
        target = _github_update_destination()
        if (asset is None or asset[0] != self.version or target is None or _UPDATE_STATUS == 'INSTALLED'
                or _UPDATE_TIMER is not None or not getattr(bpy.app, "online_access", True)):
            self.report({'WARNING'}, "No GitHub update can be installed right now.")
            return {'CANCELLED'}

        results = Queue()
        progress = Queue()
        factor = 0.0
        pending = None

        def redraw():
            wm = bpy.context.window_manager
            if wm is None:
                return
            wm.sko_update_download_progress = factor
            for window in wm.windows:
                for area in window.screen.areas:
                    if area.type in {'PROPERTIES', 'PREFERENCES'}:
                        area.tag_redraw()

        def finish_download():
            global _UPDATE_TIMER, _UPDATE_STATUS
            nonlocal factor, pending
            previous_factor = factor
            while True:
                try:
                    factor = progress.get_nowait()
                except Empty:
                    break
            if pending is None:
                try:
                    pending = results.get_nowait()
                except Empty:
                    if factor != previous_factor:
                        redraw()
                    return 0.1
                if pending[1] is None:
                    _UPDATE_STATUS = 'INSTALLING'
                    factor = 1.0
                    redraw()
                    return 0.1

            data, error = pending
            failure = None
            try:
                if error is not None:
                    raise RuntimeError(error)
                if not getattr(bpy.app, "online_access", True) or _github_update_destination() != target:
                    raise RuntimeError("The installation or Online Access setting changed.")
                _github_install_update(data, target)
            except Exception as exc:
                failure = str(exc)
                _UPDATE_STATUS = ""
            else:
                _UPDATE_STATUS = 'INSTALLED'

            _UPDATE_TIMER = None
            redraw()
            wm = bpy.context.window_manager
            if failure is not None and wm is not None and not bpy.app.background and bpy.context.window is not None:
                def draw(menu, _context):
                    menu.layout.label(text=failure)

                wm.popup_menu(draw, title="BSA Update Failed", icon='ERROR')
            return None

        Thread(target=_github_download_update, args=(asset, results, progress.put), daemon=True).start()
        bpy.app.timers.register(finish_download, first_interval=0.1, persistent=True)
        _UPDATE_TIMER = finish_download
        _UPDATE_STATUS = 'DOWNLOADING'
        redraw()
        self.report({'INFO'}, f"Downloading BSA v{asset[0]}.")
        return {'FINISHED'}


def _draw_update_status(layout, wm):
    if _UPDATE_STATUS == 'INSTALLED':
        layout.label(text="Update installed. Restart Blender to finish.", icon='CHECKMARK')
    elif _UPDATE_TIMER is not None:
        message = "Installing Update" if _UPDATE_STATUS == 'INSTALLING' else "Downloading Update"
        if hasattr(layout, "progress"):
            factor = wm.sko_update_download_progress
            layout.progress(factor=factor, type='BAR', text=f"{message} ({factor:.0%})")
        else:
            row = layout.row()
            row.enabled = False
            row.prop(wm, "sko_update_download_progress", text=message, slider=True)


class SKO_AddonPreferences(AddonPreferences):
    bl_idname = _ADDON_ID

    auto_check: BoolProperty(
        name="Check on Startup",
        description="Check GitHub for updates once after loading a file",
        default=False,
    )

    def draw(self, context):
        col = self.layout.column(align=True)
        row = col.row(align=True)
        row.prop(self, "auto_check")
        row.operator("shapekey_organizer.check_updates", icon='FILE_REFRESH')
        _draw_update_status(col, context.window_manager)


def _sko_auto_check(_dummy):
    try:
        entry = bpy.context.preferences.addons.get(_ADDON_ID)
        prefs = getattr(entry, "preferences", None)
        if getattr(prefs, "auto_check", False):
            try:
                bpy.ops.shapekey_organizer.check_updates('INVOKE_DEFAULT', silent_if_latest=True)
            except Exception:
                pass
    finally:
        try:
            bpy.app.handlers.load_post.remove(_sko_auto_check)
        except Exception:
            pass



def _on_search_change(self, context):
    """Refresh the shapekey list during text entry, not only on commit."""
    try:
        manager = context.window_manager if context else bpy.context.window_manager
        for window in manager.windows:
            for area in window.screen.areas:
                if area.type == 'PROPERTIES':
                    area.tag_redraw()
    except Exception:
        pass


def _on_find_change(self, context):
    """When the Find field changes, auto-select keys whose names contain it.
    Respects the case sensitivity toggle (default: case-insensitive)."""
    try:
        obj = active_obj_mesh(context)
        if not obj:
            return
        needle = self.find
        if not needle:
            return
        case_sensitive = getattr(self, 'find_case_sensitive', False)
        if not case_sensitive:
            needle_cmp = needle.lower()
        for k in iter_keyblocks(obj):
            hay = k.name if case_sensitive else k.name.lower()
            if (needle if case_sensitive else needle_cmp) in hay:
                set_sel(k, True, obj)
    except Exception:
        pass


def active_obj_mesh(context):
    obj = context.object
    return obj if (obj and obj.type == 'MESH') else None


def iter_keyblocks(obj):
    ks = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
    return ks or []


def _sko_shape_key_value_driver(obj, key, *, active_only=True):
    """Return the value driver for a shape key, if one is present."""
    shape_keys = getattr(getattr(obj, "data", None), "shape_keys", None)
    animation_data = getattr(shape_keys, "animation_data", None)
    if not shape_keys or not animation_data or not key:
        return None
    try:
        data_path = key.path_from_id("value")
    except (AttributeError, TypeError, ValueError):
        return None
    for driver in animation_data.drivers:
        if driver.data_path != data_path or driver.array_index != 0:
            continue
        if active_only and (
                driver.mute or not getattr(driver, "is_valid", True)):
            continue
        return driver
    return None


def _sko_shape_key_has_active_driver(obj, key):
    return _sko_shape_key_value_driver(obj, key, active_only=True) is not None


def _sko_shape_key_active_driver_names(obj):
    shape_keys = getattr(getattr(obj, "data", None), "shape_keys", None)
    animation_data = getattr(shape_keys, "animation_data", None)
    if not shape_keys or not animation_data:
        return set()
    driven_paths = {
        driver.data_path for driver in animation_data.drivers
        if (not driver.mute and getattr(driver, "is_valid", True)
            and driver.array_index == 0)
    }
    driven_names = set()
    for key in iter_keyblocks(obj):
        try:
            if key.path_from_id("value") in driven_paths:
                driven_names.add(key.name.casefold())
        except (AttributeError, TypeError, ValueError):
            continue
    return driven_names


@contextmanager
def _sko_shape_key_mix_state(obj):
    """Temporarily suspend shape-key animation and restore slider values afterward."""
    shape_keys = obj.data.shape_keys
    if not shape_keys.use_relative:
        raise ValueError("This operation requires relative shapekeys.")
    key_blocks = getattr(shape_keys, "key_blocks", ()) if shape_keys else ()
    values = {key.name: float(key.value) for key in key_blocks}
    ranges = {key.name: (key.slider_min, key.slider_max) for key in key_blocks}
    solo = obj.show_only_shape_key
    animation_data = getattr(shape_keys, "animation_data", None) if shape_keys else None
    original_action = animation_data.action if animation_data else None
    original_action_slot = getattr(animation_data, "action_slot", None) if animation_data else None
    driver_mutes = [(driver, driver.mute) for driver in animation_data.drivers] if animation_data else []
    nla_track_mutes = [(track, track.mute) for track in animation_data.nla_tracks] if animation_data else []

    try:
        obj.show_only_shape_key = False
        for key in key_blocks:
            if not is_basis_key(obj, key):
                minimum, maximum = ranges[key.name]
                _sko_set_key_slider_range(key, min(minimum, 0.0), max(maximum, 1.0))
        if animation_data:
            animation_data.action = None
            for driver, _was_muted in driver_mutes:
                driver.mute = True
            for track, _was_muted in nla_track_mutes:
                track.mute = True
            bpy.context.view_layer.update()
        yield values
    finally:
        for key_name, value in values.items():
            key = key_blocks.get(key_name) if key_blocks else None
            if key:
                try:
                    _sko_set_key_slider_range(key, *ranges[key_name])
                    key.value = value
                except Exception:
                    pass
        obj.show_only_shape_key = solo
        if animation_data:
            try:
                animation_data.action = original_action
                if original_action_slot is not None and hasattr(animation_data, "action_slot"):
                    animation_data.action_slot = original_action_slot
            except Exception:
                pass
            for driver, was_muted in driver_mutes:
                try:
                    driver.mute = was_muted
                except Exception:
                    pass
            for track, was_muted in nla_track_mutes:
                try:
                    track.mute = was_muted
                except Exception:
                    pass
        try:
            bpy.context.view_layer.update()
        except Exception:
            pass


class SKO_Item(PropertyGroup):
    key_name: StringProperty(name="Key Name")
    # Kept for migration from older builds. Selection now lives on each object.
    selected: BoolProperty(name="Selected", description="Selection state for list actions")
    group: StringProperty(name="Group", description="Optional group tag for this shapekey")


class SKO_SelectionItem(PropertyGroup):
    key_name: StringProperty(name="Key Name")
    selected: BoolProperty(name="Selected", description="Selection state for list actions")


class SKO_GroupItem(PropertyGroup):
    name: StringProperty(name="Group Name", description="Custom group tag")


def _sko_sync_match_tooltip_get(item):
    owner = getattr(item, "id_data", None)
    if not owner:
        return "Could not determine meshes containing the Also Match key."
    try:
        _source_name, alternate_name = _sko_sync_match_display_rule(owner, item)
        meshes = _sko_sync_match_meshes(owner, alternate_name)
    except Exception:
        return "Could not determine meshes containing the Also Match key."
    if not meshes:
        return f'No synced meshes contain "{alternate_name}".'
    names = "\n".join(
        f"{mesh.name}: {', '.join(key_names)}"
        for mesh, key_names in meshes
    )
    count = len(meshes)
    mesh_label = "mesh" if count == 1 else "meshes"
    return f'Also Match "{alternate_name}" is on {count} {mesh_label}:\n{names}'


class SKO_SyncMatchItem(PropertyGroup):
    key_name: StringProperty(name="Source Key")
    match_name: StringProperty(name="Also Match")
    inverse: BoolProperty(name="Inverse", default=False)
    tooltip: StringProperty(name="Affected Meshes", get=_sko_sync_match_tooltip_get)


class SKO_SyncTargetItem(PropertyGroup):
    target_object: PointerProperty(name="Target Object", type=bpy.types.Object)
    added_by: PointerProperty(
        name="Added By",
        description="Mesh that originally added this sync target rule",
        type=bpy.types.Object,
    )
    include_children: BoolProperty(
        name="Include Child Meshes",
        description="Also sync mesh objects parented under this object, at any depth",
        default=False,
    )


class SKO_SyncExclusionItem(PropertyGroup):
    key_name: StringProperty(name="Source Key")
    target_object: PointerProperty(name="Excluded Object", type=bpy.types.Object)
    include_children: BoolProperty(
        name="Include Child Meshes",
        description="Exclude matching keys on mesh descendants of this object",
        default=False,
    )


class SKO_ModifierApplyItem(PropertyGroup):
    modifier_name: StringProperty(name="Modifier")
    modifier_type: StringProperty(name="Modifier Type")
    apply_modifier: BoolProperty(name="Apply", default=False)


def _state_items():
    scn = bpy.context.scene
    return getattr(scn, 'sko_items', None)


def find_item_by_name(name: str):
    items = _state_items()
    if not items:
        return None
    for it in items:
        if it.key_name == name:
            return it
    return None


def ensure_item_by_name(name: str, create: bool = False):
    """Return state item for name. Only create when create=True (never from draw)."""
    items = _state_items()
    if items is None:
        return None
    it = find_item_by_name(name)
    if it or not create:
        return it
    it = items.add()
    it.key_name = name
    return it


def _sko_key_owner_object(key, obj=None):
    """Resolve the mesh object whose shape-key block is being accessed."""
    key_data = getattr(key, "id_data", None)
    if obj and obj.type == 'MESH' and obj.data.shape_keys == key_data:
        return obj
    active = getattr(bpy.context, "object", None)
    if active and active.type == 'MESH' and active.data.shape_keys == key_data:
        return active
    return next((candidate for candidate in bpy.data.objects
                 if candidate.type == 'MESH' and candidate.data.shape_keys == key_data), None)


def get_sel(key, obj=None):
    owner = _sko_key_owner_object(key, obj)
    if not owner:
        return False
    items = getattr(owner, "sko_selected_keys", None)
    if not items:
        return False
    it = next((item for item in items if item.key_name == key.name), None)
    return bool(it.selected) if it else False


def set_sel(key, val: bool, obj=None):
    owner = _sko_key_owner_object(key, obj)
    if not owner:
        return
    items = getattr(owner, "sko_selected_keys", None)
    if items is None:
        return
    it = next((item for item in items if item.key_name == key.name), None)
    if it is None:
        if not val:
            return
        it = items.add()
        it.key_name = key.name
    if it:
        it.selected = bool(val)


def _sko_rename_object_selection(old_name, new_name, obj):
    items = getattr(obj, "sko_selected_keys", None) if obj else None
    if not items or old_name == new_name:
        return
    old_item = next((item for item in items if item.key_name == old_name), None)
    if not old_item:
        return
    new_item = next((item for item in items if item.key_name == new_name), None)
    if new_item:
        new_item.selected = new_item.selected or old_item.selected
        old_index = next(i for i, item in enumerate(items)
                         if item.key_name == old_name)
        items.remove(old_index)
    else:
        old_item.key_name = new_name


def _sko_remove_object_selection(key_name, obj):
    items = getattr(obj, "sko_selected_keys", None) if obj else None
    if not items:
        return
    for index in range(len(items) - 1, -1, -1):
        if items[index].key_name == key_name:
            items.remove(index)


def _sko_migrate_object_selections():
    """Migrate legacy selection flags to the active mesh only, then clear them."""
    scenes = getattr(bpy.data, "scenes", None)
    if scenes is None:
        return 0.1

    context = bpy.context
    scene = getattr(context, "scene", None)
    view_layer = getattr(context, "view_layer", None)
    active = getattr(view_layer, "objects", None)
    active = getattr(active, "active", None)
    legacy_items = [item for item in getattr(scene, "sko_items", ()) if item.selected]
    if not legacy_items or not active or active.type != 'MESH' or not active.data.shape_keys:
        return None

    for legacy_item in legacy_items:
        if active.data.shape_keys.key_blocks.get(legacy_item.key_name):
            selection = next((item for item in active.sko_selected_keys
                              if item.key_name == legacy_item.key_name), None)
            if selection is None:
                selection = active.sko_selected_keys.add()
                selection.key_name = legacy_item.key_name
            selection.selected = True

        legacy_item.selected = False


def get_group(key):
    it = find_item_by_name(key.name)
    return it.group if it else ""


def set_group(key, group_name: str):
    it = ensure_item_by_name(key.name, create=True)
    if it:
        it.group = group_name or ""


def all_groups(context):
    return getattr(context.scene, 'sko_groups', [])


def ensure_group(context, name: str):
    name = (name or "").strip()
    if not name:
        return None
    groups = all_groups(context)
    for g in groups:
        if g.name == name:
            return g
    g = groups.add()
    g.name = name
    return g


def filtered_keys(context, obj):
    ks = iter_keyblocks(obj)
    if not ks:
        return []
    props = context.scene.shapekey_organizer
    query = props.search.lower().strip()
    group = props.filter_group.strip()
    out = []
    for k in ks:
        if query and query not in k.name.lower():
            continue
        if group and get_group(k) != group:
            continue
        out.append(k)
    return out


def is_basis_key(obj, key):
    shape_keys = getattr(obj.data, "shape_keys", None)
    basis = getattr(shape_keys, "reference_key", None)
    return bool(key and basis and key == basis)


def _sko_set_key_slider_range(key, minimum, maximum):
    """Move the upper bound first when the new range is above the old one."""
    if minimum > key.slider_max:
        key.slider_max = maximum
        key.slider_min = minimum
    else:
        key.slider_min = minimum
        key.slider_max = maximum


def _sko_find_shape_key(obj, name):
    """Resolve exact key names first; allow case-insensitive lookup only if unique.

    Preserve whitespace in the selected name: Blender shapekey names may contain
    leading or trailing spaces, and stripping them makes prop_search selections
    fail to resolve.
    """
    name = name or ""
    if not obj or not name.strip():
        return None, False
    keys = iter_keyblocks(obj)
    exact = next((key for key in keys if key.name == name), None)
    if exact:
        return exact, False
    matches = [key for key in keys if key.name.casefold() == name.casefold()]
    if len(matches) == 1:
        return matches[0], False
    return None, len(matches) > 1


def _ensure_active_not_basis(obj):
    """If active key lands on Basis (index 0), push it down to index 1."""
    try:
        if obj.active_shape_key_index == 0 and len(iter_keyblocks(obj)) > 1:
            bpy.ops.object.shape_key_move(type='DOWN')
    except Exception:
        pass


def move_active_to_top_below_basis(obj):
    """Move currently active shape key to the top *below Basis* (index 1)."""
    try:
        bpy.ops.object.shape_key_move(type='TOP')
        _ensure_active_not_basis(obj)
    except Exception:
        pass

# =====================================================
# Properties
# =====================================================

class SKO_Props(PropertyGroup):
    search: StringProperty(
        name="Search",
        description="Filter shapekeys whose name contains this text (case-insensitive)",
        default="",
        options={'TEXTEDIT_UPDATE'},
        update=_on_search_change,
    )
    filter_group: StringProperty(
        name="Group",
        description="Show only keys assigned to this exact group tag",
        default="",
        options={'HIDDEN'}
    )
    anchor_index: IntProperty(
        name="Selection Anchor Index",
        description="Internal: start index for Shift-click range selection",
        default=-1,
        options={'HIDDEN'}
    )
    prefix: StringProperty(
        name="Prefix",
        description="Text to add before each selected key's name",
        default="",
    )
    suffix: StringProperty(
        name="Suffix",
        description="Text to add after each selected key's name",
        default="",
    )
    find: StringProperty(
        name="Find",
        description="Auto-selects keys whose names contain this text; used by Find & Replace",
        default="",
        update=_on_find_change,
    )
    find_case_sensitive: BoolProperty(
        name="Case Sensitive",
        description="Treat Find & Replace as case-sensitive (off = case-insensitive)",
        default=False,
    )
    replace: StringProperty(
        name="Replace",
        description="Replace the 'Find' text with this",
        default="",
    )
    sort_mode: EnumProperty(
        name="Sort",
        description="Sorting mode for selected keys",
        items=[
            ('NAME_ASC', "Name A→Z", "Sort by name ascending"),
            ('NAME_DESC', "Name Z→A", "Sort by name descending"),
            ('GROUP_LIST', "Group List → Name", "Follow custom group list order, then Name A→Z"),
        ],
        default='NAME_ASC'
    )
    auto_number_start: IntProperty(
        name="Start",
        description="Starting number for Auto-Number",
        default=1, min=0
    )
    auto_number_pad: IntProperty(
        name="Pad",
        description="Digits to pad when numbering (e.g., 2 → 01, 3 → 001)",
        default=2, min=1, max=6
    )
    slider_min: FloatProperty(
        name="Slider Min",
        description="Set slider minimum for (visible) selected keys",
        default=0.0,
        min=-10.0, max=10.0,
        soft_min=-10.0, soft_max=10.0,
    )
    slider_max: FloatProperty(
        name="Slider Max",
        description="Set slider maximum for (visible) selected keys",
        default=1.0,
        min=-10.0, max=10.0,
        soft_min=-10.0, soft_max=10.0,
    )
    affect_only_selected: BoolProperty(
        name="Only Selected",
        description="If enabled, actions only affect keys with the checkbox enabled. If off, actions affect all visible keys",
        default=True
    )
    group_search: StringProperty(
        name="Group",
        description="Group name to add/select/filter",
        default="",
    )
    group_active_index: IntProperty(
        name="Active Group Index",
        default=-1,
        options={'HIDDEN'}
    )
    transfer_target: PointerProperty(
        name="Target Object",
        description="Destination mesh object to receive selected shapekeys",
        type=bpy.types.Object,
    )
    transfer_mode: EnumProperty(
        name="Mode",
        description="How to transfer shapekeys",
        items=(
            ('NAMES_ONLY', "Names Only",
             "Create empty target shapekeys using the selected source keys' names"),
            ('MATCH_TOPOLOGY', "Match Topology",
             "Fast direct copy (requires identical vertex count and order)"),
            ('NEAREST_VERTEX', "Nearest Vertex",
             "Use nearest Basis vertex in world space"),
            ('NEAREST_BARYCENTRIC', "Nearest Barycentric",
             "Use nearest point on the source surface and barycentric interpolation"),
            ('RAYCAST', "Raycast",
             "Cast along target vertex normal to the source surface and barycentrically transfer"),
        ),
        default='MATCH_TOPOLOGY',
    )
    transfer_distance_ratio: FloatProperty(
        name="Max Distance %",
        description=(
            "Maximum distance as a percentage of source object size.\n"
            "Used to limit nearest / barycentric / raycast transfers.\n"
            "0 = no limit"
        ),
        default=0.01,
        min=0.0,
        soft_max=0.05,
    )
    transfer_create_missing: BoolProperty(
        name="Create Missing",
        description="Create shapekeys on the target if they don't exist",
        default=True,
    )
    transfer_overwrite_existing: BoolProperty(
        name="Overwrite",
        description="Overwrite existing shapekeys with the same name on the target",
        default=False,
    )
    transfer_copy_settings: BoolProperty(
        name="Copy Settings",
        description="Copy value, slider range, mute, interpolation, etc. from source keys",
        default=True,
    )

    # UI foldouts
    show_groups: BoolProperty(name="Show Groups", default=False)
    show_sync_settings: BoolProperty(name="Shapekey Sync Settings", default=False)
    show_missing_sync_keys: BoolProperty(
        name="Show Missing Keys",
        description="Show source shapekeys that are missing from the active sync target",
        default=False,
    )
    missing_sync_key_index: IntProperty(default=-1, options={'HIDDEN', 'SKIP_SAVE'})
    show_rename: BoolProperty(name="Show Rename", default=False)
    show_transfer: BoolProperty(name="Shape Key Transfer", default=False)
    show_batch: BoolProperty(name="Show Batch Edits", default=False)

# =====================================================
# Shapekey value sync
# =====================================================

_SKO_SYNC_RUNTIME = {
    "running": False,
    "source_name": "",
    "default_source_name": "",
    "mode_source_name": "",
    "timer": None,
    "wm": None,
    "edit_source_name": "",
    "edit_snapshots": {},
    "last_sync_source_name": "",
    "last_sync_values": {},
    "last_sync_ranges": {},
    "solo_source_name": "",
    "solo_target_name": "",
    "solo_key_name": "",
    "solo_snapshots": {},
}


def _sko_sync_redraw(*, refresh_values=False):
    if refresh_values:
        _SKO_SYNC_RUNTIME["last_sync_source_name"] = ""
    manager = getattr(bpy.context, "window_manager", None)
    for window in manager.windows if manager else ():
        for area in window.screen.areas:
            area.tag_redraw()


def _sko_sync_restore_edit_values():
    """Restore the source's slider values saved before Edit Mode override."""
    source_name = _SKO_SYNC_RUNTIME["edit_source_name"]
    source = bpy.data.objects.get(source_name) if source_name else None
    values = _SKO_SYNC_RUNTIME["edit_snapshots"].get(source_name, {})
    if source and source.data.shape_keys:
        keys = {key.name.casefold(): key for key in source.data.shape_keys.key_blocks}
        for key_name, value in values.items():
            key = keys.get(key_name)
            if key:
                key.value = value
    _SKO_SYNC_RUNTIME["edit_snapshots"] = {}
    _SKO_SYNC_RUNTIME["edit_source_name"] = ""
    return source


def _sko_sync_family_meshes(obj):
    if not obj or obj.type != 'MESH':
        return []
    if not obj.parent:
        return [obj]
    return [candidate for candidate in bpy.data.objects
            if candidate.type == 'MESH' and candidate.parent == obj.parent]


def _sko_sync_descendant_meshes(root):
    """Return the root mesh, if any, and every mesh object below it in the hierarchy."""
    if not root:
        return []
    meshes = []
    pending = [root]
    visited = set()
    while pending:
        current = pending.pop()
        pointer = current.as_pointer()
        if pointer in visited:
            continue
        visited.add(pointer)
        if current.type == 'MESH':
            meshes.append(current)
        pending.extend(current.children)
    return meshes


def _sko_sync_meshes_for_target_item(item):
    target = getattr(item, "target_object", None)
    if not target:
        return []
    if getattr(item, "include_children", False):
        return _sko_sync_descendant_meshes(target)
    return [target] if target.type == 'MESH' else []


def _sko_sync_target_root(target):
    """Preserve the explicitly chosen object as a distinct sync target."""
    if not target:
        return None, False
    return target, target.type != 'MESH'


def _sko_sync_source_label(source):
    family = _sko_sync_family_meshes(source)
    if source and source.parent and len(family) > 1:
        return source.parent.name
    return source.name if source else "Unknown mesh"


def _sko_sync_attribution_object(source):
    """Use the parent label for a source represented by sibling meshes."""
    family = _sko_sync_family_meshes(source)
    if source and source.parent and len(family) > 1:
        return source.parent
    return source


def _sko_sync_rule_origin(mesh, item):
    """Return the true rule owner, repairing older self-target misattribution."""
    origin = getattr(item, "added_by", None)
    target = getattr(item, "target_object", None)
    family = _sko_sync_family_meshes(mesh)
    if not origin or (origin == target and target not in family):
        return _sko_sync_attribution_object(mesh)
    return origin


def _sko_sync_source_target(source):
    """Return a family root when it represents multiple sibling source meshes."""
    family = _sko_sync_family_meshes(source)
    if source and source.parent and len(family) > 1:
        return source.parent, True
    return source, False


def _sko_sync_existing_owners(target_meshes, exclude_source=None):
    """Find distinct source families that already target any requested mesh."""
    target_meshes = set(target_meshes)
    excluded = {mesh.as_pointer() for mesh in _sko_sync_family_meshes(exclude_source)}
    owners = {}
    for candidate in bpy.data.objects:
        if candidate.type != 'MESH' or candidate.as_pointer() in excluded:
            continue
        family = _sko_sync_family_meshes(candidate)
        family_id = tuple(sorted(mesh.as_pointer() for mesh in family))
        for item in getattr(candidate, "sko_sync_targets", ()):
            if target_meshes.intersection(_sko_sync_meshes_for_target_item(item)):
                owners.setdefault(family_id, candidate)
                break
    return list(owners.values())


def _sko_sync_config_owner(source):
    """Keep extra-target settings attached to the default source during mode overrides."""
    if _SKO_SYNC_RUNTIME["running"]:
        default_source = bpy.data.objects.get(_SKO_SYNC_RUNTIME["default_source_name"])
        if default_source:
            return default_source
    if source:
        family = _sko_sync_family_meshes(source)
        family_pointers = {candidate.as_pointer() for candidate in family}
        incoming_owners = []
        for candidate in bpy.data.objects:
            if candidate.type != 'MESH' or candidate.as_pointer() in family_pointers:
                continue
            if any(source in _sko_sync_meshes_for_target_item(item)
                   for item in getattr(candidate, "sko_sync_targets", ())):
                incoming_owners.append(candidate)
        incoming_families = {}
        for candidate in incoming_owners:
            candidate_family = _sko_sync_family_meshes(candidate)
            family_id = tuple(sorted(mesh.as_pointer() for mesh in candidate_family))
            incoming_families.setdefault(family_id, candidate)
        if len(incoming_families) == 1:
            return next(iter(incoming_families.values()))
        if getattr(source, "sko_sync_targets", ()):
            return source
        for candidate in family:
            if candidate != source and getattr(candidate, "sko_sync_targets", ()):
                return candidate
    return source


def _sko_sync_propagate_targets(source):
    """Keep additional target rules shared across source sibling meshes."""
    family = _sko_sync_family_meshes(source)
    if not family:
        return 0

    rules = []
    seen = set()
    for mesh in family:
        for item in getattr(mesh, "sko_sync_targets", ()):
            target = getattr(item, "target_object", None)
            if not target:
                continue
            rule_id = (target.as_pointer(), bool(item.include_children))
            if rule_id in seen:
                continue
            seen.add(rule_id)
            rules.append((
                target,
                bool(item.include_children),
                _sko_sync_rule_origin(mesh, item),
            ))

    added = 0
    for mesh in family:
        mesh_added = 0
        existing_items = {
            (item.target_object.as_pointer(), bool(item.include_children)): item
            for item in getattr(mesh, "sko_sync_targets", ())
            if item.target_object
        }
        existing = set(existing_items)
        for target, include_children, added_by in rules:
            rule_id = (target.as_pointer(), include_children)
            if rule_id in existing:
                if not existing_items[rule_id].added_by and added_by:
                    existing_items[rule_id].added_by = added_by
                continue
            item = mesh.sko_sync_targets.add()
            item.target_object = target
            item.include_children = include_children
            item.added_by = added_by
            existing.add(rule_id)
            added += 1
            mesh_added += 1
        if mesh_added:
            mesh.sko_sync_target_index = min(
                max(mesh.sko_sync_target_index, 0), len(mesh.sko_sync_targets) - 1
            )
    return added


def _sko_sync_target_objects(source):
    if not source or source.type != 'MESH':
        return []
    owner = _sko_sync_config_owner(source)
    targets = []
    for family_object in (source, owner):
        for candidate in _sko_sync_family_meshes(family_object):
            if candidate not in targets:
                targets.append(candidate)
    source_family = _sko_sync_family_meshes(owner) or [owner]
    for source_mesh in source_family:
        for item in getattr(source_mesh, "sko_sync_targets", ()):
            for target in _sko_sync_meshes_for_target_item(item):
                if target not in targets:
                    targets.append(target)
    return targets


def _sko_sync_direct_target_objects(source):
    """Return only a source family's immediate targets, without following owners."""
    family = _sko_sync_family_meshes(source)
    targets = list(family)
    for source_mesh in family:
        for item in getattr(source_mesh, "sko_sync_targets", ()):
            for target in _sko_sync_meshes_for_target_item(item):
                if target not in targets:
                    targets.append(target)
    return targets


def _sko_sync_covering_target_name(source, requested_meshes):
    """Find the linked object or hierarchy that already covers these meshes."""
    requested_meshes = set(requested_meshes)
    matches = []
    for source_mesh in _sko_sync_family_meshes(source):
        for item in getattr(source_mesh, "sko_sync_targets", ()):
            target = getattr(item, "target_object", None)
            covered = set(_sko_sync_meshes_for_target_item(item))
            if target and requested_meshes and requested_meshes.issubset(covered):
                matches.append((len(covered), target.name))
    return min(matches)[1] if matches else _sko_sync_source_label(source)


def _sko_sync_all_target_rules():
    """Collect deduplicated origin-to-target rules across mesh families."""
    rules = {}
    for mesh in bpy.data.objects:
        if mesh.type != 'MESH':
            continue
        for item in getattr(mesh, "sko_sync_targets", ()):
            target = getattr(item, "target_object", None)
            if not target:
                continue
            origin = _sko_sync_rule_origin(mesh, item)
            if not origin:
                continue
            rule_id = (
                origin.as_pointer(), target.as_pointer(), bool(item.include_children)
            )
            rules.setdefault(
                rule_id, (origin, target, bool(item.include_children))
            )
    return list(rules.values())


def _sko_sync_rule_target_meshes(target, include_children):
    if not target:
        return []
    if include_children:
        return _sko_sync_descendant_meshes(target)
    return [target] if target.type == 'MESH' else []


def _sko_sync_origin_meshes(origin):
    """Return the source meshes represented by an attribution object."""
    if not origin:
        return []
    if origin.type == 'MESH':
        return _sko_sync_family_meshes(origin)
    return _sko_sync_descendant_meshes(origin)


def _sko_sync_rule_source_meshes(origin, target=None, include_children=None):
    """Find mesh owners carrying a sync rule from origin, optionally for one target."""
    result = []
    for mesh in bpy.data.objects:
        if mesh.type != 'MESH':
            continue
        for item in getattr(mesh, "sko_sync_targets", ()):
            item_origin = _sko_sync_rule_origin(mesh, item)
            if item_origin != origin:
                continue
            if target is not None and item.target_object != target:
                continue
            if (include_children is not None
                    and item.include_children != include_children):
                continue
            result.append(mesh)
            break
    return result


def _sko_sync_connected_target_rules(obj):
    """List target rules in the undirected chain connected to this mesh."""
    if not obj or obj.type != 'MESH':
        return []
    rules = _sko_sync_all_target_rules()
    if not rules:
        return []

    source_root = _sko_sync_attribution_object(obj)
    adjacency = {}
    for origin, target, _include_children in rules:
        origin_id = origin.as_pointer()
        target_id = target.as_pointer()
        adjacency.setdefault(origin_id, set()).add(target_id)
        adjacency.setdefault(target_id, set()).add(origin_id)

    seeds = set()
    if source_root and source_root.as_pointer() in adjacency:
        seeds.add(source_root.as_pointer())
    for _origin, target, include_children in rules:
        if obj in _sko_sync_rule_target_meshes(target, include_children):
            seeds.add(target.as_pointer())
    if not seeds:
        return []

    connected = set()
    pending = list(seeds)
    while pending:
        node_id = pending.pop()
        if node_id in connected:
            continue
        connected.add(node_id)
        pending.extend(adjacency.get(node_id, ()))

    connected_rules = [
        rule for rule in rules
        if rule[0].as_pointer() in connected and rule[1].as_pointer() in connected
    ]
    incoming = {target.as_pointer() for _origin, target, _children in connected_rules}
    roots = []
    seen_roots = set()
    for origin, _target, _children in connected_rules:
        origin_id = origin.as_pointer()
        if origin_id not in incoming and origin_id not in seen_roots:
            roots.append(origin)
            seen_roots.add(origin_id)

    display = []
    for root in roots:
        if not source_root or root != source_root:
            display.append(("ROOT", root, None, False))
    for origin, target, include_children in connected_rules:
        if obj in _sko_sync_rule_target_meshes(target, include_children):
            continue
        display.append(("TARGET", target, origin, include_children))
    return display


def _sko_sync_pair_id(first, second):
    return tuple(sorted((str(first).casefold(), str(second).casefold())))


def _sko_sync_add_pair_to_family(obj, first_name, second_name, inverse=False):
    """Store a directed local rule on each sibling that has either endpoint."""
    first_name = first_name or ""
    second_name = second_name or ""
    if (not first_name.strip() or not second_name.strip()
            or first_name.casefold() == second_name.casefold()):
        return 0

    added = 0
    owner = _sko_sync_config_owner(obj)
    family = _sko_sync_target_objects(obj)
    if owner and owner in family:
        family.remove(owner)
        family.insert(0, owner)
    for mesh in family:
        key_blocks = iter_keyblocks(mesh)
        available = {key.name.casefold(): key.name for key in key_blocks}
        directions = ((first_name, second_name),)
        if mesh != owner:
            directions += ((second_name, first_name),)
        for local_name, alternate_name in directions:
            actual_local_name = available.get(local_name.casefold())
            if not actual_local_name:
                continue
            local_key = next((key for key in key_blocks
                              if key.name == actual_local_name), None)
            if local_key and is_basis_key(mesh, local_key):
                continue
            pair_id = _sko_sync_pair_id(first_name, second_name)
            exists = any(
                _sko_sync_pair_id(item.key_name, item.match_name) == pair_id
                and item.key_name.casefold() == actual_local_name.casefold()
                for item in mesh.sko_sync_matches
            )
            if exists:
                continue
            item = mesh.sko_sync_matches.add()
            item.key_name = actual_local_name
            item.match_name = alternate_name
            item.inverse = bool(inverse)
            added += 1
    return added


def _sko_sync_propagate_matches(obj):
    """Copy known match pairs to siblings that contain either key name."""
    pairs = {}
    owner = _sko_sync_config_owner(obj)
    family = _sko_sync_target_objects(obj)
    if owner and owner in family:
        family.remove(owner)
        family.insert(0, owner)
    for mesh in family:
        for item in mesh.sko_sync_matches:
            pair_id = _sko_sync_pair_id(item.key_name, item.match_name)
            pairs.setdefault(
                pair_id, (item.key_name, item.match_name, bool(item.inverse))
            )

    for first_name, second_name, inverse in pairs.values():
        _ = _sko_sync_add_pair_to_family(obj, first_name, second_name, inverse)


def _sko_sync_exclusion_id(item):
    target = getattr(item, "target_object", None)
    return (
        item.key_name.casefold(),
        target.as_pointer() if target else 0,
        bool(item.include_children),
    )


def _sko_sync_propagate_exclusions(obj):
    """Copy exclusions only to related meshes containing the excluded key."""
    owner = _sko_sync_config_owner(obj) or obj
    if not owner or owner.type != 'MESH':
        return 0

    family = _sko_sync_target_objects(owner)
    if owner not in family:
        family.insert(0, owner)
    canonical = {
        _sko_sync_exclusion_id(item): (
            item.key_name, item.target_object, bool(item.include_children),
        )
        for item in getattr(owner, "sko_sync_exclusions", ())
    }
    if not canonical:
        return 0
    changed = 0
    for mesh in family:
        exclusions = getattr(mesh, "sko_sync_exclusions", None)
        if exclusions is None:
            continue
        mesh_keys = {
            key.name.casefold() for key in iter_keyblocks(mesh)
        }
        applicable = {
            rule_id: rule
            for rule_id, rule in canonical.items()
            if (not rule[0] or rule[0].casefold() in mesh_keys)
        }
        if mesh != owner:
            for index in range(len(exclusions) - 1, -1, -1):
                if _sko_sync_exclusion_id(exclusions[index]) not in applicable:
                    exclusions.remove(index)
                    changed += 1
        existing = {_sko_sync_exclusion_id(item) for item in exclusions}
        if mesh == owner:
            continue
        for rule_id, (key_name, target, include_children) in applicable.items():
            if rule_id in existing:
                continue
            item = exclusions.add()
            item.key_name = key_name
            item.target_object = target
            item.include_children = include_children
            existing.add(rule_id)
            changed += 1
    return changed


def _sko_sync_remove_pair_from_family(obj, first_name, second_name):
    pair_id = _sko_sync_pair_id(first_name, second_name)
    removed = 0
    for mesh in _sko_sync_target_objects(obj):
        matches = mesh.sko_sync_matches
        for index in range(len(matches) - 1, -1, -1):
            item = matches[index]
            if _sko_sync_pair_id(item.key_name, item.match_name) == pair_id:
                matches.remove(index)
                removed += 1
    return removed


def _sko_sync_match_display_rule(obj, item):
    """Show each mirrored rule in the orientation stored by its source family."""
    pair_id = _sko_sync_pair_id(item.key_name, item.match_name)
    owner = _sko_sync_config_owner(obj)
    source_family = _sko_sync_family_meshes(owner) or ([owner] if owner else [])
    if owner:
        for candidate in getattr(owner, "sko_sync_matches", ()):
            if _sko_sync_pair_id(candidate.key_name, candidate.match_name) == pair_id:
                return candidate.key_name, candidate.match_name
    for source_mesh in source_family:
        for candidate in getattr(source_mesh, "sko_sync_matches", ()):
            if _sko_sync_pair_id(candidate.key_name, candidate.match_name) == pair_id:
                return candidate.key_name, candidate.match_name
    return item.key_name, item.match_name


def _sko_sync_match_is_inverse(obj, item):
    """Read the inverse flag from the canonical source family's rule."""
    pair_id = _sko_sync_pair_id(item.key_name, item.match_name)
    owner = _sko_sync_config_owner(obj)
    family = _sko_sync_family_meshes(owner) or ([owner] if owner else [])
    for mesh in family:
        for candidate in getattr(mesh, "sko_sync_matches", ()):
            if _sko_sync_pair_id(candidate.key_name, candidate.match_name) == pair_id:
                return bool(candidate.inverse)
    return bool(item.inverse)


def _sko_sync_match_meshes(obj, alternate_name):
    """List unique synced meshes containing the custom match's alternate key."""
    alternate_name = alternate_name.casefold()
    matches = []
    for mesh in _sko_sync_target_objects(obj):
        if _sko_sync_key_is_excluded(obj, mesh, alternate_name):
            continue
        shape_keys = getattr(mesh.data, "shape_keys", None)
        if not shape_keys:
            continue
        matching_names = []
        for key in shape_keys.key_blocks:
            name = key.name.casefold()
            if name != alternate_name or is_basis_key(mesh, key):
                continue
            if key.name not in matching_names:
                matching_names.append(key.name)
        if matching_names:
            matches.append((mesh, matching_names))
    return matches


def _sko_sync_match_applies_label(obj, item):
    """Describe whether this rule also applies to the mesh showing it."""
    _, alternate_name = _sko_sync_match_display_rule(obj, item)
    meshes = _sko_sync_match_meshes(obj, alternate_name)
    self_applies = any(mesh == obj for mesh, _key_names in meshes)
    if self_applies:
        other_count = len(meshes) - 1
        if other_count == 0:
            return "(applies to self)"
        mesh_label = "mesh" if other_count == 1 else "meshes"
        return f"(applies to self + {other_count} {mesh_label})"
    count = len(meshes)
    if count == 0:
        return "(inactive)"
    mesh_label = "mesh" if count == 1 else "meshes"
    return f"(applies to {count} {mesh_label})"


def _sko_sync_apply_values(source, values, ranges=None):
    """Apply matching values and ranges to sibling and explicitly targeted meshes."""
    if not source or source.type != 'MESH' or not source.data.shape_keys:
        return 0
    values = dict(values)
    ranges = dict(ranges or {})
    source_keys = {key.name.casefold(): key for key in source.data.shape_keys.key_blocks}
    source_driver_names = _sko_shape_key_active_driver_names(source)

    owner = _sko_sync_config_owner(source)
    rule_meshes = _sko_sync_family_meshes(owner) or ([owner] if owner else [source])
    if owner and owner in rule_meshes:
        rule_meshes.remove(owner)
        rule_meshes.insert(0, owner)
    seen_pairs = set()
    for rule_mesh in rule_meshes:
        for item in getattr(rule_mesh, "sko_sync_matches", ()):
            pair_id = _sko_sync_pair_id(item.key_name, item.match_name)
            if pair_id in seen_pairs:
                continue
            seen_pairs.add(pair_id)
            source_key_name, match_name = _sko_sync_match_display_rule(rule_mesh, item)
            source_key_name = source_key_name.casefold()
            match_name = match_name.casefold()
            if source_key_name not in source_keys or source_key_name not in values:
                continue
            source_value = values[source_key_name]
            source_range = ranges.get(source_key_name)
            if source_range is None:
                source_key = source_keys[source_key_name]
                source_range = (source_key.slider_min, source_key.slider_max)
            if _sko_sync_match_is_inverse(rule_mesh, item):
                source_value = source_range[0] + source_range[1] - source_value
            values[match_name] = source_value
            ranges[match_name] = source_range

    for name, value in values.items():
        source_key = source_keys.get(name)
        if not source_key:
            continue
        if name in source_driver_names:
            continue
        key_range = ranges.get(name)
        if key_range:
            _sko_set_key_slider_range(source_key, *key_range)
        if source_key.value != value:
            source_key.value = value
    changed = 0
    for target in _sko_sync_target_objects(source):
        if target == source or not target.data.shape_keys:
            continue
        target_keys = {key.name.casefold(): key for key in target.data.shape_keys.key_blocks}
        target_driver_names = _sko_shape_key_active_driver_names(target)
        for name, value in values.items():
            target_key = target_keys.get(name)
            if not target_key:
                continue
            if _sko_sync_key_is_excluded(
                    source, target, name,
                    target_driver_names=target_driver_names):
                continue
            key_range = ranges.get(name)
            if key_range:
                slider_min, slider_max = key_range
                if (target_key.slider_min != slider_min
                        or target_key.slider_max != slider_max):
                    _sko_set_key_slider_range(target_key, slider_min, slider_max)
                    changed += 1
            if target_key.value != value:
                target_key.value = value
                changed += 1
    return changed


def _sko_sync_restore_solo_values():
    """Restore source sliders saved before a target's solo-key override."""
    source_name = _SKO_SYNC_RUNTIME["solo_source_name"]
    source = bpy.data.objects.get(source_name) if source_name else None
    values = _SKO_SYNC_RUNTIME["solo_snapshots"].get(source_name, {})
    if source and source.data.shape_keys:
        keys = {key.name.casefold(): key for key in source.data.shape_keys.key_blocks}
        for key_name, value in values.items():
            key = keys.get(key_name)
            if key:
                key.value = value
    _SKO_SYNC_RUNTIME["solo_source_name"] = ""
    _SKO_SYNC_RUNTIME["solo_target_name"] = ""
    _SKO_SYNC_RUNTIME["solo_key_name"] = ""
    _SKO_SYNC_RUNTIME["solo_snapshots"] = {}
    return source


def _sko_sync_update_solo_override(target, source):
    """Apply solo-key behavior to the source or a synced sibling mesh."""
    target_key = None
    source_key_name = None
    is_source = bool(target and source and target == source)
    eligible_mode = bool(target and (
        target.mode == 'OBJECT'
        or target.mode in {'VERTEX_PAINT', 'WEIGHT_PAINT', 'TEXTURE_PAINT'}
        or (is_source and target.mode == 'SCULPT')
    ))
    if (target and source and target.type == 'MESH' and eligible_mode
            and target.show_only_shape_key and target.data.shape_keys
            and source.data.shape_keys
            and (is_source or target in _sko_sync_target_objects(source))):
        index = target.active_shape_key_index
        if 0 <= index < len(target.data.shape_keys.key_blocks):
            candidate = target.data.shape_keys.key_blocks[index]
            matching_source_key = _sko_sync_source_key_for_name(source, candidate.name)
            if matching_source_key:
                target_key = candidate
                source_key_name = matching_source_key

    state = _SKO_SYNC_RUNTIME
    new_identity = ((source.name, target.name, target_key.name.casefold())
                    if target_key else None)
    current_identity = (
        (state["solo_source_name"], state["solo_target_name"], state["solo_key_name"])
        if state["solo_source_name"] else None
    )

    if current_identity and current_identity != new_identity:
        previous_source = _sko_sync_restore_solo_values()
        if previous_source and previous_source.data.shape_keys:
            _ = _sko_sync_apply_values(
                previous_source,
                {key.name.casefold(): key.value
                 for key in previous_source.data.shape_keys.key_blocks},
            )

    if not target_key:
        return

    if not state["solo_source_name"]:
        state["solo_source_name"] = source.name
        state["solo_target_name"] = target.name
        state["solo_key_name"] = target_key.name.casefold()
        state["solo_snapshots"] = {
            source.name: {
                key.name.casefold(): key.value
                for key in source.data.shape_keys.key_blocks
            }
        }

    selected_name = source_key_name.casefold()
    for index, key in enumerate(source.data.shape_keys.key_blocks):
        key.value = 1.0 if index > 0 and key.name.casefold() == selected_name else 0.0


def _sko_sync_stop():
    state = _SKO_SYNC_RUNTIME
    try:
        restored_solo_source = _sko_sync_restore_solo_values()
        if restored_solo_source and restored_solo_source.data.shape_keys:
            _ = _sko_sync_apply_values(
                restored_solo_source,
                {key.name.casefold(): key.value
                 for key in restored_solo_source.data.shape_keys.key_blocks},
            )
        restored_source = _sko_sync_restore_edit_values()
        if restored_source and restored_source.data.shape_keys:
            _ = _sko_sync_apply_values(
                restored_source,
                {key.name.casefold(): key.value
                 for key in restored_source.data.shape_keys.key_blocks},
            )
    finally:
        state["running"] = False
        if state["timer"] and state["wm"]:
            try:
                state["wm"].event_timer_remove(state["timer"])
            except Exception:
                pass
        state["timer"] = None
        state["wm"] = None
        state["source_name"] = ""
        state["default_source_name"] = ""
        state["mode_source_name"] = ""
        state["edit_source_name"] = ""
        state["edit_snapshots"] = {}
        state["solo_source_name"] = ""
        state["solo_target_name"] = ""
        state["solo_key_name"] = ""
        state["solo_snapshots"] = {}
        state["last_sync_source_name"] = ""
        state["last_sync_values"] = {}
        state["last_sync_ranges"] = {}
        _sko_sync_redraw()


def _sko_sync_source_for(obj):
    if not _SKO_SYNC_RUNTIME["running"]:
        return None
    source = bpy.data.objects.get(_SKO_SYNC_RUNTIME["source_name"])
    if not source:
        return None
    if obj in _sko_sync_target_objects(source):
        return source


@persistent
def _sko_sync_before_file_load(_dummy):
    if _SKO_SYNC_RUNTIME["running"]:
        try:
            _sko_sync_stop()
        except Exception as exc:
            print(f"BSA: Could not restore all sync values before loading a file: {exc}")
    return None


def _sko_sync_key_is_driven(obj, key):
    source = _sko_sync_source_for(obj)
    if not source or source == obj or not source.data.shape_keys:
        return False
    key_name = key.name.casefold()
    if _sko_sync_key_is_excluded(source, obj, key_name):
        return False
    source_names = {source_key.name.casefold()
                    for source_key in source.data.shape_keys.key_blocks}
    if key_name in source_names:
        return True
    return any(item.key_name.casefold() in source_names
               and item.match_name.casefold() == key_name
               for item in getattr(source, "sko_sync_matches", ()))


def _sko_sync_local_match_driver(obj, key):
    """Return the rule's source key when this key is its driven alias."""
    if (not _SKO_SYNC_RUNTIME["running"] or not obj or not key
            or not obj.data.shape_keys):
        return None
    owner = _sko_sync_config_owner(obj)
    if not owner:
        return None
    key_name = key.name.casefold()
    applicable_meshes = _sko_sync_target_objects(owner)
    if obj not in applicable_meshes:
        return None
    source_names = {
        source_key.name.casefold()
        for source_key in owner.data.shape_keys.key_blocks
    } if owner.data.shape_keys else set()
    for item in getattr(owner, "sko_sync_matches", ()):
        source_name, alternate_name = _sko_sync_match_display_rule(owner, item)
        if (alternate_name.casefold() == key_name
                and source_name.casefold() in source_names
                and source_name.casefold() != key_name
                and not _sko_sync_key_is_excluded(owner, obj, key_name)
                and not is_basis_key(obj, key)):
            return source_name
    return None


def _sko_sync_source_key_for_name(source, name):
    """Resolve a target key name to its exact or custom-matched source key."""
    if not source or not source.data.shape_keys:
        return None
    name_cf = name.casefold()
    source_keys = {key.name.casefold(): key.name
                   for key in source.data.shape_keys.key_blocks}
    if name_cf in source_keys:
        return source_keys[name_cf]
    for item in getattr(source, "sko_sync_matches", ()):
        source_name = item.key_name.casefold()
        if source_name in source_keys and item.match_name.casefold() == name_cf:
            return source_keys[source_name]
    return None


def _sko_sync_source_name_for_sync_name(source, name):
    """Map a synced key or custom-match alias back to its source key name."""
    name_cf = (name or "").casefold()
    if not source or not source.data.shape_keys or not name_cf:
        return None
    source_names = {
        key.name.casefold() for key in source.data.shape_keys.key_blocks
    }
    if name_cf in source_names:
        return name_cf

    owner = _sko_sync_config_owner(source)
    family = _sko_sync_family_meshes(owner) or ([owner] if owner else [])
    for rule_mesh in family:
        for item in getattr(rule_mesh, "sko_sync_matches", ()):
            source_name, alternate_name = _sko_sync_match_display_rule(rule_mesh, item)
            if alternate_name.casefold() == name_cf:
                return source_name.casefold()
    return None


def _sko_sync_key_is_excluded(
        source, target, synced_key_name, *,
        target_driver_names=None):
    """Check whether incoming sync is blocked for this target key."""
    source_key_name = _sko_sync_source_name_for_sync_name(source, synced_key_name)
    if not source_key_name:
        return False

    synced_name = (synced_key_name or "").casefold()
    if target_driver_names is None:
        target_key = next(
            (key for key in iter_keyblocks(target)
             if key.name.casefold() == synced_name),
            None,
        )
        if target_key and _sko_shape_key_has_active_driver(target, target_key):
            return True
    elif synced_name in target_driver_names:
        return True

    owner = _sko_sync_config_owner(source) or source
    exclusions = getattr(owner, "sko_sync_exclusions", ()) if owner else ()
    if not exclusions:
        return False
    for item in exclusions:
        if item.key_name and item.key_name.casefold() != source_key_name:
            continue
        excluded_meshes = _sko_sync_rule_target_meshes(
            item.target_object, item.include_children
        )
        if target in excluded_meshes:
            return True
    return False


def _sko_sync_missing_key_names(source, target):
    """Return non-Basis source keys without a counterpart on this sync target."""
    if (not source or source == target or not source.data.shape_keys
            or source.data == target.data):
        return set()

    target_names = {key.name.casefold() for key in iter_keyblocks(target)}
    candidates = {
        key.name for key in iter_keyblocks(source)
        if not is_basis_key(source, key) and key.name.casefold() not in target_names
    }
    if not candidates:
        return candidates

    owner = _sko_sync_config_owner(source) or source
    covered_names = set()
    seen_pairs = set()
    for mesh in _sko_sync_family_meshes(owner):
        for item in mesh.sko_sync_matches:
            pair = _sko_sync_pair_id(item.key_name, item.match_name)
            if pair in seen_pairs:
                continue
            seen_pairs.add(pair)
            source_name, match_name = _sko_sync_match_display_rule(mesh, item)
            if match_name.casefold() in target_names:
                covered_names.add(source_name.casefold())

    for item in owner.sko_sync_exclusions:
        if target in _sko_sync_rule_target_meshes(item.target_object, item.include_children):
            if not item.key_name:
                return set()
            covered_names.add(item.key_name.casefold())

    return {name for name in candidates if name.casefold() not in covered_names}


def _sko_sync_values(source):
    """Copy current values and slider ranges by case-insensitive key name."""
    if not source or source.type != 'MESH' or not source.data.shape_keys:
        return 0
    edit_override = source.mode == 'EDIT' and not source.use_shape_key_edit_mode
    snapshot_source = _SKO_SYNC_RUNTIME["edit_source_name"]
    if snapshot_source and (not edit_override or snapshot_source != source.name):
        previous_source = _sko_sync_restore_edit_values()
        if previous_source and previous_source.data.shape_keys:
            _ = _sko_sync_apply_values(
                previous_source,
                {key.name.casefold(): key.value for key in previous_source.data.shape_keys.key_blocks},
            )

    source_blocks = source.data.shape_keys.key_blocks
    source_values = {k.name.casefold(): k.value for k in source_blocks}
    source_ranges = {
        k.name.casefold(): (k.slider_min, k.slider_max)
        for k in source_blocks
    }

    if edit_override:
        if not _SKO_SYNC_RUNTIME["edit_snapshots"]:
            _SKO_SYNC_RUNTIME["edit_snapshots"] = {source.name: source_values.copy()}
            _SKO_SYNC_RUNTIME["edit_source_name"] = source.name
        active_index = source.active_shape_key_index
        for index, key in enumerate(source_blocks):
            source_values[key.name.casefold()] = 1.0 if index == active_index and index != 0 else 0.0

    state = _SKO_SYNC_RUNTIME
    if state["last_sync_source_name"] != source.name:
        state["last_sync_source_name"] = source.name
        state["last_sync_values"] = {}
        state["last_sync_ranges"] = {}
    previous_values = state["last_sync_values"]
    previous_ranges = state["last_sync_ranges"]
    changed_values = {
        name: value for name, value in source_values.items()
        if name not in previous_values or previous_values[name] != value
    }
    changed_ranges = {
        name: key_range for name, key_range in source_ranges.items()
        if name not in previous_ranges or previous_ranges[name] != key_range
    }
    dirty_names = changed_values.keys() | changed_ranges.keys()
    changed_values = {name: source_values[name] for name in dirty_names}
    if not changed_values and not changed_ranges:
        state["last_sync_values"] = source_values
        state["last_sync_ranges"] = source_ranges
        return 0
    changed = _sko_sync_apply_values(source, changed_values, changed_ranges)
    state["last_sync_values"] = source_values
    state["last_sync_ranges"] = source_ranges
    return changed


class SKO_OT_ShapeKeySyncContinuous(Operator):
    bl_idname = "shapekey_organizer.shapekey_sync_continuous"
    bl_label = "Toggle Continuous Sync"
    bl_description = "Continuously sync matching shapekey values and slider ranges for this mesh"

    _timer = None
    _source_name = ""

    def modal(self, context, event):
        if not _SKO_SYNC_RUNTIME["running"] or self._timer != _SKO_SYNC_RUNTIME["timer"]:
            return {'CANCELLED'}
        if event.type == 'ESC':
            _sko_sync_stop()
            return {'CANCELLED'}
        if event.type == 'TIMER':
            active = context.view_layer.objects.active
            default_name = _SKO_SYNC_RUNTIME["default_source_name"]
            if (active and active.type == 'MESH'
                    and active.mode in {
                        'EDIT', 'SCULPT', 'VERTEX_PAINT', 'WEIGHT_PAINT', 'TEXTURE_PAINT'
                    }
                    and active.data.shape_keys and active.data.shape_keys.key_blocks):
                if not _SKO_SYNC_RUNTIME["mode_source_name"]:
                    _SKO_SYNC_RUNTIME["mode_source_name"] = active.name
                source_name = _SKO_SYNC_RUNTIME["mode_source_name"]
            else:
                _SKO_SYNC_RUNTIME["mode_source_name"] = ""
                source_name = default_name
            if source_name != self._source_name:
                self._source_name = source_name
                _SKO_SYNC_RUNTIME["source_name"] = source_name
                _sko_sync_redraw()
            source = bpy.data.objects.get(self._source_name)
            if not source or source.type != 'MESH' or not source.data.shape_keys:
                _sko_sync_stop()
                return {'CANCELLED'}
            if source.mode != 'EDIT' and _SKO_SYNC_RUNTIME["edit_source_name"]:
                previous_source = _sko_sync_restore_edit_values()
                if previous_source and previous_source.data.shape_keys:
                    _ = _sko_sync_apply_values(
                        previous_source,
                        {key.name.casefold(): key.value
                         for key in previous_source.data.shape_keys.key_blocks},
                    )
            try:
                _sko_sync_update_solo_override(active, source)
                _ = _sko_sync_values(source)
            except Exception as exc:
                try:
                    _sko_sync_stop()
                except Exception as restore_error:
                    print(f"BSA: Could not restore all sync values: {restore_error}")
                self.report({'ERROR'}, f"Shape key sync stopped: {exc}")
                return {'CANCELLED'}
        return {'PASS_THROUGH'}

    def invoke(self, context, event):
        if _SKO_SYNC_RUNTIME["running"]:
            _sko_sync_stop()
            self.report({'INFO'}, "Continuous shapekey sync stopped.")
            return {'FINISHED'}
        source = active_obj_mesh(context)
        if not source or not source.data.shape_keys:
            self.report({'WARNING'}, "Select a mesh with shapekeys.")
            return {'CANCELLED'}
        config_owner = _sko_sync_config_owner(source) or source
        _ = _sko_sync_propagate_targets(config_owner)
        _sko_sync_propagate_matches(source)
        _ = _sko_sync_propagate_exclusions(source)
        self._source_name = source.name
        wm = context.window_manager
        self._timer = wm.event_timer_add(0.1, window=context.window)
        _SKO_SYNC_RUNTIME.update(
            running=True,
            source_name=source.name,
            default_source_name=source.name,
            mode_source_name=(
                source.name if source.mode in {
                    'EDIT', 'SCULPT', 'VERTEX_PAINT', 'WEIGHT_PAINT', 'TEXTURE_PAINT'
                } else ""
            ),
            last_sync_source_name="",
            last_sync_values={},
            last_sync_ranges={},
            timer=self._timer,
            wm=wm,
        )
        wm.modal_handler_add(self)
        _sko_sync_redraw()
        self.report({'INFO'}, f"Syncing shapekeys from {source.name}.")
        return {'RUNNING_MODAL'}

# =====================================================
# UI List
# =====================================================

class SKO_UL_ShapeKeys(UIList):
    bl_idname = "SKO_UL_shapekeys"

    def draw_filter(self, context, layout):
        pass

    def draw_item(self, context, layout, data, item, icon, active_data, active_propname, index):
        key = item
        if not key:
            return
        obj = context.object
        is_active = (getattr(obj, "active_shape_key_index", -1) == index)
        sel = get_sel(key, obj)
        gname = get_group(key)

        split = layout.split(factor=0.5)
        left  = split.row(align=True)
        right = split.row(align=True)

        if is_active:
            left.active = True
            right.active = True

        native_selected = bool(getattr(key, "select", False)) and not is_active
        match_driver = _sko_sync_local_match_driver(obj, key)

        left_split = left.split(factor=0.75)
        name_row = left_split.row(align=True)
        name_row.alignment = 'LEFT'
        if match_driver:
            name_row.alert = True
        key_label = (f"{key.name} (driven by {match_driver})"
                     if match_driver else key.name)
        btn = name_row.operator("shapekey_organizer.key_click", text=key_label, emboss=native_selected, depress=native_selected)
        btn.key_name = key.name
        btn.key_index = index

        group_cell = left_split.row(align=True)
        group_cell.alignment = 'RIGHT'
        if gname:
            group_cell.label(text=gname, icon='OUTLINER_COLLECTION')
        else:
            group_cell.separator()

        value_cell = right.row(align=True)
        driven = _sko_sync_key_is_driven(obj, key)
        if driven or match_driver:
            value_cell.alert = True
        value_cell.prop(key, 'value', text="")
        right.prop(key, 'mute', text="", icon_only=True, icon='HIDE_OFF')
        op = right.operator(
            "shapekey_organizer.toggle_select",
            text="",
            icon='CHECKBOX_HLT' if sel else 'CHECKBOX_DEHLT',
            depress=sel
        )
        op.key_name = key.name

    def filter_items(self, context, data, propname):
        try:
            ks = getattr(data, propname)
        except Exception:
            ks = []
        props = getattr(context.scene, 'shapekey_organizer', None)
        query = (props.search.lower().strip() if props else "")
        group = (props.filter_group.strip() if props else "")

        flt_flags = []
        for k in ks:
            show = True
            if query and query not in k.name.lower():
                show = False
            if show and group and get_group(k) != group:
                show = False
            flt_flags.append(self.bitflag_filter_item if show else 0)
        return flt_flags, list(range(len(flt_flags)))


def _sko_visible_missing_key_indices(props, key_blocks, missing):
    query = props.search.strip().casefold()
    group = props.filter_group.strip()
    return [
        index for index, key in enumerate(key_blocks)
        if key.name in missing and query in key.name.casefold()
        and (not group or get_group(key) == group)
    ]


class SKO_UL_MissingSyncKeys(UIList):
    bl_idname = "SKO_UL_missing_sync_keys"

    def draw_filter(self, context, layout):
        pass

    def filter_items(self, context, data, propname):
        obj = active_obj_mesh(context)
        source = _sko_sync_source_for(obj) if obj else None
        missing = _sko_sync_missing_key_names(source, obj) if obj else set()
        props = context.scene.shapekey_organizer
        key_blocks = getattr(data, propname)
        flags = [0] * len(key_blocks)
        for index in _sko_visible_missing_key_indices(props, key_blocks, missing):
            flags[index] = self.bitflag_filter_item
        return flags, []

    def draw_item(self, context, layout, data, item, icon, active_data, active_propname, index):
        layout.label(text=item.name)
        row = layout.row(align=True)
        row.enabled = context.object.mode == 'OBJECT'
        row.operator(
            "shapekey_organizer.add_missing_sync_key", text="Create Empty", icon='ADD',
        ).key_name = item.name


class SKO_OT_AddMissingSyncKey(Operator):
    bl_idname = "shapekey_organizer.add_missing_sync_key"
    bl_label = "Add Missing Shapekey"
    bl_description = "Create an empty shapekey on the sync target and make it active"
    bl_options = {'INTERNAL', 'UNDO'}

    key_name: StringProperty(options={'HIDDEN', 'SKIP_SAVE'})

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj or obj.mode != 'OBJECT':
            self.report({'WARNING'}, "Select a sync target in Object Mode.")
            return {'CANCELLED'}
        source = _sko_sync_source_for(obj)
        missing = _sko_sync_missing_key_names(source, obj)
        if self.key_name not in missing:
            self.report({'WARNING'}, "This shapekey is no longer missing from the sync target.")
            return {'CANCELLED'}

        try:
            if not obj.data.shape_keys:
                basis_name = source.data.shape_keys.reference_key.name
                obj.shape_key_add(name=basis_name, from_mix=False)
            key = obj.shape_key_add(name=self.key_name, from_mix=False)
        except RuntimeError as exc:
            self.report({'ERROR'}, f"Could not create shapekey: {exc}")
            return {'CANCELLED'}

        props = context.scene.shapekey_organizer
        source_keys = source.data.shape_keys.key_blocks
        created_index = source_keys.find(self.key_name)
        missing.remove(self.key_name)
        visible_indices = _sko_visible_missing_key_indices(props, source_keys, missing)
        props.missing_sync_key_index = next(
            (index for index in visible_indices if index > created_index),
            visible_indices[-1] if visible_indices else -1,
        )
        _sko_clear_native_key_selection(obj, obj.data.shape_keys.key_blocks.find(key.name))
        _sko_sync_redraw(refresh_values=True)
        return {'FINISHED'}


class SKO_UL_Groups(UIList):
    bl_idname = "SKO_UL_groups"

    def draw_filter(self, context, layout):
        pass

    def filter_items(self, context, data, propname):
        self.use_filter_show = False
        self.use_filter_invert = False
        self.use_filter_sort_alpha = False
        self.use_filter_sort_reverse = False

        try:
            items = getattr(data, propname)
        except Exception:
            items = []
        flags = [self.bitflag_filter_item] * len(items)
        return flags, list(range(len(items)))

    def draw_item(self, context, layout, data, item, icon, active_data, active_propname, index):
        if not item:
            return
        row = layout.row(align=True)
        row.label(text=item.name)


class SKO_UL_SyncMatches(UIList):
    bl_idname = "SKO_UL_sync_matches"

    def draw_filter(self, context, layout):
        pass

    def filter_items(self, context, data, propname):
        try:
            items = getattr(data, propname)
        except Exception:
            items = []
        return [self.bitflag_filter_item] * len(items), list(range(len(items)))

    def draw_item(self, context, layout, data, item, icon, active_data,
                  active_propname, index):
        if item:
            row = layout.row(align=True)
            source_name, alternate_name = _sko_sync_match_display_rule(data, item)
            row.label(text=(
                f"{source_name} -> {alternate_name} "
                f"{_sko_sync_match_applies_label(data, item)}"
            ),
                      icon='SHAPEKEY_DATA')


class SKO_UL_SyncTargets(UIList):
    bl_idname = "SKO_UL_sync_targets"

    def draw_filter(self, context, layout):
        pass

    def filter_items(self, context, data, propname):
        try:
            items = getattr(data, propname)
        except Exception:
            items = []
        return [self.bitflag_filter_item] * len(items), list(range(len(items)))

    def draw_item(self, context, layout, data, item, icon, active_data,
                  active_propname, index):
        target = item.target_object if item else None
        if not target:
            label = "(Missing object)"
        else:
            source = data if getattr(data, "type", None) == 'MESH' else None
            context_obj = getattr(context, "object", None)
            meshes = _sko_sync_meshes_for_target_item(item)
            is_target_context = context_obj == target or context_obj in meshes
            source_family = _sko_sync_family_meshes(source) if source else []
            is_source_context = bool(context_obj and context_obj in source_family)

            if source and not is_source_context and is_target_context:
                label = _sko_sync_source_label(source)
            elif item.include_children:
                mesh_count = len(meshes)
                mesh_label = "mesh" if mesh_count == 1 else "meshes"
                label = f"{target.name} ({mesh_count} {mesh_label})"
            else:
                label = target.name
            added_by = item.added_by
            if not added_by and source:
                added_by = _sko_sync_attribution_object(source)
            if added_by and not is_source_context and not is_target_context:
                label = f"{label} (added by {_sko_sync_source_label(added_by)})"
        target_icon = ('OUTLINER_OB_ARMATURE' if target and target.type == 'ARMATURE'
                       else 'OUTLINER_OB_MESH' if target and target.type == 'MESH'
                       else 'OUTLINER_OB_EMPTY')
        layout.label(text=label, icon=target_icon)

# =====================================================
# Operators
# =====================================================

def _sko_sync_match_name_update(self, context):
    """Redraw the add dialog as the alternate key name is edited."""
    area = getattr(context, "area", None) if context else None
    if area:
        area.tag_redraw()
    window = getattr(context, "window", None) if context else None
    screen = getattr(window, "screen", None) if window else None
    if screen:
        for area in screen.areas:
            area.tag_redraw()


class SKO_OT_SyncMatchAdd(Operator):
    bl_idname = "shapekey_organizer.sync_match_add"
    bl_label = "Add Matching Rule"
    bl_description = "Match this source key with an alternate name across synced meshes"
    bl_options = {'REGISTER', 'UNDO'}

    key_name: StringProperty(name="Source Key")
    inverse: BoolProperty(name="Inverse", default=False)
    match_name: StringProperty(
        name="Also Match",
        description="Alternate shapekey name to match on sibling meshes",
        default="",
        update=_sko_sync_match_name_update,
    )

    def invoke(self, context, event):
        self.key_name = ""
        self.match_name = ""
        self.inverse = False
        return context.window_manager.invoke_props_dialog(self, width=360)

    def cancel(self, context):
        self.key_name = ""
        self.match_name = ""
        self.inverse = False

    def draw(self, context):
        obj = active_obj_mesh(context)
        if obj and obj.data.shape_keys:
            self.layout.prop_search(self, "key_name", obj.data.shape_keys, "key_blocks", text="Source Key")
        else:
            self.layout.prop(self, "key_name", text="Source Key")
        self.layout.prop(self, "match_name", text="Also Match")
        self.layout.prop(self, "inverse", text="Inverse")
        if self.inverse:
            notice = self.layout.box()
            notice.label(text="Inverts the matched value: 1.0 -> 0.0, 0.0 -> 1.0.")
        self.layout.label(text="Applied to synced meshes with either key.")
        alternate_name = self.match_name.strip().casefold()
        if (alternate_name and obj and obj.data.shape_keys
                and any(key.name.casefold() == alternate_name
                        and key.name.casefold() != self.key_name.casefold()
                        for key in iter_keyblocks(obj))):
            warning = self.layout.box()
            warning.alert = True
            warning.label(text="This shapekey already exists on this mesh.", icon='ERROR')
            warning.label(
                text="It will share the source slider - add this rule only if intended."
            )

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj or not obj.data.shape_keys:
            self.report({'WARNING'}, "Select a mesh with shapekeys.")
            self.key_name = ""
            self.match_name = ""
            self.inverse = False
            return {'CANCELLED'}

        source_key, ambiguous_key = _sko_find_shape_key(obj, self.key_name)
        match_name = self.match_name.strip()
        if not source_key:
            message = ("Enter the exact source shapekey name; case-insensitive matching is ambiguous."
                       if ambiguous_key else "Choose a source shapekey from the list.")
            self.report({'WARNING'}, message)
            self.key_name = ""
            self.match_name = ""
            self.inverse = False
            return {'CANCELLED'}
        if is_basis_key(obj, source_key):
            self.report({'WARNING'}, "Choose a non-Basis source key.")
            self.key_name = ""
            self.match_name = ""
            self.inverse = False
            return {'CANCELLED'}
        if not match_name or match_name.casefold() == source_key.name.casefold():
            self.report({'WARNING'}, "Enter a different alternate key name.")
            self.key_name = ""
            self.match_name = ""
            self.inverse = False
            return {'CANCELLED'}

        pair_id = _sko_sync_pair_id(source_key.name, match_name)
        family = _sko_sync_target_objects(obj)
        already_exists = any(
            _sko_sync_pair_id(item.key_name, item.match_name) == pair_id
            for mesh in family
            for item in mesh.sko_sync_matches
        )
        added = _sko_sync_add_pair_to_family(
            obj, source_key.name, match_name, inverse=self.inverse
        )
        _sko_sync_propagate_matches(obj)
        for index, item in enumerate(obj.sko_sync_matches):
            if (item.key_name.casefold() == source_key.name.casefold()
                    and item.match_name.casefold() == match_name.casefold()):
                obj.sko_sync_match_index = index
                break
        _sko_sync_redraw(refresh_values=True)
        if added:
            self.report({'INFO'}, f"Added matching rule to {added} mesh rule(s).")
        elif already_exists:
            self.report({'INFO'}, "That matching rule already exists on matching siblings.")
        else:
            self.report({'WARNING'}, "No synced mesh could use this matching rule.")
        self.key_name = ""
        self.match_name = ""
        self.inverse = False
        return {'FINISHED'}


class SKO_OT_SyncMatchRemove(Operator):
    bl_idname = "shapekey_organizer.sync_match_remove"
    bl_label = "Remove Matching Rule"
    bl_description = "Remove this matching rule from all sibling meshes"
    bl_options = {'REGISTER', 'UNDO'}

    key_name: StringProperty(options={'SKIP_SAVE'})
    match_name: StringProperty(options={'SKIP_SAVE'})

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj or not obj.sko_sync_matches:
            return {'CANCELLED'}
        if self.key_name and self.match_name:
            key_name = self.key_name
            match_name = self.match_name
            index = next((i for i, item in enumerate(obj.sko_sync_matches)
                          if item.key_name.casefold() == key_name.casefold()
                          and item.match_name.casefold() == match_name.casefold()),
                         obj.sko_sync_match_index)
        else:
            index = obj.sko_sync_match_index
            if index < 0 or index >= len(obj.sko_sync_matches):
                self.report({'INFO'}, "Select a matching rule to remove.")
                return {'CANCELLED'}
            item = obj.sko_sync_matches[index]
            key_name = item.key_name
            match_name = item.match_name

        if not key_name or not match_name:
            self.report({'INFO'}, "Select a matching rule to remove.")
            return {'CANCELLED'}
        removed = _sko_sync_remove_pair_from_family(obj, key_name, match_name)
        obj.sko_sync_match_index = min(index, len(obj.sko_sync_matches) - 1)
        _sko_sync_redraw(refresh_values=True)
        self.report({'INFO'}, f"Removed matching rule from {removed} mesh rule(s).")
        return {'FINISHED'}


class SKO_OT_SyncExclusionAdd(Operator):
    bl_idname = "shapekey_organizer.sync_exclusion_add"
    bl_label = "Add Exclusion Rule"
    bl_description = "Exclude a shapekey, exclude all keys on a linked mesh, or unlink a target"
    bl_options = {'REGISTER', 'UNDO'}

    key_name: StringProperty(name="Source Key", options={'SKIP_SAVE'})
    target_object: StringProperty(name="Target Object", options={'SKIP_SAVE'})

    def invoke(self, context, event):
        self.key_name = ""
        self.target_object = ""
        return context.window_manager.invoke_props_dialog(self, width=400)

    def cancel(self, context):
        self.key_name = ""
        self.target_object = ""

    def draw(self, context):
        source = active_obj_mesh(context)
        owner = (_sko_sync_config_owner(source) or source) if source else None
        if owner and owner.data.shape_keys:
            self.layout.prop_search(
                self, "key_name", owner.data.shape_keys, "key_blocks", text="Source Key"
            )
            self.layout.label(text="Blank: unlink targets, or exclude all keys on a linked child mesh.")
        else:
            self.layout.label(text="No sync source shapekeys are available.", icon='ERROR')
        self.layout.prop_search(
            self, "target_object", context.scene, "objects", text="Exclude From"
        )

        target = bpy.data.objects.get(self.target_object.strip()) if self.target_object.strip() else None
        if target and owner:
            include_children = target.type != 'MESH'
            excluded_meshes = set(_sko_sync_rule_target_meshes(target, include_children))
            affected = excluded_meshes.intersection(_sko_sync_target_objects(owner))
            if affected:
                count = len(affected)
                mesh_label = "mesh" if count == 1 else "meshes"
                if self.key_name.strip():
                    message = f"Exclude this key on {count} synced {mesh_label}."
                elif target.type == 'MESH':
                    active_family = set(_sko_sync_family_meshes(owner))
                    linked_rules = _sko_sync_all_target_rules()
                    covered_by_hierarchy = any(
                        include_children
                        and target in _sko_sync_rule_target_meshes(rule_target, True)
                        for _origin, rule_target, include_children in linked_rules
                    )
                    if target != source and (
                        target in active_family or covered_by_hierarchy
                    ):
                        message = f"Exclude all keys on {target.name}."
                    else:
                        message = f"This will unlink {target.name}."
                else:
                    message = f"This will unlink the {target.name} hierarchy."
                self.layout.label(text=message)
            else:
                warning = self.layout.box()
                warning.alert = True
                warning.label(text="This mesh or hierarchy is not a sync target.", icon='ERROR')

    def execute(self, context):
        source = active_obj_mesh(context)
        owner = (_sko_sync_config_owner(source) or source) if source else None
        target = bpy.data.objects.get(self.target_object.strip()) if self.target_object.strip() else None
        if not owner or not owner.data.shape_keys:
            self.report({'WARNING'}, "Select a sync source with shapekeys.")
            return {'CANCELLED'}

        if not target:
            self.report({'WARNING'}, "Choose a mesh or hierarchy to exclude.")
            return {'CANCELLED'}

        key_name = self.key_name if self.key_name.strip() else ""
        if not key_name:
            active_family = set(_sko_sync_family_meshes(source))
            if target.type == 'MESH' and target != source and target in active_family:
                include_children = False
            else:
                linked_rules = _sko_sync_all_target_rules()
                if target.type != 'MESH':
                    matching = [rule for rule in linked_rules if rule[1] == target and rule[2]]
                    if not matching:
                        self.report({'WARNING'}, "That hierarchy is not a linked sync target.")
                        return {'CANCELLED'}
                    for origin, rule_target, include_children in matching:
                        bpy.ops.shapekey_organizer.sync_target_remove_rule(
                            'EXEC_DEFAULT', origin_name=origin.name,
                            target_name=rule_target.name, include_children=include_children,
                        )
                    self.report({'INFO'}, f"Unlinked hierarchy {target.name}.")
                    return {'FINISHED'}

                covering_hierarchies = [
                    rule for rule in linked_rules
                    if rule[2] and target in _sko_sync_rule_target_meshes(rule[1], True)
                ]
                if covering_hierarchies:
                    include_children = False
                else:
                    matching = [rule for rule in linked_rules
                                if rule[1] == target and not rule[2]]
                    if not matching:
                        self.report({'WARNING'}, "That mesh is not a linked target or child of a linked hierarchy.")
                        return {'CANCELLED'}
                    for origin, rule_target, include_children in matching:
                        bpy.ops.shapekey_organizer.sync_target_remove_rule(
                            'EXEC_DEFAULT', origin_name=origin.name,
                            target_name=rule_target.name, include_children=include_children,
                        )
                    self.report({'INFO'}, f"Unlinked mesh {target.name}.")
                    return {'FINISHED'}
        else:
            include_children = target.type != 'MESH'

        if key_name:
            key, ambiguous_key = _sko_find_shape_key(owner, key_name)
            if not key:
                message = ("Enter the exact source shapekey name; case-insensitive matching is ambiguous."
                           if ambiguous_key else "Choose a source shapekey.")
                self.report({'WARNING'}, message)
                return {'CANCELLED'}
            if is_basis_key(owner, key):
                self.report({'WARNING'}, "Basis cannot have a sync exclusion.")
                return {'CANCELLED'}
            key_name = key.name
        affected = set(_sko_sync_rule_target_meshes(target, include_children))
        affected.intersection_update(_sko_sync_target_objects(owner))
        if not affected:
            self.report({'WARNING'}, "This mesh or hierarchy is not a sync target.")
            return {'CANCELLED'}

        exclusions = owner.sko_sync_exclusions
        existing_rule = next((
            item for item in exclusions
            if item.key_name.casefold() == key_name.casefold()
            and item.target_object == target
            and item.include_children == include_children
        ), None)
        if existing_rule:
            self.report({'INFO'}, "That exclusion rule already exists.")
            return {'CANCELLED'}

        item = exclusions.add()
        item.key_name = key_name
        item.target_object = target
        item.include_children = include_children
        _ = _sko_sync_propagate_exclusions(owner)
        _sko_sync_redraw(refresh_values=True)
        description = f"'{key_name}'" if key_name else "all shapekeys"
        self.report({'INFO'}, f"Excluded {description} from incoming sync on {target.name}.")
        return {'FINISHED'}


class SKO_OT_SyncExclusionRemove(Operator):
    bl_idname = "shapekey_organizer.sync_exclusion_remove"
    bl_label = "Remove Exclusion Rule"
    bl_description = "Allow this shapekey to sync to the mesh or hierarchy again"
    bl_options = {'INTERNAL', 'UNDO'}

    owner_name: StringProperty(options={'SKIP_SAVE'})
    key_name: StringProperty(options={'SKIP_SAVE'})
    target_name: StringProperty(options={'SKIP_SAVE'})
    include_children: BoolProperty(default=False, options={'SKIP_SAVE'})

    def execute(self, context):
        owner = bpy.data.objects.get(self.owner_name)
        if not owner:
            return {'CANCELLED'}
        target = bpy.data.objects.get(self.target_name)
        exclusions = owner.sko_sync_exclusions
        removed = 0
        for index in range(len(exclusions) - 1, -1, -1):
            item = exclusions[index]
            if (item.key_name.casefold() == self.key_name.casefold()
                    and item.target_object == target
                    and item.include_children == self.include_children):
                exclusions.remove(index)
                removed += 1
        if removed:
            for mesh in _sko_sync_target_objects(owner):
                if mesh == owner:
                    continue
                mesh_exclusions = mesh.sko_sync_exclusions
                for index in range(len(mesh_exclusions) - 1, -1, -1):
                    item = mesh_exclusions[index]
                    if (item.key_name.casefold() == self.key_name.casefold()
                            and item.target_object == target
                            and item.include_children == self.include_children):
                        mesh_exclusions.remove(index)
            _ = _sko_sync_propagate_exclusions(owner)
            _sko_sync_redraw(refresh_values=True)
            self.report({'INFO'}, "Removed exclusion rule.")
            return {'FINISHED'}
        return {'CANCELLED'}


class SKO_OT_SyncDriverExclusionRemove(Operator):
    bl_idname = "shapekey_organizer.sync_driver_exclusion_remove"
    bl_label = "Remove Shape Key Driver"
    bl_description = "Remove the active driver controlling this shape key"
    bl_options = {'INTERNAL', 'UNDO'}

    object_name: StringProperty(options={'SKIP_SAVE'})
    key_name: StringProperty(options={'SKIP_SAVE'})

    def invoke(self, context, event):
        return context.window_manager.invoke_props_dialog(self, width=380)

    def draw(self, context):
        layout = self.layout
        layout.label(
            text=f"Remove the active driver from '{self.key_name}' on '{self.object_name}'?"
        )
        layout.label(text="This permanently removes the driver.", icon='ERROR')

    def execute(self, context):
        obj = bpy.data.objects.get(self.object_name)
        key = next(
            (candidate for candidate in iter_keyblocks(obj)
             if candidate.name == self.key_name),
            None,
        ) if obj else None
        driver = _sko_shape_key_value_driver(obj, key, active_only=True) if key else None
        if not driver:
            self.report({'WARNING'}, "That active shape key driver no longer exists.")
            return {'CANCELLED'}

        shape_keys = obj.data.shape_keys
        try:
            shape_keys.animation_data.drivers.remove(driver)
        except (AttributeError, RuntimeError, TypeError):
            try:
                shape_keys.driver_remove(driver.data_path, driver.array_index)
            except Exception as error:
                self.report({'ERROR'}, f"Could not remove the shape key driver: {error}")
                return {'CANCELLED'}
        _sko_sync_redraw(refresh_values=True)
        self.report({'INFO'}, f"Removed the driver from '{key.name}'.")
        return {'FINISHED'}


class SKO_OT_SyncTargetAdd(Operator):
    bl_idname = "shapekey_organizer.sync_target_add"
    bl_label = "Add Sync Target"
    bl_description = "Add a mesh object or an object hierarchy to receive synced shapekeys"
    bl_options = {'REGISTER', 'UNDO'}

    target_object: StringProperty(
        name="Target Object",
        description="Choose a mesh or a hierarchy root whose mesh descendants should be synced",
        default="",
        options={'SKIP_SAVE'},
    )
    def invoke(self, context, event):
        return context.window_manager.invoke_props_dialog(self, width=400)

    def draw(self, context):
        layout = self.layout
        layout.prop_search(
            self, "target_object", context.scene, "objects", text="Target Object"
        )
        source = active_obj_mesh(context)
        target = (bpy.data.objects.get(self.target_object.strip())
                  if self.target_object.strip() else None)
        if not source or not source.data.shape_keys:
            box = layout.box()
            box.alert = True
            box.label(text="Select a source mesh with shapekeys.", icon='ERROR')
        if target:
            owner = _sko_sync_config_owner(source) if source else None
            owner = owner or source
            source_root = _sko_sync_attribution_object(source)
            owner_root = _sko_sync_attribution_object(owner)
            _, include_children = _sko_sync_target_root(target)
            requested_meshes = (
                _sko_sync_descendant_meshes(target) if include_children
                else ([target] if target.type == 'MESH' else [])
            )
            already_covered = bool(requested_meshes) and bool(owner) and set(
                requested_meshes
            ).issubset(set(_sko_sync_direct_target_objects(owner)))

            if (not already_covered and owner_root and source_root
                    and owner_root != source_root):
                box = layout.box()
                box.label(
                    text=f"The active mesh already syncs from {_sko_sync_source_label(owner)}.",
                    icon='INFO',
                )
                box.label(text=(
                    f"The target will be added to {_sko_sync_source_label(owner)} instead."
                ))

            if not requested_meshes:
                box = layout.box()
                box.alert = True
                box.label(text="This object has no mesh targets to sync.", icon='ERROR')
            elif already_covered:
                included_in = _sko_sync_covering_target_name(owner, requested_meshes)
                duplicate_message = (
                    f"This mesh is already included in {included_in}."
                    if target.type == 'MESH'
                    else f"This hierarchy is already included in {included_in}."
                )
                box = layout.box()
                box.alert = True
                box.label(text=duplicate_message, icon='ERROR')

            existing_owners = _sko_sync_existing_owners(
                requested_meshes, exclude_source=owner
            ) if owner and not already_covered else []
            if len(existing_owners) == 1:
                existing_name = _sko_sync_source_label(existing_owners[0])
                box = layout.box()
                box.label(text=f"This target already syncs from {existing_name}.", icon='INFO')
                box.label(text=f"The active object will be linked to {existing_name} instead.")
            elif len(existing_owners) > 1:
                box = layout.box()
                box.alert = True
                box.label(text="This target already has sync rules from:", icon='ERROR')
                for existing_owner in existing_owners:
                    box.label(text=_sko_sync_source_label(existing_owner), icon='OBJECT_DATA')
                box.label(text="Remove conflicting rules before adding another source.")

    def execute(self, context):
        return self.add_target(context)

    def add_target(self, context):
        source = active_obj_mesh(context)
        target = bpy.data.objects.get(self.target_object.strip()) if self.target_object.strip() else None
        if not source or not source.data.shape_keys:
            self.report({'WARNING'}, "Select a source mesh with shapekeys.")
            return {'CANCELLED'}
        if not target:
            self.report({'WARNING'}, "Choose a sync target.")
            return {'CANCELLED'}

        target, include_children = _sko_sync_target_root(target)
        owner = _sko_sync_config_owner(source) or source
        source_root = _sko_sync_attribution_object(source)
        owner_root = _sko_sync_attribution_object(owner)
        redirected_to_source = bool(owner_root and source_root and owner_root != source_root)
        current_targets = set(_sko_sync_direct_target_objects(owner))
        requested_targets = set(
            _sko_sync_descendant_meshes(target) if include_children
            else ([target] if target.type == 'MESH' else [])
        )
        if not requested_targets:
            self.report({'INFO'}, "That object has no mesh targets to sync.")
            return {'CANCELLED'}
        if requested_targets.issubset(current_targets):
            included_in = _sko_sync_covering_target_name(owner, requested_targets)
            duplicate_message = (
                f"This mesh is already included in {included_in}."
                if target.type == 'MESH'
                else f"This hierarchy is already included in {included_in}."
            )
            self.report({'WARNING'}, duplicate_message)
            return {'FINISHED'}

        existing_owners = _sko_sync_existing_owners(
            requested_targets, exclude_source=owner
        )
        if existing_owners:
            existing_owner = existing_owners[0]
            existing_name = _sko_sync_source_label(existing_owner)
            if len(existing_owners) > 1:
                self.report(
                    {'WARNING'},
                    "This target already has rules from multiple source families, resolve them before adding another.",
                )
                return {'CANCELLED'}
            redirect_target, redirect_children = _sko_sync_source_target(owner)
            existing_family = _sko_sync_family_meshes(existing_owner) or [existing_owner]
            existing_origin = _sko_sync_attribution_object(existing_owner)
            redirected = 0
            for source_mesh in existing_family:
                if any(item.target_object == redirect_target
                       and item.include_children == redirect_children
                       for item in source_mesh.sko_sync_targets):
                    continue
                item = source_mesh.sko_sync_targets.add()
                item.target_object = redirect_target
                item.include_children = redirect_children
                item.added_by = existing_origin
                source_mesh.sko_sync_target_index = len(source_mesh.sko_sync_targets) - 1
                redirected += 1
            if not redirected:
                redirect_name = redirect_target.name if redirect_target else "Source"
                self.report({'INFO'}, f"{redirect_name} is already a target of {existing_name}.")
                return {'CANCELLED'}
            _sko_sync_propagate_matches(existing_owner)
            _ = _sko_sync_propagate_exclusions(existing_owner)
            _sko_sync_redraw(refresh_values=True)
            self.report(
                {'INFO'},
                f"Added {_sko_sync_source_label(owner)} as a sync target of {existing_name}.",
            )
            return {'FINISHED'}

        source_meshes = _sko_sync_family_meshes(owner) or [owner]
        added = 0
        for source_mesh in source_meshes:
            if any(item.target_object == target
                   and item.include_children == include_children
                   for item in source_mesh.sko_sync_targets):
                continue
            item = source_mesh.sko_sync_targets.add()
            item.target_object = target
            item.include_children = include_children
            item.added_by = owner_root
            source_mesh.sko_sync_target_index = len(source_mesh.sko_sync_targets) - 1
            added += 1
        if not added:
            self.report(
                {'INFO'},
                f"That sync target is already included in "
                f"{_sko_sync_covering_target_name(owner, requested_targets)}.",
            )
            return {'CANCELLED'}
        _sko_sync_propagate_matches(owner)
        _ = _sko_sync_propagate_exclusions(owner)
        _sko_sync_redraw(refresh_values=True)
        description = "and its child meshes" if include_children else ""
        self.report(
            {'INFO'},
            (f"Added {target.name} {description} to {_sko_sync_source_label(owner)} "
             f"instead ({added} mesh rule(s)).") if redirected_to_source else
            f"Added {target.name} {description} as an additional sync target on {added} mesh(es).",
        )
        return {'FINISHED'}


class SKO_OT_SyncTargetRemoveRule(Operator):
    bl_idname = "shapekey_organizer.sync_target_remove_rule"
    bl_label = "Unlink Sync Target"
    bl_description = "Unlink this sync target"
    bl_options = {'INTERNAL', 'UNDO'}

    origin_name: StringProperty(options={'SKIP_SAVE'})
    target_name: StringProperty(options={'SKIP_SAVE'})
    include_children: BoolProperty(default=False, options={'SKIP_SAVE'})

    def execute(self, context):
        origin = bpy.data.objects.get(self.origin_name)
        target = bpy.data.objects.get(self.target_name)
        if not origin or not target:
            return {'CANCELLED'}

        source_meshes = _sko_sync_rule_source_meshes(
            origin, target, self.include_children
        )
        exclusion_owner = (
            _sko_sync_config_owner(source_meshes[0]) or source_meshes[0]
            if source_meshes else None
        )
        inherited_exclusions = {
            _sko_sync_exclusion_id(item)
            for item in getattr(exclusion_owner, "sko_sync_exclusions", ())
        }
        source_pair_ids = {
            _sko_sync_pair_id(item.key_name, item.match_name)
            for mesh in source_meshes
            for item in getattr(mesh, "sko_sync_matches", ())
        }
        target_meshes = set(_sko_sync_rule_target_meshes(target, self.include_children))
        target_meshes.difference_update(source_meshes)
        removed = 0
        for mesh in bpy.data.objects:
            if mesh.type != 'MESH':
                continue
            targets = mesh.sko_sync_targets
            for index in range(len(targets) - 1, -1, -1):
                item = targets[index]
                item_origin = _sko_sync_rule_origin(mesh, item)
                if (item.target_object == target
                        and item.include_children == self.include_children
                        and item_origin == origin):
                    targets.remove(index)
                    removed += 1
            mesh.sko_sync_target_index = min(
                mesh.sko_sync_target_index, len(mesh.sko_sync_targets) - 1
            )

        remaining_rules = _sko_sync_all_target_rules()
        for mesh in target_meshes:
            retained_pair_ids = set()
            for other_origin, other_target, other_children in remaining_rules:
                if mesh not in _sko_sync_rule_target_meshes(other_target, other_children):
                    continue
                for owner_mesh in _sko_sync_rule_source_meshes(other_origin):
                    retained_pair_ids.update(
                        _sko_sync_pair_id(item.key_name, item.match_name)
                        for item in getattr(owner_mesh, "sko_sync_matches", ())
                    )
            matches = mesh.sko_sync_matches
            for index in range(len(matches) - 1, -1, -1):
                item = matches[index]
                pair_id = _sko_sync_pair_id(item.key_name, item.match_name)
                if pair_id in source_pair_ids and pair_id not in retained_pair_ids:
                    matches.remove(index)

        if source_meshes:
            remaining_linked_meshes = set(_sko_sync_target_objects(source_meshes[0]))
            for mesh in target_meshes.difference(remaining_linked_meshes, source_meshes):
                exclusions = mesh.sko_sync_exclusions
                for index in range(len(exclusions) - 1, -1, -1):
                    if _sko_sync_exclusion_id(exclusions[index]) in inherited_exclusions:
                        exclusions.remove(index)
            _ = _sko_sync_propagate_exclusions(source_meshes[0])

        _sko_sync_redraw(refresh_values=True)
        self.report({'INFO'}, f"Removed {target.name} rule added by {origin.name} from {removed} mesh(es).")
        return {'FINISHED'}


class SKO_OT_SyncTargetRemove(Operator):
    bl_idname = "shapekey_organizer.sync_target_remove"
    bl_label = "Remove Sync Target"
    bl_description = "Remove this mesh from the additional sync targets"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        source = active_obj_mesh(context)
        if not source:
            return {'CANCELLED'}
        owner = _sko_sync_config_owner(source)
        targets = owner.sko_sync_targets
        index = owner.sko_sync_target_index
        if index < 0 or index >= len(targets):
            self.report({'INFO'}, "Select an additional sync target to remove.")
            return {'CANCELLED'}

        selected = targets[index]
        target = selected.target_object
        include_children = selected.include_children
        target_name = target.name if target else "target"
        removed = 0
        for source_mesh in (_sko_sync_family_meshes(owner) or [owner]):
            sibling_targets = source_mesh.sko_sync_targets
            for sibling_index in range(len(sibling_targets) - 1, -1, -1):
                sibling_item = sibling_targets[sibling_index]
                if (sibling_item.target_object == target
                        and sibling_item.include_children == include_children):
                    sibling_targets.remove(sibling_index)
                    removed += 1
            source_mesh.sko_sync_target_index = min(
                source_mesh.sko_sync_target_index, len(sibling_targets) - 1
            )
        _sko_sync_redraw(refresh_values=True)
        self.report({'INFO'}, f"Removed {target_name} from {removed} mesh target list(s).")
        return {'FINISHED'}


class SKO_OT_ToggleUseEditMode(bpy.types.Operator):
    bl_idname = "shapekey_organizer.toggle_use_edit_mode"
    bl_label = "Shape Key Edit Mode"
    bl_description = "Display shape keys in edit mode (for meshes only)."
    bl_options = {'INTERNAL', 'UNDO'}

    def execute(self, context):
        obj = context.object
        if not obj: return {'CANCELLED'}
        obj.use_shape_key_edit_mode = not obj.use_shape_key_edit_mode
        return {'FINISHED'}


class SKO_OT_ToggleShowOnly(bpy.types.Operator):
    bl_idname = "shapekey_organizer.toggle_show_only"
    bl_label = "Solo Active Shape Key"
    bl_description = "Only show the active shapekey at full value."
    bl_options = {'INTERNAL', 'UNDO'}

    def execute(self, context):
        obj = context.object
        if not obj: return {'CANCELLED'}
        obj.show_only_shape_key = not obj.show_only_shape_key
        return {'FINISHED'}


class SKO_OT_KeyActivateOrRename(Operator):
    bl_idname = "shapekey_organizer.key_click"
    bl_label = "Rename Shapekey"
    bl_description = "Click to activate this key and clear native highlights. Double-click to rename."
    bl_options = {'REGISTER', 'UNDO'}

    key_name: StringProperty(options={'SKIP_SAVE'})
    key_index: IntProperty(default=-1, options={'SKIP_SAVE'})
    new_name: StringProperty(name="New Name", default="", options={'SKIP_SAVE'})

    def invoke(self, context, event):
        obj = active_obj_mesh(context)
        if not obj:
            return {'CANCELLED'}

        now = time.perf_counter()
        if (_DBL_CLICK["object"] == obj.as_pointer()
                and _DBL_CLICK["name"] == self.key_name
                and (now - _DBL_CLICK["t"]) <= _DBL_THRESHOLD):
            _DBL_CLICK["name"] = ""
            self.new_name = self.key_name
            return context.window_manager.invoke_props_dialog(self, width=260)

        ks = getattr(getattr(obj.data, "shape_keys", None), "key_blocks", None)
        if not ks:
            return {'CANCELLED'}

        idx = self.key_index
        if idx < 0 or idx >= len(ks) or ks[idx].name != self.key_name:
            idx = next((i for i, key in enumerate(ks) if key.name == self.key_name), -1)
        if idx < 0:
            return {'CANCELLED'}

        _sko_clear_native_key_selection(obj, active_index=idx)

        _DBL_CLICK["object"] = obj.as_pointer()
        _DBL_CLICK["name"] = self.key_name
        _DBL_CLICK["t"] = now
        try:
            for win in bpy.context.window_manager.windows:
                for area in win.screen.areas:
                    if area.type == 'PROPERTIES':
                        area.tag_redraw()
        except Exception:
            pass

        return {'FINISHED'}

    def draw(self, context):
        self.layout.prop(self, "new_name", text="")

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            return {'CANCELLED'}
        ks = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
        if not ks:
            return {'CANCELLED'}

        kb = ks.get(self.key_name)
        if not kb:
            return {'CANCELLED'}

        new = self.new_name.strip()
        if new and new != kb.name:
            old_name = kb.name
            it = ensure_item_by_name(old_name, create=True)
            kb.name = new
            _sko_rename_object_selection(old_name, kb.name, obj)
            if it:
                it.key_name = kb.name
            exclusion_owner = _sko_sync_config_owner(obj) or obj
            if exclusion_owner.data.shape_keys == obj.data.shape_keys:
                for exclusion in exclusion_owner.sko_sync_exclusions:
                    if exclusion.key_name.casefold() == old_name.casefold():
                        exclusion.key_name = kb.name
        return {'FINISHED'}


_SHAPE_KEY_CREATE_MODES = (
    ('EMPTY', "New (Empty)", "Create an empty shapekey", 0),
    ('MIX_ALL', "From Mix (All Visible)", "Bake all currently visible deformation", 1),
    ('MIX_SELECTED', "From Mix (Selected Only)", "Bake only selected shapekeys (optionally only visible)", 2),
    ('FROM_POSE', "From Pose", "Capture the current armature pose as a shapekey without baking existing shapekeys", 3),
    ('DUP_SELECTED', "Duplicate", "Make a copy of each selected shapekey (ignores Basis)", 4),
    ('DUP_MIRROR', "Duplicate & Mirror", "Duplicate each selected and mirror it", 5),
    ('SPLIT', "Duplicate & Split", "Duplicate each selected and zero each half by axis", 6),
    ('FACE_TEMPLATE', "Face Tracking Template", "Create empty shapekeys from face tracking, viseme, or MMD presets", 7),
)
_SHAPE_KEY_STARTER_MODES = tuple(
    item for item in _SHAPE_KEY_CREATE_MODES if item[0] in {'EMPTY', 'FROM_POSE', 'FACE_TEMPLATE'}
)
_SHAPE_KEY_STARTER_MODE_NUMBERS = {item[3] for item in _SHAPE_KEY_STARTER_MODES}


def _shape_key_create_mode_items(_self, context):
    obj = active_obj_mesh(context) if context is not None else None
    if obj is not None and not iter_keyblocks(obj):
        return _SHAPE_KEY_STARTER_MODES
    return _SHAPE_KEY_CREATE_MODES


class SKO_OT_ShapeKeyAdd(Operator):
    bl_idname = "shapekey_organizer.shape_key_add"
    bl_label = "Create Shapekey"
    bl_description = "Create a new shapekey"
    bl_options = {'REGISTER', 'UNDO'}

    mode: EnumProperty(
        name="Mode",
        description="How to create the new shapekey",
        items=_shape_key_create_mode_items,
    )

    key_name: StringProperty(
        name = "Name",
        description="Optional name; if duplicating multiple keys, this will be used as a prefix",
        default="",
        options={'SKIP_SAVE'}
    )

    # Only used when mode == MIX_SELECTED
    visible_only: BoolProperty(
        name="Only Visible (Filtered)",
        description="Limit to keys that are visible in the list (respects Search/Group filter)",
        default=False
    )
    mix_at_full_weight: BoolProperty(
        name="Mix at Full Weight",
        description="Mix every selected shapekey at 1.0 instead of using its current value",
        default=False
    )
    confirm_pose_override: BoolProperty(
        name="Confirm Shape Key Override",
        description="Allow pose or mix capture to replace the active shapekey when the name is blank",
        default=False,
        options={'SKIP_SAVE'},
    )

    # Only used when mode == DUPLICATE
    bake_vertex_groups: BoolProperty(
        name="Bake Vertex Groups",
        description="Zero out vertices outside assigned vertex groups (for Unity compatibility)",
        default=False
    )

    # Only used when mode == DUP_SELECTED
    duplicate_suffix: StringProperty(
        name="Suffix",
        description="Suffix for duplicated names (when no explicit name is given)",
        default="",
        options={'SKIP_SAVE'},
    )

    # Only used when mode == DUP_MIRROR
    use_topology: BoolProperty(
        name="Use Topology",
        description="Use topology mapping when mirroring (safer on asymmetric meshes)",
        default=False,
        options={'SKIP_SAVE'},
    )

    # Only used when mode == SPLIT
    split_eps: FloatProperty(
        name="Threshold",
        description="Vertices within this distance of the split plane are kept (prevents tiny holes)",
        default=0.0001, min=0.0, soft_max=0.01
    )

    split_left_token: StringProperty(
        name="Left token",
        description="Text appended for the left-half key",
        default=""
    )
    split_right_token: StringProperty(
        name="Right token",
        description="Text appended for the right-half key",
        default=""
    )

    keep_original: BoolProperty(
        name="Keep Original",
        description="Keep the original shapekey after creating left/right halves",
        default=True,
        options={'SKIP_SAVE'},
    )

    use_median_plane: BoolProperty(
        name="Use Median Plane",
        description="Split relative to the mesh’s median on the axis (robust if the model isn’t centered on 0)",
        default=False,
        options={'SKIP_SAVE'},
    )

    # Only used when mode == FACE_TEMPLATE
    face_template: EnumProperty(
        name="Template",
        description="Choose which face tracking template to generate",
        items=[
            ("UE", "Unified Expressions (Symmetrical)", ""),
            ("ARKit", "ARKit", ""),
            ("SRanipal", "SRanipal", ""),
            ("VRChatVisemes", "VRChat Visemes", ""),
            ("MMDSimple", "MMD (Simple)", "The most common morphs according to Nero's MMD World"),
            ("MMDFull", "MMD (Full)", "All morphs defined in Xoriu's MMD Facial/Expressions Chart"),
        ],
        default="UE",
    )

    mmd_english_suffixes: BoolProperty(
        name="Append English Labels",
        description="Append English labels for navigation. Remove the labels before exporting or uploading for MMD",
        default=True,
    )

    skip_existing: BoolProperty(
        name="Skip Existing Keys",
        default=True,
    )

    def invoke(self, context, event):
        if (_shape_key_create_mode_items(self, context) is _SHAPE_KEY_STARTER_MODES
                and self.properties.get("mode", 0) not in _SHAPE_KEY_STARTER_MODE_NUMBERS):
            self.mode = 'EMPTY'
        self.key_name = ""
        self.mix_at_full_weight = False
        self.confirm_pose_override = False
        return context.window_manager.invoke_props_dialog(self, width=360)

    def cancel(self, context):
        self.mix_at_full_weight = False
        self.confirm_pose_override = False

    def _capture_overwrite_key(self, obj):
        if (self.mode in {'FROM_POSE', 'MIX_ALL', 'MIX_SELECTED'}
                and obj and not self.key_name.strip()):
            return obj.active_shape_key
        return None

    def draw(self, context):
        layout = self.layout
        layout.prop(self, "mode", text="")

        col = layout.column(align=True)
        if self.mode != 'SPLIT' and self.mode != 'FACE_TEMPLATE':
            name_label = "Prefix" if self.mode in {'DUP_SELECTED', 'DUP_MIRROR'} else "Name"
            col.prop(self, "key_name", text=name_label)

        overwrite_key = self._capture_overwrite_key(active_obj_mesh(context))
        if overwrite_key is not None:
            box = layout.box()
            box.label(text=f"Blank name replaces '{overwrite_key.name}'.", icon='ERROR')
            box.prop(self, "confirm_pose_override", text="Yes, I want to override this shapekey")

        if self.mode == 'MIX_SELECTED':
            box = layout.box()
            box.label(text="From Selected Options")
            row = box.row(align=False)
            row.prop(self, "visible_only")
            row.prop(self, "mix_at_full_weight")
            obj = active_obj_mesh(context)
            if obj:
                pool = filtered_keys(context, obj) if self.visible_only else iter_keyblocks(obj)
                mix_count = sum(
                    1 for key in pool
                    if not is_basis_key(obj, key) and get_sel(key, obj)
                )
            else:
                mix_count = 0
            box.label(text=f"This will mix {mix_count} selected shapekey(s).", icon='INFO')

        elif self.mode == 'FROM_POSE':
            box = layout.box()
            box.label(text="Use the key with the armature at Rest.", icon='INFO')

        elif self.mode == 'DUP_SELECTED':
            col.prop(self, "duplicate_suffix")
            col.prop(self, "bake_vertex_groups")
            box = layout.box()
            box.label(text=_sko_duplicate_action_summary(context, "duplicate"), icon='INFO')
            box.label(text="Tip: If Prefix and Suffix are empty,")
            box.label(text="Duplicates are suffixed with .001, .002, etc.")

        elif self.mode == 'DUP_MIRROR':
            col.prop(self, "duplicate_suffix", text="Suffix")
            row = layout.row(align=True)
            row.prop(self, "use_topology", text="Use Topology")
            row.prop(self, "bake_vertex_groups")
            box = layout.box()
            box.label(text=_sko_duplicate_action_summary(context, "mirror"), icon='INFO')
            box.label(text="Tip: If Prefix and Suffix are empty,")
            box.label(text="Duplicates are suffixed with \"_Mirror\"")

        elif self.mode == 'SPLIT':
            col.prop(self, "split_left_token", text="Left Suffix")
            col.prop(self, "split_right_token", text="Right Suffix")

            row = layout.row(align=True)
            row.prop(self, "split_eps")

            row = layout.row(align=True)
            row.prop(self, "keep_original")
            row.prop(self, "use_median_plane")
            row.prop(self, "bake_vertex_groups")
            box = layout.box()
            box.label(text=_sko_duplicate_action_summary(context, "split"), icon='INFO')
            box.label(text="Tip: If Left and/or Right token are empty,")
            box.label(text="Duplicates are suffixed with \"_L\" and \"_R\"")

        elif self.mode == 'FACE_TEMPLATE':
            col.prop(self, "face_template", text="Tracking Type")
            col.prop(self, "skip_existing", text="Skip Existing Keys")
            if self.face_template in {'MMDSimple', 'MMDFull'}:
                col.prop(self, "mmd_english_suffixes")
            box = layout.box()
            if self.face_template == 'UE':
                box.label(text="Generates 59 base keys for symmetrical sculpting.")
                box.label(text="This template is best used with the Duplicate & Split function.")
            elif self.face_template == 'ARKit':
                box.label(text="Generates 52 keys matching Apple's ARKit shapekey set.")
            elif self.face_template == 'SRanipal':
                box.label(text="Generates 51 keys matching Vive SRanipal's shapekey set.")
            elif self.face_template == 'VRChatVisemes':
                box.label(text="Generates 15 vrc.v_ viseme keys for VRChat lip sync.")
                box.label(text="Give vrc.v_sil a tiny vertex movement so Unity keeps it on import.")
            elif self.face_template in {'MMDSimple', 'MMDFull'}:
                if self.face_template == 'MMDSimple':
                    box.label(text="Generates the 17 most common MMD morphs.")
                    box.label(text="Based on Nero's MMD World.")
                else:
                    box.label(text="Generates all 55 morphs in Xoriu's chart.")
                if self.mmd_english_suffixes:
                    box.label(text="Remove English labels before upload.", icon='INFO')
                box.operator("wm.url_open", text="Open Xoriu's MMD Chart").url = "https://www.deviantart.com/xoriu/art/MMD-Facial-Expressions-Chart-341504917"
                return
            box.label(text="For detailed documentation:")
            if self.face_template == 'VRChatVisemes':
                box.operator("wm.url_open", text="Open Meta Viseme Reference").url = "https://developers.meta.com/vr/documentation/unity/audio-ovrlipsync-viseme-reference/"
            else:
                box.operator("wm.url_open", text="Open VRCFT Documentation").url = "https://docs.vrcft.io/docs/tutorial-avatars/tutorial-avatars-extras/compatibility/overview#standard-documentation"

    def _move_key_after_source(self, obj, new_key_name, source_key_name):
        """Move a newly created shape key to appear right after its source key in the list"""
        max_attempts = 100
        attempts = 0

        while attempts < max_attempts:
            key_blocks = obj.data.shape_keys.key_blocks

            source_idx = -1
            new_idx = -1

            for i, kb in enumerate(key_blocks):
                if kb.name == source_key_name:
                    source_idx = i
                if kb.name == new_key_name:
                    new_idx = i

            if source_idx < 0 or new_idx < 0:
                return

            target_idx = source_idx + 1

            if new_idx == target_idx:
                return

            if new_idx < target_idx:
                return

            obj.active_shape_key_index = new_idx
            bpy.ops.object.shape_key_move(type='UP')

            attempts += 1

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}

        overwrite_key = self._capture_overwrite_key(obj)
        if overwrite_key is not None and not self.confirm_pose_override:
            self.report({'WARNING'}, "Confirm the active shapekey override before capturing.")
            return {'CANCELLED'}
        overwrite_index = obj.active_shape_key_index

        try:
            bpy.ops.object.mode_set(mode='OBJECT')
        except Exception:
            if obj.mode != 'OBJECT':
                self.report({'WARNING'}, "Switch to Object Mode before creating shapekeys.")
                return {'CANCELLED'}

        if (self.mode in {'DUP_SELECTED', 'DUP_MIRROR', 'SPLIT'}
                and obj.data.shape_keys and not obj.data.shape_keys.use_relative):
            self.report({'WARNING'}, "This operation requires relative shapekeys.")
            return {'CANCELLED'}

        def _finalize_new_key():
            ks = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
            if not ks:
                return None
            new_key = ks[-1]
            new_key.value = 0.0
            if self.key_name.strip():
                new_key.name = self.key_name.strip()
            obj.active_shape_key_index = len(ks) - 1
            _ = ensure_item_by_name(new_key.name, create=True)
            try:
                bpy.context.view_layer.update()
                for win in bpy.context.window_manager.windows:
                    for area in win.screen.areas:
                        if area.type in {'PROPERTIES', 'VIEW_3D'}:
                            area.tag_redraw()
            except Exception:
                pass
            return new_key

        def _finish_mix(captured_key):
            if overwrite_key is None:
                return _finalize_new_key()

            try:
                coordinates = array('f', [0.0]) * (len(captured_key.data) * 3)
                captured_key.data.foreach_get("co", coordinates)
                overwrite_key.data.foreach_set("co", coordinates)
            finally:
                obj.shape_key_remove(captured_key)
                obj.active_shape_key_index = overwrite_index
            return overwrite_key

        if self.mode == 'EMPTY':
            try:
                bpy.ops.object.shape_key_add(from_mix=False)
            except Exception as e:
                self.report({'ERROR'}, f"Could not create shapekey: {e}")
                return {'CANCELLED'}
            new_key = _finalize_new_key()
            self.report({'INFO'}, f"Created shapekey: {new_key.name if new_key else '(unknown)'}")
            self.key_name = ""
            return {'FINISHED'}

        if self.mode == 'MIX_ALL':
            try:
                if overwrite_key is None:
                    bpy.ops.object.shape_key_add(from_mix=True)
                    new_key = _finalize_new_key()
                else:
                    new_key = _finish_mix(obj.shape_key_add(from_mix=True))
            except Exception as e:
                self.report({'ERROR'}, f"Could not create shapekey from mix: {e}")
                return {'CANCELLED'}
            if overwrite_key is not None:
                self.report({'INFO'}, f"Replaced '{new_key.name}' with the full mix")
            else:
                self.report({'INFO'}, f"Captured full mix to: {new_key.name if new_key else '(unknown)'}")
            self.key_name = ""
            return {'FINISHED'}

        if self.mode == 'FROM_POSE':
            armature_modifiers = [
                modifier for modifier in obj.modifiers
                if modifier.type == 'ARMATURE' and modifier.show_viewport
            ]
            if not armature_modifiers:
                self.report({'WARNING'}, "This mesh needs an enabled Armature modifier to capture a pose.")
                return {'CANCELLED'}

            temp_obj = None
            temp_mesh = None
            evaluated_mesh = None
            try:
                temp_obj = obj.copy()
                temp_mesh = obj.data.copy()
                temp_obj.data = temp_mesh
                context.scene.collection.objects.link(temp_obj)

                shape_keys = getattr(temp_mesh, 'shape_keys', None)
                if shape_keys:
                    temp_obj.active_shape_key_index = 0
                    temp_obj.show_only_shape_key = True
                    animation_data = getattr(shape_keys, 'animation_data', None)
                    if animation_data:
                        animation_data.action = None
                        for driver in animation_data.drivers:
                            driver.mute = True
                        for track in animation_data.nla_tracks:
                            track.mute = True

                armature_modifier_names = {modifier.name for modifier in armature_modifiers}
                for modifier in temp_obj.modifiers:
                    modifier.show_viewport = modifier.name in armature_modifier_names

                context.view_layer.update()
                depsgraph = context.evaluated_depsgraph_get()
                evaluated_obj = temp_obj.evaluated_get(depsgraph)
                evaluated_mesh = evaluated_obj.to_mesh()
                base_key = obj.data.shape_keys.key_blocks[0] if obj.data.shape_keys else None
                base_coords = base_key.data if base_key else obj.data.vertices

                if len(evaluated_mesh.vertices) != len(base_coords):
                    self.report({'ERROR'}, "The Armature result changed vertex count; no shapekey was created.")
                    return {'CANCELLED'}

                if overwrite_key:
                    new_key = overwrite_key
                else:
                    if not obj.data.shape_keys:
                        obj.shape_key_add(name="Basis", from_mix=False)
                    new_key = obj.shape_key_add(name="Pose", from_mix=False)
                for index, vertex in enumerate(evaluated_mesh.vertices):
                    new_key.data[index].co = vertex.co
                if overwrite_key:
                    try:
                        context.view_layer.update()
                        for win in context.window_manager.windows:
                            for area in win.screen.areas:
                                if area.type in {'PROPERTIES', 'VIEW_3D'}:
                                    area.tag_redraw()
                    except Exception:
                        pass
                    self.report({'INFO'}, f"Replaced '{new_key.name}' with the captured pose")
                else:
                    new_key = _finalize_new_key()
                    self.report({'INFO'}, f"Captured armature pose to: {new_key.name}")
                self.key_name = ""
                return {'FINISHED'}
            except Exception as e:
                self.report({'ERROR'}, f"Could not capture armature pose: {e}")
                return {'CANCELLED'}
            finally:
                if evaluated_mesh is not None:
                    try:
                        evaluated_obj.to_mesh_clear()
                    except Exception:
                        pass
                if temp_obj is not None:
                    bpy.data.objects.remove(temp_obj, do_unlink=True)
                if temp_mesh is not None and temp_mesh.users == 0:
                    bpy.data.meshes.remove(temp_mesh)

        if self.mode == 'DUP_SELECTED':
            obj = active_obj_mesh(context)
            if not obj:
                self.report({'WARNING'}, "Select a mesh object with shapekeys.")
                return {'CANCELLED'}

            ks = list(iter_keyblocks(obj))
            if not ks:
                self.report({'WARNING'}, "No shapekeys to duplicate.")
                return {'CANCELLED'}

            targets, _target_message = get_duplicate_targets(context)
            if not targets:
                self.report({'INFO'}, "No selected shapekeys to duplicate.")
                return {'CANCELLED'}

            try:
                bpy.ops.object.mode_set(mode='OBJECT')
            except Exception:
                pass

            created = 0
            multi = (len(targets) > 1)
            name_prefix = self.key_name.strip()
            suffix = self.duplicate_suffix

            for src in targets:
                try:
                    with _sko_shape_key_mix_state(obj):
                        for k in ks:
                            k.value = 0.0
                        src.value = 1.0
                        context.view_layer.update()
                        bpy.ops.object.shape_key_add(from_mix=True)
                except Exception as e:
                    self.report({'ERROR'}, f"Duplicate failed on '{src.name}': {e}")
                    return {'CANCELLED'}

                new_key = obj.data.shape_keys.key_blocks[-1]
                new_key.value = 0.0

                if multi:
                    new_key.name = f"{name_prefix}{src.name}{suffix}"
                else:
                    if name_prefix and not multi:
                        new_key.name = f"{name_prefix}{suffix}"
                    else:
                        new_key.name = f"{name_prefix}{src.name}{suffix}"


                try:
                    _sko_set_key_slider_range(new_key, src.slider_min, src.slider_max)
                except Exception:
                    pass
                
                if self.bake_vertex_groups and src.vertex_group:
                    vg = obj.vertex_groups.get(src.vertex_group)
                    if vg:
                        basis = obj.data.shape_keys.key_blocks[0]
                        for i in range(len(new_key.data)):
                            try:
                                weight = vg.weight(i)
                                if weight == 0:
                                    new_key.data[i].co = basis.data[i].co
                            except:
                                new_key.data[i].co = basis.data[i].co

                obj.active_shape_key_index = len(obj.data.shape_keys.key_blocks) - 1
                _ = ensure_item_by_name(new_key.name, create=True)
                self._move_key_after_source(obj, new_key.name, src.name)
                created += 1

            try:
                bpy.context.view_layer.update()
                for win in bpy.context.window_manager.windows:
                    for area in win.screen.areas:
                        if area.type in {'PROPERTIES', 'VIEW_3D'}:
                            area.tag_redraw()
            except Exception:
                pass

            self.key_name = ""

            self.report({'INFO'}, f"Duplicated {created} shapekey(s).")
            return {'FINISHED'}

        if self.mode == 'DUP_MIRROR':
            obj = active_obj_mesh(context)
            if not obj:
                self.report({'WARNING'}, "Select a mesh object with shapekeys.")
                return {'CANCELLED'}

            ks = list(iter_keyblocks(obj))
            if not ks:
                self.report({'WARNING'}, "No shapekeys to mirror.")
                return {'CANCELLED'}

            targets, _target_message = get_duplicate_targets(context)
            if not targets:
                self.report({'INFO'}, "No selected shapekeys to mirror.")
                return {'CANCELLED'}

            try:
                bpy.ops.object.mode_set(mode='OBJECT')
            except Exception:
                pass

            created = 0
            prefix = (self.key_name or "").strip()
            suffix = self.duplicate_suffix

            for src in targets:
                with _sko_shape_key_mix_state(obj):
                    for k in ks:
                        k.value = 0.0
                    src.value = 1.0

                    context.view_layer.update()
                    bpy.ops.object.shape_key_add(from_mix=True)

                    new_idx = len(obj.data.shape_keys.key_blocks) - 1
                    obj.active_shape_key_index = new_idx
                    new_k = obj.data.shape_keys.key_blocks[new_idx]
                    new_k.value = 0.0

                    for k in ks:
                        k.value = 0.0

                    try:
                        bpy.ops.object.shape_key_mirror(use_topology=self.use_topology)
                    except Exception as e:
                        self.report({'WARNING'}, f"Mirror failed on '{new_k.name}': {e}")
                
                if self.bake_vertex_groups and src.vertex_group:
                    vg = obj.vertex_groups.get(src.vertex_group)
                    if vg:
                        basis = obj.data.shape_keys.key_blocks[0]
                        for i in range(len(new_k.data)):
                            try:
                                weight = vg.weight(i)
                                if weight == 0:
                                    new_k.data[i].co = basis.data[i].co
                            except:
                                new_k.data[i].co = basis.data[i].co

                prefix = (self.key_name or "").strip()
                suffix = self.duplicate_suffix
                if not prefix and not suffix:
                    suffix = "_Mirror"
                new_k.name = f"{prefix}{src.name}{suffix}"
                _ = ensure_item_by_name(new_k.name, create=True)
                self._move_key_after_source(obj, new_k.name, src.name)
                created += 1

                try:
                    _sko_set_key_slider_range(new_k, src.slider_min, src.slider_max)
                except:
                    pass

            try:
                bpy.context.view_layer.update()
                for win in bpy.context.window_manager.windows:
                    for area in win.screen.areas:
                        if area.type in {'PROPERTIES', 'VIEW_3D'}:
                            area.tag_redraw()
            except Exception:
                pass

            self.key_name = ""
            self.report({'INFO'}, f"Duplicated & mirrored {created} shapekey(s).")
            return {'FINISHED'}

        elif self.mode == 'SPLIT':
            obj = active_obj_mesh(context)
            if not obj:
                self.report({'WARNING'}, "Select a mesh object with shapekeys.")
                return {'CANCELLED'}

            ks = list(iter_keyblocks(obj))
            if not ks:
                self.report({'WARNING'}, "Object has no shapekeys to split.")
                return {'CANCELLED'}

            targets, _target_message = get_duplicate_targets(context)
            if not targets:
                self.report({'WARNING'}, "Select one or more shapekeys (non-Basis) or set an active shapekey.")
                return {'CANCELLED'}

            values_cache = {k.name: float(getattr(k, "value", 0.0)) for k in ks}

            left_tok  = (self.split_left_token  or "").strip() or "_L"
            right_tok = (self.split_right_token or "").strip() or "_R"

            created = 0
            try:
                try:
                    bpy.ops.object.mode_set(mode='OBJECT')
                except Exception:
                    pass

                for src in targets:
                    with _sko_shape_key_mix_state(obj):
                        for k in ks:
                            k.value = 0.0
                        src.value = 1.0

                        context.view_layer.update()
                        bpy.ops.object.shape_key_add(from_mix=True)
                        k_left = obj.data.shape_keys.key_blocks[-1]
                        obj.active_shape_key_index = len(obj.data.shape_keys.key_blocks) - 1
                        k_left.value = 0.0

                        bpy.ops.object.shape_key_add(from_mix=True)
                        k_right = obj.data.shape_keys.key_blocks[-1]
                        obj.active_shape_key_index = len(obj.data.shape_keys.key_blocks) - 1
                        k_right.value = 0.0

                    k_left.name  = f"{src.name}{left_tok}"
                    k_right.name = f"{src.name}{right_tok}"

                    try:
                        for nk in (k_left, k_right):
                            _sko_set_key_slider_range(nk, src.slider_min, src.slider_max)
                    except Exception:
                        pass

                    changed_L = _sko_split_keyblock_half(
                        obj, k_left,
                        axis="X",
                        eps=max(0.0, self.split_eps),
                        keep_side='RIGHT',
                        use_median_plane=self.use_median_plane
                    )
                    changed_R = _sko_split_keyblock_half(
                        obj, k_right,
                        axis="X",
                        eps=max(0.0, self.split_eps),
                        keep_side='LEFT',
                        use_median_plane=self.use_median_plane
                    )

                    if changed_L == 0 or changed_R == 0:
                        self.report(
                            {'WARNING'},
                            f"Split '{src.name}' affected L:{changed_L} / R:{changed_R} vertices. "
                            f"Check threshold or the model’s symmetry vs X=0."
                        )

                    if self.bake_vertex_groups and src.vertex_group:
                        vg = obj.vertex_groups.get(src.vertex_group)
                        if vg:
                            basis = obj.data.shape_keys.key_blocks[0]
                            for key in [k_left, k_right]:
                                for i in range(len(key.data)):
                                    try:
                                        weight = vg.weight(i)
                                        if weight == 0:
                                            key.data[i].co = basis.data[i].co
                                    except:
                                        key.data[i].co = basis.data[i].co

                    _ = ensure_item_by_name(k_left.name,  create=True)
                    _ = ensure_item_by_name(k_right.name, create=True)

                    self._move_key_after_source(obj, k_left.name, src.name)
                    self._move_key_after_source(obj, k_right.name, k_left.name)

                    created += 2

                    if not self.keep_original:
                        try:
                            idx = list(obj.data.shape_keys.key_blocks).index(src)
                            obj.active_shape_key_index = idx
                            bpy.ops.object.shape_key_remove(all=False)
                        except Exception:
                            self.report({'WARNING'}, f"Could not remove original key '{src.name}'.")

                self.report({'INFO'}, f"Split {len(targets)} key(s) → created {created}.")
                return {'FINISHED'}

            finally:
                sk = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
                if sk:
                    for kb in sk:
                        try:
                            kb.value = float(values_cache.get(kb.name, 0.0))
                        except Exception:
                            pass
                try:
                    bpy.context.view_layer.update()
                    for win in bpy.context.window_manager.windows:
                        for area in win.screen.areas:
                            if area.type in {'PROPERTIES', 'VIEW_3D'}:
                                area.tag_redraw()
                except Exception:
                    pass

        elif self.mode == 'FACE_TEMPLATE':
            obj = active_obj_mesh(context)
            if not obj:
                self.report({'ERROR'}, "No mesh object selected.")
                return {'CANCELLED'}

            keys = _FACE_TEMPLATE_KEYS.get(self.face_template, [])
            if not keys:
                self.report({'ERROR'}, f"No keys defined for {self.face_template}.")
                return {'CANCELLED'}

            sk = getattr(obj.data, "shape_keys", None)
            if not sk:
                obj.shape_key_add(name="Basis")
                sk = obj.data.shape_keys

            kb = sk.key_blocks
            existing = set(kb.keys())

            created = 0
            skipped = 0

            is_mmd = self.face_template in {'MMDSimple', 'MMDFull'}
            if is_mmd:
                separator_name = "-- MMD --"
                if self.skip_existing:
                    for preset in ('MMDSimple', 'MMDFull'):
                        existing.update(
                            name.split(" - ", 1)[0]
                            for name in _FACE_TEMPLATE_KEYS[preset] if name in kb
                        )
            elif self.face_template == 'VRChatVisemes':
                separator_name = "-- VRC VISEMES --"
            else:
                separator_name = "-- FACE TRACKING --"
            if separator_name not in existing:
                try:
                    separator = obj.shape_key_add(name=separator_name, from_mix=False)
                    separator.value = 0.0
                    created += 1
                    existing.add(separator_name)
                except Exception:
                    pass

            for name in keys:
                base_name = name.split(" - ", 1)[0] if is_mmd else name
                if self.skip_existing and base_name in existing:
                    skipped += 1
                    continue
                if is_mmd and not self.mmd_english_suffixes:
                    name = base_name
                key = obj.shape_key_add(name=name, from_mix=False)
                key.value = 0.0
                created += 1

            self.report(
                {'INFO'},
                f"{self.face_template}: created {created} keys, skipped {skipped}."
            )
            return {'FINISHED'}
        
        # MIX_SELECTED
        ks = list(iter_keyblocks(obj))
        if not ks:
            self.report({'WARNING'}, "No shapekeys to combine.")
            return {'CANCELLED'}

        pool = filtered_keys(context, obj) if self.visible_only else ks

        include = []
        for k in pool:
            if is_basis_key(obj, k):
                continue
            if not get_sel(k, obj):
                continue
            include.append(k)

        if not include:
            self.report({'INFO'}, "No selected (and eligible) shapekeys to combine.")
            return {'CANCELLED'}

        if not obj.data.shape_keys.use_relative:
            self.report({'WARNING'}, "Mix Selected requires relative shapekeys.")
            return {'CANCELLED'}

        try:
            with _sko_shape_key_mix_state(obj) as values:
                for key in ks:
                    key.value = 0.0
                for key in include:
                    key.value = 1.0 if self.mix_at_full_weight else values[key.name]
                context.view_layer.update()
                new_key = obj.shape_key_add(from_mix=True)
            new_key = _finish_mix(new_key)
        except Exception as exc:
            self.report({'ERROR'}, f"Could not create shapekey from selected mix: {exc}")
            return {'CANCELLED'}

        action = "Replaced" if overwrite_key is not None else "Created"
        self.report({'INFO'}, f"{action} '{new_key.name if new_key else '(unknown)'}' from {len(include)} selected key(s).")
        self.key_name = ""
        self.mix_at_full_weight = False
        return {'FINISHED'}

class SKO_OT_ShapeKeyDelete(bpy.types.Operator):
    bl_idname = "shapekey_organizer.shape_key_delete"
    bl_label = "Delete Shapekeys"
    bl_description = "Delete checkmarked keys, then native-highlighted keys, then the active key"
    bl_options = {'REGISTER', 'UNDO'}

    target_names_json: StringProperty(options={'HIDDEN', 'SKIP_SAVE'})
    selection_source: StringProperty(options={'HIDDEN', 'SKIP_SAVE'})

    def _gather_targets(self, context):
        """Build delete targets by selection priority."""
        targets, selection = get_priority_targets(context, respect_only_selected=False)
        names = [k.name for k in targets]
        return names, selection

    def invoke(self, context, event):
        names, selection = self._gather_targets(context)
        if not names:
            self.report({'INFO'}, "No shapekeys to delete.")
            return {'CANCELLED'}

        self.target_names_json = json.dumps(names)
        self.selection_source = selection
        return context.window_manager.invoke_props_dialog(self, width=360)

    def draw(self, context):
        layout = self.layout
        try:
            names = json.loads(self.target_names_json or "[]")
        except Exception:
            names = []

        delete_messages = {
            "checked": f"This will delete {len(names)} selected key(s).",
            "highlighted": f"This will delete {len(names)} highlighted keys.",
            "active": "This will delete the active key.",
            "none": "This will delete 0 keys.",
        }
        layout.label(text=delete_messages.get(self.selection_source, "This will delete the selected keys."), icon='INFO')

        if self.selection_source == "active" and len(names) == 1:
            layout.label(text=names[0], icon='SHAPEKEY_DATA')
        else:
            for n in names[:6]:
                layout.label(text=n, icon='DOT')
            if len(names) > 6:
                layout.label(text="…")

    def execute(self, context):
        obj = context.object
        if not obj or obj.type != 'MESH':
            return {'CANCELLED'}
        sk = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
        if not sk:
            return {'CANCELLED'}

        try:
            names = json.loads(self.target_names_json or "[]")
        except Exception:
            names = []
        if not names:
            names, _selection = self._gather_targets(context)
            if not names:
                self.report({'INFO'}, "No shapekeys to delete.")
                return {'CANCELLED'}

        deleted = 0
        for n in names:
            key = sk.get(n)
            if not key or key == sk[0]:
                continue
            try:
                obj.shape_key_remove(key)
                _sko_remove_object_selection(n, obj)
                deleted += 1
            except Exception as exc:
                self.report({'WARNING'}, f"Could not delete '{n}': {exc}")

        self.report({'INFO'}, f"Deleted {deleted} shapekey(s).")
        return {'FINISHED'}


class SKO_OT_ToggleSelect(Operator):
    bl_idname = "shapekey_organizer.toggle_select"
    bl_label = "Toggle Select"
    bl_description = "Click to toggle; Shift-click to select a range between the anchor and this item"
    bl_options = {'INTERNAL', 'UNDO'}

    key_name: StringProperty(name="Key Name")
    range_mode: BoolProperty(options={'HIDDEN'}, default=False)

    def invoke(self, context, event):
        self.range_mode = bool(getattr(event, "shift", False))
        return self.execute(context)

    def execute(self, context):
        obj = context.object
        if not obj or obj.type != 'MESH':
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}

        ks = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
        if not ks:
            return {'CANCELLED'}

        props = context.scene.shapekey_organizer

        idx_of = {k.name: i for i, k in enumerate(ks)}
        if self.key_name not in idx_of:
            return {'CANCELLED'}
        current_idx = idx_of[self.key_name]

        visible_names = [k.name for k in filtered_keys(context, obj)]
        visible_set = {idx_of[n] for n in visible_names if n in idx_of}

        if self.range_mode and props.anchor_index >= 0 and props.anchor_index in visible_set and current_idx in visible_set:
            a, b = sorted([props.anchor_index, current_idx])

            new_state = not get_sel(ks[current_idx], obj)

            for i in range(a, b + 1):
                if i in visible_set:
                    set_sel(ks[i], new_state, obj)
        else:
            set_sel(ks[current_idx], not get_sel(ks[current_idx], obj), obj)
            props.anchor_index = current_idx

        return {'FINISHED'}


class SKO_OT_SyncState(Operator):
    bl_idname = "shapekey_organizer.sync_state"
    bl_label = "Refresh"
    bl_description = "Scan current object and create state entries for all shapekeys (safe)"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        created = 0
        for k in iter_keyblocks(obj):
            if not find_item_by_name(k.name):
                it = ensure_item_by_name(k.name, create=True)
                if it:
                    created += 1
        self.report({'INFO'}, f"State synced for {created} keys.")
        return {'FINISHED'}


class SKO_OT_SelectAll(Operator):
    bl_idname = "shapekey_organizer.select_all"
    bl_label = "All"
    bl_description = "Select all currently visible (filtered) shapekeys (ignores Basis)"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        for k in filtered_keys(context, obj):
            if is_basis_key(obj, k):
                continue
            set_sel(k, True, obj)
        return {'FINISHED'}


class SKO_OT_SelectNone(Operator):
    bl_idname = "shapekey_organizer.select_none"
    bl_label = "None"
    bl_description = "Clear selection for all currently visible (filtered) shapekeys"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        for k in filtered_keys(context, obj):
            set_sel(k, False, obj)
        return {'FINISHED'}


class SKO_OT_SelectNoneAll(Operator):
    bl_idname = "shapekey_organizer.select_none_all"
    bl_label = "Unselect All Keys"
    bl_description = "Clear selection for all shapekey meshes in the current scene"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        for obj in context.scene.objects:
            if obj.type != 'MESH' or not obj.data.shape_keys:
                continue
            for key in iter_keyblocks(obj):
                set_sel(key, False, obj)
        return {'FINISHED'}


class SKO_OT_SelectInvert(Operator):
    bl_idname = "shapekey_organizer.select_invert"
    bl_label = "Invert"
    bl_description = "Invert selection for all currently visible (filtered) shapekeys (ignores Basis)"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        for k in filtered_keys(context, obj):
            if is_basis_key(obj, k):
                continue
            set_sel(k, not get_sel(k, obj), obj)
        return {'FINISHED'}


class SKO_OT_AssignGroup(Operator):
    bl_idname = "shapekey_organizer.assign_group"
    bl_label = "Assign Group"
    bl_description = "Assign the current Group field value to selected shapekeys"
    bl_options = {'REGISTER', 'UNDO'}

    group: StringProperty(name="Group", description="Group name to assign to selected keys")

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}

        props = context.scene.shapekey_organizer

        gname = (self.group or "").strip() or (props.group_search or "").strip()
        if not gname:
            self.report({'WARNING'}, "Enter a group name first.")
            return {'CANCELLED'}

        all_keys = list(iter_keyblocks(obj))
        selected_targets = [k for k in all_keys if get_sel(k, obj) and not is_basis_key(obj, k)]

        if not selected_targets:
            ak = getattr(obj, "active_shape_key", None)
            if ak and not is_basis_key(obj, ak):
                targets = [ak]
            else:
                targets = []
        else:
            targets = selected_targets

        if not targets:
            self.report({'INFO'}, "No shapekeys to assign (Basis is ignored).")
            return {'CANCELLED'}

        for k in targets:
            set_group(k, gname)

        _ = ensure_group(context, gname)

        try:
            bpy.context.view_layer.update()
            for win in bpy.context.window_manager.windows:
                for area in win.screen.areas:
                    if area.type in {'PROPERTIES', 'VIEW_3D'}:
                        area.tag_redraw()
        except Exception:
            pass

        self.report({'INFO'}, f"Assigned group '{gname}' to {len(targets)} key(s).")
        return {'FINISHED'}


class SKO_OT_ClearGroup(Operator):
    bl_idname = "shapekey_organizer.clear_group"
    bl_label = "Clear Group"
    bl_description = "Clear the group tag from selected shapekeys"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        count = 0
        for k in iter_keyblocks(obj):
            if get_sel(k, obj):
                set_group(k, "")
                count += 1
        self.report({'INFO'}, f"Cleared group on {count} keys.")
        return {'FINISHED'}


class SKO_OT_PrefixSuffix(Operator):
    bl_idname = "shapekey_organizer.add_prefix_suffix"
    bl_label = "Apply Prefix/Suffix"
    bl_description = "Add prefix and/or suffix to each affected shapekey name"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}

        props = context.scene.shapekey_organizer
        pre, suf = props.prefix, props.suffix
        if not pre and not suf:
            self.report({'WARNING'}, "Nothing to add (enter a prefix and/or suffix).")
            return {'CANCELLED'}

        targets = get_target_keys(context,
                                  require_selected=props.affect_only_selected,
                                  visible_only=True,
                                  fallback_to_active=True,
                                  exclude_basis=True
        )
        if not targets:
            self.report({'INFO'}, "No shapekeys to rename.")
            return {'CANCELLED'}

        count = 0
        for k in targets:
            old_name = k.name
            it = ensure_item_by_name(old_name, create=True)
            new_name = f"{pre}{k.name}{suf}"
            k.name = new_name
            _sko_rename_object_selection(old_name, k.name, obj)
            if it:
                it.key_name = k.name
            count += 1

        self.report({'INFO'}, f"Renamed {count} key(s).")
        return {'FINISHED'}


class SKO_OT_FindReplace(Operator):
    bl_idname = "shapekey_organizer.find_replace"
    bl_label = "Find & Replace"
    bl_description = "Find text in names and replace it for each affected shapekey (case-insensitive by default)"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        props = context.scene.shapekey_organizer
        find = props.find
        repl = props.replace
        if not find:
            self.report({'WARNING'}, "Enter text to find.")
            return {'CANCELLED'}

        case_sensitive = props.find_case_sensitive
        count = 0
        if case_sensitive:
            for k in iter_keyblocks(obj):
                if props.affect_only_selected and not get_sel(k, obj):
                    continue
                if find in k.name:
                    old_name = k.name
                    it = ensure_item_by_name(old_name, create=True)
                    new_name = k.name.replace(find, repl)
                    k.name = new_name
                    _sko_rename_object_selection(old_name, k.name, obj)
                    if it:
                        it.key_name = k.name
                    count += 1
        else:
            pattern = re.compile(re.escape(find), re.IGNORECASE)
            for k in iter_keyblocks(obj):
                if props.affect_only_selected and not get_sel(k, obj):
                    continue
                if pattern.search(k.name):
                    old_name = k.name
                    it = ensure_item_by_name(old_name, create=True)
                    new_name = pattern.sub(lambda _match: repl, k.name)
                    k.name = new_name
                    _sko_rename_object_selection(old_name, k.name, obj)
                    if it:
                        it.key_name = k.name
                    count += 1

        self.report({'INFO'}, f"Renamed {count} keys.")
        return {'FINISHED'}


class SKO_OT_AutoNumber(Operator):
    bl_idname = "shapekey_organizer.auto_number"
    bl_label = "Auto-Number"
    bl_description = "Append an increasing number to each affected shapekey name"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        props = context.scene.shapekey_organizer
        i = props.auto_number_start
        pad = props.auto_number_pad
        count = 0
        for k in iter_keyblocks(obj):
            if is_basis_key(obj, k):
                continue
            if props.affect_only_selected and not get_sel(k, obj):
                continue
            old_name = k.name
            it = ensure_item_by_name(old_name, create=True)
            new_name = f"{k.name} {str(i).zfill(pad)}"
            k.name = new_name
            _sko_rename_object_selection(old_name, k.name, obj)
            it.key_name = k.name
            i += 1
            count += 1
        self.report({'INFO'}, f"Auto-numbered {count} keys.")
        return {'FINISHED'}


class SKO_OT_Sort(Operator):
    bl_idname = "shapekey_organizer.sort"
    bl_label = "Sort Selected"
    bl_description = ("Sort visible keys (or only selected if enabled). "
                      "Modes: A→Z (All), Z→A (All), or Group List → Name (ungrouped last). "
                      "Basis stays at the top.")
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = context.object
        if not obj or obj.type != 'MESH':
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}

        ks = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
        if not ks:
            self.report({'INFO'}, "No shapekeys found.")
            return {'CANCELLED'}

        props = context.scene.shapekey_organizer

        visible = [key for key in filtered_keys(context, obj)
                   if not is_basis_key(obj, key)]

        targets = [k for k in visible if get_sel(k, obj)] if props.affect_only_selected else list(visible)
        if not targets:
            self.report({'INFO'}, "Nothing to sort (check filters/selection).")
            return {'CANCELLED'}

        mode = props.sort_mode

        if mode in {'NAME_ASC', 'NAME_DESC'}:
            reverse = (mode == 'NAME_DESC')
            ordered = sorted(targets, key=lambda k: k.name.lower(), reverse=reverse)
            order_name = "Name A→Z" if not reverse else "Name Z→A"
        else:
            glist = [g.name for g in all_groups(context)]
            gprio = {name: i for i, name in enumerate(glist)}

            def sort_key(k):
                gname = get_group(k)
                gindex = gprio.get(gname, 999999)  # ungrouped last
                return (gindex, k.name.lower())

            ordered = sorted(targets, key=sort_key)
            order_name = "Group List → Name"

        def index_of(name: str) -> int:
            for i, kb in enumerate(obj.data.shape_keys.key_blocks):
                if kb.name == name:
                    return i
            return -1

        if context.mode != 'OBJECT':
            try:
                bpy.ops.object.mode_set(mode='OBJECT')
            except Exception as e:
                self.report({'ERROR'}, f"Cannot sort in current mode: {e}")
                return {'CANCELLED'}

        for k in reversed(ordered):
            i = index_of(k.name)
            if i < 0:
                continue
            obj.active_shape_key_index = i
            bpy.ops.object.shape_key_move(type='TOP')
            while obj.active_shape_key_index == 0:
                bpy.ops.object.shape_key_move(type='DOWN')

        self.report({'INFO'}, f"Sorted {len(ordered)} keys: {order_name}.")
        return {'FINISHED'}



class SKO_OT_MoveSelected(Operator):
    bl_idname = "shapekey_organizer.move_selected"
    bl_label = "Move Selected"
    bl_description = "Move selected keys within the stack. 'Top' always means just under Basis"
    bl_options = {'REGISTER', 'UNDO'}

    direction: EnumProperty(
        name="Direction",
        description="Where to move the selected keys",
        items=[('TOP', 'Top', ''), ('UP', 'Up', ''), ('DOWN', 'Down', ''), ('BOTTOM', 'Bottom', '')],
        default='TOP'
    )

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}

        ks = list(iter_keyblocks(obj))
        visible = filtered_keys(context, obj)
        sko_targets = [key for key in visible
                       if not is_basis_key(obj, key) and get_sel(key, obj)]
        native_targets = [key for key in visible
                          if not is_basis_key(obj, key)
                          and bool(getattr(key, "select", False))]
        if sko_targets:
            targets = sko_targets
        elif native_targets:
            targets = native_targets
        else:
            active_key = getattr(obj, "active_shape_key", None)
            targets = ([active_key] if active_key and active_key in visible
                       and not is_basis_key(obj, active_key) else [])
        if not targets:
            self.report({'INFO'}, "No keys to move.")
            return {'CANCELLED'}

        name_to_idx = {k.name: i for i, k in enumerate(ks)}
        idxs = [name_to_idx[k.name] for k in targets if k.name in name_to_idx]

        if self.direction in {'UP', 'BOTTOM'}:
            order = sorted(idxs)
        else:
            order = sorted(idxs, reverse=True)

        target_names = [ks[i].name for i in order]
        key_blocks = obj.data.shape_keys.key_blocks
        native_selection = {key.name: bool(getattr(key, "select", False)) for key in key_blocks}
        moved = 0
        try:
            for name in target_names:
                current_idx = next((i for i, key in enumerate(key_blocks) if key.name == name), -1)

                if current_idx < 0:
                    continue

                obj.active_shape_key_index = current_idx

                for key in key_blocks:
                    try:
                        key.select = (key.name == name)
                    except Exception:
                        pass

                if self.direction == 'TOP':
                    move_active_to_top_below_basis(obj)
                else:
                    bpy.ops.object.shape_key_move(type=self.direction)
                    if self.direction == 'UP':
                        _ensure_active_not_basis(obj)
                moved += 1
        finally:
            for key in key_blocks:
                try:
                    key.select = native_selection.get(key.name, False)
                except Exception:
                    pass

        self.report({'INFO'}, f"Moved {moved} keys {self.direction.lower()}.")
        return {'FINISHED'}


class SKO_OT_ToggleMute(Operator):
    bl_idname = "shapekey_organizer.toggle_mute"
    bl_label = "Mute/Unmute"
    bl_description = "Mute, unmute, or toggle mute state on selected (or visible) keys"
    bl_options = {'REGISTER', 'UNDO'}

    state: EnumProperty(
        name="State",
        description="How to change the mute flag",
        items=[('ON','On','Mute selected keys'),('OFF','Off','Unmute selected keys'),('TOGGLE','Toggle','Toggle the mute flag')],
        default='TOGGLE')

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        count = 0
        for k in iter_keyblocks(obj):
            if not get_sel(k, obj):
                continue
            if self.state == 'TOGGLE':
                k.mute = not k.mute
            elif self.state == 'ON':
                k.mute = True
            else:
                k.mute = False
            count += 1
        self.report({'INFO'}, f"Updated mute on {count} keys.")
        return {'FINISHED'}


class SKO_OT_SetSliderRange(Operator):
    bl_idname = "shapekey_organizer.set_slider_range"
    bl_label = "Set Slider Range"
    bl_description = "Apply slider min/max to affected shapekeys"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        props = context.scene.shapekey_organizer

        min_v = max(-10.0, min(10.0, float(props.slider_min)))
        max_v = max(-10.0, min(10.0, float(props.slider_max)))

        if min_v > max_v:
            min_v, max_v = max_v, min_v

        if abs(max_v - min_v) < 1e-9:
            eps = 1e-4
            if min_v <= -10.0:
                max_v = min(min_v + eps, 10.0)
            elif max_v >= 10.0:
                min_v = max(max_v - eps, -10.0)
            else:
                half = eps * 0.5
                min_v = max(-10.0, min_v - half)
                max_v = min(10.0, max_v + half)

        targets = get_target_keys(context,
                                  require_selected=props.affect_only_selected,
                                  visible_only=True,
                                  fallback_to_active=True,
                                  exclude_basis=True)
        if not targets:
            self.report({'INFO'}, "No visible shapekeys to update.")
            return {'CANCELLED'}

        count = 0
        for k in targets:
            try:
                _sko_set_key_slider_range(k, min_v, max_v)
            except Exception:
                continue
            try:
                if k.value < min_v:
                    k.value = min_v
                elif k.value > max_v:
                    k.value = max_v
            except Exception:
                pass
            count += 1
        self.report({'INFO'}, f"Updated slider ranges on {count} keys.")
        return {'FINISHED'}


class SKO_OT_ResetValues(Operator):
    bl_idname = "shapekey_organizer.reset_values"
    bl_label = "Reset Values to 0"
    bl_description = "Reset slider range and set value = 0.0 for affected shapekeys"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj:
            self.report({'WARNING'}, "Select a mesh object with shapekeys.")
            return {'CANCELLED'}
        props = context.scene.shapekey_organizer

        targets = get_target_keys(context,
                                  require_selected=props.affect_only_selected,
                                  visible_only=True,
                                  fallback_to_active=True,
                                  exclude_basis=True)
        if not targets:
            self.report({'INFO'}, "No visible shapekeys to reset.")
            return {'CANCELLED'}

        default_min, default_max = 0.0, 1.0
        ranges_reset = 0
        values_reset = 0

        for k in targets:
            try:
                _sko_set_key_slider_range(k, default_min, default_max)
                ranges_reset += 1
            except Exception:
                pass

            if is_basis_key(obj, k):
                continue
            try:
                k.value = 0.0
                values_reset += 1
            except Exception:
                pass

        props.slider_min = 0.0
        props.slider_max = 1.0

        try:
            for win in bpy.context.window_manager.windows:
                for area in win.screen.areas:
                    if area.type == 'PROPERTIES':
                        area.tag_redraw()
        except Exception:
            pass

        self.report({'INFO'}, f"Reset ranges on {ranges_reset} keys and values on {values_reset} keys.")
        return {'FINISHED'}


class SKO_OT_SelectEmptyShapeKeys(Operator):
    bl_idname = "shapekey_organizer.select_empty"
    bl_label = "Select Empty Shapekeys"
    bl_description = "Select shapekeys with no vertex deformation based on threshold"
    bl_options = {'REGISTER', 'UNDO'}
    
    threshold: FloatProperty(
        name="Threshold",
        description="Maximum vertex delta to consider a shapekey 'empty'",
        default=0.00001,
        min=0.0,
        soft_max=0.01,
        precision=6
    )
    
    only_visible: BoolProperty(
        name="Only Visible",
        description="Only check visible (filtered) shapekeys",
        default=True
    )
    
    deselect_others: BoolProperty(
        name="Deselect Others",
        description="Deselect all other shapekeys before selecting empty ones",
        default=False
    )

    scan_done: BoolProperty(default=False, options={'HIDDEN', 'SKIP_SAVE'})
    scan_obj_name: StringProperty(options={'HIDDEN', 'SKIP_SAVE'})
    
    def ensure_scan(self, context):
        """Compute max_delta for all non-basis shapekeys once with progress."""
        if not hasattr(self, 'all_keys_data'):
            self.all_keys_data = []
        
        obj = active_obj_mesh(context)
        obj_name = obj.name if obj else ""
        if getattr(self, 'scan_done', False) and getattr(self, 'scan_obj_name', "") == obj_name:
            return

        self.all_keys_data = []
        self.scan_obj_name = obj_name
        self.scan_done = True
        
        if not obj:
            return
        
        sk = getattr(obj.data, 'shape_keys', None)
        if not sk or len(sk.key_blocks) <= 1:
            return
        
        keys_to_scan = [k for k in iter_keyblocks(obj) if not is_basis_key(obj, k)]

        if not keys_to_scan:
            return

        wm = context.window_manager
        wm.progress_begin(0, len(keys_to_scan))
        sko_set_status_text(context, "Scanning shapekeys...")
        
        data = []
        try:
            for i, k in enumerate(keys_to_scan):
                wm.progress_update(i)
                sko_set_status_text(context, f"Scanning {k.name} ({i+1}/{len(keys_to_scan)})...")
                
                max_d = shapekey_max_delta(obj, k, relative=True)
                data.append((k, max_d))
        finally:
            wm.progress_end()
            sko_set_status_text(context, None)
        
        self.all_keys_data = data
    
    def empty_keys_for_threshold(self, threshold):
        """Keys whose max_delta <= threshold (using cached scan)."""
        if not hasattr(self, 'all_keys_data'):
            return []
        return [k for k, d in self.all_keys_data if d <= threshold]
    
    def filter_for_selection(self, context, empty_keys):
        """From the threshold-based empty keys, return those that match visibility filter."""
        obj = active_obj_mesh(context)
        if not obj:
            return []
        
        if self.only_visible:
            visible_pool = set(filtered_keys(context, obj))
        else:
            visible_pool = set(iter_keyblocks(obj))
        
        out = []
        for k in empty_keys:
            if k not in visible_pool:
                continue
            out.append(k)
        
        return out
    
    def invoke(self, context, event):
        self.scan_done = False
        self.scan_obj_name = ""
        self.all_keys_data = []
        self.ensure_scan(context)
        return context.window_manager.invoke_props_dialog(self)
    
    def draw(self, context):
        layout = self.layout
        col = layout.column(align=True)
        
        obj = active_obj_mesh(context)
        if not obj:
            col.label(text="No active mesh object.", icon='ERROR')
            return
        
        col.prop(self, "threshold")
        row = col.row(align=True)
        row.prop(self, "only_visible")
        row.prop(self, "deselect_others")

        if getattr(self, "scan_obj_name", "") != obj.name:
            return

        empty_all = self.empty_keys_for_threshold(self.threshold)
        to_select = self.filter_for_selection(context, empty_all)
        
        box = layout.box()
        box.label(text=f"Will select: {len(to_select)} shapekey(s)", icon='CHECKMARK')

        if to_select:
            col = box.column(align=True)
            col.scale_y = 0.8
            for k in to_select[:10]:
                col.label(text=f"{k.name}")
            if len(to_select) > 10:
                col.label(text=f"  ... and {len(to_select) - 10} more")
    
    def execute(self, context):
        self.ensure_scan(context)
        
        empty_all = self.empty_keys_for_threshold(self.threshold)
        if not empty_all:
            self.report({'INFO'}, "No empty shapekeys found with current threshold")
            return {'CANCELLED'}
        
        to_select = self.filter_for_selection(context, empty_all)
        if not to_select:
            self.report({'INFO'}, "No empty shapekeys match current filters")
            return {'CANCELLED'}
        
        obj = active_obj_mesh(context)
        if not obj:
            return {'CANCELLED'}

        if self.deselect_others:
            for k in iter_keyblocks(obj):
                set_sel(k, False, obj)

        for k in to_select:
            set_sel(k, True, obj)

        try:
            bpy.context.view_layer.update()
            for win in bpy.context.window_manager.windows:
                for area in win.screen.areas:
                    if area.type in {'PROPERTIES', 'VIEW_3D'}:
                        area.tag_redraw()
        except Exception:
            pass
        
        self.report({'INFO'}, f"Selected {len(to_select)} empty shapekeys")
        return {'FINISHED'}


# Adapted from Apply modifier with shape keys by Wayne Dixon / CGCookie.
# Original project: https://github.com/CGCookie/apply_modifiers_with_shape_keys
# Copyright (C) 2025 Wayne Dixon. Distributed under GNU GPL v3 or later.
class SKO_OT_ApplyModifiersWithShapeKeys(Operator):
    bl_idname = "shapekey_organizer.apply_modifiers_with_shape_keys"
    bl_label = "Apply Modifiers with Shapekeys"
    bl_description = "Choose modifiers to apply while preserving the mesh's shapekeys"
    bl_options = {'REGISTER', 'UNDO'}
    modifier_items: CollectionProperty(type=SKO_ModifierApplyItem)

    _HIGH_MEMORY_MODIFIER_TYPES = {
        'SUBSURF', 'MULTIRES', 'REMESH', 'NODES', 'BOOLEAN', 'ARRAY',
        'SCREW', 'SOLIDIFY', 'SKIN', 'BUILD', 'OCEAN', 'FLUID',
        'PARTICLE_SYSTEM',
    }
    _TOPOLOGY_CHANGING_MODIFIER_TYPES = {
        'REMESH', 'NODES', 'BOOLEAN', 'MIRROR', 'BEVEL', 'EDGE_SPLIT',
        'DECIMATE', 'WELD',
    }

    @classmethod
    def poll(cls, context):
        obj = active_obj_mesh(context)
        return bool(
            obj and obj.data.shape_keys and len(obj.data.shape_keys.key_blocks) > 1
            and len(obj.modifiers) and context.mode == 'OBJECT'
        )

    def invoke(self, context, event):
        self.modifier_items.clear()
        obj = active_obj_mesh(context)
        for modifier in obj.modifiers:
            item = self.modifier_items.add()
            item.modifier_name = modifier.name
            item.modifier_type = modifier.type
            item.apply_modifier = False
        return context.window_manager.invoke_props_dialog(self, width=520)

    def draw(self, context):
        layout = self.layout
        layout.label(text="Choose which modifiers to apply.", icon='INFO')
        for item in self.modifier_items:
            layout.prop(item, "apply_modifier", text=item.modifier_name)

        obj = active_obj_mesh(context)
        key_count = len(obj.data.shape_keys.key_blocks) if obj and obj.data.shape_keys else 0
        shared_mesh_objects = (
            [candidate for candidate in bpy.data.objects
             if candidate.type == 'MESH' and candidate.data == obj.data]
            if obj else []
        )
        if len(shared_mesh_objects) > 1:
            warning = layout.row()
            warning.alert = True
            warning.label(
                text=(f"Warning: mesh data is shared by {len(shared_mesh_objects)} objects. "
                      f"Only {obj.name} receives the applied result."),
                icon='ERROR',
            )
        if key_count >= 25:
            layout.label(
                text="This may take a while and Blender may appear unresponsive.",
                icon='TIME',
            )
        selected_types = {
            item.modifier_type for item in self.modifier_items if item.apply_modifier
        }
        if selected_types & self._HIGH_MEMORY_MODIFIER_TYPES:
            warning = layout.row()
            warning.alert = True
            warning.label(
                text="Selected modifiers may create large temporary meshes and use a lot of RAM.",
                icon='ERROR',
            )
        if selected_types & self._TOPOLOGY_CHANGING_MODIFIER_TYPES:
            warning = layout.row()
            warning.alert = True
            warning.label(
                text=("Warning: selected modifiers may produce different vertex layouts between keys. "
                      "Different vertex counts cancel the operation; same-count changes may go undetected."),
                icon='ERROR',
            )

    def execute(self, context):
        obj = active_obj_mesh(context)
        if not obj or not obj.data.shape_keys or len(obj.data.shape_keys.key_blocks) < 2:
            self.report({'ERROR'}, "The active mesh needs at least one shape key besides Basis")
            return {'CANCELLED'}

        modifier_names = [
            item.modifier_name for item in self.modifier_items
            if item.apply_modifier and obj.modifiers.get(item.modifier_name)
        ]
        if not modifier_names:
            self.report({'WARNING'}, "No modifiers selected to apply")
            return {'CANCELLED'}

        shape_keys = obj.data.shape_keys
        animation_data = shape_keys.animation_data
        if animation_data:
            if animation_data.drivers:
                self.report({'ERROR'}, "Remove shape key drivers before applying modifiers; no changes were made")
                return {'CANCELLED'}
            if animation_data.nla_tracks:
                self.report({'ERROR'}, "Shape key NLA tracks cannot be preserved when applying modifiers.")
                return {'CANCELLED'}

        source_mesh = obj.data
        original_index = obj.active_shape_key_index
        original_show_only = obj.show_only_shape_key
        original_data = {
            key.name: {
                "slider_min": key.slider_min,
                "slider_max": key.slider_max,
                "mute": key.mute,
                "vertex_group": key.vertex_group,
                "interpolation": key.interpolation,
                "frame": key.frame,
                "value": key.value,
                "relative_key": key.relative_key.name if key.relative_key else "",
            }
            for key in shape_keys.key_blocks
        }
        old_action = animation_data.action if animation_data else None
        old_action_slot = getattr(animation_data, "action_slot", None)
        original_use_relative = shape_keys.use_relative
        original_eval_time = shape_keys.eval_time
        key_names = [key.name for key in shape_keys.key_blocks]
        temp_obj = None
        temp_mesh = None
        result_obj = None
        result_mesh = None
        evaluated_mesh = None
        progress_started = False

        try:
            temp_obj = obj.copy()
            temp_mesh = source_mesh.copy()
            temp_obj.data = temp_mesh
            context.collection.objects.link(temp_obj)
            temp_obj.show_only_shape_key = True
            expected_count = None
            wm = context.window_manager
            progress_total = len(key_names) + 1
            wm.progress_begin(0, progress_total)
            progress_started = True
            sko_set_status_text(context, "Applying modifiers to shapekeys...")

            for index, key_name in enumerate(key_names):
                wm.progress_update(index)
                sko_set_status_text(
                    context,
                    f"Applying modifiers to {key_name} ({index + 1}/{len(key_names)})...",
                )
                temp_obj.active_shape_key_index = index
                for modifier in temp_obj.modifiers:
                    modifier.show_viewport = modifier.name in modifier_names
                context.view_layer.update()
                depsgraph = context.evaluated_depsgraph_get()
                evaluated_obj = temp_obj.evaluated_get(depsgraph)
                evaluated_mesh = bpy.data.meshes.new_from_object(
                    evaluated_obj,
                    preserve_all_data_layers=True,
                    depsgraph=depsgraph,
                )
                count = len(evaluated_mesh.vertices)
                if expected_count is None:
                    expected_count = count
                elif count != expected_count:
                    raise ValueError(
                        f"'{key_name}' evaluates to {count} vertices; Basis evaluates to "
                        f"{expected_count}. No changes were made."
                    )
                if index == 0:
                    result_mesh = evaluated_mesh.copy()
                    result_mesh.name = source_mesh.name
                    result_obj = bpy.data.objects.new("BSA Shape Key Result", result_mesh)
                    context.collection.objects.link(result_obj)
                    result_obj.shape_key_add(name=key_names[0], from_mix=False)
                else:
                    key = result_obj.shape_key_add(name=key_name, from_mix=False)
                    coordinates = array('f', [0.0]) * (count * 3)
                    evaluated_mesh.vertices.foreach_get("co", coordinates)
                    key.data.foreach_set("co", coordinates)
                    settings = original_data[key_name]
                    _sko_set_key_slider_range(key, settings["slider_min"], settings["slider_max"])
                    for attr in ("mute", "vertex_group", "interpolation", "frame", "value"):
                        try:
                            setattr(key, attr, settings[attr])
                        except (AttributeError, TypeError, ValueError):
                            pass
                bpy.data.meshes.remove(evaluated_mesh)
                evaluated_mesh = None
                wm.progress_update(index + 1)

            result_keys = result_mesh.shape_keys.key_blocks

            for key in result_keys:
                relative_name = original_data.get(key.name, {}).get("relative_key", "")
                relative = result_keys.get(relative_name)
                if relative:
                    key.relative_key = relative
            result_mesh.shape_keys.use_relative = original_use_relative
            result_mesh.shape_keys.eval_time = original_eval_time

            if old_action:
                result_mesh.shape_keys.animation_data_create()
                result_mesh.shape_keys.animation_data.action = old_action
                for attr in ("action_blend_type", "action_extrapolation", "action_influence"):
                    setattr(result_mesh.shape_keys.animation_data, attr, getattr(animation_data, attr))
                if old_action_slot is not None and hasattr(result_mesh.shape_keys.animation_data, "action_slot"):
                    try:
                        result_mesh.shape_keys.animation_data.action_slot = old_action_slot
                    except (AttributeError, TypeError, ValueError):
                        pass

            obj.data = result_mesh
            for modifier_name in modifier_names:
                modifier = obj.modifiers.get(modifier_name)
                if modifier:
                    obj.modifiers.remove(modifier)
            obj.active_shape_key_index = min(original_index, len(result_keys) - 1)
            obj.show_only_shape_key = original_show_only
            wm.progress_update(progress_total - 1)
            sko_set_status_text(context, "Cleaning up temporary data...")

            if source_mesh.users == 0:
                bpy.data.meshes.remove(source_mesh)
            result_mesh = None
            self.report({'INFO'}, f"Applied {len(modifier_names)} modifier(s) and preserved {len(key_names)} shapekeys")
            return {'FINISHED'}
        except Exception as exc:
            self.report({'ERROR'}, f"Could not apply modifiers with shapekeys: {exc}")
            return {'CANCELLED'}
        finally:
            if progress_started:
                sko_set_status_text(context, "Cleaning up temporary data...")
            if evaluated_mesh and evaluated_mesh.name in bpy.data.meshes and evaluated_mesh.users == 0:
                bpy.data.meshes.remove(evaluated_mesh)
            if temp_obj and temp_obj.name in bpy.data.objects:
                bpy.data.objects.remove(temp_obj, do_unlink=True)
            if temp_mesh and temp_mesh.users == 0:
                bpy.data.meshes.remove(temp_mesh)
            if result_obj and result_obj.name in bpy.data.objects:
                bpy.data.objects.remove(result_obj, do_unlink=True)
            if result_mesh and result_mesh.users == 0:
                bpy.data.meshes.remove(result_mesh)
            if progress_started:
                context.window_manager.progress_update(progress_total)
                context.window_manager.progress_end()
                sko_set_status_text(context, None)


class SKO_OT_TransferSelectedShapeKeys(Operator):
    bl_idname = "shapekey_organizer.transfer_selected"
    bl_label = "Transfer Selected Shape Keys"
    bl_description = (
        "Transfer the selected shapekeys from the active mesh to the target object\n"
        "using the chosen transfer mode"
    )
    bl_options = {'UNDO'}

    def _get_source_target(self, context):
        src = active_obj_mesh(context)
        props = context.scene.shapekey_organizer
        dst = props.transfer_target
        if dst is not None and dst.type != 'MESH':
            dst = None
        return src, dst

    def _get_selected_keys(self, context, src):
        keys = []
        for k in filtered_keys(context, src):
            if get_sel(k, src):
                keys.append(k)
        return keys

    def validate_source_keys(self, src, keys):
        """Filter out keys that are effectively empty (no deformation)"""
        valid = []
        for k in keys:
            max_delta = shapekey_max_delta(src, k)
            if max_delta < 1e-6:
                continue
            valid.append(k)
        return valid

    def direct_copy(self, src, dst, key_src, key_dst):
        """
        Direct vertex-to-vertex copy. Requires identical topology.
        """
        kd_src = key_src.data
        kd_dst = key_dst.data

        n = len(kd_src)
        if n != len(kd_dst):
            return 0, n

        for i in range(n):
            kd_dst[i].co = kd_src[i].co.copy()

        return n, 0

    def nearest_vertex(self, src, dst, key_src, key_dst, tree, max_distance):
        """
        Transfer by finding the nearest vertex on the source mesh for each destination vertex.
        Uses world-space positions.
        """
        sk_src = src.data.shape_keys
        basis_src = sk_src.key_blocks[0]
        sk_dst = dst.data.shape_keys
        basis_dst = sk_dst.key_blocks[0]

        kd_src = key_src.data
        bd_src = basis_src.data
        kd_dst = key_dst.data
        bd_dst = basis_dst.data

        mw_src = src.matrix_world
        mw_dst = dst.matrix_world
        mw_dst_inv = mw_dst.inverted()

        n_dst = len(dst.data.vertices)
        transferred = 0
        skipped = 0

        for i in range(n_dst):
            pos_world_dst = mw_dst @ bd_dst[i].co

            _, nearest_idx, dist = tree.find(pos_world_dst)

            if max_distance > 0.0 and dist > max_distance:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            if nearest_idx is None or nearest_idx < 0:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            delta_local = kd_src[nearest_idx].co - bd_src[nearest_idx].co

            delta_world = mw_src.to_3x3() @ delta_local

            basis_world_dst = mw_dst @ bd_dst[i].co
            new_world = basis_world_dst + delta_world

            kd_dst[i].co = mw_dst_inv @ new_world
            transferred += 1

        return transferred, skipped


    def nearest_barycentric(self, src, dst, key_src, key_dst, bvh, triangles, basis_world_src, max_distance):
        """
        Transfer by finding the nearest point on the source surface, then use barycentric
        interpolation within the triangle.
        """
        sk_src = src.data.shape_keys
        basis_src = sk_src.key_blocks[0]
        sk_dst = dst.data.shape_keys
        basis_dst = sk_dst.key_blocks[0]

        kd_src = key_src.data
        bd_src = basis_src.data
        kd_dst = key_dst.data
        bd_dst = basis_dst.data

        mw_src = src.matrix_world
        mw_dst = dst.matrix_world
        mw_dst_inv = mw_dst.inverted()

        n_dst = len(dst.data.vertices)
        transferred = 0
        skipped = 0

        for i in range(n_dst):
            pos_world_dst = mw_dst @ bd_dst[i].co

            hit_loc, _, tri_idx, dist = bvh.find_nearest(pos_world_dst)

            if hit_loc is None or tri_idx is None or tri_idx < 0:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            if max_distance > 0.0 and dist > max_distance:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            tri = triangles[tri_idx]
            v0_idx, v1_idx, v2_idx = tri[0], tri[1], tri[2]

            a_world = basis_world_src[v0_idx]
            b_world = basis_world_src[v1_idx]
            c_world = basis_world_src[v2_idx]

            bary = barycentric_coords(hit_loc, a_world, b_world, c_world)

            if bary is None:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            u, v, w = bary

            a_deformed = kd_src[v0_idx].co
            b_deformed = kd_src[v1_idx].co
            c_deformed = kd_src[v2_idx].co

            a_basis = bd_src[v0_idx].co
            b_basis = bd_src[v1_idx].co
            c_basis = bd_src[v2_idx].co

            basis_interp_local = u * a_basis + v * b_basis + w * c_basis

            deformed_interp_local = u * a_deformed + v * b_deformed + w * c_deformed

            delta_local = deformed_interp_local - basis_interp_local

            delta_world = mw_src.to_3x3() @ delta_local

            basis_world_dst = mw_dst @ bd_dst[i].co
            new_world = basis_world_dst + delta_world

            kd_dst[i].co = mw_dst_inv @ new_world
            transferred += 1

        return transferred, skipped


    def raycast(self, src, dst, key_src, key_dst, bvh, triangles, basis_world_src, max_distance):
        """
        Transfer shapekey by raycasting along target vertex normals to find corresponding
        source surface points, then use barycentric interpolation.
        """
        sk_src = src.data.shape_keys
        basis_src = sk_src.key_blocks[0]
        sk_dst = dst.data.shape_keys
        basis_dst = sk_dst.key_blocks[0]

        kd_src = key_src.data
        bd_src = basis_src.data
        kd_dst = key_dst.data
        bd_dst = basis_dst.data

        mw_src = src.matrix_world
        mw_dst = dst.matrix_world
        mw_dst_inv = mw_dst.inverted()
        normal_matrix = mw_dst.to_3x3().inverted_safe().transposed()

        n_dst = len(dst.data.vertices)
        transferred = 0
        skipped = 0

        for i in range(n_dst):
            v_dst = dst.data.vertices[i]

            origin_world = mw_dst @ v_dst.co
            normal_world = (normal_matrix @ v_dst.normal).normalized()

            hit_loc, _, tri_idx, dist = bvh.ray_cast(origin_world, normal_world)

            if hit_loc is None:
                hit_loc, _, tri_idx, dist = bvh.ray_cast(origin_world, -normal_world)

            if hit_loc is None:
                hit_loc, _, tri_idx, dist = bvh.find_nearest(origin_world)

            if hit_loc is None or tri_idx is None or tri_idx < 0:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            if max_distance > 0.0 and dist > max_distance:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            tri = triangles[tri_idx]
            v0_idx, v1_idx, v2_idx = tri[0], tri[1], tri[2]

            a_world = basis_world_src[v0_idx]
            b_world = basis_world_src[v1_idx]
            c_world = basis_world_src[v2_idx]

            bary = barycentric_coords(hit_loc, a_world, b_world, c_world)

            if bary is None:
                kd_dst[i].co = bd_dst[i].co
                skipped += 1
                continue

            u, v, w = bary

            a_deformed = kd_src[v0_idx].co
            b_deformed = kd_src[v1_idx].co
            c_deformed = kd_src[v2_idx].co

            a_basis = bd_src[v0_idx].co
            b_basis = bd_src[v1_idx].co
            c_basis = bd_src[v2_idx].co

            basis_interp_local = u * a_basis + v * b_basis + w * c_basis

            deformed_interp_local = u * a_deformed + v * b_deformed + w * c_deformed

            delta_local = deformed_interp_local - basis_interp_local

            delta_world = mw_src.to_3x3() @ delta_local

            basis_world_dst = mw_dst @ bd_dst[i].co
            new_world = basis_world_dst + delta_world

            kd_dst[i].co = mw_dst_inv @ new_world
            transferred += 1

        return transferred, skipped

    def execute(self, context):
        props = context.scene.shapekey_organizer
        src, dst = self._get_source_target(context)

        if not src or not dst:
            self.report({'ERROR'}, "Source (active) and target mesh required")
            return {'CANCELLED'}

        if src == dst:
            self.report({'WARNING'}, "Source and target cannot be the same object")
            return {'CANCELLED'}
        if src.data == dst.data:
            self.report({'WARNING'}, "Source and target share mesh data. Make the target mesh single-user first.")
            return {'CANCELLED'}

        keys_to_transfer = self._get_selected_keys(context, src)
        if not keys_to_transfer:
            self.report({'INFO'}, "No shapekeys selected in organizer")
            return {'CANCELLED'}

        sk_src = getattr(src.data, "shape_keys", None)
        if not sk_src:
            self.report({'ERROR'}, "Source object has no shapekeys")
            return {'CANCELLED'}

        if props.transfer_mode == 'NAMES_ONLY':
            basis_src = sk_src.key_blocks[0]
            keys_to_create = [
                key for key in keys_to_transfer
                if key != basis_src and not is_basis_key(src, key)
            ]
            if not keys_to_create:
                self.report({'INFO'}, "No non-Basis shapekeys selected")
                return {'CANCELLED'}

            sk_dst = getattr(dst.data, "shape_keys", None)
            if not sk_dst:
                dst.shape_key_add(name="Basis")
                sk_dst = dst.data.shape_keys

            created = 0
            skipped = 0
            wm = context.window_manager
            total = len(keys_to_create)
            wm.progress_begin(0, total)
            sko_set_status_text(context, "Creating shapekey names...")
            try:
                for index, key_src in enumerate(keys_to_create):
                    wm.progress_update(index)
                    sko_set_status_text(
                        context,
                        f"Creating {key_src.name} ({index + 1}/{total})...",
                    )
                    if sk_dst.key_blocks.get(key_src.name):
                        skipped += 1
                        continue
                    new_key = dst.shape_key_add(name=key_src.name, from_mix=False)
                    new_key.value = 0.0
                    created += 1
            finally:
                wm.progress_end()
                sko_set_status_text(context, None)

            summary = f"Created {created} empty shapekey(s)"
            if skipped:
                summary += f", skipped {skipped} existing"
            self.report({'INFO'}, summary)
            return {'FINISHED'}

        keys_to_transfer = self.validate_source_keys(src, keys_to_transfer)
        if not keys_to_transfer:
            self.report({'WARNING'}, "All selected shapekeys are empty (no deformation)")
            return {'CANCELLED'}

        basis_src = sk_src.key_blocks[0]
        if props.transfer_mode == 'MATCH_TOPOLOGY' and not (
            len(src.data.vertices) == len(dst.data.vertices)
            and _sko_mesh_topology_signature(src) == _sko_mesh_topology_signature(dst)
        ):
            self.report(
                {'ERROR'},
                "Match Topology mode requires identical vertex connectivity and counts",
            )
            return {'CANCELLED'}

        max_distance = 0.0
        if props.transfer_mode != 'MATCH_TOPOLOGY' and props.transfer_distance_ratio > 0.0:
            src_size = obj_world_size(src)
            dst_size = obj_world_size(dst)
            avg_size = (src_size + dst_size) / 2.0
            max_distance = avg_size * props.transfer_distance_ratio


        tree_world = None
        if props.transfer_mode == 'NEAREST_VERTEX':
            try:
                mw_src = src.matrix_world
                sk = src.data.shape_keys
                basis = sk.key_blocks[0] if sk and sk.key_blocks else None
                if not basis:
                    self.report({'ERROR'}, "Source has no Basis shapekey")
                    return {'CANCELLED'}

                n = len(basis.data)
                tree_world = KDTree(n)
                for i, kd in enumerate(basis.data):
                    tree_world.insert(mw_src @ kd.co, i)
                tree_world.balance()
            except Exception as e:
                self.report({'ERROR'}, f"Failed to build KDTree: {e}")
                return {'CANCELLED'}

        bvh = None
        triangles = None
        basis_world_src = None
        if props.transfer_mode in {'NEAREST_BARYCENTRIC', 'RAYCAST'}:
            try:
                bvh, triangles, basis_world_src = build_basis_bvh(src)
                if bvh is None:
                    self.report({'ERROR'}, "Failed to build BVH for source object (no triangles found)")
                    return {'CANCELLED'}
            except Exception as e:
                self.report({'ERROR'}, f"Failed to build BVH: {e}")
                return {'CANCELLED'}


        sk_dst = dst.data.shape_keys
        if not sk_dst:
            if not props.transfer_create_missing:
                self.report({'INFO'}, "Target has no shapekeys and Create Missing Keys is disabled.")
                return {'CANCELLED'}
            dst.shape_key_add(name="Basis", from_mix=False)
            sk_dst = dst.data.shape_keys

        created = 0
        overwritten = 0
        skipped = 0
        wm = context.window_manager
        total = len(keys_to_transfer)
        wm.progress_begin(0, total)
        sko_set_status_text(context, "Transferring shapekeys...")

        try:
            for i, key_src in enumerate(keys_to_transfer):
                wm.progress_update(i)
                sko_set_status_text(context, f"Transferring {key_src.name} ({i+1}/{total})...")

                if key_src == basis_src:
                    continue

                key_dst = sk_dst.key_blocks.get(key_src.name)

                if key_dst == sk_dst.reference_key:
                    skipped += 1
                    continue
                if key_dst is None:
                    if not props.transfer_create_missing:
                        skipped += 1
                        continue
                    key_dst = dst.shape_key_add(name=key_src.name, from_mix=False)
                    key_dst.value = 0.0
                    created += 1
                else:
                    if not props.transfer_overwrite_existing:
                        skipped += 1
                        continue
                    overwritten += 1

                mode = props.transfer_mode
                if mode == 'MATCH_TOPOLOGY':
                    _ = self.direct_copy(src, dst, key_src, key_dst)
                elif mode == 'NEAREST_VERTEX':
                    _ = self.nearest_vertex(src, dst, key_src, key_dst, tree_world, max_distance)
                elif mode == 'NEAREST_BARYCENTRIC':
                    _ = self.nearest_barycentric(src, dst, key_src, key_dst, bvh, triangles, basis_world_src, max_distance)
                elif mode == 'RAYCAST':
                    _ = self.raycast(src, dst, key_src, key_dst, bvh, triangles, basis_world_src, max_distance)

                if props.transfer_copy_settings:
                    _sko_set_key_slider_range(key_dst, key_src.slider_min, key_src.slider_max)
                    for attr in ['value', 'mute', 'interpolation']:
                        if hasattr(key_src, attr):
                            setattr(key_dst, attr, getattr(key_src, attr))
                    for attr in ['vertex_group', 'range_min', 'range_max']:
                        if hasattr(key_src, attr):
                            setattr(key_dst, attr, getattr(key_src, attr))

        finally:
            wm.progress_end()
            sko_set_status_text(context, None)

        summary_parts = []
        if created > 0:
            summary_parts.append(f"created {created}")
        if overwritten > 0:
            summary_parts.append(f"overwrote {overwritten}")
        if skipped > 0:
            summary_parts.append(f"skipped {skipped}")

        if not summary_parts:
            summary = "No shapekeys transferred"
            icon = {'WARNING'}
        else:
            summary = f"Transfer complete: {', '.join(summary_parts)}"
            icon = {'INFO'}

        self.report(icon, summary)
        return {'FINISHED'}


class SKO_OT_GroupAdd(Operator):
    bl_idname = "shapekey_organizer.group_add"
    bl_label = "Add"
    bl_description = (
        "Add the typed group name to the Groups list (no duplicates) and assign it to currently selected shapekeys. "
        "If the group already exists, it becomes the active selection."
    )
    bl_options = {'REGISTER', 'UNDO'}

    group: StringProperty(
        name="Group",
        description="Group name to create/assign",
        default=""
    )

    def execute(self, context):
        scn = context.scene
        props = scn.shapekey_organizer

        name = (self.group or props.group_search or "").strip()
        if not name:
            self.report({'WARNING'}, "Enter a group name to add.")
            return {'CANCELLED'}

        groups = scn.sko_groups
        existed = any(g.name == name for g in groups)

        _ = ensure_group(context, name)
        for i, g in enumerate(groups):
            if g.name == name:
                scn.sko_groups_index = i
                break
        props.group_search = name

        assigned = 0
        obj = active_obj_mesh(context)
        if obj:
            sk = getattr(getattr(obj.data, 'shape_keys', None), 'key_blocks', None)
            all_keys = list(sk) if sk else []
    
            selected = [k for k in all_keys if get_sel(k, obj) and not is_basis_key(obj, k)]
            if selected:
                targets = selected
            else:
                idx = getattr(obj, "active_shape_key_index", -1)
                ak = sk[idx] if (sk and 0 <= idx < len(sk)) else None
                targets = [ak] if (ak and not is_basis_key(obj, ak)) else []
    
            for k in targets:
                set_group(k, name)
                assigned += 1

        try:
            for area in context.screen.areas:
                if area.type == 'PROPERTIES':
                    area.tag_redraw()
        except Exception:
            pass

        if existed:
            self.report({'INFO'}, f"Selected existing group '{name}'. Assigned to {assigned} keys.")
        else:
            self.report({'INFO'}, f"Added group '{name}'. Assigned to {assigned} keys.")
        return {'FINISHED'}


class SKO_OT_GroupRemove(Operator):
    bl_idname = "shapekey_organizer.group_remove"
    bl_label = "Remove"
    bl_description = "Remove the selected group from the list and clear it from all assigned shapekeys"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        scn = context.scene
        idx = scn.sko_groups_index
        groups = scn.sko_groups
        if idx < 0 or idx >= len(groups):
            return {'CANCELLED'}

        group_name = groups[idx].name

        removed_count = 0
        for item in scn.sko_items:
            if item.group == group_name:
                item.group = ""
                removed_count += 1
        if scn.shapekey_organizer.filter_group == group_name:
            scn.shapekey_organizer.filter_group = ""

        groups.remove(idx)
        scn.sko_groups_index = min(idx, len(groups) - 1)

        self.report({'INFO'}, f"Removed group '{group_name}' from list and cleared from {removed_count} keys.")
        for area in context.screen.areas if context.screen else ():
            if area.type == 'PROPERTIES':
                area.tag_redraw()
        return {'FINISHED'}


class SKO_OT_GroupMove(Operator):
    bl_idname = "shapekey_organizer.group_move"
    bl_label = "Move"
    bl_description = "Reorder groups in the list"
    bl_options = {'REGISTER', 'UNDO'}

    direction: EnumProperty(items=[('UP','Up',''),('DOWN','Down','')], default='UP')

    def execute(self, context):
        scn = context.scene
        idx = scn.sko_groups_index
        groups = scn.sko_groups
        if idx < 0 or idx >= len(groups):
            return {'CANCELLED'}
        new_idx = idx - 1 if self.direction == 'UP' else idx + 1
        if new_idx < 0 or new_idx >= len(groups):
            return {'CANCELLED'}
        groups.move(idx, new_idx)
        scn.sko_groups_index = new_idx
        return {'FINISHED'}


class SKO_OT_GroupSelectKeys(Operator):
    bl_idname = "shapekey_organizer.group_select_keys"
    bl_label = "Select Keys"
    bl_description = "Select all keys tagged with the selected group (ignores Basis)"
    bl_options = {'REGISTER', 'UNDO'}

    def execute(self, context):
        obj = context.object
        if not obj or obj.type != 'MESH':
            return {'CANCELLED'}
        scn = context.scene
        idx = scn.sko_groups_index
        groups = scn.sko_groups
        if idx < 0 or idx >= len(groups):
            return {'CANCELLED'}
        gname = groups[idx].name
        for k in iter_keyblocks(obj):
            if is_basis_key(obj, k):
                continue
            if get_group(k) == gname:
                set_sel(k, True, obj)
        return {'FINISHED'}


class SKO_OT_GroupFilterApply(Operator):
    bl_idname = "shapekey_organizer.group_filter_apply"
    bl_label = "Filter"
    bl_description = "Filter the shapekey list to the selected group"
    bl_options = {'REGISTER'}

    def execute(self, context):
        scn = context.scene
        props = scn.shapekey_organizer
        idx = scn.sko_groups_index
        if idx < 0 or idx >= len(scn.sko_groups):
            return {'CANCELLED'}
        props.filter_group = scn.sko_groups[idx].name
        return {'FINISHED'}


class SKO_OT_GroupFilterClear(Operator):
    bl_idname = "shapekey_organizer.group_filter_clear"
    bl_label = "Clear Filter"
    bl_description = "Clear the group filter in the list"
    bl_options = {'REGISTER'}

    def execute(self, context):
        props = context.scene.shapekey_organizer
        props.filter_group = ""
        return {'FINISHED'}

# =====================================================
# Panel
# =====================================================

class SKO_PT_Main(Panel):
    bl_label = "Blender Shapekey Add-Ons"
    bl_idname = "SKO_PT_main"
    bl_space_type = 'PROPERTIES'
    bl_region_type = 'WINDOW'
    bl_context = "data"

    @classmethod
    def poll(cls, context):
        return active_obj_mesh(context) is not None

    def draw_missing_sync_keys(self, layout, props, source):
        if props.show_missing_sync_keys and source and source.data.shape_keys:
            layout.label(text=f"Missing Keys from {source.name}")
            layout.template_list(
                "SKO_UL_missing_sync_keys", "", source.data.shape_keys, "key_blocks",
                props, "missing_sync_key_index", rows=3, maxrows=6,
            )

    def draw(self, context):
        layout = self.layout
        obj = context.object
        props = context.scene.shapekey_organizer

        # Updates
        entry = bpy.context.preferences.addons.get(_ADDON_ID)
        prefs = entry.preferences if entry else None
        row = layout.row(align=True)
        if prefs:
            row.prop(prefs, "auto_check", text="Check on Startup")
        row.operator("shapekey_organizer.check_updates", text="Check for Updates", icon='FILE_REFRESH')
        _draw_update_status(layout, context.window_manager)
        row = layout.row(align=True)
        row.alignment = 'RIGHT'
        row.label(text=f"Installed: v{current_version_display()}")

        sync_source = _sko_sync_source_for(obj)
        missing_key_source = sync_source if sync_source != obj else None
        if not iter_keyblocks(obj):
            box = layout.box()
            box.label(text="This mesh has no shapekeys.", icon='INFO')
            box.operator_context = 'INVOKE_DEFAULT'
            box.operator("shapekey_organizer.shape_key_add", text="Create…", icon='ADD')
            if missing_key_source:
                box.prop(props, "show_missing_sync_keys")
                if props.show_missing_sync_keys:
                    box.prop(props, 'search', text="Search")
                    if props.filter_group:
                        box.operator("shapekey_organizer.group_filter_clear", icon='X')
                    self.draw_missing_sync_keys(box, props, missing_key_source)
            return

        # Filters
        state_edit = bool(getattr(obj, "use_shape_key_edit_mode", False))
        state_solo = bool(getattr(obj, "show_only_shape_key", False))

        box = layout.box()
        row = box.row(align=True)
        row.prop(props, 'search', text="Search")
        layout.separator()
        row.operator("shapekey_organizer.toggle_show_only",
            text="", icon=('SOLO_ON' if obj.show_only_shape_key else 'SOLO_OFF'), depress=state_solo)
        row.operator("shapekey_organizer.toggle_use_edit_mode",
            text="", icon=('EDITMODE_HLT'), depress=state_edit)
        row.operator(
            "shapekey_organizer.apply_modifiers_with_shape_keys",
            text="",
            icon='MODIFIER',
        )

        # List
        list_row = box.row(align=True)
        list_row.template_list("SKO_UL_shapekeys", "", obj.data.shape_keys, "key_blocks", obj, "sko_active_shape_key_index", rows=10)
        if obj.data.shape_keys and obj.active_shape_key_index >= 0:
            active_key = obj.data.shape_keys.key_blocks[obj.active_shape_key_index]
            settings_col = box.column(align=True)
            range_split = settings_col.split(factor=0.24, align=True)
            range_split.label(text="Slider Range:")
            range_row = range_split.row(align=True)
            range_row.prop(active_key, "slider_min", text="Min")
            range_row.prop(active_key, "slider_max", text="Max")
            vg_row = settings_col.row(align=True)
            vg_row.prop_search(active_key, "vertex_group", obj, "vertex_groups", text="Vertex Group", icon='GROUP_VERTEX')
        self.draw_missing_sync_keys(box, props, missing_key_source)
        sub = box.box()
        row = sub.row(align=True)
        row.operator("shapekey_organizer.shape_key_add", text="Create…", icon='ADD')
        row.operator("shapekey_organizer.shape_key_delete", text="Delete", icon='TRASH')
        controls = sub.row(align=True)
        controls.operator("shapekey_organizer.select_all", icon='CHECKBOX_HLT')
        controls.operator("shapekey_organizer.select_none", icon='CHECKBOX_DEHLT')
        controls.operator("shapekey_organizer.select_invert", icon='ARROW_LEFTRIGHT')
        controls.operator("shapekey_organizer.sync_state", icon='FILE_REFRESH')
        if sync_source == obj:
            default_name = _SKO_SYNC_RUNTIME["default_source_name"]
            if sync_source.name != default_name:
                mode_names = {
                    'EDIT': "Edit Mode",
                    'SCULPT': "Sculpt Mode",
                    'VERTEX_PAINT': "Vertex Paint Mode",
                    'WEIGHT_PAINT': "Weight Paint Mode",
                    'TEXTURE_PAINT': "Texture Paint Mode",
                }
                mode_name = mode_names.get(sync_source.mode, sync_source.mode.replace('_', ' ').title())
                sub.label(text=f"{sync_source.name} is temporarily the active sync source in {mode_name}.")
                sub.label(text=f"The active source and its settings will revert to {default_name} in Object Mode.")
            else:
                sub.label(text="This mesh is the active sync source.")
        elif sync_source:
            sub.label(text=f"This mesh is being synced with {sync_source.name}.")

        # Ordering
        sm = layout.box()
        sm.label(text="Ordering")
        row = sm.row(align=True)
        row.prop(props, 'sort_mode', text="")
        row.operator("shapekey_organizer.sort", icon='SORTALPHA')
        row = sm.row(align=True)
        row.operator("shapekey_organizer.move_selected", text="Top", icon="TRIA_UP_BAR").direction = 'TOP'
        row.operator("shapekey_organizer.move_selected", text="Up", icon="TRIA_UP").direction = 'UP'
        row.operator("shapekey_organizer.move_selected", text="Down", icon="TRIA_DOWN").direction = 'DOWN'
        row.operator("shapekey_organizer.move_selected", text="Bottom", icon="TRIA_DOWN_BAR").direction = 'BOTTOM'

        # Shapekey Sync Settings
        sync_settings = layout.box()
        sync_settings.operator(
                            "shapekey_organizer.shapekey_sync_continuous",
                            text="Stop Syncing" if _SKO_SYNC_RUNTIME["running"] else "Enable Shapekey Sync",
                            icon='PAUSE' if _SKO_SYNC_RUNTIME["running"] else 'REC',
                            depress=_SKO_SYNC_RUNTIME["running"],
                        )
        sync_header = sync_settings.row(align=True)
        sync_icon = 'TRIA_DOWN' if props.show_sync_settings else 'TRIA_RIGHT'
        sync_header.prop(props, 'show_sync_settings', text="", icon=sync_icon, emboss=False)
        sync_header.label(text="Shapekey Sync Settings")
        if props.show_sync_settings:
            sync_settings.prop(props, "show_missing_sync_keys")
            rules_box = sync_settings.box()
            rules_box.label(text="Matching Rules & Exclusions")
            rules_box.label(text="Matching Rules")
            if obj.sko_sync_matches:
                match_list = rules_box.column(align=True)
                match_owner = _sko_sync_config_owner(obj)
                shown_match_pairs = set()
                can_remove_matches = (
                    _sko_sync_attribution_object(match_owner)
                    == _sko_sync_attribution_object(obj)
                )
                for item in obj.sko_sync_matches:
                    pair_id = _sko_sync_pair_id(item.key_name, item.match_name)
                    if pair_id in shown_match_pairs:
                        continue
                    shown_match_pairs.add(pair_id)
                    source_name, alternate_name = _sko_sync_match_display_rule(obj, item)
                    row = match_list.row(align=True)
                    row.label(
                        text=(f"{source_name} -> {alternate_name} "
                              f"{'(inverse) ' if _sko_sync_match_is_inverse(obj, item) else ''}"
                              f"{_sko_sync_match_applies_label(obj, item)}"),
                        icon='SHAPEKEY_DATA',
                    )
                    if can_remove_matches:
                        remove = row.operator(
                            "shapekey_organizer.sync_match_remove",
                            text="", icon='REMOVE',
                        )
                        remove.key_name = item.key_name
                        remove.match_name = item.match_name
            else:
                rules_box.label(text="Map differently named keys to sync them together.")
            rules_box.operator(
                "shapekey_organizer.sync_match_add",
                text="Add Matching Rule", icon='ADD',
            )

            rules_box.separator()
            rules_box.label(text="Exclusion Rules")
            exclusion_owner = _sko_sync_config_owner(obj) or obj
            active_driver_keys = []
            for mesh in _sko_sync_target_objects(exclusion_owner):
                driven_names = _sko_shape_key_active_driver_names(mesh)
                active_driver_keys.extend(
                    (mesh, key) for key in iter_keyblocks(mesh)
                    if key.name.casefold() in driven_names
                )
            if exclusion_owner.sko_sync_exclusions or active_driver_keys:
                for exclusion in exclusion_owner.sko_sync_exclusions:
                    target = exclusion.target_object
                    if target and exclusion.include_children:
                        target_meshes = set(_sko_sync_rule_target_meshes(target, True))
                        affected_count = len(
                            target_meshes.intersection(_sko_sync_target_objects(exclusion_owner))
                        )
                        mesh_label = "mesh" if affected_count == 1 else "meshes"
                        target_label = f"{target.name} ({affected_count} {mesh_label})"
                    else:
                        target_label = target.name if target else "(Missing object)"

                    row = rules_box.row(align=True)
                    exclusion_label = exclusion.key_name or "All Shapekeys"
                    row.label(
                        text=f"{exclusion_label} -> {target_label}",
                        icon='SHAPEKEY_DATA',
                    )
                    remove = row.operator(
                        "shapekey_organizer.sync_exclusion_remove",
                        text="", icon='REMOVE',
                    )
                    remove.owner_name = exclusion_owner.name
                    remove.key_name = exclusion.key_name
                    remove.target_name = target.name if target else ""
                    remove.include_children = exclusion.include_children
                for mesh, key in active_driver_keys:
                    row = rules_box.row(align=True)
                    row.label(
                        text=f"{key.name} (driver) on {mesh.name}",
                        icon='DRIVER',
                    )
                    remove = row.operator(
                        "shapekey_organizer.sync_driver_exclusion_remove",
                        text="", icon='REMOVE',
                    )
                    remove.object_name = mesh.name
                    remove.key_name = key.name
            else:
                rules_box.label(text="Choose keys or meshes to exclude from syncing.")
            rules_box.operator(
                "shapekey_organizer.sync_exclusion_add",
                text="Add Exclusion Rule", icon='ADD',
            )

            target_box = sync_settings.box()
            target_box.label(text="Linked Sync Targets")
            source_root = _sko_sync_attribution_object(obj)
            all_rules = _sko_sync_all_target_rules()
            connected_rules = _sko_sync_connected_target_rules(obj)
            if connected_rules:
                target_list = target_box.column(align=True)
                for rule_type, target, origin, include_children in connected_rules:
                    row = target_list.row(align=True)
                    if rule_type == 'ROOT':
                        root_meshes = _sko_sync_origin_meshes(target)
                        root_label = target.name
                        if root_meshes:
                            mesh_count = len(root_meshes)
                            mesh_label = "mesh" if mesh_count == 1 else "meshes"
                            root_label += f" ({mesh_count} {mesh_label})"
                        row.label(text=root_label, icon=(
                            'OUTLINER_OB_ARMATURE' if target.type == 'ARMATURE'
                            else 'OUTLINER_OB_MESH' if target.type == 'MESH'
                            else 'OUTLINER_OB_EMPTY'
                        ))
                        incoming_rule = next((
                            (rule_target, rule_children)
                            for rule_origin, rule_target, rule_children in all_rules
                            if rule_origin == target
                            and obj in _sko_sync_rule_target_meshes(
                                rule_target, rule_children
                            )
                        ), None)
                        if incoming_rule:
                            unlink = row.operator(
                                "shapekey_organizer.sync_target_remove_rule",
                                text="", icon='UNLINKED',
                            )
                            unlink.origin_name = target.name
                            unlink.target_name = incoming_rule[0].name
                            unlink.include_children = incoming_rule[1]
                        continue

                    if include_children:
                        mesh_count = len(_sko_sync_rule_target_meshes(target, True))
                        mesh_label = "mesh" if mesh_count == 1 else "meshes"
                        label = f"{target.name} ({mesh_count} {mesh_label})"
                    else:
                        label = target.name
                    if origin and origin != source_root:
                        label += f" (added by {_sko_sync_source_label(origin)})"
                    row.label(text=label, icon=(
                        'OUTLINER_OB_ARMATURE' if target.type == 'ARMATURE'
                        else 'OUTLINER_OB_MESH' if target.type == 'MESH'
                        else 'OUTLINER_OB_EMPTY'
                    ))
                    if origin == source_root:
                        remove = row.operator(
                            "shapekey_organizer.sync_target_remove_rule",
                            text="", icon='UNLINKED',
                        )
                        remove.origin_name = origin.name
                        remove.target_name = target.name
                        remove.include_children = include_children
            else:
                target_box.label(text="Add external meshes or hierarchies to sync with.")
            target_box.operator(
                "shapekey_organizer.sync_target_add", text="Add Sync Target", icon='ADD'
            )

        # Groups
        grp = layout.box()
        hdr = grp.row(align=True)
        icon = 'TRIA_DOWN' if props.show_groups else 'TRIA_RIGHT'
        hdr.prop(props, 'show_groups', text="", icon=icon, emboss=False)
        hdr.label(text="Groups")
        if props.show_groups:
            r = grp.row(align=True)
            r.prop(props, 'group_search', text="Group")
            r.operator("shapekey_organizer.group_add", text="Add", icon='ADD')

            rr = grp.row(align=True)
            rr.template_list("SKO_UL_groups", "", context.scene, "sko_groups", context.scene, "sko_groups_index", rows=5)
            col = rr.column(align=True)
            col.operator("shapekey_organizer.group_move", text="Up", icon="TRIA_UP").direction = 'UP'
            col.operator("shapekey_organizer.group_move", text="Down", icon="TRIA_DOWN").direction = 'DOWN'
            col.separator()
            col.operator("shapekey_organizer.group_remove", text="Remove", icon='REMOVE')

            r2 = grp.row(align=True)
            r2.operator("shapekey_organizer.group_select_keys", text="Select Keys", icon='RESTRICT_SELECT_OFF')
            r2.operator("shapekey_organizer.group_filter_apply", text="Filter", icon='FILTER')
            r2.operator("shapekey_organizer.group_filter_clear", text="Clear Filter", icon='X')
            grp.label(text=f"Active filter: '{props.filter_group or 'None'}'")

        # Rename
        rn = layout.box()
        hdr = rn.row(align=True)
        icon = 'TRIA_DOWN' if props.show_rename else 'TRIA_RIGHT'
        hdr.prop(props, 'show_rename', text="", icon=icon, emboss=False)
        hdr.label(text="Rename")
        if props.show_rename:
            row = rn.row(align=True)
            row.prop(props, 'prefix')
            row.separator()
            row.prop(props, 'suffix')
            rn.operator("shapekey_organizer.add_prefix_suffix")

            rn.separator()

            row = rn.row(align=True)
            row.prop(props, 'find')
            row.separator()
            row.prop(props, 'replace')
            rn.operator("shapekey_organizer.find_replace")
            row = rn.row(align=True)
            row.prop(props, 'find_case_sensitive', text='Case-Sensitive')

            rn.separator()

            row = rn.row(align=True)
            row.prop(props, 'auto_number_start')
            row.prop(props, 'auto_number_pad')
            rn.operator("shapekey_organizer.auto_number")

        # Transfer
        tf = layout.box()
        hdr = tf.row(align=True)

        icon = 'TRIA_DOWN' if props.show_transfer else 'TRIA_RIGHT'
        hdr.prop(props, 'show_transfer', text="", icon=icon, emboss=False)
        hdr.label(text="Transfer Shapekeys (EXPERIMENTAL)")
        if props.show_transfer:
            box = tf.box()
            box.label(text="Warning", icon='ERROR')

            col = box.column()
            col.scale_y = 0.9
            col.label(text="Transfer shapekeys BEFORE modifying the mesh.")
            col.label(text="Transferring onto already-fitted assets may cause distorted deformations.")
            col.label(text="Ensure both meshes are in the same rest pose.")

            row = tf.row()
            row.prop(props, "transfer_target", text="Target")
            row = tf.row()
            row.prop(props, "transfer_mode", text="Mode")

            if props.transfer_mode not in {'MATCH_TOPOLOGY', 'NAMES_ONLY'}:
                row = tf.row()
                row.prop(props, "transfer_distance_ratio", text="Max Dist (ratio)")

            if props.transfer_mode != 'NAMES_ONLY':
                row = tf.row(align=True)
                row.prop(props, "transfer_create_missing")
                row.prop(props, "transfer_overwrite_existing")

                row = tf.row()
                row.prop(props, "transfer_copy_settings")

            src = active_obj_mesh(context)
            src_name = src.name if src else "<none>"
            dst_name = props.transfer_target.name if props.transfer_target else "<none>"

            box = tf.box()
            box.label(text=f"Source: {src_name}")
            box.label(text=f"Target: {dst_name}")

            if src:
                selected_keys = [k for k in filtered_keys(context, src) if get_sel(k, src)]
                box.label(text=f"Selected keys: {len(selected_keys)}")

            row = tf.row()
            row.operator(
                "shapekey_organizer.transfer_selected",
                text=("Create Names Only" if props.transfer_mode == 'NAMES_ONLY'
                      else "Transfer Selected Shape Keys"),
                icon='CON_TRANSLIKE',
            )

        # Batch edits
        bt = layout.box()
        hdr = bt.row(align=True)
        icon = 'TRIA_DOWN' if props.show_batch else 'TRIA_RIGHT'
        hdr.prop(props, 'show_batch', text="", icon=icon, emboss=False)
        hdr.label(text="Batch Edits")
        if props.show_batch:
            row = bt.row(align=True)
            row.prop(props, 'slider_min')
            row.prop(props, 'slider_max')
            bt.operator("shapekey_organizer.set_slider_range")
            row = bt.row(align=True)
            row.operator("shapekey_organizer.toggle_mute", text="Mute").state = 'ON'
            row.operator("shapekey_organizer.toggle_mute", text="Unmute").state = 'OFF'
            row.operator("shapekey_organizer.toggle_mute", text="Toggle").state = 'TOGGLE'
            bt.operator("shapekey_organizer.reset_values")
            row = bt.row(align=True)
            row.operator("shapekey_organizer.select_empty", text="Select Empty Keys")
            row.operator("shapekey_organizer.select_none_all", text="Unselect All Keys", icon='CHECKBOX_DEHLT')

        layout.prop(props, 'affect_only_selected')

# =====================================================
# Registration
# =====================================================

classes = (
    SKO_Item,
    SKO_SelectionItem,
    SKO_GroupItem,
    SKO_SyncMatchItem,
    SKO_SyncTargetItem,
    SKO_SyncExclusionItem,
    SKO_ModifierApplyItem,
    SKO_Props,
    SKO_AddonPreferences,
    SKO_UL_ShapeKeys,
    SKO_UL_MissingSyncKeys,
    SKO_UL_Groups,
    SKO_UL_SyncMatches,
    SKO_UL_SyncTargets,
    SKO_OT_ApplyModifiersWithShapeKeys,
    SKO_OT_TransferSelectedShapeKeys,
    SKO_OT_ShapeKeySyncContinuous,
    SKO_OT_AddMissingSyncKey,
    SKO_OT_SyncMatchAdd,
    SKO_OT_SyncMatchRemove,
    SKO_OT_SyncExclusionAdd,
    SKO_OT_SyncExclusionRemove,
    SKO_OT_SyncDriverExclusionRemove,
    SKO_OT_SyncTargetAdd,
    SKO_OT_SyncTargetRemove,
    SKO_OT_SyncTargetRemoveRule,
    SKO_OT_SelectEmptyShapeKeys,
    SKO_OT_ToggleUseEditMode,
    SKO_OT_ToggleShowOnly,
    SKO_OT_KeyActivateOrRename,
    SKO_OT_ShapeKeyAdd,
    SKO_OT_ShapeKeyDelete,
    SKO_OT_CheckUpdates,
    SKO_OT_InstallUpdate,
    SKO_OT_ToggleSelect,
    SKO_OT_SelectAll,
    SKO_OT_SelectNone,
    SKO_OT_SelectNoneAll,
    SKO_OT_SelectInvert,
    SKO_OT_AssignGroup,
    SKO_OT_ClearGroup,
    SKO_OT_PrefixSuffix,
    SKO_OT_FindReplace,
    SKO_OT_AutoNumber,
    SKO_OT_Sort,
    SKO_OT_MoveSelected,
    SKO_OT_ToggleMute,
    SKO_OT_SetSliderRange,
    SKO_OT_ResetValues,
    SKO_OT_SyncState,
    SKO_OT_GroupAdd,
    SKO_OT_GroupRemove,
    SKO_OT_GroupMove,
    SKO_OT_GroupSelectKeys,
    SKO_OT_GroupFilterApply,
    SKO_OT_GroupFilterClear,
    SKO_PT_Main,
)


def register():
    bpy.types.WindowManager.sko_update_download_progress = FloatProperty(
        min=0.0, max=1.0, subtype='FACTOR', options={'SKIP_SAVE'},
    )
    for c in classes:
        bpy.utils.register_class(c)
    bpy.types.Scene.shapekey_organizer = bpy.props.PointerProperty(type=SKO_Props)
    bpy.types.Scene.sko_items = CollectionProperty(type=SKO_Item)
    bpy.types.Scene.sko_groups = CollectionProperty(type=SKO_GroupItem)
    bpy.types.Scene.sko_groups_index = IntProperty(default=-1)
    bpy.types.Object.sko_sync_matches = CollectionProperty(type=SKO_SyncMatchItem)
    bpy.types.Object.sko_sync_match_index = IntProperty(default=-1, options={'HIDDEN'})
    bpy.types.Object.sko_sync_targets = CollectionProperty(type=SKO_SyncTargetItem)
    bpy.types.Object.sko_sync_target_index = IntProperty(default=-1, options={'HIDDEN'})
    bpy.types.Object.sko_sync_exclusions = CollectionProperty(type=SKO_SyncExclusionItem)
    bpy.types.Object.sko_selected_keys = CollectionProperty(type=SKO_SelectionItem)
    bpy.types.Object.sko_active_shape_key_index = IntProperty(
        name="Active Shape Key Index",
        get=_sko_get_active_shape_key_index,
        set=_sko_set_active_shape_key_index,
        options={'HIDDEN'},
    )
    if not bpy.app.timers.is_registered(_sko_migrate_object_selections):
        bpy.app.timers.register(_sko_migrate_object_selections, first_interval=0.1)

    if _sko_auto_check not in bpy.app.handlers.load_post:
        bpy.app.handlers.load_post.append(_sko_auto_check)
    if _sko_sync_before_file_load not in bpy.app.handlers.load_pre:
        bpy.app.handlers.load_pre.append(_sko_sync_before_file_load)


def unregister():
    global _UPDATE_TIMER, _UPDATE_RELEASE, _UPDATE_STATUS
    if _UPDATE_TIMER is not None:
        if bpy.app.timers.is_registered(_UPDATE_TIMER):
            bpy.app.timers.unregister(_UPDATE_TIMER)
        _UPDATE_TIMER = None
        _UPDATE_STATUS = ""
    _UPDATE_RELEASE = None
    del bpy.types.WindowManager.sko_update_download_progress
    if _sko_sync_before_file_load in bpy.app.handlers.load_pre:
        bpy.app.handlers.load_pre.remove(_sko_sync_before_file_load)
    try:
        if bpy.app.timers.is_registered(_sko_migrate_object_selections):
            bpy.app.timers.unregister(_sko_migrate_object_selections)
    except Exception:
        pass

    try:
        _sko_sync_stop()
    except Exception as exc:
        print(f"BSA: Could not fully stop continuous sync during unregister: {exc}")

    try:
        if _sko_auto_check in bpy.app.handlers.load_post:
            bpy.app.handlers.load_post.remove(_sko_auto_check)
    except Exception:
        pass

    if hasattr(bpy.types.Object, 'sko_active_shape_key_index'):
        del bpy.types.Object.sko_active_shape_key_index
    if hasattr(bpy.types.Object, 'sko_sync_matches'):
        del bpy.types.Object.sko_sync_matches
    if hasattr(bpy.types.Object, 'sko_sync_match_index'):
        del bpy.types.Object.sko_sync_match_index
    if hasattr(bpy.types.Object, 'sko_sync_targets'):
        del bpy.types.Object.sko_sync_targets
    if hasattr(bpy.types.Object, 'sko_sync_target_index'):
        del bpy.types.Object.sko_sync_target_index
    if hasattr(bpy.types.Object, 'sko_sync_exclusions'):
        del bpy.types.Object.sko_sync_exclusions
    if hasattr(bpy.types.Object, 'sko_selected_keys'):
        del bpy.types.Object.sko_selected_keys

    for c in reversed(classes):
        bpy.utils.unregister_class(c)
    del bpy.types.Scene.shapekey_organizer
    if hasattr(bpy.types.Scene, 'sko_items'):
        del bpy.types.Scene.sko_items
    if hasattr(bpy.types.Scene, 'sko_groups'):
        del bpy.types.Scene.sko_groups
    if hasattr(bpy.types.Scene, 'sko_groups_index'):
        del bpy.types.Scene.sko_groups_index


if __name__ == "__main__":
    register()
