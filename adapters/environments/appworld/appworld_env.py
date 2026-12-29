"""Apply native AppWorld actions to private database copies."""

from __future__ import annotations
import os
import shutil
import sys
from pathlib import Path
import vendorpaths as _VP

APPWORLD = _VP.require(_VP.APPWORLD, "the AppWorld checkout")
TRACK = _VP.SCRATCH / "appworld"
os.environ["APPWORLD_ROOT"] = str(APPWORLD)
if str(APPWORLD / "src") not in sys.path:
    sys.path.insert(0, str(APPWORLD / "src"))
BASE_DBS = APPWORLD / "data" / "base_dbs"


def scratch_db(name: str) -> str:
    d = TRACK / "raw" / "dbs" / name
    if d.exists():
        shutil.rmtree(d)
    d.parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(BASE_DBS, d)
    return str(d)


def load(apps, name="scratch", from_path=None):
    from appworld.collections.apis import ApiCollection
    from appworld.collections.models import ModelCollection

    path = from_path or scratch_db(name)
    apis, requester = ApiCollection.load(
        to_db_home_path=path,
        from_db_home_path=path,
        load_apps=list(apps),
        add_login_shortcut=True,
        allow_datetime_change=True,
    )
    models = ModelCollection.load(
        to_db_home_path=path, from_db_home_path=path, load_apps=list(apps)
    )
    return (apis, models, path, requester)
