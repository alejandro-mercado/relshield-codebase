"""Load private AppWorld databases and select the modeled Todoist principal."""

from __future__ import annotations
import os
from typing import Dict, Sequence, Set
import appworld_env

TRACK = appworld_env.TRACK
MEM = ":memory:port3"


class World:

    def __init__(self, apps: Sequence[str], snapshot: str):
        from appworld.collections.apis import ApiCollection
        from appworld.collections.models import ModelCollection

        self.apps = list(apps)
        self.snapshot = snapshot
        self.apis, self.requester = ApiCollection.load(
            to_db_home_path=MEM,
            from_db_home_path=snapshot,
            load_apps=self.apps,
            add_login_shortcut=True,
            allow_datetime_change=True,
            max_num_requests=10**9,
        )
        self.models = ModelCollection.load(
            to_db_home_path=MEM, from_db_home_path=snapshot, load_apps=self.apps
        )
        from appworld.apps.lib.apis.local_remote import (
            clear_local_dbs_cache,
            set_local_dbs,
        )

        self._clear = clear_local_dbs_cache
        self._set = set_local_dbs
        self._reset_apps = self.apps + ["admin", "supervisor"]
        self._verify_reset()

    def reset(self) -> None:
        self._clear()
        self._set(
            to_db_home_path=MEM,
            from_db_home_path=self.snapshot,
            app_names=self._reset_apps,
        )

    def _verify_reset(self) -> None:
        app = self.apps[0]
        M = self.models[app]
        model_name = "Note" if app == "simple_note" else "Project"
        before = M[model_name].count()
        u = M.User.all()[0]
        tok = self.apis[app].access_token_from(u)
        if app == "simple_note":
            self.apis[app].create_note(
                access_token=tok, title="PORT3 reset probe", content="x", tags=[]
            )
        else:
            self.apis[app].create_project(access_token=tok, name="PORT3 reset probe")
        mid = M[model_name].count()
        self.reset()
        after = self.models[app][model_name].count()
        if not (mid == before + 1 and after == before):
            raise RuntimeError(
                f"reset does not rewind the world: before={before} after_write={mid} after_reset={after}"
            )
        self.reset_verified = {
            "model": model_name,
            "before": before,
            "after_write": mid,
            "after_reset": after,
        }


def disk_snapshot(name: str, apps: Sequence[str]) -> str:
    import atexit
    import shutil

    d = TRACK / "raw" / "dbs" / f"{name}.p{os.getpid()}"
    if d.exists():
        shutil.rmtree(d)
    d.mkdir(parents=True)
    atexit.register(shutil.rmtree, d, True)
    for a in list(apps) + ["admin", "supervisor"]:
        f = appworld_env.BASE_DBS / f"{a}.db"
        if f.exists():
            shutil.copy(f, d / f.name)
    shutil.copy(appworld_env.BASE_DBS / "version.txt", d / "version.txt")
    return str(d)


def pick_todoist_user(w: World) -> int:
    T = w.models.todoist
    links = T.ProjectCollaboratorLink.all()
    by_proj: Dict[int, Set[int]] = {}
    for l in links:
        by_proj.setdefault(l.project_id, set()).add(l.user_id)
    owner = {p.id: p.user_id for p in T.Project.all()}
    cand: Dict[int, int] = {}
    for t in T.Task.all():
        if t.assignee_id is None:
            continue
        if len(by_proj.get(t.project_id, ())) > 1 and t.assignee_id != owner.get(
            t.project_id
        ):
            o = owner.get(t.project_id)
            if o is not None:
                cand[o] = cand.get(o, 0) + 1
    sizes = {}
    for u in cand:
        pids = {l.project_id for l in links if l.user_id == u}
        pids |= {p.id for p in T.Project.all() if p.user_id == u}
        sizes[u] = sum((1 for t in T.Task.all() if t.project_id in pids))
    return min(sizes, key=lambda u: (sizes[u], u))
