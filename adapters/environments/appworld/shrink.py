"""Construct the selected AppWorld initial database fragments."""

from __future__ import annotations
import appworld_projected as ap


def shrink_todoist(w, me_id, keep_projects=2, keep_tasks=3, keep_sections=1):
    T = w.models.todoist
    a = w.apis.todoist
    tok = a.access_token_from(T.User.by_id(me_id))
    witness = []
    P0 = ap.td_base_projects(w.models, me_id)
    projects = [p for p in T.Project.all() if p.id in P0 or p.user_id == me_id]
    by_proj = {}
    for l in T.ProjectCollaboratorLink.all():
        by_proj.setdefault(l.project_id, set()).add(l.user_id)
    triple = None
    for p in projects:
        if p.is_inbox or len(by_proj.get(p.id, ())) <= 1:
            continue
        for t in T.Task.find_all(project_id=p.id):
            if (
                t.assignee_id is not None
                and t.assignee_id != p.user_id
                and (t.assignee_id in by_proj.get(p.id, ()))
            ):
                triple = (p.id, t.id, t.assignee_id)
                break
        if triple:
            break
    if triple is None:
        raise RuntimeError(
            "no TD-1 witness triple in this deployment; shrink refuses to run"
        )
    p_star, t_star, u_star = triple
    keep_ids = {p_star}
    for p in projects:
        if p.is_inbox:
            keep_ids.add(p.id)
    for p in projects:
        if len(keep_ids) >= keep_projects + 1:
            break
        keep_ids.add(p.id)
    for p in projects:
        if p.id not in keep_ids and (not p.is_inbox):
            a.delete_project(access_token=tok, project_id=p.id)
            witness.append("delete_project(%d)" % p.id)
    for pid in list(keep_ids):
        for s_ in T.Section.find_all(project_id=pid)[keep_sections:]:
            if any((t.id == t_star for t in T.Task.find_all(section_id=s_.id))):
                continue
            a.delete_section(access_token=tok, section_id=s_.id)
            witness.append("delete_section(%d)" % s_.id)
    for pid in list(keep_ids):
        tasks = [t for t in T.Task.find_all(project_id=pid) if t.id != t_star]
        assigned = [t for t in tasks if t.assignee_id is not None]
        rest = [t for t in tasks if t.assignee_id is None]
        budget = max(0, keep_tasks - 1 - len(assigned))
        for t in rest[budget:]:
            a.delete_task(access_token=tok, task_id=t.id)
            witness.append("delete_task(%d)" % t.id)
    t_now = T.Task.by_id(t_star)
    still = (
        t_now is not None
        and t_now.assignee_id == u_star
        and (
            (p_star, u_star)
            in {(l.project_id, l.user_id) for l in T.ProjectCollaboratorLink.all()}
        )
    )
    if not still:
        raise RuntimeError("shrink destroyed the TD-1 witness triple %s" % (triple,))
    witness.append(
        "# TD-1 witness triple preserved: project=%d task=%d assignee=%d"
        % (p_star, t_star, u_star)
    )
    return witness


def shrink_simple_note(w, me_id, keep_notes=3):
    S = w.models.simple_note
    a = w.apis.simple_note
    tok = a.access_token_from(S.User.by_id(me_id))
    witness = []
    for n in S.Note.find_all(user_id=me_id)[keep_notes:]:
        a.delete_note(access_token=tok, note_id=n.id)
        witness.append("delete_note(%d)" % n.id)
    return witness
