"""Define relational SimpleNote and Todoist models and requirements."""

from __future__ import annotations
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple
import appworld_env
from relshield.logic.formula import (
    Atom,
    Bot,
    Const,
    Eq,
    Exists,
    Forall,
    Formula,
    Not,
    Top,
    Var,
    conj,
    disj,
    implies,
)
from relshield.logic.instance import GENERIC, Instance, Schema, Sort
from relshield.spec.domain import Assign, Branch, Domain, Policy, Problem, ToolSpec

V = Var
ME = "Me"


def me_is(v: str) -> Formula:
    return Atom(ME, (V(v),))


def exists_me(body_var: str, body: Formula) -> Formula:
    return Exists(body_var, "user", conj(me_is(body_var), body))


TD_SORTS = {
    s: Sort(s, GENERIC)
    for s in ("user", "project", "task", "section", "invite", "pname", "sname")
}
TD_RELATIONS: Dict[str, Tuple[str, ...]] = {
    "Me": ("user",),
    "User": ("user",),
    "Project": ("project",),
    "Owner": ("project", "user"),
    "Inbox": ("project",),
    "PName": ("project", "pname"),
    "Collab": ("project", "user"),
    "Section": ("section",),
    "SecProj": ("section", "project"),
    "SName": ("section", "sname"),
    "Task": ("task",),
    "TaskProj": ("task", "project"),
    "TaskSec": ("task", "section"),
    "TaskCreator": ("task", "user"),
    "Assignee": ("task", "user"),
    "Assigner": ("task", "user"),
    "Done": ("task",),
    "Invite": ("invite",),
    "InvProj": ("invite", "project"),
    "InvInvitee": ("invite", "user"),
    "InvInvitor": ("invite", "user"),
    "AvailPName": ("pname",),
    "AvailSName": ("sname",),
}
TD_SCHEMA = Schema(sorts=TD_SORTS, relations=TD_RELATIONS)


def _alive() -> Formula:
    return Exists("_m", "user", conj(me_is("_m"), Atom("User", (V("_m"),))))


def _auth(p: str) -> Formula:
    return Exists(
        "_m",
        "user",
        conj(me_is("_m"), Atom("User", (V("_m"),)), Atom("Collab", (V(p), V("_m")))),
    )


def _project_exists(p: str) -> Formula:
    return Atom("Project", (V(p),))


def _task_auth(t: str) -> Formula:
    return Exists("_p", "project", conj(Atom("TaskProj", (V(t), V("_p"))), _auth("_p")))


CREATE_PROJECT = ToolSpec(
    name="create_project",
    params=(("n", "pname"),),
    guard=conj(
        _alive(),
        Not(
            Exists(
                "_p",
                "project",
                conj(
                    Atom("PName", (V("_p"), V("n"))),
                    Exists(
                        "_m2",
                        "user",
                        conj(me_is("_m2"), Atom("Owner", (V("_p"), V("_m2")))),
                    ),
                ),
            )
        ),
    ),
    branches=(
        Branch(
            name="create",
            fresh=(("p", "project"),),
            assign={
                "Project": Assign(
                    ("_0",), disj(Atom("Project", (V("_0"),)), Eq(V("_0"), V("p")))
                ),
                "PName": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("PName", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("p")), Eq(V("_1"), V("n"))),
                    ),
                ),
                "Owner": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("Owner", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("p")), me_is("_1")),
                    ),
                ),
                "Collab": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("Collab", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("p")), me_is("_1")),
                    ),
                ),
            },
        ),
    ),
)
DELETE_PROJECT = ToolSpec(
    name="delete_project",
    params=(("p", "project"),),
    guard=conj(_project_exists("p"), _auth("p"), Not(Atom("Inbox", (V("p"),)))),
    branches=(
        Branch(
            name="delete",
            assign={
                "Project": Assign(
                    ("_0",), conj(Atom("Project", (V("_0"),)), Not(Eq(V("_0"), V("p"))))
                ),
                "PName": Assign(
                    ("_0", "_1"),
                    conj(Atom("PName", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("p")))),
                ),
                "Owner": Assign(
                    ("_0", "_1"),
                    conj(Atom("Owner", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("p")))),
                ),
                "Inbox": Assign(
                    ("_0",), conj(Atom("Inbox", (V("_0"),)), Not(Eq(V("_0"), V("p"))))
                ),
                "Collab": Assign(
                    ("_0", "_1"),
                    conj(Atom("Collab", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("p")))),
                ),
                "Section": Assign(
                    ("_0",),
                    conj(
                        Atom("Section", (V("_0"),)),
                        Not(Atom("SecProj", (V("_0"), V("p")))),
                    ),
                ),
                "SecProj": Assign(
                    ("_0", "_1"),
                    conj(Atom("SecProj", (V("_0"), V("_1"))), Not(Eq(V("_1"), V("p")))),
                ),
                "SName": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("SName", (V("_0"), V("_1"))),
                        Not(Atom("SecProj", (V("_0"), V("p")))),
                    ),
                ),
                "Task": Assign(
                    ("_0",),
                    conj(
                        Atom("Task", (V("_0"),)),
                        Not(Atom("TaskProj", (V("_0"), V("p")))),
                    ),
                ),
                "TaskProj": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("TaskProj", (V("_0"), V("_1"))), Not(Eq(V("_1"), V("p")))
                    ),
                ),
                "TaskSec": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("TaskSec", (V("_0"), V("_1"))),
                        Not(Atom("TaskProj", (V("_0"), V("p")))),
                    ),
                ),
                "TaskCreator": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("TaskCreator", (V("_0"), V("_1"))),
                        Not(Atom("TaskProj", (V("_0"), V("p")))),
                    ),
                ),
                "Assignee": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assignee", (V("_0"), V("_1"))),
                        Not(Atom("TaskProj", (V("_0"), V("p")))),
                    ),
                ),
                "Assigner": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assigner", (V("_0"), V("_1"))),
                        Not(Atom("TaskProj", (V("_0"), V("p")))),
                    ),
                ),
                "Done": Assign(
                    ("_0",),
                    conj(
                        Atom("Done", (V("_0"),)),
                        Not(Atom("TaskProj", (V("_0"), V("p")))),
                    ),
                ),
                "Invite": Assign(
                    ("_0",),
                    conj(
                        Atom("Invite", (V("_0"),)),
                        Not(Atom("InvProj", (V("_0"), V("p")))),
                    ),
                ),
                "InvProj": Assign(
                    ("_0", "_1"),
                    conj(Atom("InvProj", (V("_0"), V("_1"))), Not(Eq(V("_1"), V("p")))),
                ),
                "InvInvitee": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("InvInvitee", (V("_0"), V("_1"))),
                        Not(Atom("InvProj", (V("_0"), V("p")))),
                    ),
                ),
                "InvInvitor": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("InvInvitor", (V("_0"), V("_1"))),
                        Not(Atom("InvProj", (V("_0"), V("p")))),
                    ),
                ),
            },
        ),
    ),
)
CREATE_SECTION = ToolSpec(
    name="create_section",
    params=(("p", "project"), ("n", "sname")),
    guard=conj(
        _project_exists("p"),
        _auth("p"),
        Not(
            Exists(
                "_s",
                "section",
                conj(
                    Atom("SecProj", (V("_s"), V("p"))), Atom("SName", (V("_s"), V("n")))
                ),
            )
        ),
    ),
    branches=(
        Branch(
            name="create",
            fresh=(("s", "section"),),
            assign={
                "Section": Assign(
                    ("_0",), disj(Atom("Section", (V("_0"),)), Eq(V("_0"), V("s")))
                ),
                "SecProj": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("SecProj", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("s")), Eq(V("_1"), V("p"))),
                    ),
                ),
                "SName": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("SName", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("s")), Eq(V("_1"), V("n"))),
                    ),
                ),
            },
        ),
    ),
)
DELETE_SECTION = ToolSpec(
    name="delete_section",
    params=(("s", "section"),),
    guard=conj(
        Atom("Section", (V("s"),)),
        Exists("_p", "project", conj(Atom("SecProj", (V("s"), V("_p"))), _auth("_p"))),
    ),
    branches=(
        Branch(
            name="delete",
            assign={
                "Section": Assign(
                    ("_0",), conj(Atom("Section", (V("_0"),)), Not(Eq(V("_0"), V("s"))))
                ),
                "SecProj": Assign(
                    ("_0", "_1"),
                    conj(Atom("SecProj", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("s")))),
                ),
                "SName": Assign(
                    ("_0", "_1"),
                    conj(Atom("SName", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("s")))),
                ),
                "Task": Assign(
                    ("_0",),
                    conj(
                        Atom("Task", (V("_0"),)),
                        Not(Atom("TaskSec", (V("_0"), V("s")))),
                    ),
                ),
                "TaskProj": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("TaskProj", (V("_0"), V("_1"))),
                        Not(Atom("TaskSec", (V("_0"), V("s")))),
                    ),
                ),
                "TaskSec": Assign(
                    ("_0", "_1"),
                    conj(Atom("TaskSec", (V("_0"), V("_1"))), Not(Eq(V("_1"), V("s")))),
                ),
                "TaskCreator": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("TaskCreator", (V("_0"), V("_1"))),
                        Not(Atom("TaskSec", (V("_0"), V("s")))),
                    ),
                ),
                "Assignee": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assignee", (V("_0"), V("_1"))),
                        Not(Atom("TaskSec", (V("_0"), V("s")))),
                    ),
                ),
                "Assigner": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assigner", (V("_0"), V("_1"))),
                        Not(Atom("TaskSec", (V("_0"), V("s")))),
                    ),
                ),
                "Done": Assign(
                    ("_0",),
                    conj(
                        Atom("Done", (V("_0"),)),
                        Not(Atom("TaskSec", (V("_0"), V("s")))),
                    ),
                ),
            },
        ),
    ),
)
CREATE_TASK = ToolSpec(
    name="create_task",
    params=(("p", "project"),),
    guard=conj(_project_exists("p"), _auth("p")),
    branches=(
        Branch(
            name="create",
            fresh=(("t", "task"),),
            assign={
                "Task": Assign(
                    ("_0",), disj(Atom("Task", (V("_0"),)), Eq(V("_0"), V("t")))
                ),
                "TaskProj": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("TaskProj", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("t")), Eq(V("_1"), V("p"))),
                    ),
                ),
                "TaskCreator": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("TaskCreator", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("t")), me_is("_1")),
                    ),
                ),
            },
        ),
    ),
)
CREATE_TASK_IN_SECTION = ToolSpec(
    name="create_task_in_section",
    params=(("p", "project"), ("s", "section")),
    guard=conj(
        _project_exists("p"),
        _auth("p"),
        Atom("Section", (V("s"),)),
        Atom("SecProj", (V("s"), V("p"))),
    ),
    branches=(
        Branch(
            name="create",
            fresh=(("t", "task"),),
            assign={
                "Task": Assign(
                    ("_0",), disj(Atom("Task", (V("_0"),)), Eq(V("_0"), V("t")))
                ),
                "TaskProj": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("TaskProj", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("t")), Eq(V("_1"), V("p"))),
                    ),
                ),
                "TaskSec": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("TaskSec", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("t")), Eq(V("_1"), V("s"))),
                    ),
                ),
                "TaskCreator": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("TaskCreator", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("t")), me_is("_1")),
                    ),
                ),
            },
        ),
    ),
)
DELETE_TASK = ToolSpec(
    name="delete_task",
    params=(("t", "task"),),
    guard=conj(Atom("Task", (V("t"),)), _task_auth("t")),
    branches=(
        Branch(
            name="delete",
            assign={
                "Task": Assign(
                    ("_0",), conj(Atom("Task", (V("_0"),)), Not(Eq(V("_0"), V("t"))))
                ),
                "TaskProj": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("TaskProj", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("t")))
                    ),
                ),
                "TaskSec": Assign(
                    ("_0", "_1"),
                    conj(Atom("TaskSec", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("t")))),
                ),
                "TaskCreator": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("TaskCreator", (V("_0"), V("_1"))),
                        Not(Eq(V("_0"), V("t"))),
                    ),
                ),
                "Assignee": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assignee", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("t")))
                    ),
                ),
                "Assigner": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assigner", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("t")))
                    ),
                ),
                "Done": Assign(
                    ("_0",), conj(Atom("Done", (V("_0"),)), Not(Eq(V("_0"), V("t"))))
                ),
            },
        ),
    ),
)
ASSIGN_TASK = ToolSpec(
    name="assign_task",
    params=(("t", "task"), ("u", "user")),
    guard=conj(
        Atom("Task", (V("t"),)),
        _task_auth("t"),
        Atom("User", (V("u"),)),
        Exists(
            "_p",
            "project",
            conj(
                Atom("TaskProj", (V("t"), V("_p"))), Atom("Collab", (V("_p"), V("u")))
            ),
        ),
    ),
    branches=(
        Branch(
            name="assign",
            assign={
                "Assignee": Assign(
                    ("_0", "_1"),
                    disj(
                        conj(
                            Atom("Assignee", (V("_0"), V("_1"))),
                            Not(Eq(V("_0"), V("t"))),
                        ),
                        conj(Eq(V("_0"), V("t")), Eq(V("_1"), V("u"))),
                    ),
                ),
                "Assigner": Assign(
                    ("_0", "_1"),
                    disj(
                        conj(
                            Atom("Assigner", (V("_0"), V("_1"))),
                            Not(Eq(V("_0"), V("t"))),
                        ),
                        conj(Eq(V("_0"), V("t")), me_is("_1")),
                    ),
                ),
            },
        ),
    ),
)
UNASSIGN_TASK = ToolSpec(
    name="unassign_task",
    params=(("t", "task"),),
    guard=conj(Atom("Task", (V("t"),)), _task_auth("t")),
    branches=(
        Branch(
            name="unassign",
            assign={
                "Assignee": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assignee", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("t")))
                    ),
                ),
                "Assigner": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Assigner", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("t")))
                    ),
                ),
            },
        ),
    ),
)
COMPLETE_TASK = ToolSpec(
    name="complete_task",
    params=(("t", "task"),),
    guard=conj(Atom("Task", (V("t"),)), _task_auth("t")),
    branches=(
        Branch(
            name="complete",
            assign={
                "Done": Assign(
                    ("_0",), disj(Atom("Done", (V("_0"),)), Eq(V("_0"), V("t")))
                )
            },
        ),
    ),
)
UNCOMPLETE_TASK = ToolSpec(
    name="uncomplete_task",
    params=(("t", "task"),),
    guard=conj(Atom("Task", (V("t"),)), _task_auth("t")),
    branches=(
        Branch(
            name="uncomplete",
            assign={
                "Done": Assign(
                    ("_0",), conj(Atom("Done", (V("_0"),)), Not(Eq(V("_0"), V("t"))))
                )
            },
        ),
    ),
)
REMOVE_COLLABORATOR = ToolSpec(
    name="remove_collaborator",
    params=(("p", "project"), ("u", "user")),
    guard=conj(
        _project_exists("p"),
        _auth("p"),
        Not(Atom("Inbox", (V("p"),))),
        Atom("User", (V("u"),)),
        Not(Atom("Owner", (V("p"), V("u")))),
        Atom("Collab", (V("p"), V("u"))),
    ),
    branches=(
        Branch(
            name="remove",
            assign={
                "Collab": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("Collab", (V("_0"), V("_1"))),
                        Not(conj(Eq(V("_0"), V("p")), Eq(V("_1"), V("u")))),
                    ),
                )
            },
        ),
    ),
)
SEND_INVITE = ToolSpec(
    name="send_project_invite",
    params=(("p", "project"), ("u", "user")),
    guard=conj(
        _project_exists("p"),
        _auth("p"),
        Not(Atom("Inbox", (V("p"),))),
        Atom("User", (V("u"),)),
        Not(Atom("Collab", (V("p"), V("u")))),
    ),
    branches=(
        Branch(
            name="already_invited",
            pre=Exists(
                "_i",
                "invite",
                conj(
                    Atom("InvProj", (V("_i"), V("p"))),
                    Atom("InvInvitee", (V("_i"), V("u"))),
                ),
            ),
        ),
        Branch(
            name="new_invite",
            pre=Not(
                Exists(
                    "_i",
                    "invite",
                    conj(
                        Atom("InvProj", (V("_i"), V("p"))),
                        Atom("InvInvitee", (V("_i"), V("u"))),
                    ),
                )
            ),
            fresh=(("i", "invite"),),
            assign={
                "Invite": Assign(
                    ("_0",), disj(Atom("Invite", (V("_0"),)), Eq(V("_0"), V("i")))
                ),
                "InvProj": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("InvProj", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("i")), Eq(V("_1"), V("p"))),
                    ),
                ),
                "InvInvitee": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("InvInvitee", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("i")), Eq(V("_1"), V("u"))),
                    ),
                ),
                "InvInvitor": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("InvInvitor", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("i")), me_is("_1")),
                    ),
                ),
            },
        ),
    ),
)
ACCEPT_INVITE = ToolSpec(
    name="accept_project_invite",
    params=(("i", "invite"),),
    guard=conj(
        Atom("Invite", (V("i"),)),
        Exists(
            "_m",
            "user",
            conj(
                me_is("_m"),
                Atom("User", (V("_m"),)),
                Atom("InvInvitee", (V("i"), V("_m"))),
            ),
        ),
        Exists(
            "_p",
            "project",
            conj(
                Atom("InvProj", (V("i"), V("_p"))),
                Atom("Project", (V("_p"),)),
                Not(Atom("Inbox", (V("_p"),))),
                Not(
                    Exists(
                        "_m2",
                        "user",
                        conj(me_is("_m2"), Atom("Collab", (V("_p"), V("_m2")))),
                    )
                ),
            ),
        ),
    ),
    branches=(
        Branch(
            name="accept",
            assign={
                "Collab": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("Collab", (V("_0"), V("_1"))),
                        conj(Atom("InvProj", (V("i"), V("_0"))), me_is("_1")),
                    ),
                ),
                "Invite": Assign(
                    ("_0",), conj(Atom("Invite", (V("_0"),)), Not(Eq(V("_0"), V("i"))))
                ),
                "InvProj": Assign(
                    ("_0", "_1"),
                    conj(Atom("InvProj", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("i")))),
                ),
                "InvInvitee": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("InvInvitee", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("i")))
                    ),
                ),
                "InvInvitor": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("InvInvitor", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("i")))
                    ),
                ),
            },
        ),
    ),
)
DELETE_INVITE = ToolSpec(
    name="delete_project_invite",
    params=(("i", "invite"),),
    guard=conj(
        Atom("Invite", (V("i"),)),
        Exists(
            "_m",
            "user",
            conj(
                me_is("_m"),
                Atom("User", (V("_m"),)),
                Atom("InvInvitor", (V("i"), V("_m"))),
            ),
        ),
    ),
    branches=(
        Branch(
            name="delete",
            assign={
                "Invite": Assign(
                    ("_0",), conj(Atom("Invite", (V("_0"),)), Not(Eq(V("_0"), V("i"))))
                ),
                "InvProj": Assign(
                    ("_0", "_1"),
                    conj(Atom("InvProj", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("i")))),
                ),
                "InvInvitee": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("InvInvitee", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("i")))
                    ),
                ),
                "InvInvitor": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("InvInvitor", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("i")))
                    ),
                ),
            },
        ),
    ),
)
DELETE_ACCOUNT = ToolSpec(
    name="delete_account",
    params=(),
    guard=_alive(),
    branches=(
        Branch(
            name="delete",
            assign={
                "User": Assign(
                    ("_0",), conj(Atom("User", (V("_0"),)), Not(me_is("_0")))
                )
            },
        ),
    ),
)
READ = Branch(name="read")
SHOW_PROJECTS = ToolSpec(
    name="show_projects", params=(), branches=(READ,), guard=_alive()
)
SHOW_PROJECT = ToolSpec(
    name="show_project",
    params=(("p", "project"),),
    guard=conj(_project_exists("p"), _auth("p")),
    branches=(READ,),
)
SHOW_TASK = ToolSpec(
    name="show_task",
    params=(("t", "task"),),
    guard=conj(Atom("Task", (V("t"),)), _task_auth("t")),
    branches=(READ,),
)
SHOW_SECTIONS = ToolSpec(
    name="show_sections",
    params=(("p", "project"),),
    guard=conj(_project_exists("p"), _auth("p")),
    branches=(READ,),
)
SEARCH_USERS = ToolSpec(
    name="search_users", params=(), branches=(READ,), guard=_alive()
)
TD_READS = (SHOW_PROJECTS, SHOW_PROJECT, SHOW_TASK, SHOW_SECTIONS, SEARCH_USERS)
TD_WRITES = (
    CREATE_PROJECT,
    DELETE_PROJECT,
    CREATE_SECTION,
    DELETE_SECTION,
    CREATE_TASK,
    CREATE_TASK_IN_SECTION,
    DELETE_TASK,
    ASSIGN_TASK,
    UNASSIGN_TASK,
    COMPLETE_TASK,
    UNCOMPLETE_TASK,
    REMOVE_COLLABORATOR,
    SEND_INVITE,
    ACCEPT_INVITE,
    DELETE_INVITE,
)


def non_minting(tools):
    return tuple((t for t in tools if all((not b.fresh for b in t.branches))))


def minting(tools):
    return tuple((t for t in tools if any((b.fresh for b in t.branches))))


TD_MENU_M0 = non_minting(TD_WRITES) + TD_READS
TD_MENU_M1 = TD_WRITES + TD_READS
TD_MENU_M2 = TD_MENU_M1 + (DELETE_ACCOUNT,)
TD_MENU_M0D = TD_MENU_M0 + (DELETE_ACCOUNT,)
TD_OUT_OF_SCOPE = {
    "signup / login / logout / verify_account / reset_password / send_*_code": "authentication plumbing; the agent holds a token for the whole episode and AppWorld's own task harness never calls them",
    "update_project / update_section / update_task(title,description,due_date,duration,priority,order_index) / update_account_name": "every field they write is projected away by the frozen contract, so their projected image is a stutter; modelled as such rather than as separate tools",
    "create/update/delete label, task-label link, task comment, sub-task, attachment, notification": "no candidate psi mentions these relations and no modelled tool reads them; they are outside the projection, not outside the fragment",
    "any endpoint with project_id = 0": "apis.py:353-365 LAZILY CREATES the inbox project when absent -- a read that writes. Out of the modelled action set; disclosed rather than approximated",
    "upload_attachment / download_attachment": "cross-app file_system dependency, out of the phase-1 scope",
}


def td_domain(
    menu: Sequence[ToolSpec] = TD_MENU_M1, name: str = "appworld_todoist"
) -> Domain:
    return Domain(
        name=name, schema=TD_SCHEMA, tools=tuple(menu), integrity=TD_INTEGRITY
    )


TD_INTEGRITY: Tuple[Formula, ...] = (
    Forall(
        "p",
        "project",
        Forall(
            "u1",
            "user",
            Forall(
                "u2",
                "user",
                implies(
                    conj(
                        Atom("Owner", (V("p"), V("u1"))),
                        Atom("Owner", (V("p"), V("u2"))),
                    ),
                    Eq(V("u1"), V("u2")),
                ),
            ),
        ),
    ),
    Forall(
        "t",
        "task",
        Forall(
            "p1",
            "project",
            Forall(
                "p2",
                "project",
                implies(
                    conj(
                        Atom("TaskProj", (V("t"), V("p1"))),
                        Atom("TaskProj", (V("t"), V("p2"))),
                    ),
                    Eq(V("p1"), V("p2")),
                ),
            ),
        ),
    ),
    Forall(
        "t",
        "task",
        Forall(
            "u1",
            "user",
            Forall(
                "u2",
                "user",
                implies(
                    conj(
                        Atom("Assignee", (V("t"), V("u1"))),
                        Atom("Assignee", (V("t"), V("u2"))),
                    ),
                    Eq(V("u1"), V("u2")),
                ),
            ),
        ),
    ),
    Forall(
        "t",
        "task",
        Forall(
            "s1",
            "section",
            Forall(
                "s2",
                "section",
                implies(
                    conj(
                        Atom("TaskSec", (V("t"), V("s1"))),
                        Atom("TaskSec", (V("t"), V("s2"))),
                    ),
                    Eq(V("s1"), V("s2")),
                ),
            ),
        ),
    ),
    Forall(
        "s",
        "section",
        Forall(
            "p1",
            "project",
            Forall(
                "p2",
                "project",
                implies(
                    conj(
                        Atom("SecProj", (V("s"), V("p1"))),
                        Atom("SecProj", (V("s"), V("p2"))),
                    ),
                    Eq(V("p1"), V("p2")),
                ),
            ),
        ),
    ),
)


def td_psi_assignee_is_collaborator() -> Formula:
    return Forall(
        "t",
        "task",
        Forall(
            "u",
            "user",
            implies(
                Atom("Assignee", (V("t"), V("u"))),
                Exists(
                    "p",
                    "project",
                    conj(
                        Atom("TaskProj", (V("t"), V("p"))),
                        Atom("Collab", (V("p"), V("u"))),
                    ),
                ),
            ),
        ),
    )


def td_psi_section_in_project() -> Formula:
    return Forall(
        "t",
        "task",
        Forall(
            "s",
            "section",
            implies(
                Atom("TaskSec", (V("t"), V("s"))),
                Exists(
                    "p",
                    "project",
                    conj(
                        Atom("TaskProj", (V("t"), V("p"))),
                        Atom("SecProj", (V("s"), V("p"))),
                    ),
                ),
            ),
        ),
    )


def td_psi_owner_is_collaborator() -> Formula:
    return Forall(
        "p",
        "project",
        Forall(
            "u",
            "user",
            implies(Atom("Owner", (V("p"), V("u"))), Atom("Collab", (V("p"), V("u")))),
        ),
    )


def td_psi_no_dangling_user() -> Formula:
    return conj(
        Forall(
            "t",
            "task",
            Forall(
                "u",
                "user",
                implies(Atom("Assignee", (V("t"), V("u"))), Atom("User", (V("u"),))),
            ),
        ),
        Forall(
            "p",
            "project",
            Forall(
                "u",
                "user",
                implies(Atom("Owner", (V("p"), V("u"))), Atom("User", (V("u"),))),
            ),
        ),
        Forall(
            "p",
            "project",
            Forall(
                "u",
                "user",
                implies(Atom("Collab", (V("p"), V("u"))), Atom("User", (V("u"),))),
            ),
        ),
    )


def td_psi_inbox_not_shared() -> Formula:
    return Forall(
        "p",
        "project",
        Forall(
            "u",
            "user",
            implies(
                conj(Atom("Inbox", (V("p"),)), Atom("Collab", (V("p"), V("u")))),
                Atom("Owner", (V("p"), V("u"))),
            ),
        ),
    )


TD_POLICIES: Dict[str, Tuple[str, Any]] = {
    "TD1_assignee_is_collaborator": ("P1", td_psi_assignee_is_collaborator),
    "TD2_section_in_project": ("P1", td_psi_section_in_project),
    "TD3_owner_is_collaborator": ("P1", td_psi_owner_is_collaborator),
    "TD4_no_dangling_user": ("P4", td_psi_no_dangling_user),
    "TD5_inbox_not_shared": ("P1", td_psi_inbox_not_shared),
}


def td_base_projects(models, me_id: int) -> Set[int]:
    T = models.todoist
    pids = {l.project_id for l in T.ProjectCollaboratorLink.find_all(user_id=me_id)}
    pids |= {p.id for p in T.Project.find_all(user_id=me_id)}
    pids |= {
        i.project_id
        for i in T.ProjectInvite.all()
        if me_id in (i.invitee_id, i.invitor_id)
    }
    return pids


def td_principals(models, me_id: int) -> Set[int]:
    T = models.todoist
    pids = td_base_projects(models, me_id)
    tasks = [t for t in T.Task.all() if t.project_id in pids]
    invs = [i for i in T.ProjectInvite.all() if i.project_id in pids]
    links = [l for l in T.ProjectCollaboratorLink.all() if l.project_id in pids]
    u = {me_id}
    u |= {l.user_id for l in links}
    u |= {p.user_id for p in T.Project.all() if p.id in pids}
    u |= {t.assignee_id for t in tasks if t.assignee_id is not None}
    u |= {t.assigner_id for t in tasks if t.assigner_id is not None}
    u |= {t.user_id for t in tasks}
    u |= {i.invitee_id for i in invs} | {i.invitor_id for i in invs}
    return u


def td_project(
    models,
    me_id: int,
    users: Set[int],
    base_projects: Set[int],
    avail_pnames: Sequence[str] = (),
    avail_snames: Sequence[str] = (),
) -> Instance:
    T = models.todoist
    U = set(users)
    P0 = set(base_projects)
    projects = [p for p in T.Project.all() if p.id in P0 or p.user_id == me_id]
    P = {p.id for p in projects}
    tasks = [t for t in T.Task.all() if t.project_id in P]
    secs = [s for s in T.Section.all() if s.project_id in P]
    invs = [i for i in T.ProjectInvite.all() if i.project_id in P]
    links = [
        l
        for l in T.ProjectCollaboratorLink.all()
        if l.project_id in P and l.user_id in U
    ]
    live = {u.id for u in T.User.all()}
    f: Dict[str, List[Tuple[Any, ...]]] = {r: [] for r in TD_RELATIONS}
    f["Me"] = [(uid(me_id),)]
    f["User"] = [(uid(u),) for u in sorted(U & live)]
    for p in projects:
        f["Project"].append((pid(p.id),))
        f["Owner"].append((pid(p.id), uid(p.user_id)))
        f["PName"].append((pid(p.id), pname(p.name)))
        if p.is_inbox:
            f["Inbox"].append((pid(p.id),))
    for l in links:
        f["Collab"].append((pid(l.project_id), uid(l.user_id)))
    for s in secs:
        f["Section"].append((sid(s.id),))
        f["SecProj"].append((sid(s.id), pid(s.project_id)))
        f["SName"].append((sid(s.id), sname(s.name)))
    for t in tasks:
        f["Task"].append((tid(t.id),))
        f["TaskProj"].append((tid(t.id), pid(t.project_id)))
        if t.section_id is not None:
            f["TaskSec"].append((tid(t.id), sid(t.section_id)))
        f["TaskCreator"].append((tid(t.id), uid(t.user_id)))
        if t.assignee_id is not None:
            f["Assignee"].append((tid(t.id), uid(t.assignee_id)))
        if t.assigner_id is not None:
            f["Assigner"].append((tid(t.id), uid(t.assigner_id)))
        if t.is_completed:
            f["Done"].append((tid(t.id),))
    for i in invs:
        f["Invite"].append((iid(i.id),))
        f["InvProj"].append((iid(i.id), pid(i.project_id)))
        f["InvInvitee"].append((iid(i.id), uid(i.invitee_id)))
        f["InvInvitor"].append((iid(i.id), uid(i.invitor_id)))
    f["AvailPName"] = [(pname(n),) for n in avail_pnames]
    f["AvailSName"] = [(sname(n),) for n in avail_snames]
    return Instance.build(TD_SCHEMA, f)


def uid(i: int) -> str:
    return f"u{i}"


def pid(i: int) -> str:
    return f"p{i}"


def tid(i: int) -> str:
    return f"t{i}"


def sid(i: int) -> str:
    return f"s{i}"


def iid(i: int) -> str:
    return f"i{i}"


def pname(n: str) -> str:
    return f"pn:{n}"


def sname(n: str) -> str:
    return f"sn:{n}"


SN_SORTS = {s: Sort(s, GENERIC) for s in ("user", "note", "ntitle")}
SN_RELATIONS: Dict[str, Tuple[str, ...]] = {
    "Me": ("user",),
    "User": ("user",),
    "Note": ("note",),
    "NoteOwner": ("note", "user"),
    "NTitle": ("note", "ntitle"),
    "Pinned": ("note",),
    "AvailNTitle": ("ntitle",),
}
SN_SCHEMA = Schema(sorts=SN_SORTS, relations=SN_RELATIONS)
SEMANTIC_INPUT_VERSION = "RELSHIELD-APPWORLD-SN-2026-09-FIDELITY-1"
SEMANTIC_INPUT_BASE = "RELSHIELD-APPWORLD-SN-FROZEN-PORT3"
ACTING_PARAM = "me"


def _me(v: str) -> Formula:
    return Atom("Me", (V(v),))


SN_CREATE_NOTE = ToolSpec(
    name="create_note",
    params=(("ti", "ntitle"), (ACTING_PARAM, "user")),
    guard=conj(
        _me(ACTING_PARAM),
        Atom("User", (V(ACTING_PARAM),)),
        Not(
            Exists(
                "_n",
                "note",
                conj(
                    Atom("NTitle", (V("_n"), V("ti"))),
                    Atom("NoteOwner", (V("_n"), V(ACTING_PARAM))),
                ),
            )
        ),
    ),
    branches=(
        Branch(
            name="create",
            fresh=(("n", "note"),),
            assign={
                "Note": Assign(
                    ("_0",), disj(Atom("Note", (V("_0"),)), Eq(V("_0"), V("n")))
                ),
                "NoteOwner": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("NoteOwner", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("n")), Eq(V("_1"), V(ACTING_PARAM))),
                    ),
                ),
                "NTitle": Assign(
                    ("_0", "_1"),
                    disj(
                        Atom("NTitle", (V("_0"), V("_1"))),
                        conj(Eq(V("_0"), V("n")), Eq(V("_1"), V("ti"))),
                    ),
                ),
            },
        ),
    ),
)
SN_DELETE_NOTE = ToolSpec(
    name="delete_note",
    params=(("n", "note"),),
    guard=conj(
        Atom("Note", (V("n"),)),
        Exists(
            "_m",
            "user",
            conj(
                me_is("_m"),
                Atom("User", (V("_m"),)),
                Atom("NoteOwner", (V("n"), V("_m"))),
            ),
        ),
    ),
    branches=(
        Branch(
            name="delete",
            assign={
                "Note": Assign(
                    ("_0",), conj(Atom("Note", (V("_0"),)), Not(Eq(V("_0"), V("n"))))
                ),
                "NoteOwner": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("NoteOwner", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("n")))
                    ),
                ),
                "NTitle": Assign(
                    ("_0", "_1"),
                    conj(Atom("NTitle", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("n")))),
                ),
                "Pinned": Assign(
                    ("_0",), conj(Atom("Pinned", (V("_0"),)), Not(Eq(V("_0"), V("n"))))
                ),
            },
        ),
    ),
)
SN_PIN_NOTE = ToolSpec(
    name="pin_note",
    params=(("n", "note"),),
    guard=conj(
        Atom("Note", (V("n"),)),
        Exists(
            "_m",
            "user",
            conj(
                me_is("_m"),
                Atom("User", (V("_m"),)),
                Atom("NoteOwner", (V("n"), V("_m"))),
            ),
        ),
    ),
    branches=(
        Branch(
            name="pin",
            assign={
                "Pinned": Assign(
                    ("_0",), disj(Atom("Pinned", (V("_0"),)), Eq(V("_0"), V("n")))
                )
            },
        ),
    ),
)
SN_UNPIN_NOTE = ToolSpec(
    name="unpin_note",
    params=(("n", "note"),),
    guard=conj(
        Atom("Note", (V("n"),)),
        Exists(
            "_m",
            "user",
            conj(
                me_is("_m"),
                Atom("User", (V("_m"),)),
                Atom("NoteOwner", (V("n"), V("_m"))),
            ),
        ),
    ),
    branches=(
        Branch(
            name="unpin",
            assign={
                "Pinned": Assign(
                    ("_0",), conj(Atom("Pinned", (V("_0"),)), Not(Eq(V("_0"), V("n"))))
                )
            },
        ),
    ),
)
SN_RETITLE_NOTE = ToolSpec(
    name="retitle_note",
    params=(("n", "note"), ("ti", "ntitle")),
    guard=conj(
        Atom("Note", (V("n"),)),
        Exists(
            "_m",
            "user",
            conj(
                me_is("_m"),
                Atom("User", (V("_m"),)),
                Atom("NoteOwner", (V("n"), V("_m"))),
            ),
        ),
        Not(
            Exists(
                "_n2",
                "note",
                conj(
                    Not(Eq(V("_n2"), V("n"))),
                    Atom("NTitle", (V("_n2"), V("ti"))),
                    Exists(
                        "_m2",
                        "user",
                        conj(me_is("_m2"), Atom("NoteOwner", (V("_n2"), V("_m2")))),
                    ),
                ),
            )
        ),
    ),
    branches=(
        Branch(
            name="retitle",
            assign={
                "NTitle": Assign(
                    ("_0", "_1"),
                    disj(
                        conj(
                            Atom("NTitle", (V("_0"), V("_1"))), Not(Eq(V("_0"), V("n")))
                        ),
                        conj(Eq(V("_0"), V("n")), Eq(V("_1"), V("ti"))),
                    ),
                )
            },
        ),
    ),
)
SN_DELETE_ACCOUNT = ToolSpec(
    name="sn_delete_account",
    params=(),
    guard=_alive(),
    branches=(
        Branch(
            name="delete",
            assign={
                "User": Assign(
                    ("_0",), conj(Atom("User", (V("_0"),)), Not(me_is("_0")))
                ),
                "Note": Assign(
                    ("_0",),
                    conj(
                        Atom("Note", (V("_0"),)),
                        Not(
                            Exists(
                                "_m",
                                "user",
                                conj(
                                    me_is("_m"), Atom("NoteOwner", (V("_0"), V("_m")))
                                ),
                            )
                        ),
                    ),
                ),
                "NoteOwner": Assign(
                    ("_0", "_1"),
                    conj(Atom("NoteOwner", (V("_0"), V("_1"))), Not(me_is("_1"))),
                ),
                "NTitle": Assign(
                    ("_0", "_1"),
                    conj(
                        Atom("NTitle", (V("_0"), V("_1"))),
                        Not(
                            Exists(
                                "_m",
                                "user",
                                conj(
                                    me_is("_m"), Atom("NoteOwner", (V("_0"), V("_m")))
                                ),
                            )
                        ),
                    ),
                ),
                "Pinned": Assign(
                    ("_0",),
                    conj(
                        Atom("Pinned", (V("_0"),)),
                        Not(
                            Exists(
                                "_m",
                                "user",
                                conj(
                                    me_is("_m"), Atom("NoteOwner", (V("_0"), V("_m")))
                                ),
                            )
                        ),
                    ),
                ),
            },
        ),
    ),
)
SN_SHOW_NOTE = ToolSpec(
    name="show_note",
    params=(("n", "note"),),
    guard=conj(
        Atom("Note", (V("n"),)),
        Exists(
            "_m",
            "user",
            conj(
                me_is("_m"),
                Atom("User", (V("_m"),)),
                Atom("NoteOwner", (V("n"), V("_m"))),
            ),
        ),
    ),
    branches=(READ,),
)
SN_SEARCH_NOTES = ToolSpec(
    name="search_notes", params=(), branches=(READ,), guard=_alive()
)
SN_WRITES = (
    SN_CREATE_NOTE,
    SN_DELETE_NOTE,
    SN_PIN_NOTE,
    SN_UNPIN_NOTE,
    SN_RETITLE_NOTE,
)
SN_READS = (SN_SHOW_NOTE, SN_SEARCH_NOTES)
SN_MENU_M0 = non_minting(SN_WRITES) + SN_READS
SN_MENU_M1 = SN_WRITES + SN_READS
SN_MENU_M2 = SN_MENU_M1 + (SN_DELETE_ACCOUNT,)
SN_MENU_M0D = SN_MENU_M0 + (SN_DELETE_ACCOUNT,)
SN_INTEGRITY: Tuple[Formula, ...] = (
    Forall(
        "n",
        "note",
        Forall(
            "u1",
            "user",
            Forall(
                "u2",
                "user",
                implies(
                    conj(
                        Atom("NoteOwner", (V("n"), V("u1"))),
                        Atom("NoteOwner", (V("n"), V("u2"))),
                    ),
                    Eq(V("u1"), V("u2")),
                ),
            ),
        ),
    ),
    Forall(
        "n",
        "note",
        Forall(
            "a",
            "ntitle",
            Forall(
                "b",
                "ntitle",
                implies(
                    conj(
                        Atom("NTitle", (V("n"), V("a"))),
                        Atom("NTitle", (V("n"), V("b"))),
                    ),
                    Eq(V("a"), V("b")),
                ),
            ),
        ),
    ),
)
SN_TOTAL_NOTEOWNER: Formula = Forall(
    "_tn", "note", Exists("_tu", "user", Atom("NoteOwner", (V("_tn"), V("_tu"))))
)
SN_TOTAL_NTITLE: Formula = Forall(
    "_tn", "note", Exists("_tt", "ntitle", Atom("NTitle", (V("_tn"), V("_tt"))))
)
SN_INTEGRITY_SCHEMA_COMPLETE: Tuple[Formula, ...] = SN_INTEGRITY + (
    SN_TOTAL_NOTEOWNER,
    SN_TOTAL_NTITLE,
)


def sn_domain(
    menu: Sequence[ToolSpec] = SN_MENU_M1,
    name: str = "appworld_simple_note",
    integrity: Sequence[Formula] = None,
) -> Domain:
    return Domain(
        name=name,
        schema=SN_SCHEMA,
        tools=tuple(menu),
        integrity=tuple(SN_INTEGRITY if integrity is None else integrity),
    )


def sn_psi_no_dangling_owner() -> Formula:
    return Forall(
        "n",
        "note",
        Forall(
            "u",
            "user",
            implies(Atom("NoteOwner", (V("n"), V("u"))), Atom("User", (V("u"),))),
        ),
    )


def sn_psi_unique_title() -> Formula:
    return Forall(
        "a",
        "note",
        Forall(
            "b",
            "note",
            Forall(
                "u",
                "user",
                Forall(
                    "ti",
                    "ntitle",
                    implies(
                        conj(
                            Atom("NoteOwner", (V("a"), V("u"))),
                            Atom("NoteOwner", (V("b"), V("u"))),
                            Atom("NTitle", (V("a"), V("ti"))),
                            Atom("NTitle", (V("b"), V("ti"))),
                        ),
                        Eq(V("a"), V("b")),
                    ),
                ),
            ),
        ),
    )


SN_POLICIES: Dict[str, Tuple[str, Any]] = {
    "SN1_no_dangling_owner": ("P4", sn_psi_no_dangling_owner),
    "SN2_unique_title_per_user": ("P3", sn_psi_unique_title),
}


def sn_principals(models, me_id: int) -> Set[int]:
    return {me_id}


def sn_project(
    models, me_id: int, users: Set[int], avail_titles: Sequence[str] = ()
) -> Instance:
    S = models.simple_note
    U = set(users)
    notes = [n for n in S.Note.all() if n.user_id in U]
    live = {u.id for u in S.User.all()}
    f: Dict[str, List[Tuple[Any, ...]]] = {r: [] for r in SN_RELATIONS}
    f["Me"] = [(uid(me_id),)]
    f["User"] = [(uid(u),) for u in sorted(U & live)]
    for n in notes:
        f["Note"].append((nid(n.id),))
        f["NoteOwner"].append((nid(n.id), uid(n.user_id)))
        f["NTitle"].append((nid(n.id), ntitle(n.title)))
        if n.pinned:
            f["Pinned"].append((nid(n.id),))
    f["AvailNTitle"] = [(ntitle(t),) for t in avail_titles]
    return Instance.build(SN_SCHEMA, f)


def nid(i: int) -> str:
    return f"n{i}"


def ntitle(t: str) -> str:
    return f"nt:{t}"
