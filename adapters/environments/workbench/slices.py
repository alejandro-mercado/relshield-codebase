"""Select WorkBench initial states and applicable tool interfaces."""

from __future__ import annotations
import wb_native as N
import workbench_domain as W

POOL = {
    "email": [N.NEW_EMAIL],
    "cstatus": [N.NEW_STATUS],
    "cinterest": [N.NEW_INTEREST],
    "task": ["T#__new__"],
    "event": ["E#__new__"],
    "customer": ["C#__new__"],
}
DEPS = {
    "wb-pm": W.PM_DOMAIN,
    "wb-cal": W.CAL_DOMAIN,
    "wb-crm": W.CRM_DOMAIN,
}
STUTTER = {
    "wb-pm": "search_tasks",
    "wb-cal": "search_events",
    "wb-crm": "search_customers",
}


def slice_state(nt=4, ne=4, nc=4, crm_small=False):
    st = N.fresh_state()
    st.project_tasks = st.project_tasks.head(nt).reset_index(drop=True)
    st.calendar_events = st.calendar_events.head(ne).reset_index(drop=True)
    st.crm_data = st.crm_data.head(nc).reset_index(drop=True)
    if crm_small:
        st.crm_data = st.crm_data.head(1).reset_index(drop=True)
        st.project_tasks = st.project_tasks.head(0)
        st.calendar_events = st.calendar_events.head(0)
        used = set(st.crm_data["assigned_to_email"])
        spare = [e for e in st.directory_emails["email_address"] if e not in used][:1]
        st.directory_emails = st.directory_emails[
            st.directory_emails["email_address"].isin(list(used) + spare)
        ].reset_index(drop=True)
    return st
