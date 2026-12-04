from land_github_api import LAB_REPO, MITOS_ID, OWNER_ID, Refused, positive_id
from land_github_events import utc


class Held(Refused):
    pass


def check(condition, reason):
    if not condition:
        raise Refused(reason)


def read_comments(lab, pr):
    api = f"https://api.github.com/repos/{LAB_REPO}"
    web = f"https://github.com/{LAB_REPO}/pull/{pr}"
    issue = lab.get(f"issues/{pr}")
    check(isinstance(issue, dict) and positive_id(issue.get("id")) and positive_id(issue.get("number"))
          and issue["number"] == pr and issue.get("url") == f"{api}/issues/{pr}"
          and issue.get("repository_url") == api and issue.get("html_url") == web
          and isinstance(issue.get("pull_request"), dict) and issue["pull_request"].get("url") == f"{api}/pulls/{pr}"
          and issue["pull_request"].get("html_url") == web, "comment inventory refers to a different PR")
    count = issue.get("comments")
    check(type(count) is int and 0 <= count < 100, "lab comment inventory exceeds a single bounded page")
    rows = lab.get(f"issues/{pr}/comments?per_page=100")
    check(isinstance(rows, list) and len(rows) == count, "incomplete lab PR comment listing")
    ids = set()
    for row in rows:
        check(isinstance(row, dict) and positive_id(row.get("id")), "unidentified lab comment")
        ident = row["id"]
        check(ident not in ids and row.get("url") == f"{api}/issues/comments/{ident}"
              and row.get("issue_url") == issue["url"] and row.get("html_url") == f"{web}#issuecomment-{ident}",
              "duplicate comment or mismatched lab comment link")
        ids.add(ident)
    return issue["id"], sorted(rows, key=lambda row: row["id"])


def command_on(row):
    posting_app = row.get("performed_via_github_app")
    if isinstance(posting_app, dict) and positive_id(posting_app.get("id")):
        return None
    body = row.get("body")
    if (isinstance(body, str) and body not in ("/land", "/hold")
            and row.get("updated_at") == row["created_at"]):
        return None
    user = row.get("user")
    if isinstance(user, dict) and positive_id(user.get("id")) and isinstance(user.get("login"), str) and user["login"]:
        owner_by_id = user["id"] == OWNER_ID
        owner_by_login = user["login"].lower() == LAB_REPO.split("/")[0]
        check(owner_by_id == owner_by_login, "inconsistent owner account on a lab comment")
        if not owner_by_id:
            return None
    else:
        raise Refused("unidentified author of a possible lab command")
    check(user.get("type") == "User" and "performed_via_github_app" in row and posting_app is None,
          "original native owner attribution unavailable")
    check(isinstance(row.get("body"), str) and utc(row.get("updated_at")) == utc(row.get("created_at")),
          "edited or unreadable owner comment could mask a withdrawal")
    return row["body"]


def check_command(lab, pr, comment_id, activated_at):
    check(lab.repo == LAB_REPO and positive_id(lab.id) and lab.id != MITOS_ID and lab.owner_id == OWNER_ID
          and positive_id(pr) and positive_id(comment_id), "expected the pinned lab PR and comment ID")
    try:
        lab.identify()
        start = utc(activated_at)
        first = read_comments(lab, pr)
        check(first == read_comments(lab, pr), "lab PR comments changed during the read")
        selected = None
        held = None
        previous = None
        for row in first[1]:
            said = utc(row.get("created_at"))
            check(previous is None or previous <= said, "lab comment times disagree with ID order")
            previous = said
            ident = row["id"]
            if ident < comment_id:
                continue
            word = command_on(row)
            if ident == comment_id:
                check(word == "/land" and said > start, "selected fresh visible native owner /land unavailable")
                selected = row["html_url"]
            elif word == "/hold":
                held = row["html_url"]
        check(selected is not None, "selected lab command was removed or is unavailable")
        if held is not None:
            raise Held(f"visible owner withdrawal: {held}")
        return selected
    except (TypeError, ValueError, KeyError) as error:
        raise Refused("unreadable lab command identity or timestamp") from error
