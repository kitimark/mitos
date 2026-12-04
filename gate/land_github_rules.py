from land_github_api import LAB_REPO, Refused, positive_id


MAIN_REF = "refs/heads/main"
TAG_PATTERN = "refs/tags/land-lab-attempt/*"
GATE = {"context": "land-lab-gate", "integration_id": 15368}


def check(condition, reason):
    if not condition:
        raise Refused(reason)


def rule_types(ruleset):
    rows = ruleset.get("rules")
    check(isinstance(rows, list), "ruleset rules unavailable")
    rules = {}
    for row in rows:
        check(isinstance(row, dict) and isinstance(row.get("type"), str), "invalid ruleset rule")
        name = row["type"]
        check(name not in rules, f"duplicate {name} rule")
        rules[name] = row
    return rules


def ref_conditions(include, exclude=()):
    return {"ref_name": {"include": [include], "exclude": list(exclude)}}


def classify(ruleset, source_app_id):
    actors = ruleset.get("bypass_actors")
    check(isinstance(actors, list), "ruleset bypass actors unavailable to auditor")
    rules = rule_types(ruleset)
    conditions = ruleset.get("conditions")
    target = ruleset.get("target")

    if target == "branch" and conditions == ref_conditions(MAIN_REF):
        check(actors == [] and rules.keys() == {"pull_request", "required_status_checks"},
              "main must require a PR and strict CI without bypass")
        pr = rules["pull_request"].get("parameters")
        methods = pr.get("allowed_merge_methods") if isinstance(pr, dict) else None
        check(isinstance(methods, list) and "rebase" in methods and
              all(m in ("merge", "squash", "rebase") for m in methods), "main must permit rebase merges")
        reviews = pr.get("required_approving_review_count")
        check(type(reviews) is int and reviews == 0, "lab main must require exactly zero approving reviews")
        params = rules["required_status_checks"].get("parameters")
        checks = params.get("required_status_checks") if isinstance(params, dict) else None
        check(checks == [GATE] and positive_id(checks[0]["integration_id"])
              and params.get("strict_required_status_checks_policy") is True
              and params.get("do_not_enforce_on_create", False) is False,
              "main requires strict land-lab-gate from GitHub Actions")
        return "main"

    if target == "branch" and conditions == ref_conditions("~ALL", [MAIN_REF]):
        check(len(actors) == 1 and isinstance(actors[0], dict)
              and positive_id(actors[0].get("actor_id")) and actors[0] ==
              {"actor_id": source_app_id, "actor_type": "Integration", "bypass_mode": "always"},
              "only the source App may bypass the non-main update rule")
        check(rules.keys() == {"update"}, "all other branches require restricted updates")
        role = "non_main"
    elif target == "tag" and conditions in (ref_conditions(TAG_PATTERN), ref_conditions("~ALL")):
        check(actors == [] and rules.keys() == {"update", "deletion"},
              "attempt tags must permit creation and prohibit updates and deletions without bypass")
        role = "marker_tags"
    else:
        raise Refused("unexpected lab rule target or ref conditions")

    update = rules["update"]
    if "parameters" in update:
        params = update["parameters"]
        check(isinstance(params, dict) and params.get("update_allows_fetch_and_merge") is False,
              "unexpected update rule parameters")
    return role


def verify_rules(lab, source_app_id, merge_app_id):
    check(lab.repo == LAB_REPO and positive_id(lab.id) and positive_id(lab.owner_id),
          "rules audit requires the pinned lab")
    check(positive_id(source_app_id) and positive_id(merge_app_id)
          and len({source_app_id, merge_app_id, GATE["integration_id"]}) == 3,
          "source, merge and checks must use distinct App identities")
    repo = lab.get("")
    owner = repo.get("owner") if isinstance(repo, dict) else None
    check(isinstance(owner, dict) and owner.get("type") == "User" and positive_id(owner.get("id"))
          and owner["id"] == lab.owner_id and positive_id(repo.get("id")) and repo["id"] == lab.id
          and repo.get("full_name") == LAB_REPO and repo.get("private") is True
          and repo.get("default_branch") == "main" and repo.get("allow_rebase_merge") is True,
          "pinned private lab must enable rebase merges on main")

    rows = lab.get("rulesets?includes_parents=true&per_page=100")
    check(isinstance(rows, list) and len(rows) == 3, "expected exactly three lab rulesets")
    roles = {}
    for row in rows:
        check(isinstance(row, dict) and positive_id(row.get("id")) and row["id"] not in roles.values(),
              "invalid or duplicated ruleset ID")
        detail = lab.get(f"rulesets/{row['id']}")
        check(isinstance(detail, dict) and positive_id(detail.get("id")) and detail["id"] == row["id"],
              "ruleset detail identity differs")
        check(row.get("target", detail.get("target")) == detail.get("target"), "ruleset target changed")
        for item in (row, detail):
            check(item.get("source_type") == "Repository" and item.get("source") == LAB_REPO
                  and item.get("enforcement") == "active", "expected an active ruleset owned by the lab")
        role = classify(detail, source_app_id)
        check(role not in roles, "duplicate lab ruleset role")
        roles[role] = row["id"]
    return roles
