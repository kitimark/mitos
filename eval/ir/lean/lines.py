"""Where the declarations of a Lean file are, by its lines. A long text or `open A in` at the margin can look like one."""
import re

HEAD = re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local|public|meta)\s+)*"
                  r"(?:def|theorem|instance|abbrev|structure|class|inductive|macro|macro_rules|notation|infix[lr]?|syntax|elab|elab_rules|simproc|dsimproc|attribute|initialize|opaque)\b")
PART = ("|", "where", "--", "/-", "-/", ")", "}", "termination_by", "decreasing_by")


COMMAND = re.compile(r"^(?:#\w|example\b|run_cmd\b|run_meta\b|open .* in\b|set_option .* in\b|unseal .* in\b)")

def declarations(ls, commands=False):
    """From where to delete, the line of the declaration, and its end."""
    at = [i for i, l in enumerate(ls) if l[:1].strip() and not l.startswith(PART)]
    for i, end in zip(at, at[1:] + [len(ls)]):
        if not HEAD.match(ls[i]) and not (commands and COMMAND.match(ls[i])): continue
        first = i
        while first and ls[first - 1].startswith("@[") and not HEAD.match(ls[first - 1]): first -= 1
        if first and ls[first - 1].rstrip().endswith("-/"):
            doc = first - 1
            while doc and "/-" not in ls[doc]: doc -= 1
            if "/--" in ls[doc]: first = doc
        while end > i + 1 and (not ls[end - 1].strip() or ls[end - 1].startswith(("@[", "/-", "--")) or ls[end - 1].rstrip().endswith("-/")): end -= 1
        yield first, i, end

def kept(ls, gone):
    """The lines without these declarations. Empty ones keep the places."""
    ls = list(ls)
    for first, _, end in gone: ls[first:end] = [""] * (end - first)
    return ls
