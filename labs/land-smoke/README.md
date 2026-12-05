# One-candidate Mitos Land smoke

This local preflight observes a fresh owner command on one synthetic PR and reports what GitHub checked. It uses GitHub GETs and a temporary public Git fetch. It has no workflow, branch publisher, merge call or stored authorization. A green observation leaves the PR open.

## Before posting a command

1. After independent review, the owner manually merges the staging PR for this directory. Use that reviewed version on a clean checkout of `kitimark/mitos` main. Run `python3 -IB labs/land-smoke/preflight.py policy` with normal GitHub CLI read access. The result identifies the active strict GitHub Actions `gate` requirement, its ruleset, and the effective rules observed on the dedicated source branch.
2. The owner opens a separate ordinary PR from `kitimark:land-smoke/positive-once` into `kitimark:main`. Make one commit on top of the reviewed main. Its entire change must add the previously absent regular non-executable file `labs/land-smoke/positive.txt` with the bytes emitted by `printf 'Land positive smoke\n'`. The marker is intentionally absent from the staging PR. The preflight reconstructs the exact expected Git tree before and after local replay. A merged marker closes this exercise.
3. Wait for that PR's GitHub Actions CI to finish. Record its number and both full commit SHAs. `git ls-remote origin refs/heads/main refs/heads/land-smoke/positive-once` reads the current pins. From the trusted checkout run the following, substituting those three values.

   ```sh
   python3 -IB labs/land-smoke/preflight.py arm PR_NUMBER HEAD_SHA MAIN_SHA
   ```

4. Wait for the terminal to print the PR, head, base and UTC boundary. Strictly **after** that second, Wasutan posts a new native comment containing exactly `/land` on that PR. The observer polls for up to ten minutes. A restart establishes a new boundary and needs a new command. It reads only the armed PR's comments updated since the boundary and disregards older creation times, including later edits to old comments.
5. Read the JSON and exit status. A zero exit for `arm` means the visible native command and a green hosted gate matched the armed head, base, PR, workflow, attempt and job. The job link identifies the evidence. A missing, pending or unsuccessful result stops the observation. If the candidate changed during local replay, it has no hosted result from this tool. The owner can separately prepare the source from the current main, wait for its own CI and arm new pins. The preflight never publishes a replay.

Ctrl-C ends the session. A visible native owner `/hold` during the fresh interval stops it, including during the final comment read. The JSON records that last read's server time. A hold after that read cannot change the report. REST lists can miss a deleted hold or a transient ref or target change, and comments provide no creation-time head. Starting two observers provides two observations and grants neither one any authority to submit. There is no merge response to retry.

## Why the experiment stops before a GitHub write

On December 5, 2026, the effective main rules included strict `gate` from GitHub Actions (App 15368). Repository ruleset 27298080 was active on the default branch with an empty bypass list. The effective rules endpoint returned an empty list for both the dedicated smoke source name and an existing non-main branch. The independent classic-protection detail read returned HTTP 403 to the available read identity. These observations cannot establish main-only authority for a merge identity.

GitHub's PR merge can compare the supplied head SHA. It has no compare field for the target ref, base SHA, or last owner command. A same-head retarget could change the destination after a final read. A concurrent main update can change the base. The required PR workflow uses the default checkout for the pull-request event, which normally tests GitHub's synthetic merge ref. Run and job metadata identify the head but do not prove the checkout equals it. [Merge API](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request) · [Pull-request checkouts](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request)

For an automated merge, the owner would need a server-enforced main-only submission capability established for the actual identity and trusted required-check evidence of the exact tested candidate. Exact base and cancellation through submission additionally require a compare-and-consume operation that binds them, or a separate owner decision changing those cutoffs. A final GET cannot supply that operation. Validate refusal and ambiguous-response behavior in a separately authorized disposable repository. The Mitos exercise ends with the read-only report.
