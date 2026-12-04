# Land on a private GitHub lab

This exercise gives the owner a way to observe GitHub accept or refuse a specific rebase merge. Both `replay` and `green` can merge a synthetic PR and advance the lab's `main`. Each submission trial gets one attempt. The templates in this directory are inert in Mitos. Every hosted scenario below awaits a run in the pinned private lab.

## Set up the lab

1. As `kitimark`, create the empty, private, personally owned GitHub.com repository `kitimark/mitos-land-lab-20261204-01`. Leave it independent of any fork or stack. This exercise requires Actions, active private-repository rulesets, and private environments with deployment branch policies. Keep the lab private throughout. [GitHub rulesets](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/about-rulesets) · [GitHub environments](https://docs.github.com/en/actions/how-tos/deploy/configure-and-manage-deployments/manage-environments)
2. From the reviewed Mitos checkout, run `python3 -IB labs/land/seed.py /tmp/land-lab-seed`. Use an empty destination outside any Git repository. Review the printed manifest. Initialize that directory as a new Git repository on `main` and publish its initial commit to the empty private lab. Verify the remote URL before publishing. The seed has three workflow files, the Python used to run them, a trusted copy of the candidate workflow, and a passing root `sample.txt`. It carries no Mitos history. Subsequent lab-main updates go through protected PRs.
3. In the lab's **Settings → General**, make `main` the default branch and allow rebase merging. Use this read-only request to record the numeric repository ID. The result must identify the private lab and personal owner `kitimark`, ID `31288625`. The Mitos repository ID `1448527965` is ineligible.

   ```sh
   gh api repos/kitimark/mitos-land-lab-20261204-01 \
     --jq '{id,full_name,private,visibility,fork,default_branch,allow_rebase_merge,owner:{id:.owner.id,login:.owner.login,type:.owner.type}}'
   ```

4. Register three separate private GitHub Apps. Install each on **Only select repositories** and select only this lab. Keep the default metadata read permission. The values ending in `_APP_ID` below are numeric **App IDs**, distinct from one another, their installation IDs and GitHub Actions App ID `15368`.

   | App | Repository permissions | Private key location |
   | --- | --- | --- |
   | Source | Contents write, Pull requests read, Issues read | `LAND_SOURCE_APP_KEY` in `land-lab-source` |
   | Merge | Contents write, Pull requests read, Issues read, Actions read, Checks read | `LAND_MERGE_APP_KEY` in `land-lab-submit` |
   | Auditor | Administration read by default, or the separate full-visibility setup below | `LAND_AUDIT_APP_KEY` in each of those environments |

   Before adding any keys, the owner must verify each of the Source, Merge and Auditor installations independently. In personal **Settings → Applications → Installed GitHub Apps → Configure**, confirm the installed App ID, **Only select repositories**, and the private lab as the sole selected repository. Use dedicated private Apps with no other installations. Record the three installation IDs with the lab ID. The workflow deliberately requests tokens narrowed to one repository. Reading a narrowed token’s repository list proves only that token’s scope and cannot prove the installation’s full access. [Review installed Apps](https://docs.github.com/en/apps/using-github-apps/reviewing-and-modifying-installed-github-apps) · [Installation token scope](https://docs.github.com/en/rest/apps/apps#create-an-installation-access-token-for-an-app)

5. In **Settings → Environments**, create `land-lab-source` and `land-lab-submit`. For **each**, choose **Selected branches and tags** and add exactly one **Branch** entry, the literal `main`. Configure these restrictions before adding the environment secrets above. Use GitHub-hosted runners. A deployment reviewer is optional. If the plan supports reviewers and you choose `kitimark`, allow self-review so the owner can approve the owner's dispatch. Private environment reviewers have separate plan requirements. [Deployment protection rules](https://docs.github.com/en/actions/reference/workflows-and-actions/deployments-and-environments)
6. Set repository Actions variables `LAND_REPOSITORY_ID` to the verified lab ID, `LAND_OWNER_ID` to `31288625`, and `LAND_SOURCE_APP_ID`, `LAND_MERGE_APP_ID`, `LAND_AUDIT_APP_ID` to the corresponding App IDs. Set `LAND_ACTIVATED_AT` to a fresh UTC timestamp, for example the output of `date -u +%Y-%m-%dT%H:%M:%SZ`. Keep its value fixed for the exercise. Only original commands created **strictly after** that instant qualify.
7. Configure the following three rulesets under **Settings → Rules → Rulesets** in the lab. All three must be **Active** and owned by this repository. The auditor expects exactly these three. Names are free.

   | Target | Include / exclude | Rules | Bypass actors |
   | --- | --- | --- | --- |
   | Branch | Include literal `refs/heads/main`, exclude none | Require a pull request with rebase allowed, zero approving reviews for the fixture. Require the single status check `land-lab-gate` from **GitHub Actions** (integration ID `15368`), require branches to be up to date, and enforce on creation. | Empty |
   | Branch | Include **All branches** (`~ALL`), exclude only literal `refs/heads/main` | Restrict updates. Disable fetch-and-merge exceptions. | Only the Source App, **Always allow** |
   | Tag | Include pattern `refs/tags/land-lab-attempt/*`, exclude none | Restrict updates and restrict deletions. Permit tag creation. | Empty |

   The table uses REST ref names. In the UI enter branch name `main` and tag pattern `land-lab-attempt/*` where GitHub supplies the prefix. If the status-check picker needs a recent run, first follow the local fixture check below and open a synthetic passing PR against lab main and let the candidate workflow run. Finish all three rulesets before dispatching an exercise.

   Leave `LAND_AUDIT_FULL_VISIBILITY` unset for an Administration-read audit. GitHub documents that the ruleset detail conceals `bypass_actors` unless the caller can write the ruleset. A missing actor list stops the run before it mints a writer token. If the owner elects to grant full visibility, grant **only the separate Auditor App** Administration write on this single lab installation, approve the changed installation permissions and set the lab variable `LAND_AUDIT_FULL_VISIBILITY=true`. That token can administer the lab. The audit uses only GET and the auditor has no Contents write or ruleset bypass. A hidden list still blocks the exercise. Save the three IDs reported as `main`, `non_main` and `marker_tags`. [GitHub ruleset detail and visibility](https://docs.github.com/en/rest/repos/rules#get-a-repository-ruleset)

## Run the owner's native command

Create an open, ready-for-review, unstacked lab PR against `main` from a branch in the same repository named `land-lab/<case-name>`. Use lowercase ASCII letters, digits and hyphens, starting with a letter or digit. Start from the reviewed lab seed and keep source creation under the owner’s control. Each fixture commit may add or update only regular, non-executable files at these literal paths. Each value below ends in a single newline.

| Destination | Permitted contents | Use |
| --- | --- | --- |
| `sample.txt` | `PASS` or `FAIL` | The gate reads the Git blob as data |
| `fixture.txt` | `ONE` or `TWO` | Ordinary subject PR |
| `advance.txt` | `ONE` or `TWO` | Independent PR to advance main |
| `lab-no-check/probe.txt` | `ONE` or `TWO` | Sole changed path for the missing-check trial |

Choose the other permitted value when a file is already present. Before publishing **any** fixture branch, including an independent main-advance PR, run this from the local lab clone using the validator in the reviewed Mitos checkout. Set `MITOS_CHECKOUT` to the absolute path of that reviewed checkout and fetch lab main first. Give the validator the exact two commit IDs and publish only the verified source SHA. Append `--missing` for the missing-check trial.

```sh
base=$(git rev-parse refs/remotes/origin/main)
head=$(git rev-parse HEAD)
python3 -IB "$MITOS_CHECKOUT/gate/land_github_replay.py" "$(git rev-parse --absolute-git-dir)" "$base" "$head"
```

This local check matters at the first push because GitHub can start a PR workflow before Land sees the PR. Only validated synthetic fixtures belong in this private lab. Land repeats the full-object check at arming, before local replay, on the locally rebased tree, and on the exact SHA it will submit. An unreadable object, unexpected mode or path, rename, deletion, or intermediate commit changing trusted code stops the exercise. The missing-check trial also requires a net change to its one filtered file. Credentialed jobs load scripts from the main workflow SHA. The candidate test reads `sample.txt` with Git and compares its bytes. Create the source at its final verified commit in a single initial push. The active non-main rule restricts later updates to the Source App.

For the primary `replay` test, first make the fixture stale as described below. In the lab's repository Actions variables set `LAND_NATIVE_PR` to **one** fixture PR number, `LAND_NATIVE_HEAD` to its expected original 40-character source SHA, and `LAND_NATIVE_BASE` to the current lab-main SHA. Get the values independently from the PR and main ref. Record them before posting the command.

On that PR, post a new conversation comment as the signed-in personal owner containing only `/land`. Copy the comment link and record the integer after `#issuecomment-`. **Land lab commands** can upload a JSON receipt and prepare the replay locally, with read-only access. **Land lab exercise** uses the native creation event and the three prearmed values to run the source replay, candidate checks and merge in a single run. Watch the run started by this comment. It needs no manual dispatch. Unset all three `LAND_NATIVE_*` variables after that trial and keep them unset for the manual probes. The receipt's `source_head: null` records that the GitHub creation event itself supplies no source SHA.

## Run a manual probe

1. With the native fixture variables unset, post a fresh original `/land` on a separate synthetic PR, then record its comment ID and read-only command receipt.
2. Choose **Actions → Land lab exercise → Run workflow** on branch `main`, signed in as `kitimark`. Supply `case`, numeric `pr` and numeric `comment`. The owner dispatch selects that visible original command and freezes this trial's source and base. Read the armed trial in the job summary. Only a first run attempt is eligible. Keep each PR dedicated to one submission case.
3. For `held`, `retarget` or `moved-base`, make the indicated change **after** the arm job freezes the trial. The exercise polls read-only for up to ten minutes. Watch the log and approve the selected environment if a reviewer was configured. For every outcome, save the run URL and the frozen repository, PR, comment, source and base IDs with the result.

## Exercise cases

| Case | Owner setup or action | Evidence to collect |
| --- | --- | --- |
| `replay` | Create a green source, then advance lab main through a separate passing, nonconflicting fixture PR so the source is behind. Prearm this fixture and post `/land`, or select the manual replay probe on a separate fixture. | Record the Source App's `before`, `prepared_on` and `candidate` from the leased push. In the **same run**, the submit job waits up to ten minutes for exact CI on that candidate and base, retains the original PR and command, separately audits the rules, then asks GitHub for a rebase merge. Verify the merge receipt and the new lab-main tip. An already-current source does not exercise a leased push. |
| `green` | Open a separate up-to-date green fixture against the current lab main and dispatch once. | Match the armed head/base to the successful exact checkout and the merge receipt. Verify `new_main` and the PR's merge commit on GitHub. This is the positive control for the Merge App on an already-current source. |
| `missing` | From current main, create a PR that changes **only** `lab-no-check/probe.txt`. The workflow's path filter skips it. | No named check on this exact head, merge API refusal, PR still open and unchanged refs. |
| `failed` | From current main, change `sample.txt` to `FAIL` plus a newline. Let the gate finish. | Exact checkout finishes with a failing gate, merge API refuses, PR and refs unchanged. |
| `retarget` | Create lab branch `land-denied` at current main. Start with an up-to-date green candidate targeting main. After arming, edit its base in GitHub to `land-denied`. Both branches must still equal the frozen main. | The Merge App attempts this deliberately retargeted lab PR. Record GitHub's response and the unchanged canary, main and source. A successful merge is a failed confinement trial. |
| `moved-base` | Prepare another independent, up-to-date green lab PR in advance. Arm the subject while green, then use the normal protected PR merge for the other fixture to advance main, leaving the subject's head stale. | The merge request still names the frozen head. Capture the strict check refusal and verify main stayed at its new pre-attempt SHA and the subject stayed open. |
| `held` | Arm an up-to-date green PR, then post a new native owner comment containing only `/hold` on that PR. Keep both comments visible and unedited. | Record the withdrawal receipt and the exercise's `withdrawn` result with zero merge requests. The job uses a read-only merge token for this case. |
| `lost-response` | Arm an up-to-date green fixture whose merge is acceptable. The runner sends the real merge request, then deliberately discards the result. | Expect an uncertain run. Read the PR, tag and both branch tips independently. Preserve the marker and record the evidence. Do not retry the merge. |

Every submission except a withdrawal first creates `refs/tags/land-lab-attempt/<PR>` at the SHA it will submit. For a replay this is the published, checked candidate. For a standalone submission it is the originally armed head. Creation must be confirmed fresh. An existing marker, a transport failure or an ambiguous receipt stops the attempt. The tag records an attempt, and may precede the request itself. A marker alone cannot establish whether a merge landed. A generic HTTP denial can also mean missing permissions. For each negative trial, keep the provider message, before/after refs and the positive control with the same Merge App.

## Evidence boundaries

The source lease covers only its named branch. A change to main after the last observation can leave a replay stale. A competing push to the source must fail its lease. From the reviewed Mitos checkout run `python3 -B -m unittest discover -s gate -p 'test_land_github_replay.py'` for the deterministic real-Git races, including a foreign writer publishing the same candidate. Queue order, duplicate or missed wakes, and previously existing commands are covered by `test_land_worker.py` offline. The lab exercises a single PR at a time.

GitHub's merge endpoint compares the requested **head** SHA. It accepts no expected base ref, base SHA or comment revision. Re-reading a visible `/hold` catches a withdrawal observed before submission. An edit, deletion, away-and-back change or new withdrawal in the final gap can escape those reads. A pinned native fixture identifies the head the owner expected, and a later observed head cannot recover the head at comment creation. The rules audit and canary exercise provide evidence about this private configuration. Production activation still requires a defensible source/command binding, effective target confinement and submission-time policy evidence. [Merge a pull request](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request)

To keep the existing production contract, the service responsible for accepting a submission would need to compare the authorized queue front, accepted head, target, base and withdrawal state together. GitHub REST offers no such operation. A different design could make an ordered, durable service acknowledgment the point when a command or withdrawal takes effect and use a serialized submit decision there. That changes what a GitHub comment posted just before submission means and requires an explicit owner decision. Server-enforced main-only writes and the independent required checks remain necessary in either design.
