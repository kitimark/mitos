# Land one synthetic PR on Mitos

After independent review and the owner's manual merge of the workflow PR, Wasutan can arm **one** synthetic PR. An original native `/land` starts a GitHub Actions job on reviewed `main`. A successful run actually rebase-merges that PR. The job stays disabled while the repository variable `LAND_ONE_SHOT` is unset.

## Run once

1. In a clean clone of `kitimark/mitos`, create the fixture from current main. The file must be absent on main. Use the literal commit message, PR title, empty description and branch below. Leave the PR’s Development links empty. Wait for ordinary PR CI. The current-main fixture exercises a real rebase merge without a source push. To exercise a leased replay as well, start the fixture from a recent trusted ancestor of current main with identical `.github/workflows` contents. Use that commit in the `git switch` below and create the marker directory if needed. Keep the current main SHA as the arm’s base. After the replay, verify the published source SHA changed and its parent is that pinned main SHA.

   ```sh
   git fetch origin main
   git switch -c land-smoke/native-once origin/main
   mkdir -p labs/land-native
   printf 'Land native one-shot\n' > labs/land-native/positive.txt
   git add -- labs/land-native/positive.txt
   git commit -m 'Land native smoke'
   git push origin HEAD:refs/heads/land-smoke/native-once
   gh pr create --repo kitimark/mitos --base main --head land-smoke/native-once --title 'Land native smoke' --body ''
   ```

2. Set one **repository Actions variable**. Record a UTC boundary, the PR number, and both current ref SHAs. The arm expires an hour after the boundary.

   ```sh
   repo=kitimark/mitos
   pr=$(gh pr view land-smoke/native-once --repo "$repo" --json number --jq .number)
   head=$(gh api "repos/$repo/git/ref/heads/land-smoke/native-once" --jq .object.sha)
   base=$(gh api "repos/$repo/git/ref/heads/main" --jq .object.sha)
   after=$(date -u +%Y-%m-%dT%H:%M:%SZ)
   gh variable set LAND_ONE_SHOT --repo "$repo" --body "$(jq -nc --argjson pr "$pr" --arg head "$head" --arg base "$base" --arg after "$after" '{pr:$pr,head:$head,base:$base,after:$after}')"
   ```

3. Once the variable is set and the UTC second has passed, Wasutan posts one new comment containing exactly `/land` on that PR from the personal `kitimark` account. No terminal process is needed. Follow **Land one synthetic PR** in Actions. A run accepts one original owner command and one original workflow run for that PR, base and interval. A visible fresh `/hold` cancels before the final command read. GitHub lists can omit a deleted hold or a same-second edit. Account attribution cannot identify which person used a shared credential.

4. If the source was behind the pinned main, Land replays the one allowed commit and pushes only to `land-smoke/native-once` with a lease on the armed head. A source push using `GITHUB_TOKEN` can produce an approval-required PR CI run. If GitHub offers **Approve workflows to run**, approve ordinary CI on the published head. Land waits up to 35 minutes for the latest exact-head CI run, its current gate job and its linked GitHub Actions check. [GitHub workflow trigger rules](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/trigger-a-workflow#triggering-a-workflow-from-a-workflow)

5. After success, verify the merge receipt in the run and delete the activation variable with `gh variable delete LAND_ONE_SHOT --repo kitimark/mitos`. The marker on main prevents a second use. Removing the variable prevents new eligible jobs. An already-started job uses its original values.

## Submission boundary

The job fetches two refs into a temporary repository, verifies the exact text-file addition before and after local replay, and uses GitHub’s normal `PUT /pulls/NUMBER/merge` with `merge_method=rebase` and the exact published SHA. It checks the strict required main gate, re-reads the PR and both refs, checks GitHub’s proposed merge tree and parents against the pinned commits, and reads the visible owner comments before the single submission. The normal PR workflow uses GitHub's merge-ref checkout. The gate metadata identifies the PR and published head. The proposed tree is a separate current GitHub read. To verify the actual checkout afterward, compare the SHA in the gate and test-job checkout logs, and its full tree and parents, with the published candidate and pinned base.

The merge endpoint compares the expected head at execution. The target, main SHA and a hold can change after their last reads. A same-head retarget in that interval could send the merge to a different branch. From arming through the merge receipt, leave the target, branches and empty Development links alone. GitHub can close an issue manually linked to the PR when it merges. A main update during source publication can leave the synthetic source on the old base, which stops the later merge. A late hold can miss the cutoff. A failed or ambiguous request ends the run. Inspect the run and GitHub's PR state before taking any further action. Do not rerun or post another command to recover a lost response. [GitHub merge parameters](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request)

The only writer is the ordinary repository workflow token with `contents: write` in the existing main-only `trusted` environment. The workflow uses no PAT, updater key, admin permission or bypass request. The repository's workflow verifier reserves updater-App mints to existing workflows. The dispatch-only updater accepts a PR number and chooses its own source lease at execution. This one-shot needs the source SHA from the arm. A token-generated push to main after merging may suppress separate push-triggered workflows under GitHub's recursion rules. A permission refusal is reported with the HTTP status. The job leaves protections in force.
