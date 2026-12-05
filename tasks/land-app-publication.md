# Publish Land rebases with the Mitos App

goal: A fresh owner `/land` on a behind Mitos branch publishes its rebase through the updater installation so ordinary PR CI can start automatically.
touches: .github/workflows/land-command.yml, .github/scripts/land-command/land.py, .github/scripts/land-command/test_land.py, .github/scripts/app-token.test.sh, gate/MitosGate/Workflow/LandCommandPins.lean, gate/MitosGate/Workflow/Pins.lean, gate/workflow-pins-check.py, gate/app-token-input-contract.sh, gate/app-token-input-contract.test.cjs, tasks/land-command-workflow.md, tasks/land-app-publication.md, ops/runs/2026-12-05/land-app-publication-builder-1.json
checks: bash gate/land-command-test.sh, bash gate/workflow-pins-test.sh, bash .github/scripts/app-token.test.sh, runlog, pre-PR review, PR CI.

## Design

library: The gate compares the Mitos-specific Land workflow with its expected YAML tree using the existing Yaml and PinNode.same definitions. It reuses the checked inventory for all other workflows.

The trusted default-branch job prepares the candidate before minting. Only the leased source push uses the contents-write installation token. Reads, required checks and the normal SHA-pinned merge use the workflow token. A GitHub refusal stops the run. Live acceptance requires the owner to merge the reviewed change and post a fresh command on a behind Mitos PR.
