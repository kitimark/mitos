import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

BIN = pathlib.Path(sys.argv[1]).resolve()
ROOT = pathlib.Path(sys.argv[2]).resolve()
SOURCE = ROOT / '.github/workflows'
passed = 0


def invoke(root):
    return subprocess.run([str(BIN), 'workflow', 'pins', str(root)],
                          capture_output=True, text=True, timeout=30)


def check(root, reason=None, status=1):
    global passed
    result = invoke(root)
    wanted = status if reason else 0
    assert result.returncode == wanted, ('exit', wanted, result.returncode, result.stderr)
    assert not result.stdout, 'unexpected stdout'
    if reason:
        assert result.stderr == f'workflow pins: {reason}\n', ('reason', result.stderr)
    else:
        assert not result.stderr, 'unexpected stderr'
    passed += 1


def change(text, old, new, occurrence=0):
    offset = 0
    for _ in range(occurrence + 1):
        found = text.find(old, offset)
        assert found >= 0, 'mutation anchor missing'
        offset = found + len(old)
    return text[:found] + new + text[offset:]


with tempfile.TemporaryDirectory(prefix='workflow-pins-') as scratch:
    scratch = pathlib.Path(scratch)
    check(ROOT)

    def case(name, file, mutate, reason=None, status=1):
        folder = scratch / name
        shutil.copytree(SOURCE, folder / '.github/workflows')
        path = folder / '.github/workflows' / file
        path.write_text(mutate(path.read_text()))
        check(folder, f'refused {reason}' if reason else None, status)

    for name in ['land.yml', 'land.yaml', 'Land.YML']:
        folder = scratch / ('retired-' + name)
        shutil.copytree(SOURCE, folder / '.github/workflows')
        (folder / '.github/workflows' / name).write_text('jobs: {}\n')
        check(folder, 'refused retired land workflow')

    folder = scratch / 'retired-display-name'
    shutil.copytree(SOURCE, folder / '.github/workflows')
    (folder / '.github/workflows/report.yaml').write_text(
        'name: "land"\npermissions:\n  issues: write\njobs:\n  report:\n    steps:\n      - run: true\n')
    check(folder, 'refused retired land workflow')

    checkout = 'actions/checkout@11d5960a326750d5838078e36cf38b85af677262'
    case('protection-permission-type', 'land-protection.yml', lambda s: change(s, 'permissions: {}', "permissions: '{}'"), 'protection.permissions')
    case('protection-extra-job', 'land-protection.yml', lambda s: s + '\n  other: {}\n', 'protection.jobs')
    case('protection-condition', 'land-protection.yml', lambda s: change(s, "github.event_name == 'push'", "github.event_name == 'other'"), 'protection.condition')
    case('protection-action', 'land-protection.yml', lambda s: change(s, checkout, 'actions/checkout@v4'), 'protection.steps')
    case('protection-extra-permission', 'land-protection.yml', lambda s: change(s, '      contents: read', '      contents: read\n      actions: read'), 'protection.permissions')
    case('protection-trigger', 'land-protection.yml', lambda s: change(s, '    branches: [main]', '    branches: [other]'), 'protection.triggers')

    def swap_protection(s, first, second, end=None):
        a = s.index(first)
        b = s.index(second, a)
        c = s.index(end, b) if end else len(s)
        return s[:a] + s[b:c] + s[a:b] + s[c:]

    case('read-before-mint', 'land-protection.yml', lambda s: swap_protection(s,
         '      - name: Mint', '      - name: Read', '      - uses: actions/upload'), 'protection.steps')
    case('upload-before-read', 'land-protection.yml', lambda s: swap_protection(s,
         '      - name: Read', '      - uses: actions/upload'), 'protection.steps')
    case('protection-secret', 'land-protection.yml', lambda s: change(s, '          GH_TOKEN: ${{ steps.app.outputs.token }}', '          GH_TOKEN: ${{ secrets.OTHER }}'), 'protection.steps')

    mint = '''jobs:
  check:
    environment: trusted
    steps:
      - uses: actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510
        with:
          permission-contents: read
'''
    for name, text, reason in [
        ('mint-extra-plain', mint, 'mint.inventory'),
        ('mint-step-shape', mint.replace('      - uses:', '      - id: {}\n        uses:'), 'mint.shape'),
        ('mint-outside-trusted', mint.replace('    environment: trusted\n', ''), 'mint.authority'),
        ('mint-floating', mint.replace('@64ab729a6294000f5aa4a4bc0b73d1f32bc45510', '@v1'), 'mint.authority'),
        ('mint-extra-scope', mint.replace('          permission-contents:', '          owner: other\n          permission-contents:'), 'mint.authority'),
        ('mint-permission-outside', mint.replace('        with:', '        env:\n          permission-contents: write\n        with:'), 'mint.authority'),
        ('mint-no-permission', mint.replace('          permission-contents: read', '          app-id: app'), 'mint.authority'),
        ('mint-wrong-type', mint.replace('          permission-contents: read', '          permission-contents: {}'), 'mint.authority'),
        ('mint-unsupported-permission', mint.replace('permission-contents: read', 'permission-issues: write'), 'mint.authority')]:
        folder = scratch / name
        shutil.copytree(SOURCE, folder / '.github/workflows')
        (folder / '.github/workflows/extra.yaml').write_text(text)
        check(folder, f'refused {reason}' if reason else None)

    closed_mints = [
        ('root-env', 'env:\n  INPUT_PERMISSION_ADMINISTRATION: write\n' + mint),
        ('job-env', mint.replace('    environment:',
             '    env:\n      INPUT_PERMISSION_ADMINISTRATION: write\n    environment:')),
        ('step-env', mint.replace('        with:',
             '        env:\n          INPUT_PERMISSION_ADMINISTRATION: write\n        with:')),
        ('earlier-env-file', mint.replace('      - uses:',
             '      - run: echo "INPUT_PERMISSION_ADMINISTRATION=write" >> "$GITHUB_ENV"\n      - uses:')),
        ('underscore-with', mint.replace('        with:',
             '        with:\n          permission_administration: write'))]
    for name, text in closed_mints:
        folder = scratch / ('mint-closed-' + name)
        shutil.copytree(SOURCE, folder / '.github/workflows')
        (folder / '.github/workflows/extra.yml').write_text(text)
        check(folder, 'refused mint.inventory')
    for file in ['ci.yml', 'owner-ping.yml']:
        case('mint-in-' + file, file, lambda s: s + mint.removeprefix('jobs:'), 'mint.inventory')
    folder = scratch / 'safe-nonmint-workflow'
    shutil.copytree(SOURCE, folder / '.github/workflows')
    (folder / '.github/workflows/extra.yaml').write_text('jobs:\n  check:\n    steps:\n      - run: true\n')
    check(folder)

    for file, job, step_reason, root_reason, job_reason, earlier_name in [
            ('land-protection.yml', 'read', 'protection.steps', 'protection.jobs', 'protection.jobs', 'protectionEarlierEnvWriterRefuses'),
            ('update-prs.yml', 'rebase', 'mint.updater', 'mint.updater', 'mint.updater', 'updaterEarlierEnvWriterRefuses')]:
        case('owned-mint-root-env-' + job, file, lambda s: 'env:\n  INPUT_PERMISSION_ADMINISTRATION: write\n' + s, root_reason)
        case('owned-mint-job-env-' + job, file, lambda s, j=job: change(s,
             '  ' + j + ':\n', '  ' + j + ':\n    env:\n      INPUT_PERMISSION_ADMINISTRATION: write\n'), job_reason)
        case('owned-mint-step-env-' + job, file, lambda s: change(s,
             '        uses: actions/create-github-app-token@',
             '        env:\n          INPUT_PERMISSION_ADMINISTRATION: write\n        uses: actions/create-github-app-token@'), step_reason)
        case('owned-mint-underscore-with-' + job, file, lambda s: change(s,
             '          app-id:', '          permission_administration: write\n          app-id:'), step_reason)
        case(earlier_name, file, lambda s: change(s,
             '      - name: Mint',
             '      - run: echo "INPUT_PERMISSION_ADMINISTRATION=write" >> "$GITHUB_ENV"\n      - name: Mint'), step_reason)
    for name, original, changed in [
            ('producer-ref', '?ref=$GITHUB_WORKFLOW_SHA', '?ref=main'),
            ('signer-pin', 'actions/attest@1e69f48acb82d1966a394da916b4c1698aa569d6', 'actions/attest@v4'),
            ('subject', 'subject-path: ${{ runner.temp }}/opening.json', 'subject-path: other.json'),
            ('bundle', 'test -s "$BUNDLE_PATH"', 'true'),
            ('permission', '      attestations: write', '      attestations: read'),
            ('permission-scope', 'permissions: {}', 'permissions:\n  id-token: write')]:
        case('opening-' + name, 'record.yml', lambda s, a=original, b=changed: change(s, a, b), 'mint.record')
    for name, before, after in [
        ('scope', 'permission-contents: write', 'permission-contents: write\n          permission-workflows: write'),
        ('repository', 'permission-contents: write', 'permission-contents: write\n          owner: kitimark'),
        ('unguarded-mint', "if: steps.prepare.outputs.push == 'true'", 'if: always()'),
        ('trust', 'environment: trusted', 'environment: untrusted'),
        ('key', 'secrets.PR_UPDATER_APP_KEY', 'secrets.OTHER_APP_KEY'),
        ('consumer', 'LAND_PUSH_TOKEN:', 'GH_APP_TOKEN:'),
        ('checkout', 'persist-credentials: false', 'persist-credentials: true'),
        ('root-env', 'permissions: {}', 'env:\n  INPUT_PERMISSION_ADMINISTRATION: write\npermissions: {}'),
        ('issue-read-only', '      issues: write', '      issues: read'),
        ('issue-write-outside-job', 'permissions: {}', 'permissions:\n  issues: write'),
        ('issue-write-on-app', 'permission-contents: write', 'permission-contents: write\n          permission-issues: write'),
        ('report-on-success', 'if: failure() && !cancelled()', 'if: always()'),
        ('report-token', 'GH_TOKEN: ${{ github.token }}\n          MINT_OUTCOME', 'GH_TOKEN: ${{ steps.app.outputs.token }}\n          MINT_OUTCOME'),
        ('merge-identity', 'GH_TOKEN: ${{ github.token }}\n        run: python3 -IB .github/scripts/land-command/land.py merge',
         'GH_TOKEN: ${{ steps.app.outputs.token }}\n        run: python3 -IB .github/scripts/land-command/land.py merge'),
    ]:
        case('land-publish-' + name, 'land-command.yml', lambda s: change(s, before, after), 'mint.land')
    case('updater-token', 'update-prs.yml', lambda s: change(s, '          token: ${{ steps.app.outputs.token }}', '          token: ${{ github.token }}'), 'mint.updater')
    case('updater-extra-mint', 'update-prs.yml', lambda s: s + '\n      - uses: actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510\n        with:\n          permission-contents: read\n', 'mint.updater')
    for name, expression in [
            ('indexed', "steps['app']['outputs']['token']"), ('aggregate', 'toJSON(steps)'),
            ('mixed-case', "StEpS['app'].outputs.token")]:
        ref = '${{ ' + expression + ' }}'
        mutations = [
            ('extra-step', lambda s, v=ref: s + '\n      - run: true\n        env:\n          EXTRA: ' + v + '\n'),
            ('root-env', lambda s, v=ref: 'env:\n  EXTRA: ' + v + '\n' + s),
            ('root-output', lambda s, v=ref: 'outputs:\n  EXTRA: ' + v + '\n' + s),
            ('root-name', lambda s, v=ref: change(s, 'name: Keep PR branches up to date', 'name: ' + v)),
            ('root-run-name', lambda s, v=ref: 'run-name: ' + v + '\n' + s),
            ('job-env', lambda s, v=ref: change(s, '  rebase:\n', '  rebase:\n    env:\n      EXTRA: ' + v + '\n')),
            ('job-output', lambda s, v=ref: change(s, '  rebase:\n', '  rebase:\n    outputs:\n      EXTRA: ' + v + '\n')),
            ('job-runner', lambda s, v=ref: change(s, '    runs-on: ubuntu-24.04', '    runs-on: ' + v)),
            ('config-env', lambda s, v=ref: change(s, '          APP_ID:', '          EXTRA: ' + v + '\n          APP_ID:')),
            ('config-run', lambda s, v=ref: change(s, '          if [ -z "$APP_ID" ]', '          echo ' + v + '\n          if [ -z "$APP_ID" ]')),
            ('mint-input', lambda s, v=ref: change(s, '          app-id: ${{ vars.PR_UPDATER_APP_ID }}', '          app-id: ' + v)),
            ('checkout-input', lambda s, v=ref: change(s, '          fetch-depth: 0', '          fetch-depth: ' + v)),
            ('rebase-env', lambda s, v=ref: change(s, '          GH_TOKEN:', '          EXTRA: ' + v + '\n          GH_TOKEN:')),
            ('rebase-pr-env', lambda s, v=ref: change(s, '          PR_NUMBER: ${{ inputs.pr }}', '          PR_NUMBER: ' + v)),
            ('dispatch-input', lambda s, v=ref: change(s, '        type: string', '        default: ' + v + '\n        type: string'))]
        for site, mutate in mutations:
            case('updater-' + site + '-' + name, 'update-prs.yml', mutate, 'mint.updater')
    case('updater-push-trigger', 'update-prs.yml', lambda s: change(s,
         'on:\n  workflow_dispatch:', 'on:\n  push:\n    branches: [main]\n  workflow_dispatch:'), 'mint.updater')
    case('updater-dispatch-without-input', 'update-prs.yml', lambda s: change(s,
         '        required: true', '        required: false'), 'mint.updater')
    case('updater-input-in-run', 'update-prs.yml', lambda s: change(s,
         '        run: .github/scripts/rebase-prs.sh', '        run: .github/scripts/rebase-prs.sh ${{ inputs.pr }}'), 'mint.updater')
    case('updater-config-changed', 'update-prs.yml', lambda s: change(s,
         'echo "ok=true"', 'echo "ok=false"'), 'mint.updater')
    case('safe-updater-map-order', 'update-prs.yml', lambda s: change(s,
         '          APP_ID: ${{ vars.PR_UPDATER_APP_ID }}\n          APP_KEY: ${{ secrets.PR_UPDATER_APP_KEY }}',
         '          APP_KEY: ${{ secrets.PR_UPDATER_APP_KEY }}\n          APP_ID: ${{ vars.PR_UPDATER_APP_ID }}'))
    ci_types = '[opened, synchronize, reopened, labeled, unlabeled]'
    ci_push = '  push:\n    branches: [main]\n'
    ci_pr = '  pull_request:\n    types: ' + ci_types + '\n'
    ci_dispatch = '  workflow_dispatch:\n'
    ci_on = 'on:\n' + ci_push + ci_pr + ci_dispatch
    trigger_mutations = [
        ('label-only', ci_on.replace(ci_types, '[labeled, unlabeled]')),
        ('on-absent', ''), ('on-empty', 'on: {}\n'),
        ('on-scalar', 'on: push\n'), ('on-sequence', 'on: [push, pull_request]\n'),
        ('on-sequence-dispatch', 'on: [push, pull_request, workflow_dispatch]\n'),
        ('push-absent', 'on:\n' + ci_pr + ci_dispatch), ('pr-absent', 'on:\n' + ci_push + ci_dispatch),
        ('dispatch-absent', 'on:\n' + ci_push + ci_pr),
        ('dispatch-empty-map', ci_on.replace('  workflow_dispatch:\n', '  workflow_dispatch: {}\n')),
        ('dispatch-scalar', ci_on.replace('  workflow_dispatch:\n', '  workflow_dispatch: main\n')),
        ('dispatch-inputs', ci_on + '    inputs:\n      ref:\n        type: string\n'),
        ('dispatch-branches', ci_on + '    branches: [main]\n'),
        ('wrong-main', ci_on.replace('[main]', '[other]')),
        ('main-absent', ci_on.replace('[main]', '[]')),
        ('extra-branch', ci_on.replace('[main]', '[main, other]')),
        ('branch-scalar', ci_on.replace('[main]', 'main')),
        ('push-default', ci_on.replace(ci_push, '  push:\n')),
        ('pr-default', ci_on.replace(ci_pr, '  pull_request:\n')),
        ('pr-empty', ci_on.replace(ci_pr, '  pull_request: {}\n')),
        ('pr-scalar', ci_on.replace(ci_pr, '  pull_request: opened\n')),
        ('pr-sequence', ci_on.replace(ci_pr, '  pull_request: [opened]\n')),
        ('extra-event', ci_on + '  merge_group:\n'),
        ('extra-schedule', ci_on + "  schedule:\n    - cron: '0 0 * * *'\n")]
    for activity in ['opened', 'synchronize', 'reopened', 'labeled', 'unlabeled']:
        remaining = [value for value in ['opened', 'synchronize', 'reopened', 'labeled', 'unlabeled']
                     if value != activity]
        trigger_mutations.append(('missing-' + activity,
                                  ci_on.replace(ci_types, '[' + ', '.join(remaining) + ']')))
    for name, value in [('empty', '[]'), ('scalar', 'opened'), ('map', '{}'),
                        ('nontext', '\n      - opened\n      - synchronize\n      - reopened\n      - labeled\n      - other: value'),
                        ('duplicate', '[opened, opened, reopened, labeled, unlabeled]'),
                        ('extra', '[opened, synchronize, reopened, labeled, unlabeled, edited]')]:
        trigger_mutations.append(('types-' + name, ci_on.replace(ci_types, value)))
    for event, filters in [('push', ['paths', 'paths-ignore', 'branches-ignore', 'tags', 'tags-ignore']),
                           ('pull_request', ['paths', 'paths-ignore', 'branches', 'branches-ignore'])]:
        for key in filters:
            trigger_mutations.append((event + '-' + key,
                                      change(ci_on, '  ' + event + ':\n',
                                             '  ' + event + ':\n    ' + key + ': [never-match]\n')))
    for name, trigger in trigger_mutations:
        case('ci-trigger-' + name, 'ci.yml', lambda s, value=trigger: change(s, ci_on, value), 'ci.trigger')
    case('safe-ci-trigger-activity-order', 'ci.yml', lambda s: change(s, ci_types,
         '[unlabeled, labeled, reopened, synchronize, opened]'))
    case('safe-ci-trigger-map-order', 'ci.yml', lambda s: change(s, ci_on, 'on:\n' + ci_dispatch + ci_pr + ci_push))

    lane_step = '      - name: Lane ${{ matrix.lane }}\n        run: .github/scripts/ci-lane.sh "$LANE"\n'
    build_step = ('      - name: Build the gate once, and pack the tree\n'
                  '        run: .github/scripts/ci-lane.sh build\n')
    for step_name, step in [('build', build_step), ('lane', lane_step)]:
        case('ci-' + step_name + '-duplicate', 'ci.yml', lambda s, st=step: change(s, st, st + st), 'ci.schedule')
        case('ci-' + step_name + '-missing', 'ci.yml', lambda s, st=step: change(s, st, ''), 'ci.schedule')
        case('ci-' + step_name + '-skipped', 'ci.yml', lambda s, st=step: change(s, st,
             st.replace('        run:', '        if: false\n        run:')), 'ci.schedule')
        case('ci-' + step_name + '-masked', 'ci.yml', lambda s, st=step: change(s, st, st[:-1] + ' || true\n'),
             'ci.schedule')
        case('ci-' + step_name + '-continue', 'ci.yml', lambda s, st=step: change(s, st,
             st + '        continue-on-error: true\n'), 'ci.schedule')
    case('ci-lane-other-lane', 'ci.yml', lambda s: change(s, lane_step, lane_step.replace('"$LANE"', 'core')),
         'ci.schedule')
    main_dispatch = "(github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main')"
    ci_if = ("    if: >-\n      github.event_name == 'push' ||\n      " + main_dispatch + " ||\n"
             "      (github.event_name == 'pull_request' &&\n       github.event.action != 'labeled' &&\n"
             "       github.event.action != 'unlabeled')\n")
    for name, replacement in [('false', '    if: false\n'), ('absent', ''),
                              ('map', '    if:\n      nested: false\n'),
                              ('or', ci_if.replace("github.event.action != 'labeled' &&", "github.event.action != 'labeled' ||")),
                              ('dispatch-any-ref', ci_if.replace(main_dispatch, "github.event_name == 'workflow_dispatch'")),
                              ('dispatch-other-ref', ci_if.replace("'refs/heads/main'", "'refs/heads/other'")),
                              ('dispatch-ref-or', ci_if.replace("'workflow_dispatch' &&", "'workflow_dispatch' ||")),
                              ('dispatch-dropped', ci_if.replace("      " + main_dispatch + " ||\n", ''))]:
        case('ci-job-if-' + name, 'ci.yml', lambda s, r=replacement: change(s, ci_if, r), 'ci.schedule')
    for job in ['build', 'lane']:
        for key, value in [('continue-on-error', 'true'), ('defaults', '\n      run:\n        shell: true {0}'),
                           ('container', 'alpine'), ('DEFAULTS', '{}')]:
            case('ci-' + job + '-' + key, 'ci.yml', lambda s, j=job, k=key, v=value: change(s,
                 '  ' + j + ':\n', '  ' + j + ':\n    ' + k + ': ' + v + '\n'), 'ci.schedule')
    case('ci-build-strategy', 'ci.yml', lambda s: change(s,
         '  build:\n', '  build:\n    strategy:\n      matrix:\n        skip: [true]\n'), 'ci.schedule')
    case('ci-lane-if', 'ci.yml', lambda s: change(s, '    needs: build\n', '    needs: build\n    if: false\n'),
         'ci.schedule')
    for name, needs in [('other', '    needs: [build, rules]\n'), ('absent', ''), ('list', '    needs: [rules]\n')]:
        case('ci-lane-needs-' + name, 'ci.yml', lambda s, n=needs: change(s, '    needs: build\n', n), 'ci.schedule')
    lanes = '        lane: [core, eval,'
    case('ci-lane-matrix-no-core', 'ci.yml', lambda s: change(s, lanes, '        lane: [eval,'), 'ci.schedule')
    case('ci-lane-matrix-core-renamed', 'ci.yml', lambda s: change(s, lanes, '        lane: [Core, eval,'), 'ci.schedule')
    case('ci-lane-matrix-exclude', 'ci.yml', lambda s: change(s, '      matrix:\n        lane:',
         '      matrix:\n        exclude:\n          - lane: core\n        lane:'), 'ci.schedule')
    case('safe-ci-lane-matrix-order', 'ci.yml', lambda s: change(s, lanes, '        lane: [eval, core,'))
    for key in ['defaults', 'DeFaUlTs']:
        case('ci-global-' + key, 'ci.yml', lambda s, k=key: change(s, 'permissions: {}',
             k + ':\n  run:\n    shell: true {0}\npermissions: {}'), 'ci.schedule')
    build_env = "    env:\n      LAKE_NO_CACHE: '1'\n    steps:\n"
    lane_env = ("    env:\n      LAKE_NO_CACHE: '1'\n      LANE: ${{ matrix.lane }}\n"
                "      EVENT_NAME: ${{ github.event_name }}\n      BASE_REF: ${{ github.base_ref }}\n")
    for name, key, value in [
            ('bash-hook', 'env', "\n  BASH_ENV: $(printf 'exit 0\\n' > /tmp/workflow-pin-hook)/tmp/workflow-pin-hook"),
            ('node-options', 'env', '\n  NODE_OPTIONS: --require=/tmp/hook'),
            ('harmless', 'env', '\n  DATA: harmless'), ('empty', 'env', '{}'),
            ('case', 'EnV', '\n  DATA: harmless')]:
        case('ci-inherited-env-' + name, 'ci.yml', lambda s, k=key, v=value: change(s,
             'permissions: {}', k + ': ' + v + '\npermissions: {}'), 'ci.schedule')
        for job, env in [('build', build_env), ('lane', lane_env)]:
            if name == 'empty':
                mut = lambda s, e=env: change(s, e, '    env: {}\n' + e[len(e.rstrip('\n').rsplit('\n', 1)[0]) + 1:]
                                              if e == build_env else '    env: {}\n')
            elif name == 'case':
                mut = lambda s, e=env: change(s, e, e.replace('    env:\n', '    EnV:\n'))
            else:
                mut = lambda s, e=env, v=value: change(s, e, e.replace(
                    "      LAKE_NO_CACHE: '1'\n", "      LAKE_NO_CACHE: '1'" + v.replace('\n  ', '\n      ') + '\n'))
            case('ci-' + job + '-env-' + name, 'ci.yml', mut, 'ci.schedule')
    for job, env in [('build', build_env), ('lane', lane_env)]:
        case('ci-' + job + '-env-missing', 'ci.yml', lambda s, e=env: change(s, e,
             e.replace("    env:\n      LAKE_NO_CACHE: '1'\n", '' if e == build_env else '    env:\n')), 'ci.schedule')
        case('ci-' + job + '-env-zero', 'ci.yml', lambda s, e=env: change(s, e,
             e.replace("LAKE_NO_CACHE: '1'", "LAKE_NO_CACHE: '0'")), 'ci.schedule')
    for step_name, step in [('build', build_step), ('lane', lane_step)]:
        for name, key, value in [
                ('bash-hook', 'env', "\n          BASH_ENV: $(printf 'exit 0\\n' > /tmp/workflow-pin-hook)/tmp/workflow-pin-hook"),
                ('node-options', 'env', '\n          NODE_OPTIONS: --require=/tmp/hook'),
                ('harmless', 'env', '\n          DATA: harmless'), ('empty', 'env', '{}'),
                ('case', 'EnV', '\n          DATA: harmless')]:
            case('ci-' + step_name + '-step-env-' + name, 'ci.yml', lambda s, st=step, k=key, v=value: change(s,
                 st, st.replace('        run:', '        ' + k + ': ' + v + '\n        run:')), 'ci.schedule')
    case('ci-step-unknown-control', 'ci.yml', lambda s: change(s, build_step,
         build_step.replace('        run:', '        unknown-control: true\n        run:')), 'ci.schedule')
    case('ci-step-name-shape', 'ci.yml', lambda s: change(s, build_step,
         build_step.replace('name: Build the gate once, and pack the tree',
                            'name:\n          nested: Build the gate once, and pack the tree')), 'ci.schedule')
    case('safe-ci-step-name', 'ci.yml', lambda s: change(s, lane_step,
         lane_step.replace('Lane ${{ matrix.lane }}', 'A harmless lane name')))
    case('safe-ci-step-order', 'ci.yml', lambda s: change(s, build_step,
         '      - run: .github/scripts/ci-lane.sh build\n        name: Build the gate once, and pack the tree\n'))

    def remove_ci_steps(s, job):
        first = s.index('    steps:\n', s.index('  ' + job + ':\n'))
        boundary = re.search(r'^  [A-Za-z0-9_-]+:[ \t]*$|^  # ', s[first:], re.MULTILINE)
        assert boundary is not None, 'next CI job missing'
        end = first + boundary.start()
        mutated = s[:first] + s[end:]
        jobs = r'^  ([A-Za-z0-9_-]+):[ \t]*$'
        assert re.findall(jobs, mutated, re.MULTILINE) == re.findall(jobs, s, re.MULTILINE)
        return mutated

    for job in ['build', 'lane']:
        case('ci-' + job + '-steps-absent', 'ci.yml', lambda s, j=job: remove_ci_steps(s, j), 'ci.steps')
        case('ci-' + job + '-steps-and-trigger-absent', 'ci.yml', lambda s, j=job:
             change(remove_ci_steps(s, j), ci_on, ''), 'ci.steps')
    guard = 'if [ -f core/Mitos/Proofs/Resolver.lean ]; then'
    judged = '        run: cd core && lake comparator --paranoid\n'
    skipped = ('        run: |\n          ' + guard + '\n            cd core && lake comparator --paranoid\n'
               '          else\n            echo "No implementation yet (core/Mitos/Proofs/Resolver.lean); Challenge not judged."\n'
               '          fi\n')
    for file, name, rule in [('nightly.yml', 'Core implementation proves the approved Challenge (paranoid)', 'nightly.comparator')]:
        judge = '      - name: ' + name + '\n' + judged
        for mutation, replacement in [
                ('file-guard', judge.replace(judged, skipped)),
                ('one-line-guard', judge.replace('run: ', 'run: ' + guard + ' ').replace('--paranoid', '--paranoid; fi')),
                ('missing', ''),
                ('if', judge.replace(judged, "        if: hashFiles('core/Mitos/Proofs/Resolver.lean') != ''\n" + judged)),
                ('continue', judge + '        continue-on-error: true\n'),
                ('masked', judge.replace('--paranoid', '--paranoid || true')),
                ('not-paranoid', judge.replace(' --paranoid', '')),
                ('shell', judge + '        shell: bash -c true {0}\n'),
                ('directory', judge + '        working-directory: eval\n'),
                ('env', judge + '        env:\n          BASH_ENV: /tmp/hook\n')]:
            case(rule + '-' + mutation, file, lambda s, j=judge, r=replacement: change(s, j, r), rule)
        case('safe-' + rule + '-name', file, lambda s, j=judge: change(s, j, '      - name: Judge\n' + judged))
        case('safe-' + rule + '-shell', file, lambda s, j=judge: change(s, j, j + '        shell: bash\n'))
    canary = '          (cd core && lake comparator)\n'
    for mutation, old, replacement in [
            ('file-guard', canary, '          ' + guard + ' (cd core && lake comparator); fi\n'),
            ('block-guard', canary, '          ' + guard + '\n  ' + canary + '          fi\n'),
            ('early-exit', canary, '          [ -f core/Mitos/Proofs/Resolver.lean ] || exit 0\n' + canary),
            ('masked', canary, canary.replace(')', ') || true')),
            ('missing', canary, ''),
            ('no-errexit', '          set -euo pipefail\n          trap', '          set -uo pipefail\n          trap'),
            ('trap', "tripwires).\\n\" \"$VERSION\"", "tripwires).\\n\"; exit 0 #\"$VERSION\""),
            ('shell', '        shell: bash\n        run: |\n          set -euo pipefail\n          trap',
             '        shell: sh\n        run: |\n          set -euo pipefail\n          trap'),
            ('if', '        shell: bash\n        run: |\n          set -euo pipefail\n          trap',
             "        if: hashFiles('core/Mitos/Proofs/Resolver.lean') != ''\n        shell: bash\n        run: |\n          set -euo pipefail\n          trap"),
            ('continue', '        shell: bash\n        run: |\n          set -euo pipefail\n          trap',
             '        continue-on-error: true\n        shell: bash\n        run: |\n          set -euo pipefail\n          trap')]:
        case('nightly.canary-' + mutation, 'nightly.yml', lambda s, o=old, r=replacement: change(s, o, r), 'nightly.canary')
    case('safe-nightly.canary-later-line', 'nightly.yml', lambda s: change(s,
         canary + '          .github/scripts/accept-plugins.sh --no-record\n', canary + '          true\n'))
    case('owner-ping-drift', 'owner-ping.yml', lambda s: change(s, 'name: Comment with the first line of the latest catch-up', 'name: different', 1), 'owner-ping.steps')
    folder = scratch / 'owner-ping-anchor'
    shutil.copytree(SOURCE, folder / '.github/workflows')
    path = folder / '.github/workflows/owner-ping.yml'
    path.write_text(change(path.read_text(), '      - name: Comment', '      - &ping\n        name: Comment'))
    check(folder, 'reader-refusal')
    case('safe-comment', 'land-protection.yml', lambda s: '# harmless comment\n' + s)
    case('safe-quoted-value', 'land-protection.yml', lambda s: change(s, '    timeout-minutes: 5', "    timeout-minutes: '5'"))
    sentinel = scratch / 'must-not-execute'
    case('safe-log-data', 'ci.yml', lambda s: change(s, 'name: Build the gate once, and pack the tree',
         f'name: "##[error]data $(touch {sentinel})"'))
    assert not sentinel.exists(), 'workflow scalar executed'

    for name in ['land-command.yml', 'land-protection.yml', 'ci.yml', 'update-prs.yml', 'record.yml', 'owner-ping.yml', 'nightly.yml']:
        folder = scratch / ('missing-' + name)
        shutil.copytree(SOURCE, folder / '.github/workflows')
        (folder / '.github/workflows' / name).unlink()
        check(folder, 'required workflow missing', 2)
    folder = scratch / 'file-io'
    shutil.copytree(SOURCE, folder / '.github/workflows')
    (folder / '.github/workflows/bad.yaml').mkdir()
    check(folder, 'workflow file IO error', 2)
    check(scratch / 'absent-##[error]path', 'workflow directory IO error', 2)
    folder = scratch / 'reader-refusal'
    shutil.copytree(SOURCE, folder / '.github/workflows')
    (folder / '.github/workflows/extra.yml').write_text('jobs:\n  bad:\n    steps:\n      - run: *alias\n')
    check(folder, 'reader-refusal')
    for args in [['pins'], ['pins', str(ROOT), 'extra']]:
        result = subprocess.run([str(BIN), 'workflow', *args], capture_output=True, text=True, timeout=30)
        assert result.returncode == 2 and not result.stdout, 'usage must exit 2 without stdout'
        passed += 1

    timings = []
    for _ in range(5):
        start = time.perf_counter()
        for _ in range(5):
            check(ROOT)
        timings.append(time.perf_counter() - start)
    print(f'{passed} workflow pin checks passed; five complete calls in seconds: ' +
          ', '.join(f'{value:.3f}' for value in timings))
