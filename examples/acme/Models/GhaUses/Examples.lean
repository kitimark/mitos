module

public import Mitos.Core

@[expose] public section

namespace Models.GhaUses

/-- A job's `uses` and a step's, with the same key in `with` and `env`, which are not read. -/
def wholeWorkflow : Mitos.GoldenFile where
  file := "name: ci\non: push\njobs:\n  call:\n    uses: octo-org/shared/.github/workflows/build.yml@v1\n    with:\n      uses: not/read@v1\n  build:\n    runs-on: ubuntu-24.04\n    env:\n      uses: not/read@v2\n    steps:\n      - uses: actions/checkout@v4\n      - name: Go\n        uses: actions/setup-go@v5\n        with:\n          uses: not/read@v3\n          go-version: '1.24'\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "octo-org/shared/.github/workflows/build.yml@v1" },
        span := .after "name: ci\non: push\njobs:\n  call:\n    uses: "
          "octo-org/shared/.github/workflows/build.yml@v1",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "name: ci\non: push\njobs:\n  call:\n    uses: octo-org/shared/.github/workflows/build.yml@v1\n    with:\n      uses: not/read@v1\n  build:\n    runs-on: ubuntu-24.04\n    env:\n      uses: not/read@v2\n    steps:\n      - uses: "
          "actions/checkout@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/setup-go@v5" },
        span := .after "name: ci\non: push\njobs:\n  call:\n    uses: octo-org/shared/.github/workflows/build.yml@v1\n    with:\n      uses: not/read@v1\n  build:\n    runs-on: ubuntu-24.04\n    env:\n      uses: not/read@v2\n    steps:\n      - uses: actions/checkout@v4\n      - name: Go\n        uses: "
          "actions/setup-go@v5",
        scope := .build } ]

def commentedOutLine : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      # - uses: commented/out@v1\n      - run: echo hi\n"
  facts := []

def quotedValues : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - uses: \"actions/checkout@v4\"\n      - uses: 'actions/cache@v4'\n      - uses: \"./.github/actions/setup\"\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - uses: \""
          "actions/checkout@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/cache@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - uses: \"actions/checkout@v4\"\n      - uses: '"
          "actions/cache@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "./.github/actions/setup" },
        span := .after "jobs:\n  a:\n    steps:\n      - uses: \"actions/checkout@v4\"\n      - uses: 'actions/cache@v4'\n      - uses: \""
          "./.github/actions/setup",
        scope := .build } ]

def blockScalarIsText : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - run: |\n          uses: fake/one@v1\n            - uses: fake/two@v1\n      - uses: actions/checkout@v4\n      - run: >-\n          uses: fake/three@v1\n      - uses: actions/cache@v4\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - run: |\n          uses: fake/one@v1\n            - uses: fake/two@v1\n      - uses: "
          "actions/checkout@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/cache@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - run: |\n          uses: fake/one@v1\n            - uses: fake/two@v1\n      - uses: actions/checkout@v4\n      - run: >-\n          uses: fake/three@v1\n      - uses: "
          "actions/cache@v4",
        scope := .build } ]

def sameIndentSequence : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n    - uses: actions/checkout@v4\n    - name: Go\n      uses: actions/setup-go@v5\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "jobs:\n  a:\n    steps:\n    - uses: "
          "actions/checkout@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/setup-go@v5" },
        span := .after "jobs:\n  a:\n    steps:\n    - uses: actions/checkout@v4\n    - name: Go\n      uses: "
          "actions/setup-go@v5",
        scope := .build } ]

def commentsAfterValue : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - uses: actions/checkout@v4 # pinned\n      - uses: actions/cache@v4#frag\n      - uses: \"actions/setup-go@v5\"   # quoted\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - uses: "
          "actions/checkout@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/cache@v4#frag" },
        span := .after "jobs:\n  a:\n    steps:\n      - uses: actions/checkout@v4 # pinned\n      - uses: "
          "actions/cache@v4#frag",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/setup-go@v5" },
        span := .after "jobs:\n  a:\n    steps:\n      - uses: actions/checkout@v4 # pinned\n      - uses: actions/cache@v4#frag\n      - uses: \""
          "actions/setup-go@v5",
        scope := .build } ]

def charOffsetNotByteOffset : Mitos.GoldenFile where
  file := "# é\njobs:\n  a:\n    steps:\n      - name: é\n        uses: ./.github/actions/é\n      - uses: actions/checkout@v4\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "./.github/actions/é" },
        span := .after "# é\njobs:\n  a:\n    steps:\n      - name: é\n        uses: "
          "./.github/actions/é",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "# é\njobs:\n  a:\n    steps:\n      - name: é\n        uses: ./.github/actions/é\n      - uses: "
          "actions/checkout@v4",
        scope := .build } ]

def flowIsNotRead : Mitos.GoldenFile where
  file := "jobs: {a: {steps: [{uses: actions/checkout@v4}]}}\n"
  facts := []

def anchorAndAliasAreNotRead : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - uses: &checkout actions/checkout@v4\n      - uses: *checkout\n      - uses: !!str actions/cache@v4\n"
  facts := []

def blockScalarValueIsNotRead : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - uses: >-\n          actions/checkout@v4\n      - uses: |\n          actions/cache@v4\n"
  facts := []

def escapesAreNotRead : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - uses: \"actions/\\x63heckout@v4\"\n      - uses: 'it''s/odd@v1'\n      - uses: \"\"\n      - uses: \"unclosed/quote@v1\n"
  facts := []

def crlfLines : Mitos.GoldenFile where
  file := "jobs:\r\n  a:\r\n    steps:\r\n      - uses: actions/checkout@v4\r\n      - uses: \"actions/cache@v4\"\r\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "jobs:\r\n  a:\r\n    steps:\r\n      - uses: "
          "actions/checkout@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/cache@v4" },
        span := .after "jobs:\r\n  a:\r\n    steps:\r\n      - uses: actions/checkout@v4\r\n      - uses: \""
          "actions/cache@v4",
        scope := .build } ]

def emptyValueIsNotRead : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - uses:\n      - uses: # nothing\n      - uses:   \n"
  facts := []

def onlyJobsAndStepsAreRead : Mitos.GoldenFile where
  file := "uses: top/level@v1\nname: x\nother:\n  jobs:\n    a:\n      uses: nested/jobs@v1\njobs:\n  a:\n    strategy:\n      matrix:\n        uses: matrix/value@v1\n    steps:\n      - name: x\n        with:\n          uses: with/value@v1\n  b:\n    uses: ./.github/workflows/b.yml\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "./.github/workflows/b.yml" },
        span := .after "uses: top/level@v1\nname: x\nother:\n  jobs:\n    a:\n      uses: nested/jobs@v1\njobs:\n  a:\n    strategy:\n      matrix:\n        uses: matrix/value@v1\n    steps:\n      - name: x\n        with:\n          uses: with/value@v1\n  b:\n    uses: "
          "./.github/workflows/b.yml",
        scope := .build } ]

def keyMustBeExactlyUses : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - uses: actions/checkout@v4\n      - reuses: other/action@v1\n      - uses-not: other/action@v2\n      - \"uses\": other/action@v3\n      - uses : other/action@v4\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - uses: "
          "actions/checkout@v4",
        scope := .build } ]

def blockKeepsDeeperLinesOnly : Mitos.GoldenFile where
  file := "jobs:\n  a:\n    steps:\n      - run: |\n          echo one\n      - uses: actions/checkout@v4\n    runs-on: ubuntu-24.04\n  b:\n    steps:\n      - name: |\n          text\n        uses: actions/cache@v4\n"
  facts :=
    [ { kind := .requires, ident := { kind := "gha-uses", key := "actions/checkout@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - run: |\n          echo one\n      - uses: "
          "actions/checkout@v4",
        scope := .build },
      { kind := .requires, ident := { kind := "gha-uses", key := "actions/cache@v4" },
        span := .after "jobs:\n  a:\n    steps:\n      - run: |\n          echo one\n      - uses: actions/checkout@v4\n    runs-on: ubuntu-24.04\n  b:\n    steps:\n      - name: |\n          text\n        uses: "
          "actions/cache@v4",
        scope := .build } ]

def model.examples : Mitos.ModelExamples where
  golden :=
    [ wholeWorkflow,
      commentedOutLine,
      quotedValues,
      blockScalarIsText,
      sameIndentSequence,
      commentsAfterValue,
      charOffsetNotByteOffset,
      flowIsNotRead,
      anchorAndAliasAreNotRead,
      blockScalarValueIsNotRead,
      escapesAreNotRead,
      crlfLines,
      emptyValueIsNotRead,
      onlyJobsAndStepsAreRead,
      keyMustBeExactlyUses,
      blockKeepsDeeperLinesOnly ]

end Models.GhaUses
