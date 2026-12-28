module

public import Mitos.Core

@[expose] public section

namespace Models.DeployBinding

/-- A text and the text of the file before it. -/
abbrev Place : Type := String × String

def Place.field (name : String) (p : Place) : Mitos.Field := ⟨name, .after p.1 p.2, p.2⟩

/-- The golden fact of a workload's program. No type has a key. -/
def runs (environment workload program : Place) : Mitos.GoldenFact where
  obs := ⟨"deploy.workload",
    [environment.field "environment", workload.field "workload", program.field "program"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of an item that points a key to a service. -/
def binds (environment workload key service : Place) : Mitos.GoldenFact where
  obs := ⟨"deploy.binding",
    [environment.field "environment", workload.field "workload", key.field "key",
      service.field "service"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of an item whose target is not a plain service. -/
def missesItem (environment workload key at_ : Place) : Mitos.GoldenFact where
  obs := ⟨"deploy.binding-gap",
    [environment.field "environment", workload.field "workload", key.field "key", at_.field "at"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- The golden fact of a line that the form does not have, below a supported environment and workload. -/
def missesEntry (environment workload at_ : Place) : Mitos.GoldenFact where
  obs := ⟨"deploy.binding-gap",
    [environment.field "environment", workload.field "workload", at_.field "at"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- The golden fact of a file that looks like the form and is not. -/
def missesFile (at_ : Place) : Mitos.GoldenFact where
  obs := ⟨"deploy.binding-gap", [at_.field "at"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- A file that says what a workload runs, with a comment, a blank line and no last line end. -/
def runsProgram : Mitos.GoldenFile where
  file := "# deployed by hand\nenvironment: production\n\nworkload: checkout\n  # the Go main package\nprogram: example.test/shop/cmd/checkout"
  facts :=
    [ runs ("# deployed by hand\nenvironment: ", "production")
        ("# deployed by hand\nenvironment: production\n\nworkload: ", "checkout")
        ("# deployed by hand\nenvironment: production\n\nworkload: checkout\n  # the Go main package\nprogram: ", "example.test/shop/cmd/checkout") ]

/-- Two items. Each service belongs to the key above it. -/
def twoBindings : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: STATUS_ADDR\n    service: north\n  - name: AUDIT_ADDR\n    service: south\n"
  facts :=
    [ binds ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ", "STATUS_ADDR")
        ("environment: production\nworkload: checkout\nenv:\n  - name: STATUS_ADDR\n    service: ", "north"),
      binds ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: STATUS_ADDR\n    service: north\n  - name: ", "AUDIT_ADDR")
        ("environment: production\nworkload: checkout\nenv:\n  - name: STATUS_ADDR\n    service: north\n  - name: AUDIT_ADDR\n    service: ", "south") ]

/-- One key with two services, and one binding twice. Each item is read. -/
def sameKeyTwice : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: ADDR\n    service: north\n  - name: ADDR\n    service: south\n  - name: ADDR\n    service: north\n"
  facts :=
    [ binds ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ", "ADDR")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ADDR\n    service: ", "north"),
      binds ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ADDR\n    service: north\n  - name: ", "ADDR")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ADDR\n    service: north\n  - name: ADDR\n    service: ", "south"),
      binds ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ADDR\n    service: north\n  - name: ADDR\n    service: south\n  - name: ", "ADDR")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ADDR\n    service: north\n  - name: ADDR\n    service: south\n  - name: ADDR\n    service: ", "north") ]

/-- Comments between the lines of an item, with characters of more than one byte. -/
def bytesNotCharacters : Mitos.GoldenFile where
  file := "# é\nenvironment: production\nworkload: checkout\nenv:\n  - name: STATUS_ADDR\n# 北\n\n    # north — for now\n    service: north\n"
  facts :=
    [ binds ("# é\nenvironment: ", "production")
        ("# é\nenvironment: production\nworkload: ", "checkout")
        ("# é\nenvironment: production\nworkload: checkout\nenv:\n  - name: ", "STATUS_ADDR")
        ("# é\nenvironment: production\nworkload: checkout\nenv:\n  - name: STATUS_ADDR\n# 北\n\n    # north — for now\n    service: ", "north") ]

/-- Items without a plain service leave the other items alone. -/
def itemGaps : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    service: north\n    port: 50051\n  - name: E\n    service: \"north\"\n  - name: F\n    service: north # for now\n  - name: G\n    service: south\n"
  facts :=
    [ missesItem ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: ", "A")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    ", "value:"),
      missesItem ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: ", "B")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    ", "valueFrom:"),
      missesItem ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: ", "C")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: ", "C"),
      missesItem ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: ", "D")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    ", "service:"),
      missesItem ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    service: north\n    port: 50051\n  - name: ", "E")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    service: north\n    port: 50051\n  - name: E\n    ", "service:"),
      missesItem ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    service: north\n    port: 50051\n  - name: E\n    service: \"north\"\n  - name: ", "F")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    service: north\n    port: 50051\n  - name: E\n    service: \"north\"\n  - name: F\n    ", "service:"),
      binds ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    service: north\n    port: 50051\n  - name: E\n    service: \"north\"\n  - name: F\n    service: north # for now\n  - name: ", "G")
        ("environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: north:50051\n  - name: B\n    valueFrom:\n      configMapKeyRef:\n        name: addresses\n        key: b\n  - name: C\n  - name: D\n    service: north\n    port: 50051\n  - name: E\n    service: \"north\"\n  - name: F\n    service: north # for now\n  - name: G\n    service: ", "south") ]

/-- Lines after the first two that the form does not have. -/
def entryGaps : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nreplicas: 3\nports:\n  - 50051\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "replicas:"),
      missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nreplicas: 3\n", "ports:") ]

/-- A file says one of the two, not both. -/
def programAndEnv : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nprogram: example.test/a\nenv:\n  - name: ADDR\n    service: north\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "program:"),
      missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\nprogram: example.test/a\n", "env:") ]

/-- A quote that an item leaves open can hold the items below it. -/
def openQuote : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: A\n    value: \"\n  - name: B\n    service: north\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "env:") ]

/-- An item that gives its key twice. -/
def keyNamedAgain : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: A\n    name: B\n    service: north\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "env:") ]

/-- A key that goes on in the next line is another key. -/
def keyGoesOn : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: A\n      x: 1\n    service: north\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "env:") ]

/-- Each line has two quotes, and the second of the first line is still open. -/
def quotesInPairs : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: A\n    a\"b: \"\n  - name: B\n    service: north\n  - name: C\n    \" # \"\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "env:") ]

/-- An alias can be the key `name`. -/
def aliasAsKey : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: A\n    x: &k name\n  - name: B\n    *k : C\n    service: north\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "env:") ]

/-- `env` without an item. -/
def noItems : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n"
  facts :=
    [ missesEntry ("environment: ", "production")
        ("environment: production\nworkload: ", "checkout")
        ("environment: production\nworkload: checkout\n", "env:") ]

/-- A workload that goes on in the next line is another workload, so the file has none. -/
def workloadGoesOn : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\n  canary\nprogram: example.test/a\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- A second document can name another environment. -/
def secondDocument : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nprogram: example.test/a\n---\nenvironment: staging\nworkload: checkout\nprogram: example.test/a\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- A file that names a workload and says nothing about it. -/
def onlyTheHead : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- The two lines in the other order. -/
def otherOrder : Mitos.GoldenFile where
  file := "workload: checkout\nenvironment: production\nprogram: example.test/a\n"
  facts :=
    [ missesFile ("workload: checkout\n", "environment") ]

/-- Quoted keys and values. -/
def quotedKeys : Mitos.GoldenFile where
  file := "\"environment\": \"production\"\n\"workload\": \"checkout\"\nprogram: example.test/a\n"
  facts :=
    [ missesFile ("\"", "environment") ]

/-- Flow style. -/
def flowStyle : Mitos.GoldenFile where
  file := "{environment: production, workload: checkout, program: example.test/a}\n"
  facts :=
    [ missesFile ("{", "environment") ]

/-- YAML 1.1 reads `on` as true. -/
def notText : Mitos.GoldenFile where
  file := "environment: On\nworkload: checkout\nprogram: example.test/a\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- A template can add any line, so nothing that the file says is sure. -/
def template : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nenv:\n  - name: A\n    service: north\n    {{- include \"shop.env\" . }}\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- Some YAML readers refuse a line with only a tab. -/
def onlyATab : Mitos.GoldenFile where
  file := "environment: production\n\t\nworkload: checkout\nprogram: example.test/a\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- CRLF line ends. -/
def crlfLines : Mitos.GoldenFile where
  file := "environment: production\r\nworkload: checkout\r\nprogram: example.test/a\r\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- A YAML 1.1 reader ends the comment at U+2028 and reads a second program. -/
def hiddenLineEnd : Mitos.GoldenFile where
  file := "environment: production\nworkload: checkout\nprogram: example.test/a\n# \u2028program: example.test/b\n"
  facts :=
    [ missesFile ("", "environment") ]

/-- Another kind of file that holds both words. -/
def prose : Mitos.GoldenFile where
  file := "description: the environment — é — of a workload\n"
  facts :=
    [ missesFile ("description: the ", "environment") ]

/-- Words that only contain the two. -/
def otherWords : Mitos.GoldenFile where
  file := "environments: production\nworkload: checkout\nworkload-environment: x\n"
  facts := []

/-- A file with one of the words. -/
def unrelated : Mitos.GoldenFile where
  file := "kind: Deployment\nmetadata:\n  name: checkout\n  environment: production\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden :=
    [ runsProgram,
      twoBindings,
      sameKeyTwice,
      bytesNotCharacters,
      itemGaps,
      entryGaps,
      programAndEnv,
      openQuote,
      keyNamedAgain,
      keyGoesOn,
      quotesInPairs,
      aliasAsKey,
      noItems,
      workloadGoesOn,
      secondDocument,
      onlyTheHead,
      otherOrder,
      quotedKeys,
      flowStyle,
      notText,
      template,
      onlyATab,
      crlfLines,
      hiddenLineEnd,
      prose,
      otherWords,
      unrelated ]

end Models.DeployBinding
