# Checks that say something else now

For each group: what the check said, what it says now, and why that is right. A check whose text only moved is not here.

## Direct

| Before | Now | Why |
|---|---|---|
| A function that puts a value into a variable "leads to" it | `hook.Set` does not lead to `hook.one`, `hook.Run` does | `Set` only stores it. `Run` is what calls it |
| A method of an interface is a step of a way, and counts as unsure | It is no step. The way goes from the call to the method that runs | The interface runs nothing, so it was counted twice |
| `uses Square.area` lists a call on `Circle`, which is another class | It lists who can call this one. `--signature` has the other one | No `Circle` is a `Square`. Both only need one signature |
| With `--in store`, a function of another folder counts, since its name fits | It does not | The file of each declaration is known now |
| With `--in disk/more.go`, each function of the folder counts | Only those of the file | The same |
| A name that only a test has is "not read" | It has an answer, and the basis says "with tests" | A name that nothing else has is looked for in the tests too |
| A use of a type is missing in `ask --direct` | `testing.T` and `pay.Payer` are in it | The code names them |
| A test that does not compile opens an answer with "no test of the module is read" | It opens it with the file and the import that is missing | Only that package is unknown |

## Ends

| Before | Now | Why |
|---|---|---|
| A request in Go is "not known", with the place | `GET /{prefix}/api/v1/rules`, and whether somebody serves it | The address is followed as a value. What is not known of it is `{prefix}` |
| `http.get` and `https.request` of Node are "not read" | The operation | Rows for these clients |
| `srv.Proxy`, which makes a reverse proxy, is open | `srv.Front`, which serves with it, leads to `ReverseProxy.ServeHTTP` | To make one sends nothing. The proxy itself sends what comes to it |

## Connect

| Before | Now | Why |
|---|---|---|
| Who makes a handler or a client "leads to" it and is led to | Only who runs it | `hand.New` makes a client and sends nothing |
| A client whose address another function gets is open | It sends its operation if that function changes nothing, and the other one if it does | The change is a store, and the values have it. Each has a case |
| A constructor that is stored is open | The operation leads to the handler | A stored function is a value like any other |
| A function that only code outside can give: "can be missing" | "none in the code that was read", and the sentence says what only code outside gives | Nothing of the project is missing. The reason is the same |
| "whose name is computed", "changes what serves", "serves each operation that nothing else serves" | "serves operations that are not known" | One sentence for one reason. The answer is as open as before |

## Library

| Before | Now | Why |
|---|---|---|
| `NewReader`, which gives back an `io.Reader`, leads to its `Read` | It does not, and `Read` still leads back to `R.Read` | It calls nothing. Who reads from it does |
| A variable with a `RoundTripper` leads to its method | `Fetch`, which sends with it, does | A variable runs nothing |
| `fmt.Println` of a message that `protoc` made does not lead to its `String` | It does | It runs. The old answer was a choice that the README named |
| `AskOther` does not lead to `kept` | It does | `other.Give` calls `last.Kept.Go`, and that runs it. The old answer was a wrong "no" |

## Callers

What each caller leads to was compared with what Go runs.

| Before | Now | Why |
|---|---|---|
| Where `Run` also keeps what it gets, `A` leads to what `B` gave | `A` leads to its own only | What `B` gave can run later, and not because of `A` |
| Where `Run` only keeps it, `A` leads to both | To none | Nothing runs |
| Who makes an iterator leads to the bodies of its loops | Only who loops over it | To make one runs no body |
| Two callers of one interface are told apart | The function of the other one is there as `fits`, or in the line about what only a library leads to | Code outside can have a type behind the interface, and it can keep one function and run it when somebody else calls. The same for `errgroup` |
| The parameter `Run(f)` is a step of a way | It is none, and `uses` still has it | A person sees `Run` and then `y` |
| Who stores a function leads to it | It does not | To store it runs nothing |

## Hidden

| Before | Now | Why |
|---|---|---|
| A walk in TypeScript says at most "as far as TypeScript resolves" | It can say "none" | It follows values, and a cast does not change a value. The suite asks now that the hidden use is in the list of such an answer |
| `web/a.pick` to `x.b` is not known | "yes", and the step to `page` only can be | `pick` runs what it is given, and `page` is a function that can be given |

## First, Names, Spelled

| Before | Now | Why |
|---|---|---|
| A question with a name that two or three things have ends with "Which one?" | It answers for each | Nobody has to ask again. With `--to` it still asks back |
| `uses` starts each reader | It starts the reader of the language that declares the name, and says where else the word is | No code of one language names a thing of another one. A walk still needs all |
| A walk in TypeScript says that it "took Go, TypeScript or JavaScript", and why Lean is not read | The basis says "no code of Go, since this comes to no operation" | TypeScript meets the other languages only at an operation, a topic or a [[link]]. A walk that comes to none does not read them |
| With `--in` a folder of another language, `uses` says "can be" | "none" | The same |

## Acme, Holes, GoBroken

| Before | Now | Why |
|---|---|---|
| `kept.New`, which names a publisher, is open | It does not lead to the topic | It does not call it |
| `fmt.Println(v.pub)` opens an answer | It does not. A hook of `net/http/httptrace` does | `fmt` prints a function and never calls it |
| A server whose start is handed on is open | The operation leads to the handler | The value is followed |
| `healthClient.Check`, code of a library, is in the answer | `north.healthy`, which calls it, is | An answer lists no code of a library. A question can be about one: `ask fmt.Println --back` |
| "is complete" and "leads to" ask for the exit code 0 | They read the answer | An open answer ends with 0 too, so the checks had looked at nothing. 98 of 608 were red by it |
| An import that is not found opens each answer of its module | It opens what the package with that import can come to | Nobody else imports it. `Programs` asks for it |
| `p.main` to a function of `far`, which does not compile and which `p` does not import, is open | "no". A program that imports `far` is open | Go runs no package that the program does not import |
| With a `go.work` that cannot be read, who calls `alone.help` is open | It is closed | Each module is read by itself then, and Go lets only the same package name `help` |

## Operations

| Before | Now | Why |
|---|---|---|
| `uses operation:X` lists the generated client next to its callers | The callers. The generated client has a line of its own | Nobody edits generated code. Who calls it is what a person wants to know |
| `uses f` lists who calls `f` out of a list of functions | It says in which result or variable `f` is a value, and that `--signature` has who calls it there. The question to etcd about `passIRRLeaseCheckpoint` ("What has to change with this function?") asks with `--signature` now. What it must find is the same | The line of the call has no name of `f`. To find it takes as long as a walk |

## TypeScript

| Before | Now | Why |
|---|---|---|
| `value.loose`, which nobody calls, reaches each function that is a value somewhere | It has the sentence about what code outside can give it | Each function is as likely as any other. A list of them says nothing |
| `uses b.e` has `runAll` under "the same signature" | `uses b.e --signature` has it as a user | It calls `e` out of a list. That is a call that has to change, and no function of the same kind |
| The function without a name in `ctx.tshd.getApp = () => 2` is a thing with the same signature | `story.Story` is a user, with this line | It is the same line |
| What only code outside can do counts as a reason that opens an answer | It stands after "unless" | No edit of this repository follows from it |
| The generated client of an operation is `KeysClient.sync` | `IKeysClient.sync` stands there too | The interface is generated as well, and a change of the operation changes both |
| `uses KeysClient.getAPIKey --signature` has `byDeclaration`, which takes the client of another version | It has not | Both methods have one shape, but no code gives this client there |
| `nice-grpc` that is not installed: "this client of gRPC is not read" | "imports nice-grpc, which is not found" | It says what to do. The same without the packages of protobuf-ts |
| `import { m } from "./gone"` and a call of `m` is complete, since no gRPC is near | It is open | The file can have any code |
| A route that no code names ends with "it is not known if anything is named so" | It has an answer: no code that was read serves it, and why something can be missing | The reason is the same, and an agent sees what to look at |

## Stored results of etcd that are worse than before

`eval/coverage/projects/etcd.tsv` has the results of the new core. They are stored so that the next change is compared with them. They are not all as good as the old ones, and nobody should read
them as the goal.

- **Found now, and missed before (5 names):** `Quota.Cost` and `passthroughQuota.Cost` for `BackendQuota.Cost`, `passIRRPut` and `passIRRTxn` for `passIRRLeaseCheckpoint`, and `BytesToBucketKey` from
  `etcdutl.main`. Nothing is missed. The two of `passIRRLeaseCheckpoint` are found with `--signature`, which the question has now.
- **Complete before, and open now (7 answers):** `ensureLeadership --back`, `Lease/LeaseKeepAlive`, `Maintenance/Defragment`, `mkGteRange --back`, `NewTimeoutTransport --back`, `storeTxnWrite.put`,
  `etcdutl.main`. In the first two, a library got functions of etcd with the same number of arguments as a call of something from outside has, so it could be one of them. The others were not read.
- **Right before, and too wide now (2 names):** `KV/Range` for `ensureLeadership --back`, and `storeTxnWrite.End` from `storeTxnWrite.put`. Both stand
  only in the list of what runs "only if a library runs what it was given": a handler that Prometheus could call, and a function that zap could. The result counts that list as the answer.

## Stored results of the other large projects

Each project got one hour. Batteries and cslib have the same results as before. In mitos 8 lines are better and in lean4 15, and none is worse. Prometheus:

- **Found now, and missed before (8 names):** the seven that reach `discovery/file.SDConfig.UnmarshalYAML`, and this name itself from `config.LoadFile`. So these two answers said before that they are complete, and
  they were not.
- **Complete before, and open now (6 answers):** all of them. They go through places where Prometheus calls a function that a library gives, such as `storage/remote/write_handler.go:283`, or gives a library
  something that is not known. Nobody here can read what runs there.
- **Right before, and not named now (1 name):** `reloader.reloader` for `tracing.buildTracerProvider --back`. It is a field that holds a function. The walk goes through the value in it, and names only what runs.
  `reloadConfig`, which calls it, and `main` are found.

Its results are from a run with `MITOS_OTHER_SIDE_MS=0`. Without it, the first question does not end within its 10 minutes: after the 6 minutes for Go it waits as long again, and one minute more, for the
TypeScript of the web pages, and no question here starts there.

These keep the results of the old core, since they did not end within the hour:

- **TypeScript:** 26 of its questions ended, and none of them misses a name. 27 names of functions that hold others, such as `createTypeChecker`, were right before and are open now. The answer names the function
  inside (`a.outer.inner@3:3`), so the questions need the new names. Its walks (`--all`) take too long.
- **Go:** 28 questions ended, and 27 of them miss nothing. The first one did not end within its 10 minutes. The walk from `noder.writePkgStub` ran for 7 minutes and was not at its end.
- **argo-cd:** it did not end, and nothing of it was kept.
