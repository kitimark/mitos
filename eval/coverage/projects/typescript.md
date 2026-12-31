# TypeScript 6.0.3 (commit `050880ce5`, Node 22.24.0, reader of `cli-0fed3184a2b1`)

**Verdict:** no name is missed, 392 results. But 58 of 62 answers are `OPEN`, and lists of direct users are far too long.

## What a person has to do
- The whole repository does not fit. With its 20,000 test files the reader stops at 8 GB of memory after 5 minutes. `prepare` takes out
  the tests, `src/harness` and `src/testRunner`, and makes `diagnosticInformationMap.generated.ts`, without which nothing compiles.
- What is left is 281,000 lines. The first question takes 180 s and 4.3 GB, each later one 1.7 s.

## Who says what is true
- `compiler`: 29 questions on direct users. The language service of the same version finds the references. Imports, exports and types
  are left out. Functions were drawn at random with a fixed seed, but for ten that were chosen.
- `run`: 25 questions. `lib/_tsc.js` compiled four small files, with 4 targets, each with `-p` and with `-b`, and the profiler of Node
  looked every 60 microseconds. A name is there if it was seen below the other one, with at least one between them. So a missing name
  would be a real miss. A name that was not seen says nothing, and is not in `lacks`.
- `hand`: 8 questions on small functions, read down to the last call. None of them can lead to the checker.

## What it showed
- `Debug.formatSyntaxKind` has `(ts as any).SyntaxKind`. The module goes into an `any`, so each such line "uses" every export of the
  compiler: about 20 wrong users in most answers. By `Debug.assert`, `convertToBase64` "leads to" `createTypeChecker`.
- `noop`, `identity` and `notImplemented` are in many places. "With the same signature" joins all of these places, 4,005 functions, so
  7 of 29 questions on direct users list about 2,300 names where 1 to 46 are true. 10 of 29 are exact.
- `createTypeChecker` is one function of 50,000 lines, and all that is in it has its name. No question can be about `isTypeAssignableTo`.
