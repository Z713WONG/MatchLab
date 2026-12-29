# Offline Lean replay

[Component names](BUILDS.md) · [Test pairs](CONTROLS.md) · [Assumptions](ASSUMPTIONS.md) · [Manuscript coverage](../FORMALIZATION.md)

Use Python 3.12 and the release build of Lean 4.37.1. Each component has a toolchain file, a versions.json and an Audit.lean. Supply a local JSON file outside this tree. The driver makes no downloads. Use trusted prebuilt packages and a Lake manifest for exactly the nine revisions recorded in the version files.

| JSON field | Local value |
|---|---|
| runtime_bin | Absolute directory containing the Lean binary |
| manifest | Absolute path to the local lake-manifest.json |
| lean_path | List of absolute dependency directories, each under `.lake/packages/<package>/.lake/build/lib/lean` beside the manifest |
| dynamic_library_paths | List of existing loader directories for the compiler and dependencies, limited to runtime_bin, dependency build/lib and build/bin |

Include each built package exactly once. The manifest includes Cli, whose object directory may be omitted when it is unused. Keep project objects out of these directories. Revision checks rely on the local manifest and the supplied prebuilt libraries. They do not rebuild third-party code.

Run from this directory. Use a **nonexistent** output directory outside the source distribution for each invocation. Run one command at a time.

```text
python -I -B -X utf8 replay.py all ../../objects-all ../../dependencies.json
python -I -B -X utf8 replay.py reversal ../../objects-reversal ../../dependencies.json
```

The first command checks the entire inventory. Replace `all` by a component to limit compilation as in the second command. Each component uses its own fresh object directory. The driver copies the pinned sources and appends a read-only `#check Nat` query to each ordinary module and audit for a completion record. Qualified module names distinguish logs. Each compiler call has a 1,750 second timeout. Audits require exactly the registered names. The only permitted axioms are propext, Classical.choice and Quot.sound. Mathematical assumptions appear in the types.

The [case manifest](cases.json) records the actual and requested types in the pinned compiler's notation. [The independent inventory](inventory.json) fixes the audited names and source digests. Every selected pair runs once, in separate compilation units. A deliberate rejection needs exit 1 and one structured error at the specified application, with the exact proof term and both types. A tactic failure supplies no evidence. The raw diagnostics remain under the chosen output directory.

| Replay exit | Meaning |
|---|---|
| 0 | Every selected positive compiled, every expected mutation was rejected, and the audits matched |
| 2 | Unexpected acceptance of a mutated assertion |
| 3 | Wrong failure, including a rejected positive or an unrelated diagnostic |
| 4 | Infrastructure problem, including missing prerequisites, invalid output, timeout or crash |
| 5 | Inventory, source integrity or axiom mismatch |

Only a complete successful invocation creates `pass.json`. An attempt to reuse a directory revokes its old marker and stops. Use the exit code and current run ID together. Do not transfer markers between directories.

## Regression tests

```text
python -I -B -X utf8 test_replay.py ../../fixtures
python -I -B -X utf8 test_replay.py ../../test-normal ../../dependencies.json
python -I -B -O -X utf8 test_replay.py ../../test-optimized ../../dependencies.json
```

Omitting the configuration runs parser, inventory, stale-output and timeout tests only. With the configuration the test runner also rebuilds reversal and compiles disposable copies. It substitutes each true direction separately, checks the sibling, and injects a stuck decision, missing import, invalid syntax, unknown name and extra error. These injections are separate from the pinned suite. The replay and tests use explicit runtime checks under optimized Python.

