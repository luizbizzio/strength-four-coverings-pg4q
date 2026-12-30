# Security policy

The maintainers of this repository are its two authors, Luiz Bizzio and James Sealtiel.

## What counts as a security issue

This repository contains a paper, one Python program (`paper/check_draft.py`) and two Lean projects (`point/` and `line/`) with their Lean and Lake files (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`). There is no workflow and no build script.

A security issue is a vulnerability in these files that could harm someone who runs or builds them. Examples:

- a crafted input that makes `paper/check_draft.py` execute code or write files; the program only reads the `.tex` file that it is given;
- a Lean file that writes, changes or deletes files outside its project folder when it is built or run. The only Lean files that write a file are `point/DotLean003/RowDependencies.lean` and `point/DotLean003/UnifiedOverlapDependencies.lean`: they write `dependencies-*.txt` into the current folder;
- a Lake file or manifest that fetches code from somewhere other than the pinned versions of Mathlib and its dependencies.

A **mathematical error** is not a security issue: a false step in a proof, a wrong statement, a wrong reference, or a check that gives a wrong result. Please report it in public, as an [issue](https://github.com/luizbizzio/strength-four-coverings-pg4q/issues), so that it can be corrected openly; see [CONTRIBUTING.md](CONTRIBUTING.md).

## Reporting a vulnerability privately

Do not open a public issue for a vulnerability. Use GitHub's private vulnerability reporting:
<https://github.com/luizbizzio/strength-four-coverings-pg4q/security/advisories/new>.

Please include the file and the commit, the steps or the input that show the problem, and its effect. You can expect a first answer within 7 days. Reporters are credited, unless they ask otherwise.

The release `v1.0.0` never changes. A fix goes into a new version with a new tag.

## Supported versions

| Version | Supported |
|---|---|
| the current files on `main` | yes |
| `v1.0.0` | fixed; fixes go into a later version |

## Licences

The code is under the MIT licence ([LICENSE](LICENSE)), and the text of the paper under CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
