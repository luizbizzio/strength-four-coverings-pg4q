# Contributing

This repository is joint work. Its maintainers are the two authors, Luiz Bizzio and James Sealtiel.

Contributions are welcome:

- errors in a proof or in a statement, in the paper or in Lean;
- missing or wrong references;
- independent checks by people;
- problems with the Lean builds or with `paper/check_draft.py`.

**A review of the proofs by a person is especially welcome,** because there has been none: so far only AI systems have checked them (see [AI_DISCLOSURE.md](AI_DISCLOSURE.md)). Everyone who takes part follows the [Code of Conduct](CODE_OF_CONDUCT.md).

## How to report

Open a GitHub [issue](https://github.com/luizbizzio/strength-four-coverings-pg4q/issues) and give:

- the version, for example `v1.0.0`, or the commit;
- the section, lemma, proposition or theorem of the paper, or the Lean name and file, with the project (`point/` or `line/`);
- what is wrong, and why. A counterexample or a failing command helps most.

A vulnerability in a program or in a Lean or Lake file goes the private way described in [SECURITY.md](SECURITY.md), not to an issue.

## How the paper and the proofs change

- **The release `v1.0.0` never changes.** A correction goes into a new version with a new tag, and the new version says what changed and who found it.
- **Any change to the paper needs the approval of both authors.**
- Each author is responsible for the Lean project of the case that this author contributed (Section 16 of the paper).

## Credit, AI and licences

- Please say which AI tools took part in your contribution, if any, and for what.
- Contributions of text are under CC BY 4.0, as the paper ([LICENSE-paper](LICENSE-paper)). Contributions of code are under the MIT licence ([LICENSE](LICENSE)).
- You will be credited by name, unless you ask otherwise.
