# Banach–Mazur distances between spaces C(K) and c

Lean 4 companion to *Banach–Mazur distances between spaces C(K) and c* by Agnieszka Gergont and Łukasz Piasecki. Version 0.2.0.

For positive integers $n,k$, the main theorem gives the minimum of $\|T\|\|T^{-1}\|$ over all real continuous linear equivalences from $C([1,\omega^n k])$ onto the space $c$ of convergent sequences with the supremum norm.

| Multiplicity | Minimum |
| --- | --- |
| $k=1$ | $n+\sqrt{(n-1)(n+3)}$ |
| $k=2$ | $(2n+3+\sqrt{4n^2+4n-7})/2$ |
| $k\ge 3$ | $n+1+\sqrt{n(n+2)}$ |

Start with [Forest.main](BMCK/Main.lean). Its `IsLeast` conclusion states both the lower bound for every isomorphism and the existence of an isomorphism attaining it. [Audit.three](BMCK/Audit.lean) spells out the case of three convergent sequences. All scalar fields here are real.

## Build and check

Install [Lean with elan](https://lean-lang.org/install/) and Git. From the directory containing `lakefile.toml`, run the following in a shell with Python 3.10 or later.

```sh
lake exe cache get
lake build BMCK
lake env python3 scripts/check.py
```

The first run needs access to Lean and the package repositories. The distribution includes the toolchain specification and the package lockfile. Leave both unchanged when reproducing this version. The final command rechecks all project modules from source, including the independent arithmetic check of Remark 5.4.

* [Theorems and conventions](docs/theorems.md) lists the entry points for each section of the paper.
* [Verification](docs/verification.md) describes the checks performed, scope and limitations.
* [Lean transcript](docs/lean-check.txt) records the source check and axiom dependencies.
* [Supplementary calculations](docs/calculations.txt) records the separate exact arithmetic and finite matrix tests.

The reduction of arbitrary compact spaces to ordinal intervals uses classical classification results cited in the paper. The formal theorem starts at the ordinal intervals.

## Attribution and citation

The research, writing and development of this formalisation involved substantial use of OpenAI ChatGPT and Codex. When referring to the software, please cite the version used and the article. The bibliographic information is in [CITATION.cff](CITATION.cff).
