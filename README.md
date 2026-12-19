# Banach–Mazur distances between spaces C(K) and c

Lean 4 companion to *Banach–Mazur distances between spaces C(K) and c* by Agnieszka Gergont and Łukasz Piasecki. Version 0.2.0.

## Preprint

Agnieszka Gergont and Łukasz Piasecki,
*Banach–Mazur distances between spaces C(K) and c*.

[Read the paper (PDF)](Gergont_Piasecki_Banach_Mazur_c.pdf)

Let $c$ denote the space of all convergent real sequences equipped with the supremum norm. For positive integers $n$ and $k$, the main theorem gives the minimum of $\lVert T\rVert\,\lVert T^{-1}\rVert$ over all isomorphisms $T$ of $C([1,\omega^n k])$ onto $c$. 

| Multiplicity | Minimum |
| --- | --- |
| $k=1$ | $n+\sqrt{(n-1)(n+3)}$ |
| $k=2$ | $(2n+3+\sqrt{4n^2+4n-7})/2$ |
| $k\ge 3$ | $n+1+\sqrt{n(n+2)}$ |

The main result (Theorem 1.1) is formalised in [Forest.main](BMCK/Main.lean). The proof provides both a lower estimate valid for every isomorphism and an explicit isomorphism attaining this bound. The particular case of three convergent sequences is given in [Audit.three](BMCK/Audit.lean). All Banach spaces considered here are real.

## Build and check

Install [Lean with elan](https://lean-lang.org/install/) and Git. From the directory containing `lakefile.toml`, run the following in a shell with Python 3.10 or later.

```sh
lake exe cache get
lake build BMCK
lake env python3 scripts/check.py
```

The first run needs access to Lean and the package repositories. The distribution includes the toolchain specification and the package lockfile. Leave both unchanged when reproducing this version. The final command rechecks all project modules from source.

* [Theorems and conventions](docs/theorems.md) lists the entry points for each section of the paper.
* [Verification](docs/verification.md) describes the checks performed, scope and limitations.
* [Lean transcript](docs/lean-check.txt) records the source check and axiom dependencies.
* [Supplementary calculations](docs/calculations.txt) records the separate exact arithmetic and finite matrix tests.

The reduction to ordinal intervals for compact Hausdorff spaces $K$ such that $C(K)$ is isomorphic to $c$ follows from the classical results of Mazurkiewicz and Sierpiński, and Bessaga and Pełczyński. This reduction is not included in the Lean formalisation.

## Attribution and citation

The research, writing and development of this formalisation involved substantial use of OpenAI ChatGPT and Codex. When referring to the software, please cite the version used and the article. The bibliographic information is in [CITATION.cff](CITATION.cff).

## Licence

The [Apache License, Version 2.0](LICENSE) applies only to the Lean formalisation and the accompanying scripts.
