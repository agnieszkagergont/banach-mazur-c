# Verification record for version 0.2.0

## Scope

The main statement is [Forest.main](../BMCK/Main.lean). The least-element formulation avoids any convention about the infimum of an empty set. All isomorphisms are real continuous linear equivalences. [The theorem map](theorems.md) describes the two models for convergent sequences and points to the exact definitions.

Lean checks the formal statements. The match to the printed proof, attributions, the transcription of the systems in Remark 5.4 and the use of classical classification results must be reviewed separately. The formal proof sometimes uses auxiliary inequalities in a different order and exact rational inequalities in place of shorter radical comparisons.

## Reproducing the Lean run

Lean 4.19.0 and Mathlib v4.19.0 are specified in [lean-toolchain](../lean-toolchain) and [lakefile.toml](../lakefile.toml). The locked Mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Transitive packages are listed in [lake-manifest.json](../lake-manifest.json).

1. Run `lake exe cache get` and `lake build BMCK` from the project root.
2. Run `lake env python3 scripts/check.py`. This uses the Python standard library. The script orders local imports topologically, places new build outputs first on `LEAN_PATH` and invokes Lean with `--trust=0` for each project module. It rejects nonzero exit codes, reported proof placeholders, missing requested reports and unexpected axioms. The compiler and external Mathlib dependencies are supplied by the Lean environment.
3. Compare the last line and the axiom lists with [lean-check.txt](lean-check.txt). The run covered **27 project modules and 37 distinct requested declarations**. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The number of reports counts selected declarations, including the main theorem, not every intermediate lemma.

The local Linux build used Lake with pre-fetched dependencies supplied through local package path overrides. The project sources and lockfile are those distributed here. The example in the theorem map was also run. A hosted CI run and a fresh network download of every dependency were outside this test.

## Optional arithmetic checks

From the same directory, in an isolated Python environment, run the following with assertions enabled.

```sh
python3 -m pip install -r requirements.txt
python3 scripts/constants.py
python3 scripts/systems.py
python3 scripts/matrices.py
```

* `constants.py` checks identities and strict comparisons in §5.3 using exact radicals.
* `systems.py` checks the three intervals of parameters in Remark 5.4 by monotonicity and rational endpoint evaluation. See also `KP.feasible`. Solutions of these inequalities do not establish the existence of an isomorphism with the indicated distortion.
* `matrices.py` checks symbolic identities in §§2 and 4 and both products and maximum absolute row sums of 15 finite matrix examples. For $n=1$ the first $k-1$ sequences retain three terms each and the last retains $3(k-1)$ terms. For $n=2,3,4$ the truncations have two successors at each branching. These calculations are supplementary. The infinite-dimensional result follows from the proofs.

The [calculation log](calculations.txt) records the local run. These scripts use SymPy 1.14.0 and are independent of the Lean build.
