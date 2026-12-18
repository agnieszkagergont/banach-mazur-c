# From the article to the Lean statements

The references below follow the five-section version of the paper. Source files are in [BMCK](../BMCK). In the first four sections, unqualified declaration names belong to the `Forest` namespace.

## What the main theorem says

In [Segments.lean](../BMCK/Segments.lean), `Many N k` abbreviates the subtype `Set.Icc (1 : Ordinal.{0}) (Ordinal.omega0 ^ N * (k : Ordinal.{0}))` with its order topology. The product is ordinal multiplication on the right. The notation `Cc K` stands for `C(K, ℝ)`. The target `C(OnePoint ℕ, ℝ)` is the space of convergent sequences including their limit. The counterpart with an ordinal target uses `Many 1 1`. The isometric identifications are proved in the project.

In [Forest.lean](../BMCK/Forest.lean), `Exact E F t` expresses that `t` is the least element of the range of the distortion function on `E ≃L[ℝ] F`. Membership gives an attaining isomorphism. The lower-bound clause quantifies over the entire range. `Upper` supplies an equivalence with forward norm at most `t` and inverse norm at most one. [Bounds.lean](../BMCK/Bounds.lean) defines `Lower` using all continuous linear equivalences. The paper writes the distance with $c$ first. Taking inverses interchanges the two spaces without changing the product of the norms.

| Part of the paper | Source | Formal statement or tool |
| --- | --- | --- |
| Theorem 1.1 | [Main](../BMCK/Main.lean) | `main`, `columnFormula` and the three clauses of `value`. The exponent `N` is the paper's $n$. |
| §2.1, the three sequences and their extension | [BM_Exact](../BMCK/BM_Exact.lean), [BM_Finite](../BMCK/BM_Finite.lean) | `MixedTails.Pairs.T` is the forward map and `MixedTails.Pairs.S` its inverse. See `MixedTails.optimum_attained` and `MixedTails.attained_finite`. |
| §§2.2–2.4, differences and pairing | [Forest](../BMCK/Forest.lean), [Segments](../BMCK/Segments.lean), [Pairs](../BMCK/Pairs.lean), [Rows](../BMCK/Rows.lean) | The recursive coordinate model, `ordinalExact`, `allUpper` with one target and `diagonal` with one interval. |
| §2.5, two intervals | [Double](../BMCK/Double.lean) | `exactC2` and `exactTwo` include the upper estimates. |
| §3, auxiliary estimates | [Gain](../BMCK/Gain.lean), [Weight](../BMCK/Weight.lean), [CommonTail](../BMCK/CommonTail.lean) | `gain` and `gainStart` implement successive choices. The cutoff and disjointness arguments are distributed over several lemmas. |
| §4, Proposition 4.1 | [TwoLower](../BMCK/TwoLower.lean) | `lowerOne` for at least two intervals. |
| §4, Theorem 4.2 | [ThreeCells](../BMCK/ThreeCells.lean), [ThreePrice](../BMCK/ThreePrice.lean), [ThreeLower](../BMCK/ThreeLower.lean) | `threeCore` and `manyToOne`. The latter combines both estimates. |
| §5, Theorem 5.1 | [Audit](../BMCK/Audit.lean), [BM_Finite](../BMCK/BM_Finite.lean) | `Audit.both_intervals` and `MixedTails.ordinal_distortion_finite`. |
| §5.1, Lemmas 5.2 and 5.3 | [BM_Lower](../BMCK/BM_Lower.lean) | `MixedTails.Model.sum_of_tails`, `average_of_tails` and `averaged_witness` use averages of the tails needed here. The standalone lemma about arbitrary bounded sequences is used in this specialised form. |
| §5.1, signs and endpoint values | [BM_Lower](../BMCK/BM_Lower.lean) | `MixedTails.Model.shifted_bound` and `MixedTails.Model.finite_signs`. |
| §5.2, at least four sequences | [BM_Finite](../BMCK/BM_Finite.lean) | `MixedTails.Model.large_lower`. |
| §5.3, three sequences | [BM_Lower](../BMCK/BM_Lower.lean), [BM_Exact](../BMCK/BM_Exact.lean) | `MixedTails.Data.step_seven` and `step_eight` are the two branches of Steps 4 and 5 in print. See `MixedTails.ordinal_distortion` and `MixedTails.exact_three`. |
| Remark 5.4 | [PrintedSystems](../BMCK/PrintedSystems.lean) | `KP.feasible` concerns only the three systems as printed in [arXiv:2511.03435v2](https://arxiv.org/abs/2511.03435v2). This module is independent of the proof of `Forest.main`. |

In several internal statements `n+1` denotes the paper's exponent. Some auxiliary lemmas allow several target limits. The specialisations used by Theorem 1.1 can be followed through `oneColumn` in [Main.lean](../BMCK/Main.lean). The finite coordinates in Lean start at zero. The first output coordinate of the paper is the zeroth coordinate in the code.

For a short entry point in Lean, save this example in the project directory and run `lake env lean Example.lean` after building.

```lean
import BMCK

#print Forest.value
#print Forest.main
#check Forest.main (N := 1) (k := 3) (by decide) (by decide)
#check Audit.three
#print axioms Forest.main
```
