import BMCK.BM_Finite

/-!
Here the minimum is written out in full, without using the local
definition of Banach–Mazur distance. The last theorem uses ordinal
intervals on both sides.
-/
noncomputable section
namespace Audit
open MixedTails

theorem three :
    IsLeast (Set.range (fun T : C(Set.Icc (1 : Ordinal.{0}) (Ordinal.omega0*3), ℝ)
      ≃L[ℝ] C(OnePoint ℕ, ℝ) =>
        ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)) (2+Real.sqrt 3) := by
  refine ⟨⟨optimum,optimum_attained⟩,?_⟩
  rintro _ ⟨T,rfl⟩
  exact ordinal_distortion T

theorem finite (k : ℕ) (hk : 3 ≤ k) :
    IsLeast (Set.range (fun T : C(Set.Icc (1 : Ordinal.{0}) (Ordinal.omega0*(k : Ordinal.{0})), ℝ)
      ≃L[ℝ] C(OnePoint ℕ, ℝ) =>
        ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)) (2+Real.sqrt 3) := by
  refine ⟨attained_finite k hk,?_⟩
  rintro _ ⟨T,rfl⟩
  exact ordinal_distortion_finite hk T

def oneBlock : Pairs.Blocks 1 ≃ₗᵢ[ℝ] Seq where
  toFun f := f 0
  invFun x := fun _ => x
  left_inv f := by funext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine le_antisymm (norm_le_pi_norm f 0) ?_
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [Subsingleton.elim i 0]
    exact le_rfl

def seqInterval : C(Set.Icc (1:Ordinal.{0}) Ordinal.omega0,ℝ) ≃ₗᵢ[ℝ] Seq := by
  have h := (readBlocksK 1).trans oneBlock
  unfold Interval.Kk at h
  rw [Nat.cast_one,mul_one] at h
  exact h

lemma post_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E ≃L[ℝ] F) (L : F ≃ₗᵢ[ℝ] G) :
    distortion (T.trans L.toContinuousLinearEquiv) ≤ distortion T := by
  have h (A : E ≃L[ℝ] G) : distortion A = distortion A.symm := by
    simp only [distortion,ContinuousLinearEquiv.symm_symm,mul_comm]
  rw [h]
  apply (precompose_le L.symm T.symm).trans
  exact le_of_eq (mul_comm _ _)

theorem both_intervals (k : ℕ) (hk : 3 ≤ k) :
    IsLeast (Set.range (fun T : C(Set.Icc (1 : Ordinal.{0}) (Ordinal.omega0*(k : Ordinal.{0})), ℝ)
      ≃L[ℝ] C(Set.Icc (1 : Ordinal.{0}) Ordinal.omega0, ℝ) =>
        ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)) (2+Real.sqrt 3) := by
  have hL : ∀ T : C(Interval.Kk k,ℝ) ≃L[ℝ] C(Set.Icc (1 : Ordinal.{0}) Ordinal.omega0, ℝ),
      2+Real.sqrt 3 ≤ distortion T := fun T =>
    (ordinal_distortion_finite hk _).trans (post_le T seqInterval)
  obtain ⟨T,hT⟩ := attained_finite k hk
  let S := T.trans seqInterval.symm.toContinuousLinearEquiv
  refine ⟨⟨S,le_antisymm ((post_le T seqInterval.symm).trans_eq hT) (hL S)⟩,?_⟩
  rintro _ ⟨A,rfl⟩
  exact hL A

end Audit
end

#check Audit.three
#check Audit.finite
#check Audit.both_intervals
#print axioms Audit.three
#print axioms Audit.finite
#print axioms Audit.both_intervals
