import BMCK.Rows
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

open MixedTails
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Lower (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (t : ℝ) :=
  ∀ T : E ≃L[ℝ] F, t ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖

theorem lowerTransfer [Nontrivial E] {t : ℝ}
    (h : ∀ T : E →L[ℝ] F, (∀ f, ‖f‖ ≤ ‖T f‖) → Function.Surjective T → t ≤ ‖T‖) :
    Lower E F t := by
  have lo (T : E ≃L[ℝ] F) : t ≤ distortion T := by
    let a := ‖T.symm.toContinuousLinearMap‖
    let S := a • T.toContinuousLinearMap
    have h0 : 0 ≤ a := norm_nonneg _
    have hT (f : E) : ‖f‖ ≤ a * ‖T f‖ := by
      have hh := T.symm.toContinuousLinearMap.le_opNorm (T f)
      change ‖T.symm (T f)‖ ≤ _ at hh
      rwa [T.symm_apply_apply] at hh
    have ha : a ≠ 0 := by
      intro hz
      obtain ⟨x,hx⟩ := exists_ne (0:E)
      exact (norm_pos_iff.mpr hx).not_le (by simpa [hz] using hT x)
    have hS (f : E) : ‖f‖ ≤ ‖S f‖ := by
      change ‖f‖ ≤ ‖a • T f‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
      exact hT f
    have hs : Function.Surjective S := by
      intro g
      refine ⟨T.symm (a⁻¹ • g),?_⟩
      change a • T (T.symm (a⁻¹ • g)) = g
      rw [T.apply_symm_apply,smul_inv_smul₀ ha]
    have he := ContinuousLinearMap.opNorm_smul_le a T.toContinuousLinearMap
    rw [Real.norm_eq_abs,abs_of_nonneg h0,mul_comm a] at he
    exact (h S hS hs).trans he

  exact lo

theorem Lower.move {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {t : ℝ} (h : Lower E F t)
    (i : E' ≃ₗᵢ[ℝ] E) (j : F' ≃ₗᵢ[ℝ] F) : Lower E' F' t :=
  fun U => (h _).trans ((precompose_le i.symm (U.trans j.toContinuousLinearEquiv)).trans
      (Audit.post_le U j))

theorem closeBounds {t : ℝ} (ht : 0 ≤ t) (u : Upper E F t) (l : Lower E F t) :
    Exact E F t := by
  obtain ⟨T,hT,hS⟩ := u
  have h1 := T.toContinuousLinearMap.opNorm_le_bound ht hT
  have h2 := T.symm.toContinuousLinearMap.opNorm_le_bound zero_le_one (by simpa using hS)
  refine ⟨⟨T,le_antisymm ?_ (l T)⟩,?_⟩
  · exact (mul_le_mul h1 h2 (norm_nonneg _) ht).trans_eq (mul_one _)
  · rintro _ ⟨U,rfl⟩
    exact l U

variable {n k m : ℕ}

theorem lowerMany (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Lower (Cc (Many (n+1) k)) (Cc (Many 1 m)) (Rval n) ∧
    (m ≤ k → Lower (Cc (Many (n+1) k)) (Cc (Many 1 m)) (A n)) ∧
    (m < k → Lower (Cc (Many (n+1) k)) (Cc (Many 1 m)) (Eval n)) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  haveI : Nonempty (Forest.Ord (n+1)) :=
    ⟨⟨1,le_rfl,Ordinal.one_le_iff_ne_zero.mpr (Wpos _).ne'⟩⟩
  have h (T : Cc (Fin k × Forest.Ord (n+1)) →L[ℝ] (Fin m → Forest.Seq))
      (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T) :=
    compare T (ordinalModel (Nat.succ_pos n)).2 hl hs hn
  let i := pull (Segments.finite (W^(n+1)) k)
  let j := readTarget m
  exact ⟨(lowerTransfer (fun T hl hs => (h T hl hs).1)).move i j,
    fun hmk => (lowerTransfer (fun T hl hs => (h T hl hs).2.1 (by simpa using hmk))).move i j,
    fun hmk => (lowerTransfer (fun T hl hs => (h T hl hs).2.2 (by simpa using hmk))).move i j⟩
end Forest
end
#print axioms Forest.lowerMany
