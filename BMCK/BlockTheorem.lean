import BMCK.TopLower
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {G B : Type*} [TopologicalSpace G] [DiscreteTopology G] [Infinite G]
variable [TopologicalSpace B] [CompactSpace B] [T2Space B]
variable {n : ℕ}

lemma chooseTop {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace I] [DiscreteTopology I]
    (T : E →L[ℝ] Out I) (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hy' : 1 ≤ |T y ∞|) :
    ∃ h, ‖h‖ ≤ 1 ∧ 1 ≤ |T h ∞| ∧ |T x ∞| ≤ |T h ∞| := by
  rcases le_total |T x ∞| |T y ∞| with hl|hl
  · exact ⟨y,hy,hy',hl⟩
  · exact ⟨x,hx,hy'.trans hl,le_rfl⟩

lemma one_bound {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    ‖(1:Cc K)‖ ≤ 1 := sup_le zero_le_one fun _ => by simp

theorem compactExact (hn : 1 ≤ n) (C : Chart B n) (hd : Depth n (1:Cc B)) :
    Exact (Cc (Up G B)) (Cc (Grid G)) (A n) := by
  classical
  refine exactOfBounds (zero_le_one.trans (Apos hn).le) (C.upper hn) ?_
  intro T hl hs
  obtain ⟨y,hy⟩ := hs 1
  obtain ⟨h,hh,hq,ht⟩ := chooseTop T 1 y one_bound
    ((hl y).trans (hy ▸ one_bound : ‖T y‖ ≤ 1)) (by simp [hy])
  have hnorm (v) (hv : ‖v‖ ≤ 1) : ‖T v‖ ≤ ‖T‖ :=
    (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hc : Compatible T h (T h) ‖T‖ :=
    ⟨fun v hv => by rw [← map_add]; exact hnorm _ hv,
      fun v hv => by rw [← map_sub]; exact hnorm _ hv⟩
  refine lower hn (fun x => T.le_opNorm x) hh hc hq ((pt _ _).trans (hnorm _ hh)) ht
    (apart_cells (G:=G) (1:Cc B)) (fun i => cell_depth i hd) ?_
  exact (Eventually.of_forall (fun _ x _ => hl x)).frequently

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma Upper.side {t : ℝ} (u : Upper E F t) (ht : 1 ≤ t) :
    Upper (E × Z) (F × Z) t := by
  obtain ⟨e,he,h⟩ := u
  let p := e.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ Z)
  refine upperOfLinear p.toLinearMap ?_ ?_ p.surjective
  · rintro ⟨x,z⟩
    change max ‖e x‖ ‖z‖ ≤ t * max ‖x‖ ‖z‖
    exact max_le ((he _).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (zero_le_one.trans ht)))
      ((le_max_right ..).trans (le_mul_of_one_le_left (by positivity) ht))
  · rintro ⟨x,z⟩
    have hh := h (e x)
    rw [e.symm_apply_apply] at hh
    exact max_le_max hh (le_refl ‖z‖)


open MixedTails
theorem Exact.move {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {t : ℝ} (h : Exact E F t)
    (i : E' ≃ₗᵢ[ℝ] E) (j : F' ≃ₗᵢ[ℝ] F) : Exact E' F' t := by
  have H (U : E' ≃L[ℝ] F') : t ≤ distortion U :=
    (h.2 ⟨_,rfl⟩).trans ((precompose_le i.symm (U.trans j.toContinuousLinearEquiv)).trans
      (Audit.post_le U j))
  obtain ⟨T,ht⟩ := h.1
  let V := (i.toContinuousLinearEquiv.trans T).trans j.symm.toContinuousLinearEquiv
  refine ⟨⟨V,le_antisymm ?_ (H _)⟩,?_⟩
  · exact ((Audit.post_le _ j.symm).trans (precompose_le i T)).trans_eq ht
  · rintro _ ⟨S,rfl⟩; exact H S

end Forest
end
