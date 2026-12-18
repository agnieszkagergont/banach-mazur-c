import BMCK.Branch
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {K I : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace I] [DiscreteTopology I]
abbrev Out (I : Type*) [TopologicalSpace I] := Cc (OnePoint I)
abbrev Op (K I : Type*) [TopologicalSpace K] [CompactSpace K] [TopologicalSpace I] :=
    Cc K →L[ℝ] Out I

lemma small {J : Type*} {v : J → Cc K} (ha : Apart v) (hv : ∀ j, ‖v j‖ ≤ 1)
    (T : Op K I) (y : OnePoint I) :
    Tendsto (fun j => T (v j) y) cofinite (𝓝 0) :=
  (weak ha hv ((ContinuousMap.evalCLM ℝ y).comp T)).tendsto_cofinite_zero

lemma atTail (f : Out I) {e : ℝ} (h : |f ∞| < e) :
    ∀ᶠ i : I in cofinite, |f i| < e :=
  (((OnePoint.continuous_iff_from_discrete _).mp f.continuous).abs).eventually (gt_mem_nhds h)

lemma selectSmall {J : Type*} {g : J → Out I} (ht : ∀ x, Tendsto (fun j => g j x) cofinite (𝓝 0))
    {P : I → Prop} (hp : ∀ᶠ x in cofinite, P x)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in cofinite, ∀ x : I, ¬ P x → |g j x| < r := by
  apply (eventually_cofinite.mp hp).eventually_all.mpr
  intro i _
  simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp (ht i) r hr

lemma twice {a b h r : ℝ} (hp : |2*a-b+h| ≤ r) (hm : |2*a-b-h| ≤ r) :
    2*|a| ≤ r+|b|-|h| := by
  rw [abs_le] at hp hm
  simp only [abs_eq_max_neg]
  rcases le_total a (-a) with h1|h1 <;> rcases le_total h (-h) with h2|h2 <;>
    simp only [max_def] <;> split_ifs <;>
    linarith [le_abs_self b, neg_le_abs b]

/-- A fixed image H can be used with either sign outside the initial cell. -/
def Shield (T : Op K I) (a : Cc K) (H : Out I) (r : ℝ) :=
  ∀ u, Sub u a → ‖u‖ ≤ 1 → ‖T u + H‖ ≤ r ∧ ‖T u - H‖ ≤ r

lemma nextBound {T : Op K I} {a v w : Cc K} {H : Out I} {r : ℝ}
    (sh : Shield T a H r) (hs : Sub v a) (hv : Bit v) (hw : Bit w) (h : Sub w v)
    (z : OnePoint I) : 2*|T w z| ≤ r+|T v z|-|H z| := by
  have hh : Sub ((2:ℝ) • w - v) a := by
    intro x hx
    simp [hs x hx,h x (hs x hx)]
  obtain ⟨hp,hm⟩ := sh _ hh (hv.diff hw h)
  apply twice
  · simpa only [map_sub,map_smul,ContinuousMap.add_apply,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,smul_eq_mul] using (pt _ z).trans hp
  · simpa only [map_sub,map_smul,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,smul_eq_mul] using (pt _ z).trans hm

/-- Finite-height gliding argument. No weights or inverse coordinates are assumed. -/
theorem glide {T : Op K I} {a : Cc K} {H : Out I} {r e q b R : ℝ}
    (expand : ∀ x, Sub x a → ‖x‖ ≤ ‖T x‖)
    (sh : Shield T a H r) (hH : q-e < |H ∞|) (he : 0 < e) (hb : 0 < b)
    (cost : 2*e+b*(r-q+3*e) < 2*R)
    {v f : Cc K} {s : ℝ} {n : ℕ} (depth : Depth n v) (hs : Sub v a) (sf : Sub f a)
    (hf : ∀ x, v x = 1 → f x = s) (hR : ‖T f‖ < R)
    (hv : |T v ∞| < e) (hfe : |T f ∞| < e) : s+n*b < R := by
  induction n generalizing v f s with
  | zero =>
    obtain ⟨_,x,hx⟩ := depth
    have hu := (pt f x).trans (expand f sf)
    rw [hf x hx] at hu
    simpa using (le_abs_self _).trans_lt (hu.trans_lt hR)
  | succ n ih =>
    obtain ⟨vb,w,hw,hd⟩ := depth
    have ht := small hw (fun i => (hd i).2.bit.unit) T
    let P (i : I) := |T f i| < e ∧ |T v i| < e ∧ q-2*e < |H i|
    have hp : ∀ᶠ i in cofinite, P i := by
      have hh := ((OnePoint.continuous_iff_from_discrete _).mp H.continuous).abs
      filter_upwards [atTail _ hfe,atTail _ hv,
        hh.eventually (lt_mem_nhds (show q-2*e < |H ∞| by linarith))] with i hi hj hk
      exact ⟨hi,hj,hk⟩
    have hm : 0 < (R-‖T f‖)/b := div_pos (by linarith) hb
    have ht' : Tendsto (fun i => T f ∞ + b*T (w i) ∞) cofinite (𝓝 (T f ∞)) := by
      simpa only [mul_zero,add_zero] using ((ht ∞).const_mul b).const_add (T f ∞)
    have hgood := selectSmall (g:=fun i => T (w i)) ht hp hm
    have hw' : ∀ᶠ i in cofinite, |T (w i) ∞| < e :=
      (ht ∞).abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < e))
    obtain ⟨i,hi,hwi,hfi⟩ := (hgood.and (hw'.and
      (ht'.abs.eventually (gt_mem_nhds (lt_min hfe ((pt _ ∞).trans_lt hR)))))).exists
    let g := f+b • w i
    have gval (z : OnePoint I) : T g z = T f z + b*T (w i) z := by
      simp only [g,map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    have gsup : ‖T g‖ < R := by
      apply ((T g).norm_lt_iff ((norm_nonneg _).trans_lt hR)).mpr
      intro z
      rw [Real.norm_eq_abs,gval]
      induction z using OnePoint.rec with
      | infty => exact (lt_min_iff.mp hfi).2
      | coe k =>
        refine (abs_add_le ..).trans_lt ?_
        rw [abs_mul,abs_of_pos hb]
        by_cases pk : P k
        · obtain ⟨h1,h2,h3⟩ := pk
          have hg := nextBound sh hs vb (hd i).2.bit (hd i).1 k
          have hu := mul_le_mul_of_nonneg_left (show 2*|T (w i) k| ≤ r-q+3*e by linarith) hb.le
          linarith
        · have hz := (lt_div_iff₀ hb).mp (hi k pk)
          linarith [pt (T f) (↑k)]
    have sg : Sub g a := fun x hx => by
      simp [g,sf x hx, (hd i).1 x (hs x hx)]
    have hg (x) (hx : w i x = 1) : g x = s+b := by
      have hv1 : v x = 1 := (vb x).resolve_left (fun hz => by
        have := (hd i).1 x hz; linarith)
      simp [g,hf x hv1,hx]
    have hh := ih (hd i).2 ((hd i).1.trans hs) sg hg gsup hwi
      (by rw [gval];exact (lt_min_iff.mp hfi).1)
    push_cast; linarith
end Forest
