import BMCK.Double
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

section
variable {K I J : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace I] [DiscreteTopology I]
   {v : Cc K} {s a b R r : ℝ} [Finite J] {L : J → Op K I}
theorem gainWeak {n : ℕ} (ht : Tests L r) (hr : 0 < R)
    {u : Cc K} {y : J → Cc K} (hy : ∀ j, ‖y j‖ ≤ 1)
    {U H : J → Out I} (d : Depth (n+1) v) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ x, v x = 1 → s ≤ u x) (hu : ∀ j, ‖L j u‖ < R)
    (cap : ∀ j, Cap (L j) v (U j) (H j) r)
    (c : ∀ j, 2*|L j u ∞|+a*(r+|U j ∞|-|H j ∞|) < 2*R)
    (c' : ∀ j, 2*|L j u ∞|+b*(r-|L j (y j) ∞|) < 2*R) :
    s+a+n*b < R := by
  induction n generalizing v u s a U H with
  | _ =>
    obtain ⟨vb,w,hw,hd⟩ := d
    have hg : ∀ᶠ i in cofinite, ∀ j, ‖L j (u+a • w i)‖ < R ∧
        2*|L j (u+a • w i) ∞|+b*(r-|L j (y j) ∞|) < 2*R ∧
        2*|L j (u+a • w i) ∞|+b*(r+|L j (w i) ∞|-|(L j (y j)-L j (w i*y j)) ∞|) < 2*R :=
      eventually_all.mpr fun j =>
        (shift hw (fun i => ⟨(hd i).2.bit,(hd i).1⟩) ha (cap j) (hu j) (c j)).and
          (budgetNext hw (fun i => (hd i).2.bit) (hy j) (c' j))
    obtain ⟨i,hi⟩ := hg.exists
    have hh (x) (hx : w i x = 1) : s+a ≤ (u+a • w i) x := by
      have hv1 : v x = 1 := (vb x).resolve_left (fun h => by linarith [(hd i).1 x h])
      simpa [hx] using hv x hv1
    have hn := fun j => (hi j).1
    first
    | obtain ⟨_,x,hx⟩ := (hd i).2
      have hbnd := (pt _ x).trans_lt (ht.2 _ R hr hn)
      simpa using ((hh x hx).trans (le_abs_self _)).trans_lt hbnd
    | rename_i n ih
      have hnext := ih (U:=fun j => L j (w i)) (H:=fun j => L j (y j)-L j (w i*y j))
        (hd i).2 hb hh hn (fun j => innerCap (ht.1 j) (hd i).2.bit (hy j))
        (fun j => (hi j).2.2) (fun j => (hi j).2.1)
      push_cast; linarith


end
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {T : Op K ℕ}
    {v w h : Cc K} {ε r : ℝ}

def weights (T : Op K ℕ) (v : Cc K) := {a | ∃ f, Sub f v ∧ ‖f‖ ≤ 1 ∧ T f ∞ = a}
def wt (T : Op K ℕ) (v : Cc K) : ℝ := sSup (weights T v)

lemma w0 (T : Op K ℕ) (v : Cc K) : (0:ℝ) ∈ weights T v :=
  ⟨0,fun _ _ => rfl,by simp,by simp⟩
lemma wbounded (T : Op K ℕ) (v : Cc K) : ‖T‖ ∈ upperBounds (weights T v) := by
  rintro a ⟨f,_,hf,rfl⟩
  exact ((le_abs_self _).trans (pt _ ∞)).trans
    ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hf))
lemma wnonneg (T : Op K ℕ) (v : Cc K) : 0 ≤ wt T v :=
  le_csSup ⟨_,wbounded T v⟩ (w0 T v)
lemma wle (T : Op K ℕ) (v : Cc K) : wt T v ≤ ‖T‖ :=
  csSup_le ⟨_,w0 T v⟩ (wbounded T v)
lemma wtest (T : Op K ℕ) (hs : Sub h v) (hh : ‖h‖ ≤ 1) : |T h ∞| ≤ wt T v := by
  apply abs_le.mpr
  have hb : BddAbove (weights T v) := ⟨_,wbounded T v⟩
  have h1 : -T h ∞ ∈ weights T v :=
    ⟨-h,fun x hx => by simp [hs x hx],by simpa using hh, by simp⟩
  exact ⟨neg_le.mp (le_csSup hb h1),le_csSup hb ⟨h,hs,hh,rfl⟩⟩

lemma wtotal (T : Op K ℕ) (hh : ‖h‖ ≤ 1) : |T h ∞| ≤ wt T 1 :=
  wtest T (fun x hx => by simp at hx) hh

lemma near (T : Op K ℕ) (v : Cc K) (he : 0 < ε) :
    ∃ f, Sub f v ∧ ‖f‖ ≤ 1 ∧ wt T v - ε < T f ∞ := by
  obtain ⟨a,⟨f,hf,hh,rfl⟩,hc⟩ := exists_lt_of_lt_csSup ⟨_,w0 T v⟩ (sub_lt_self _ he)
  exact ⟨f,hf,hh,hc⟩

def Sep (v w : Cc K) := ∀ x, v x ≠ 0 → w x = 0

lemma loss (T : Op K ℕ) (hs : Sep v w) {u : Cc K} (hu : ‖u‖ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : ∀ x, v x ≠ 0 → |u x| + a ≤ 1)
    (hw : ∀ x, w x ≠ 0 → |u x| + b ≤ 1) :
    T u ∞ + a*wt T v + b*wt T w ≤ wt T 1 := by
  by_contra! h
  let e := (T u ∞ + a*wt T v + b*wt T w-wt T 1)/(a+b+1)
  have he : 0 < e := div_pos (by linarith) (by positivity)
  obtain ⟨f,hf,h1,h2⟩ := near T v he
  obtain ⟨g,hg,h3,h4⟩ := near T w he
  have hn : ‖u+a • f+b • g‖ ≤ 1 := by
    apply sup_le zero_le_one
    intro x
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    by_cases h : v x = 0
    · simp only [hf x h,mul_zero,add_zero]
      by_cases k : w x = 0
      · simpa [hg x k] using (pt u x).trans hu
      · apply (abs_add_le ..).trans
        rw [abs_mul,abs_of_nonneg hb]
        exact (add_le_add_left (mul_le_of_le_one_right hb ((pt g x).trans h3)) _).trans (hw x k)
    · rw [hg x (hs x h),mul_zero,add_zero]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg ha]
      exact (add_le_add_left (mul_le_of_le_one_right ha ((pt f x).trans h1)) _).trans (hv x h)
  have hi := (le_abs_self _).trans (wtotal T hn)
  simp only [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul] at hi
  have hh : e*(a+b+1)=T u ∞ + a*wt T v + b*wt T w-wt T 1 :=
    div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left h2.le ha,mul_le_mul_of_nonneg_left h4.le hb]

lemma wsum (T : Op K ℕ) (hs : Sep v w) : wt T v+wt T w ≤ wt T 1 := by
  simpa using loss T hs (u:=0) (by simp) zero_le_one zero_le_one
    (by simp) (by simp)

lemma outer (T : Op K ℕ) (hv : Bit v) (he : 0 < ε) :
    ∃ g, ‖g‖ ≤ 1 ∧ (∀ x, v x = 1 → g x = 0) ∧ wt T 1-wt T v-ε < T g ∞ := by
  obtain ⟨f,_,hf,hz⟩ := near T 1 he
  have hw := (le_abs_self _).trans (wtest T (h:=v*f) (v:=v) (fun x hx => by simp [hx])
    ((norm_mul_le ..).trans ((mul_le_mul hv.unit hf (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))
  refine ⟨f-v*f,sup_le zero_le_one ?_,fun x hx => by simp [hx],?_⟩
  · intro x;rcases hv x with h|h
    · simpa [h] using (pt f x).trans hf
    · simp [h]
  · rw [map_sub,ContinuousMap.sub_apply];linarith
def spike (m : ℕ) : Seq := OnePoint.continuousMapMkDiscrete
  (fun i : ℕ => if m ≤ i then 1 else 0) 1 (by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun _ h => (if_pos h).symm))

lemma spike_norm (m : ℕ) : ‖spike m‖ ≤ 1 := by
  apply sup_le zero_le_one
  intro z
  induction z using OnePoint.rec with
  | infty => exact (abs_one.le : |(1:ℝ)| ≤ 1)
  | coe i =>
    change |if m ≤ i then (1:ℝ) else 0| ≤ 1
    split <;> simp

lemma spike_cost {s c : ℝ} (g : Seq) (hg : ‖g‖ < s) (hc : |c| < s) :
    ∀ᶠ m in atTop, ‖g-g ∞ • spike m+c • spike m‖ < s := by
  have hp := flatTail g (sub_pos.mpr hc)
  rw [Nat.cofinite_eq_atTop] at hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop N] with m hm
  apply (ContinuousMap.norm_lt_iff _ ((norm_nonneg _).trans_lt hg)).mpr
  intro z
  change ‖g z-g ∞*spike m z+c*spike m z‖ < s
  rw [Real.norm_eq_abs]
  induction z using OnePoint.rec with
  | infty => simpa [show spike m ∞ = 1 from rfl] using hc
  | coe i =>
    rw [show spike m i = if m ≤ i then (1:ℝ) else 0 from rfl]
    split
    · rename_i h
      rw [mul_one,mul_one]
      exact (abs_add_le ..).trans_lt (by linarith [hN i (hm.trans h)])
    · simpa using (pt g (↑i)).trans_lt hg

lemma flank (hv : Bit v) (gh : ‖h‖ ≤ 1) (hz : ∀ x, v x = 1 → h x = 0)
    {c : ℝ} (hc : |c| ≤ 1) : ‖v+c • h‖ ≤ 1 := by
  apply sup_le zero_le_one
  intro x
  rcases hv x with hx|hx
  · simp only [ContinuousMap.add_apply,hx,zero_add,ContinuousMap.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul hc ((pt _ _).trans gh) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp [hx,hz x hx]

def GoodCost (T : Op K ℕ) (H f : Cc K) (c s : ℝ) :=
  ‖T (f-(T f ∞) • H+c • H)‖ < s
lemma costReady {s c : ℝ} (hs : ‖T‖ < s) (hc : |c| < s) (f : Cc K) (hf : ‖f‖ ≤ 1)
    (H : ℕ → Cc K) (hH : ∀ i, T (H i) = spike i) :
    ∀ᶠ i in atTop, GoodCost T (H i) f c s := by
  have h := spike_cost (T f)
    (((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hf)).trans_lt hs) hc
  simpa only [GoodCost,map_add,map_sub,map_smul,hH] using h

lemma onCell (hl : ∀ x, ‖x‖ ≤ ‖T x‖) {H g : Cc K} {s t η : ℝ} (ht : 1 < t)
    (hst : 2*η*t ≤ t-s) (he0 : 0 ≤ η) (hH : ‖H‖ ≤ 1) (hg : ∀ x, w x = 1 → g x = 0) (hw : Bit w)
    (hp : ∀ c : ℝ, |c|=1 → ∀ e : ℝ, |e|=s →
      GoodCost T H (w+c • g) e (s+η))
    (h1 : |T w ∞|-T g ∞ ≤ η)
    (h2 : s > 0) :
    ∀ x, w x ≠ 0 → |H x| + 1/t ≤ 1 := by
  intro x hx
  have hw1 := (hw x).resolve_left hx
  have hgt := hg x hw1
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, |c|=1 ∧ c*H x = -|H x| := by
    rcases le_total 0 (H x) with h|h
    · exact ⟨-1,by norm_num,by rw [abs_of_nonneg h];ring⟩
    · exact ⟨1,by norm_num,by rw [abs_of_nonpos h];ring⟩
  have hs : 0 < s := h2
  have he : |-(s*c)|=s := by rw [abs_neg,abs_mul,hc,mul_one,abs_of_pos hs]
  have h := (le_abs_self _).trans_lt ((pt _ x).trans_lt ((hl _).trans_lt (hp c hc _ he)))
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,map_add,map_smul,hw1,hgt,mul_zero,add_zero] at h
  have hi := (le_abs_self _).trans_eq (abs_mul (T w ∞) (H x))
  have hz : 1+(s-η)*|H x| < s+η := by
    linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (H x)),
      congrArg (fun z : ℝ => s*z) hc',congrArg (fun z : ℝ => T g ∞*z) hc']
  have hu : |H x| ≤ 1 := (pt H x).trans hH
  have hy : 1+s*|H x| < s+2*η := by linarith [mul_le_of_le_one_right he0 hu]
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by linarith : 0 < t)]
  by_contra! hbad
  linarith [mul_lt_mul_of_pos_right hy (by linarith : 0 < t),mul_lt_mul_of_pos_left hbad hs]

end Forest
end
#print axioms Forest.onCell
