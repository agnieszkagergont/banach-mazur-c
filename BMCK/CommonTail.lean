import BMCK.ThreeCells
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {T : Op K ℕ}
    {v w h : Cc K} {ε r t s : ℝ}

lemma eventually_sign {α : Type*} {l : Filter α} {P : α → ℝ → Prop} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ c, |c|=a → ∀ᶠ i in l, P i c) : ∀ᶠ i in l, ∀ c, |c|=a → P i c := by
  filter_upwards [h a (abs_of_nonneg ha),h (-a) (by rw [abs_neg,abs_of_nonneg ha])] with i hi hj c hc
  rcases (abs_eq ha).mp hc with h1|h1
  · rwa [h1]
  · rwa [h1]

lemma tailTwo (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T)
    (hrt : ‖T‖ < t) (ht : 1 < t) (hw : Bit w) (hm : 2*wt T w ≤ wt T 1)
    (hv : Bit v) (hh : ‖h‖ ≤ 1) (hz : ∀ x, v x = 1 → h x = 0) :
    ∃ H, ‖H‖ ≤ 1 ∧ T H ∞ = 1 ∧ (∀ x, w x ≠ 0 → |H x| + 1/t ≤ 1) ∧
      ∀ c : ℝ, |c|=1 → ‖T ((v+c • h)-(T (v+c • h) ∞) • H)‖ < t := by
  let s := (‖T‖+t)/2
  have hrs : ‖T‖ < s := by unfold s;linarith
  have hst : s < t := by unfold s;linarith
  have hs0 := (norm_nonneg T).trans_lt hrs
  let η := (t-s)/(2*t)
  have ht0 : 0 < t := by linarith
  have he : 0 < η := div_pos (by linarith) (by positivity)
  have hsη : ‖T‖ < s+η := by linarith
  have he' : 2*η*t ≤ t-s := by unfold η;apply le_of_eq;field_simp;ring
  obtain ⟨g,gh,g0,gl⟩ := outer T hw he
  have hw' := wtest T (v:=w) (fun _ hx => hx) hw.unit
  have hb : |T w ∞|-T g ∞ ≤ η := by linarith
  choose H hH using fun i => hs (spike i)
  have hhH (i) : ‖H i‖ ≤ 1 := (hl _).trans (by rw [hH];exact spike_norm _)
  have hp : ∀ᶠ i in atTop, ∀ c : ℝ, |c|=1 → ∀ e : ℝ, |e|=s →
      GoodCost T (H i) (w+c • g) e (s+η) := by
    refine eventually_sign zero_le_one fun c hc => eventually_sign hs0.le fun e hE => ?_
    exact costReady hsη (by linarith : |e| < s+η) _ (flank hw gh g0 hc.le) H hH
  have hq : ∀ᶠ i in atTop, ∀ c : ℝ, |c|=1 →
      GoodCost T (H i) (v+c • h) 0 t :=
    eventually_sign zero_le_one fun c hc =>
      costReady hrt (by simpa using ht0 : |(0:ℝ)| < t) _ (flank hv hh hz hc.le) H hH
  obtain ⟨i,hi,hj⟩ := (hp.and hq).exists
  refine ⟨H i,hhH i,by rw [hH];rfl,
    onCell hl ht he' he.le (hhH i) g0 hw hi hb hs0,?_⟩
  intro c hc
  simpa only [GoodCost,zero_smul,add_zero] using hj c hc

lemma outerCap (hv : Bit v) (hh : ‖h‖ ≤ 1) (hz : ∀ x, v x = 1 → h x = 0)
    (ha : Sub w v) : Cap T w (T v) (T h) ‖T‖ := by
  have hn (z) (hu : ‖z‖ ≤ 1) : ‖T z‖ ≤ ‖T‖ :=
    (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have H := innerCap hn hv hh
  have he : v*h = 0 := by
    ext x;rcases hv x with h'|h'
    · simp [h']
    · simp [h',hz x h']
  rw [he,map_zero,sub_zero] at H
  exact fun f hf hs => H f hf (hs.trans ha)

lemma signWindow {H : Cc K} (hu : ‖H‖ ≤ 1) (p : K) (he : 0 < ε) :
    ∃ b c : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ |c|=1 ∧
    ∀ x, |H x-H p| < ε → |H x| ≤ b ∧ |H x+c*b| ≤ 2*ε := by
  let b := min 1 (|H p|+ε)
  have hp : |H p| ≤ b := le_min ((pt _ _).trans hu) (by linarith)
  have hb : b ≤ |H p|+ε := min_le_right ..
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, |c|=1 ∧ c*|H p| = -H p := by
    rcases le_total 0 (H p) with h|h
    · exact ⟨-1,by norm_num,by rw [abs_of_nonneg h];ring⟩
    · exact ⟨1,by norm_num,by rw [abs_of_nonpos h];ring⟩
  refine ⟨b,c,(abs_nonneg _).trans hp,min_le_left ..,hc,?_⟩
  intro x hx
  constructor
  · apply le_min ((pt _ _).trans hu)
    have h := abs_sub_le (H x) (H p) 0
    simp only [sub_zero] at h
    linarith
  · rw [show H x+c*b=H x-H p+c*(b-|H p|) by rw [mul_sub,hc'];ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,hc,one_mul,abs_of_nonneg (by linarith : 0 ≤ b-|H p|)]
    linarith

lemma lowerValue {H : Cc K} {b c a Q : ℝ}
    (ht : ‖T‖ ≤ t) (hv : Bit v) (hh : ‖h‖ ≤ 1) (hz : ∀ x, v x = 1 → h x = 0)
    (hc : |c| = 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (he : 0 ≤ ε)
    (h1 : |T v ∞|-T h ∞ ≤ 2*a-Q+3*ε)
    (x : K) (hx : v x=1) (hhx : |H x+c*b| ≤ 2*ε) :
    1+(Q-2*a)*b-(3+2*t)*ε ≤ ((v+c • h)-(T (v+c • h) ∞) • H) x := by
  let f := v+c • h
  have hf := flank hv hh hz hc.le
  have hf' : |T f ∞| ≤ t :=
    (pt _ ∞).trans (((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hf)).trans ht)
  have hf1 : f x = 1 := by simp [f,hx,hz x hx]
  have hs : c*T f ∞ ≥ Q-2*a-3*ε := by
    have hc2 : c*c=1 := by
      rcases (abs_eq zero_le_one).mp hc with h|h <;> rw [h] <;> norm_num
    have h2 := neg_le_abs (c*T v ∞)
    rw [abs_mul,hc,one_mul] at h2
    unfold f
    rw [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      mul_add,← mul_assoc,hc2,one_mul]
    linarith
  have hx' := (le_abs_self (T f ∞*(H x+c*b))).trans
    ((abs_mul _ _).trans_le (mul_le_mul hf' hhx (abs_nonneg _) ((abs_nonneg _).trans hf')))
  change _ ≤ f x-T f ∞*H x
  rw [hf1]
  linarith [mul_le_mul_of_nonneg_right hs hb,mul_le_of_le_one_right he hb']
end Forest
end
