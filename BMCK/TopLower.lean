import BMCK.Glide
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {K I : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace I] [DiscreteTopology I]
variable {J : Type*} {n : ℕ}

lemma price (hn : 1 ≤ n) {t q : ℝ} (ht : t < A n) (hq : 1 ≤ q) (hqt : q < t) :
    (t-q)*(t+q)/2 ≤ (t-q)+n*(t+q) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : n+1 ≤ A n := by unfold A; linarith [Real.sqrt_nonneg ((n:ℝ)*(n+4))]
  have hh : t^2-2*((n:ℝ)+1)*t-2*(n:ℝ)+1 ≤ 0 := by
    by_cases h : 2*((n:ℝ)+1) ≤ t
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (show 0 ≤ A n+t-2*((n:ℝ)+1) by linarith),Aeq n]
    · nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr (not_le.mp h).le)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hq),sq_nonneg (q-1)]

def Compatible (T : Op K I) (h : Cc K) (H : Out I) (r : ℝ) :=
  (∀ v, ‖v+h‖ ≤ 1 → ‖T v + H‖ ≤ r) ∧ (∀ v, ‖v-h‖ ≤ 1 → ‖T v - H‖ ≤ r)

lemma protect {h a : Cc K} {H : Out I} {T : Op K I} {r : ℝ}
    (c : Compatible T h H r) (hh : ‖h‖ ≤ 1) (ha : Bit a) :
    Shield T a (H - T (a*h)) r := by
  intro u hs hu
  have h1 : ‖u-a*h+h‖ ≤ 1 := by
    apply sup_le zero_le_one
    intro x
    rcases ha x with hx|hx
    · simpa [hx,hs x hx] using (pt h x).trans hh
    · simpa [hx] using (pt u x).trans hu
  have h2 : ‖u+a*h-h‖ ≤ 1 := by
    apply sup_le zero_le_one
    intro x
    rcases ha x with hx|hx
    · simpa [hx,hs x hx] using (pt h x).trans hh
    · simpa [hx] using (pt u x).trans hu
  -- Apply the two one-sided estimates separately.
  have he : ‖T (u-a*h)+H‖ ≤ r := by
    exact c.1 _ h1
  have hf : ‖T (u+a*h)-H‖ ≤ r := by
    exact c.2 _ h2
  rw [map_sub] at he
  rw [map_add] at hf
  rw [show T u + (H-T (a*h)) = T u - T (a*h)+H by abel,
      show T u - (H-T (a*h)) = T u + T (a*h)-H by abel]
  exact ⟨he,hf⟩

theorem lower {T : Op K I} {h : Cc K} {H : Out I} {r : ℝ}
    (hn : 1 ≤ n) (hnorm : ∀ x, ‖T x‖ ≤ r*‖x‖)
    (hh : ‖h‖ ≤ 1) (c : Compatible T h H r) (hQ : 1 ≤ |H ∞|)
    (hQr : |H ∞| ≤ r) (hT : |T 1 ∞| ≤ |H ∞|)
    {a : J → Cc K} (ha : Apart a) (hd : ∀ i, Depth n (a i))
    (hf : ∃ᶠ i in cofinite, ∀ x, Sub x (a i) → ‖x‖ ≤ ‖T x‖) : A n ≤ r := by
  by_contra! hbad
  obtain ⟨t,hrt,ht⟩ := exists_between hbad
  let q := |H ∞|
  let e := (t-r)/8
  let b := t+q
  let R := (t-q)*b/2
  have hqt : q < t := hQr.trans_lt hrt
  have hq : 1 ≤ q := hQ
  have he : 0 < e := by unfold e;linarith
  have hb : 1 < b := by unfold b;linarith
  have htq : 0 < t-q := sub_pos.mpr hqt
  have hr : r-q ≥ 0 := sub_nonneg.mpr hQr
  have hR : 0 < R := by unfold R; positivity
  have cost : 2*e+b*(r-q+3*e) < 2*R := by
    unfold R e b
    unfold b at hb
    nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hrt)]
  have hau := fun j => (hd j).bit.unit
  have hva := small ha hau T
  have hprod : Apart (fun i => a i*h) := by
    intro i j hij x hnz
    rw [ContinuousMap.mul_apply,ha i j hij x (fun hh => hnz (by simp [hh])),zero_mul]
  have hvb := small hprod (fun j => (norm_mul_le ..).trans
    ((mul_le_mul (hau j) hh (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))) T ∞
  have h1 : |T 1 ∞| < q+e := hT.trans_lt (lt_add_of_pos_right _ he)
  have hc := selectSmall (g:=fun j => T (a j)) hva (atTail _ h1)
    (show 0 < b/2 by linarith)
  have sm : ∀ᶠ j in cofinite, |T (a j) ∞| < min e (e/(t-q)) := by
    exact (hva ∞).abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  have sp : ∀ᶠ j in cofinite, |T (a j*h) ∞| < e :=
    hvb.abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < e))
  obtain ⟨i,⟨hi,hsm,hsp⟩,hex⟩ := frequently_iff.mp hf (hc.and (sm.and sp))
  have hH : q-e < |(H - T (a i*h)) ∞| := by
    rw [ContinuousMap.sub_apply]
    have hh := abs_sub_le (H ∞) (T (a i*h) ∞) 0
    simp only [sub_zero] at hh
    unfold q; linarith
  have hA : ‖T (a i)‖ < b/2 := by
    apply ((T _).norm_lt_iff (by linarith : 0 < b/2)).mpr
    intro z
    rw [Real.norm_eq_abs]
    have hpt : 2*|T (a i) z| ≤ r + |T 1 z| := by
      have hh := (hd i).bit
      have h2 := Bit.diff (a:=(1:Cc K)) (fun _ => Or.inr rfl) hh
        (fun x hx => by simp at hx)
      have ht' := (pt _ z).trans ((hnorm _).trans (mul_le_of_le_one_right
        (show 0 ≤ r by linarith) h2))
      rw [map_sub,map_smul,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul] at ht'
      have hle := abs_add_le (2*T (a i) z - T 1 z) (T 1 z)
      rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hle
      linarith
    have good (hh : |T 1 z| < q+e) : |T (a i) z| < b/2 := by
      unfold e at hh;unfold b;linarith
    induction z using OnePoint.rec with
    | infty => exact good h1
    | coe k =>
      by_cases hk : |T 1 (↑k)| < q+e
      · exact good hk
      · exact hi k hk
  let f := (t-q) • a i
  have hff : ‖T f‖ < R := by
    unfold f R
    rw [map_smul, mul_div_assoc]
    refine lt_of_eq_of_lt (norm_smul (t-q) (T (a i))) ?_
    rw [Real.norm_eq_abs,abs_of_pos htq]
    exact mul_lt_mul_of_pos_left hA htq
  have hff' : |T f ∞| < e := by
    simp only [f,map_smul,ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos htq]
    rw [mul_comm]
    exact (lt_div_iff₀ htq).mp (lt_min_iff.mp hsm).2
  have hg := glide hex (protect c hh (hd i).bit) hH he (by linarith : 0 < b) cost
    (hd i) (fun _ hx => hx) (f:=f) (fun x hx => by simp [f,hx]) (s:=t-q)
    (fun x hx => by simp [f,hx]) hff (lt_min_iff.mp hsm).1 hff'
  exact not_lt_of_ge (price hn ht hq hqt) hg
end Forest
