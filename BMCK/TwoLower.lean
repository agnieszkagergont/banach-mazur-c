import BMCK.Pairs
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

def Bval (n : ℕ) : ℝ := (2*n+5+Real.sqrt (4*(n:ℝ)^2+12*n+1))/2

lemma Bpoly (n : ℕ) : (Bval n-3)*(Bval n-2)=2*n*(Bval n-1) := by
  unfold Bval
  linear_combination Real.sq_sqrt (by positivity : 0 ≤ 4*(n:ℝ)^2+12*n+1) / 4

lemma Bpos (n : ℕ) : 2 < Bval n := by
  unfold Bval
  linarith [Nat.cast_nonneg (α:=ℝ) n,Real.sqrt_nonneg (4*(n:ℝ)^2+12*n+1)]

lemma Bprice {n : ℕ} {t b : ℝ} (ht : 2 < t) (hp : (t-3)*(t-2)=2*n*(t-1))
    (hb : 0 ≤ b) (hbt : b < t) :
    t ≤ 1+2*t/(t-b)+n*(2*t*(t-1)/(t*(t-2)+b)) := by
  have h1 := sub_pos.mpr hbt
  have h2 : 0 < t*(t-2)+b := by nlinarith
  have e : (1+2*t/(t-b)+n*(2*t*(t-1)/(t*(t-2)+b)) - t)*((t-b)*(t*(t-2)+b)) =
      b*(b+t)*(t-1) := by
    field_simp
    linear_combination -t*(t-b)*hp
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos h1 h2)
  rw [e]
  have : 0 < t-1 := by linarith
  have : 0 < t := by linarith
  positivity

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {T : Op K ℕ} {t r b : ℝ}
    {v w : Cc K}

def Divide (v w : Cc K) := ∀ x, (v x = 1 ∧ w x = 0) ∨ (v x = 0 ∧ w x = 1)
lemma Divide.symm (d : Divide v w) : Divide w v := by
  intro x;rcases d x with h|h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

lemma Divide.unit (d : Divide v w) {a : ℝ} (ha : |a| ≤ 1) : ‖v+a • w‖ ≤ 1 := by
  apply sup_le zero_le_one
  intro x
  rcases d x with ⟨h,g⟩|⟨h,g⟩
  · simp [h,g]
  · simpa [h,g] using ha

lemma Divide.sign (d : Divide v w) (T : Op K ℕ) (h : |T v ∞| ≤ |T w ∞|) :
    ∃ f, (∀ x, |f x| = 1) ∧ |T f ∞| = |T w ∞| - |T v ∞| := by
  have hs : ∃ a : ℝ, |a| = 1 ∧ |T v ∞ + a*T w ∞| = |T w ∞| - |T v ∞| := by
    generalize T v ∞ = p, T w ∞ = q at *
    rcases le_total 0 p with hp|hp <;> rcases le_total 0 q with hq|hq
    · rw [abs_of_nonneg hp,abs_of_nonneg hq] at *
      exact ⟨-1,by norm_num,by rw [abs_of_nonpos (by linarith : p + -1*q ≤ 0)];ring⟩
    · rw [abs_of_nonneg hp,abs_of_nonpos hq] at *
      exact ⟨1,by norm_num,by rw [abs_of_nonpos (by linarith : p + 1*q ≤ 0)];ring⟩
    · rw [abs_of_nonpos hp,abs_of_nonneg hq] at *
      exact ⟨1,by norm_num,by rw [abs_of_nonneg (by linarith : 0 ≤ p + 1*q)];ring⟩
    · rw [abs_of_nonpos hp,abs_of_nonpos hq] at *
      exact ⟨-1,by norm_num,by rw [abs_of_nonneg (by linarith : 0 ≤ p + -1*q)];ring⟩
  obtain ⟨a,ha,he⟩ := hs
  refine ⟨v+a • w,?_,by simpa using he⟩
  intro x; rcases d x with ⟨h,g⟩|⟨h,g⟩ <;> simp [h,g,ha]

lemma Divide.cancel (d : Divide v w) (T : Op K ℕ) (h : |T v ∞| ≤ |T w ∞|) :
    ∃ f, (∀ x, v x = 1 → f x = 1) ∧ ‖f‖ ≤ 1 ∧ T f ∞ = 0 := by
  by_cases hw : T w ∞ = 0
  · refine ⟨v,fun _ e => e,?_,abs_nonpos_iff.mp (by simpa [hw] using h)⟩
    simpa using d.unit (a:=0) (by simp)
  have ha : |-(T v ∞ / T w ∞)| ≤ 1 := by
    rw [abs_neg,abs_div,div_le_iff₀ (abs_pos.mpr hw),one_mul]
    exact h
  refine ⟨_,?_,d.unit ha,?_⟩
  · intro x hx
    rcases d x with hd|hd
    · simp [hd.1,hd.2]
    · linarith [hd.1]
  · simp;field_simp

lemma Divide.cap (d : Divide v w) (hn : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ r)
    (hv : Bit v) : Cap T v (T v) (T w) r := by
  have hw : ‖w‖ ≤ 1 := by simpa using d.symm.unit (a:=0) (by simp)
  have ht := innerCap hn hv hw
  have hz : v*w = 0 := by
    ext x;rcases d x with h|h <;> simp [h.1,h.2]
  simpa [hz] using ht

lemma peak (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T)
    (hn : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ r) (hr : r < t) (ht : 2 < t)
    {f : Cc K} (hf : ∀ x, |f x| = 1) (he : |T f ∞| = b) :
    ∃ y, ‖y‖ ≤ 1 ∧ r-|T y ∞| < t - (t-b)/(t-1) := by
  classical
  let s := (r+t)/2
  have hrt : r < s := by unfold s;linarith
  have hst : s < t := by unfold s;linarith
  have hfn : ‖T f‖ ≤ r := hn _ (sup_le zero_le_one fun x => (hf x).le)
  have hb : b ≤ r := he ▸ (pt _ ∞).trans hfn
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hfn.trans hrt.le)
  let a := T f ∞
  let P (i : ℕ) := |T f i-a| < t-s
  have hp : ∀ᶠ i in cofinite, P i := flatTail _ (sub_pos.mpr hst)
  let z : Seq := OnePoint.continuousMapMkDiscrete (fun i => if P i then (1:ℝ) else 0) 1
    (tendsto_const_nhds.congr' (hp.mono fun _ h => (if_pos h).symm))
  obtain ⟨x,hx⟩ := hs z
  have hu (c : ℝ) (hc : |c|=s) : ‖f-a • x+c • x‖ ≤ t := by
    apply (hl _).trans
    rw [map_add,map_sub,map_smul,map_smul,hx]
    apply sup_le (by linarith)
    intro p
    change |T f p - a*z p + c*z p| ≤ t
    induction p using OnePoint.rec with
    | infty =>
      change |a-a*1+c*1| ≤ t
      simpa using hc.trans_le hst.le
    | coe i =>
      change |T f i-a*(if P i then 1 else 0)+c*(if P i then 1 else 0)| ≤ t
      split
      · rename_i h
        rw [mul_one,mul_one]
        exact (abs_add_le ..).trans (by unfold P at h; linarith)
      · simpa using (pt (T f) (↑i)).trans (hfn.trans hr.le)
  have hq : 0 < (s-b)/(t-1) := div_pos (by linarith) (by linarith)
  refine ⟨((s-b)/(t-1)) • x,?_,?_⟩
  · apply sup_le zero_le_one
    intro p
    have hh := twice (a:=f p/2) (b:=a*x p) (h:=s*x p) (r:=t)
      (by rw [show 2*(f p/2)=f p by ring];exact (pt _ p).trans (hu s (abs_of_nonneg hs0)))
      (by rw [show 2*(f p/2)=f p by ring,sub_eq_add_neg _ (s*x p),← neg_mul]
          exact (pt _ p).trans (hu (-s) (by rw [abs_neg,abs_of_nonneg hs0])))
    rw [abs_div,hf,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_mul,abs_of_nonneg hs0,
      show |a|=b from he] at hh
    rw [ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hq,div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : 0 < t-1)]
    linarith
  · rw [map_smul,hx,ContinuousMap.smul_apply,smul_eq_mul,show z ∞=1 from rfl,mul_one,abs_of_pos hq]
    have h1 : 0 < t-1 := by linarith
    field_simp
    rw [div_lt_div_iff_of_pos_right h1]
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0<t-2 by linarith)]
variable {n : ℕ}

theorem twoLowerAux (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T)
    (d : Divide v w) (hv : Depth (n+1) v) (hw : |T v ∞| ≤ |T w ∞|) :
    Bval n ≤ ‖T‖ := by
  by_contra! hbad
  let t := Bval n
  let b := |T w ∞|-|T v ∞|
  have h0 := Bpos n
  have ht : 2 < t := h0
  have hr : ‖T‖ < t := hbad
  have hn (x) (hx : ‖x‖ ≤ 1) : ‖T x‖ ≤ ‖T‖ :=
    (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  obtain ⟨f,hf,he⟩ := d.sign T hw
  have hb : 0 ≤ b := sub_nonneg.mpr hw
  have hbt : b < t := he.symm.trans_lt (((pt _ ∞).trans (hn f (sup_le zero_le_one fun x => (hf x).le))).trans_lt hr)
  obtain ⟨y,hy,hq⟩ := peak hl hs hn hr ht hf he
  obtain ⟨u,hu,hu',hz⟩ := d.cancel T hw
  have ht0 : 0 < t := by linarith
  have hp := sub_pos.mpr hbt
  have h1 : 0 < t-1 := by linarith
  have h2 : 0 < t*(t-2)+b := by nlinarith
  have hs' : Tests (fun _ : Unit => T) ‖T‖ :=
    ⟨fun _ => hn,fun x _ _ h => (hl x).trans_lt (h ())⟩
  have ha : 0 < 2*t/(t-b) := by positivity
  have hc : 0 < 2*t*(t-1)/(t*(t-2)+b) := by positivity
  have hq' : ‖T‖-|T y ∞| < (t*(t-2)+b)/(t-1) := by
    refine hq.trans_eq ?_
    change t-(t-b)/(t-1) = _
    field_simp;ring
  have hg := gain hs' ht0 (y:=fun _ => y) (fun _ => hy)
    (U:=fun _ => T v) (H:=fun _ => T w) hv ha hc hu (fun _ => (hn _ hu').trans_lt hr)
    (fun _ => d.cap hn hv.bit)
    (fun _ => by
      rw [hz,abs_zero,mul_zero,zero_add]
      exact (mul_lt_mul_of_pos_left (show ‖T‖+|T v ∞|-|T w ∞| < t-b by unfold b;linarith)
        ha).trans_eq (by field_simp))
    (fun _ => by
      rw [hz,abs_zero,mul_zero,zero_add]
      exact (mul_lt_mul_of_pos_left hq' hc).trans_eq (by field_simp))
  exact not_lt_of_ge (Bprice ht (Bpoly n) hb hbt) hg

theorem twoLower (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T)
    (d : Divide v w) (hv : Depth (n+1) v) (hw : Depth (n+1) w) :
    Bval n ≤ ‖T‖ := by
  rcases le_total |T v ∞| |T w ∞| with h|h
  · exact twoLowerAux hl hs d hv h
  · exact twoLowerAux hl hs d.symm hw h

lemma Depth.enlarge {a : Cc K} (d : Depth (n+1) v) (ha : Bit a) (hv : Sub v a) :
    Depth (n+1) a := by
  obtain ⟨_,u,hu,hd⟩ := d
  exact ⟨ha,u,hu,fun j => ⟨(hd j).1.trans hv,(hd j).2⟩⟩

set_option maxHeartbeats 850000 in
theorem lowerOne {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Lower (Cc (Many (n+1) k)) (Cc (Many 1 1)) (Bval n) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  haveI : Nonempty (Ord (n+1)) :=
    ⟨⟨1,le_rfl,Ordinal.one_le_iff_ne_zero.mpr (Wpos _).ne'⟩⟩
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  let v : Cc (Fin k × Ord (n+1)) := slice i 1
  let w := 1-v
  have d := (ordinalModel (Nat.succ_pos n)).2
  have hv : Depth (n+1) v := slice_depth i d
  have he : Divide v w := by
    intro x;rcases hv.bit x with h|h
    · exact Or.inr ⟨h,by simp [w,h]⟩
    · exact Or.inl ⟨h,by simp [w,h]⟩
  have hw : Depth (n+1) w := by
    apply (slice_depth j d).enlarge
    · intro x;rcases he x with h|h
      · exact Or.inl h.2
      · exact Or.inr h.2
    · rintro ⟨l,x⟩ hx
      by_cases hl : l=j
      · have hij : j ≠ i := by simp [i,j]
        simp [w,v,hl,hij] at hx
      · simp [hl]
  exact (lowerTransfer (E:=Cc (Fin k × Ord (n+1))) (F:=Seq) (fun T hl hs => twoLower (T:=T) hl hs he hv hw)).move
    (pull (Segments.finite (W^(n+1)) k)) single
end Forest
end
#print axioms Forest.lowerOne
