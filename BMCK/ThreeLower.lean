import BMCK.ThreePrice
import BMCK.CommonTail
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

lemma margin {a Q r t ε b : ℝ} (ht : 1 < t) (hqt : Q ≤ r) (ha : 0 ≤ a)
    (h3 : 3*a ≤ Q) (he : 0 < ε) (hε : 4*t*((3+2*t)*ε) = t-r)
    (hb : b ≤ r-Q+2*a+3*ε) :
    (2*t/(t-Q+2*a)+(3+2*t)*ε)*b < 2*t := by
  let d := (3+2*t)*ε
  have ht0 : 0 < t := by linarith
  have hd : 0 < d := by unfold d;positivity
  have hh : 4*t*d = t-r := hε
  have hrd : r < t := by nlinarith
  have hdε : 3*ε ≤ d := by unfold d;nlinarith
  have hv : 0 < t-Q+2*a := by linarith
  have ha' : 1 ≤ 2*t/(t-Q+2*a) := (le_div_iff₀ hv).mpr (by linarith)
  have hc : b+2*t*d < t-Q+2*a := by nlinarith
  have h0 := mul_lt_mul_of_pos_left hc (zero_lt_one.trans_le ha')
  rw [div_mul_cancel₀ _ hv.ne'] at h0
  have h1 := mul_le_mul_of_nonneg_right ha' (show 0 ≤ 2*t*d by positivity)
  have h2 : b ≤ 2*t := by nlinarith
  change (2*t/(t-Q+2*a)+d)*b < 2*t
  linarith [mul_le_mul_of_nonneg_left h2 hd.le]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {T : Op K ℕ} {n : ℕ}

theorem threeCore (D : Three K n) (hn : 1 ≤ n)
    (hl : ∀ x, ‖x‖ ≤ ‖T x‖) (hs : Function.Surjective T) :
    Rval (n+1) ≤ ‖T‖ := by
  by_contra! hbad
  let t := Rval (n+1)
  let r := ‖T‖
  let Q := wt T 1
  let a := D.least T
  have ht : 1 < t := rpos (Nat.succ_pos n)
  have ht0 := zero_lt_one.trans ht
  have hrt : r < t := hbad
  have hQr : Q ≤ r := wle T 1
  have hQt := hQr.trans_lt hrt
  have ha : 0 ≤ a := D.min_nonneg T
  have h3 : 3*a ≤ Q := D.three_min T
  let e := (t-r)/(4*t*(3+2*t))
  have he : 0 < e := div_pos (by linarith) (by positivity)
  have heq : 4*t*((3+2*t)*e)=t-r := by
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 4*t*(3+2*t) ≠ 0)]
  obtain ⟨i,v,hvi,hv,hp,hva⟩ := D.pick T he
  obtain ⟨j,hij,hj⟩ := D.other T i
  obtain ⟨h,hh,hz,hh'⟩ := outer T hv he
  have hv' : |T v ∞| ≤ wt T v := wtest T (fun _ hx => hx) hv.unit
  have hh1 : |T v ∞|-T h ∞ ≤ 2*a-Q+3*e := by unfold a Q; linarith
  obtain ⟨H,hH,hH1,hHj,hHc⟩ := tailTwo hl hs hrt ht (D.bits j) hj hv hh hz
  have hQ : 1 ≤ Q := by
    have hu := wtotal T hH
    rw [hH1,abs_one] at hu
    exact hu
  obtain ⟨b,c,hb,hb',hc,hw⟩ := signWindow hH (D.p i) he
  obtain ⟨w,hsw,d,hw1,hw2⟩ := D.deep i v hvi hv hp H e he
  have hswi := hsw.trans hvi
  have hsep : Sep w (D.D j) := fun x hx => D.sep i j hij x (fun h => hx (hswi x h))
  have hcost : 1+(1-b)*a+(1/t)*a ≤ Q := by
    have h1 : 0 ≤ 1-b := by linarith
    have h2 : 0 ≤ 1/t := by positivity
    have h3' := loss T hsep hH h1 h2 (fun x hx => by
      have hw' := (hw x (hw2 x ((d.bit x).resolve_left hx))).1
      linarith) hHj
    rw [hH1] at h3'
    exact (add_le_add (add_le_add_left
      (mul_le_mul_of_nonneg_left (D.min_le T hswi d.bit hw1) h1) _)
      (mul_le_mul_of_nonneg_left (D.least_le T j) h2)).trans h3'
  let u := v+c • h-(T (v+c • h) ∞) • H
  have hu : ‖T u‖ < t := hHc c hc
  have hu0 : T u ∞=0 := by
    unfold u
    rw [map_sub,map_smul,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,hH1,mul_one,sub_self]
  have hlow (x) (hx : w x = 1) : 1+(Q-2*a)*b-(3+2*t)*e ≤ u x := by
    have hvx := (hv x).resolve_left (fun hnz => by linarith [hsw x hnz])
    exact lowerValue hrt.le hv hh hz hc hb hb' he.le hh1 x hvx (hw x (hw2 x hx)).2
  obtain ⟨y,_,hy,hy'⟩ := near T 1 (sub_pos.mpr hrt)
  have hfirst := margin ht hQr ha h3 he heq
    (b:=r+|T v ∞|-|T h ∞|) (by linarith [le_abs_self (T h ∞)])
  have hlast : 2*t/(t-Q)*(r-|T y ∞|) < 2*t := by
    have h1 : r-|T y ∞| < t-Q := by unfold Q;linarith [le_abs_self (T y ∞)]
    exact (mul_lt_mul_of_pos_left h1 (div_pos (by positivity) (sub_pos.mpr hQt))).trans_eq
      (div_mul_cancel₀ _ (sub_pos.mpr hQt).ne')
  have hts : Tests (fun _ : Unit => T) r :=
    ⟨fun _ x hx => (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx),
      fun x _ _ h => (hl x).trans_lt (h ())⟩
  have h0 : 0 < t-Q := sub_pos.mpr hQt
  have hg := gainWeak hts ht0 (y:=fun _ => y) (fun _ => hy)
    (U:=fun _ => T v) (H:=fun _ => T h) d
    (by positivity : 0 < 2*t/(t-Q+2*a)+(3+2*t)*e) (by positivity : 0 < 2*t/(t-Q))
    hlow (fun _ => hu) (fun _ => outerCap hv hh hz hsw)
    (fun _ => by rw [hu0,abs_zero,mul_zero,zero_add];exact hfirst)
    (fun _ => by rw [hu0,abs_zero,mul_zero,zero_add];exact hlast)
  have Hfinal := uPrice hn (t:=t) rfl hQ hQt ha h3 hb hcost
  linarith only [hg,Hfinal]

theorem manyToOne {k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    Exact (Cc (Many (n+1) k)) (Cc (Many 1 1)) (Rval (n+1)) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  let D := Three.build hk (ordinalModel hn).2
  have l : Lower (Cc (Fin k × Up ℕ (Ord n))) Seq (Rval (n+1)) :=
    lowerTransfer (fun T hl hs => threeCore D hn hl hs)
  let i := (pull (Segments.finite (W^(n+1)) k)).trans
    (pull ((Homeomorph.refl (Fin k)).prodCongr (ordStep n)))
  exact closeBounds (zero_le_one.trans (rpos (Nat.succ_pos n)).le)
    (allUpper hn (by omega) le_rfl) (l.move i single)
end Forest
end
#print axioms Forest.manyToOne
