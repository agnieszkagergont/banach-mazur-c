import BMCK.Segments
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

variable {K I J : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace I] [DiscreteTopology I]
   {T : Op K I} {w : ℕ → Cc K} {f v h : Cc K} {s a b R r : ℝ}

def Cap (T : Op K I) (v : Cc K) (U H : Out I) (r : ℝ) :=
  ∀ y, Bit y → Sub y v → ∀ z, 2*|T y z| ≤ r+|U z|-|H z|

lemma initialCap (hn : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ r)
    (hv : Bit v) (hu : ‖h‖ ≤ 1) (hz : ∀ x, v x = 1 → h x = 1) :
    Cap T v (T h) 0 r := by
  intro y hy sub z
  have hh : ‖(2:ℝ) • y - h‖ ≤ 1 := by
    apply sup_le zero_le_one
    intro x
    rcases hy x with hx|hx
    · simpa [hx] using (pt h x).trans hu
    · have h1 : v x = 1 := (hv x).resolve_left (fun e => by linarith [sub x e])
      norm_num [hx,hz x h1]
  have e := (pt _ z).trans (hn _ hh)
  rw [map_sub,map_smul,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul] at e
  apply twice <;> simpa using e

lemma innerCap (hn : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ r)
    (hv : Bit v) (hh : ‖h‖ ≤ 1) : Cap T v (T v) (T h - T (v*h)) r := by
  have hc : Compatible T h (T h) r :=
    ⟨fun _ h1 => by rw [← map_add];exact hn _ h1,
     fun _ h1 => by rw [← map_sub];exact hn _ h1⟩
  exact fun _ hy hs => nextBound (protect hc hh hv) (fun _ hx => hx) hv hy hs

lemma shift {U H : Out I} (hw : Apart w) (hs : ∀ i, Bit (w i) ∧ Sub (w i) v)
    (ha : 0 < a) (cap : Cap T v U H r) (hr : ‖T f‖ < R)
    (hc : 2*|T f ∞|+a*(r+|U ∞|-|H ∞|) < 2*R) :
    ∀ᶠ i in cofinite, ‖T (f+a • w i)‖ < R := by
  have ht := small hw (fun i => (hs i).1.unit) T
  let P (z : OnePoint I) := 2*|T f z|+a*(r+|U z|-|H z|) < 2*R
  have hlim (g : Out I) := (OnePoint.continuous_iff_from_discrete _).mp g.continuous
  have hp : ∀ᶠ i : I in cofinite, P i := by
    have H1 := ((hlim (T f)).abs.const_mul 2).add
      ((((hlim U).abs.const_add r).sub (hlim H).abs).const_mul a)
    exact H1.eventually (gt_mem_nhds hc)
  have hm : 0 < (R-‖T f‖)/a := div_pos (by linarith) ha
  have hg := selectSmall (g:=fun i => T (w i)) ht hp hm
  filter_upwards [hg] with i hi
  apply ((T _).norm_lt_iff ((norm_nonneg _).trans_lt hr)).mpr
  intro z
  rw [Real.norm_eq_abs,map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  refine (abs_add_le ..).trans_lt ?_
  rw [abs_mul,abs_of_pos ha]
  by_cases hz : P z
  · have hh := mul_le_mul_of_nonneg_left (cap _ (hs i).1 (hs i).2 z) ha.le
    unfold P at hz
    linarith
  · induction z using OnePoint.rec with
    | infty => exact (hz hc).elim
    | coe k =>
      have hh := (lt_div_iff₀ ha).mp (hi k hz)
      linarith [pt (T f) (↑k)]

lemma budgetNext (hw : Apart w) (hs : ∀ i, Bit (w i)) (hh : ‖h‖ ≤ 1)
    (hc : 2*|T f ∞|+b*(r-|T h ∞|) < 2*R) :
    ∀ᶠ i in cofinite,
      2*|T (f+a • w i) ∞|+b*(r-|T h ∞|) < 2*R ∧
      2*|T (f+a • w i) ∞|+b*(r+|T (w i) ∞|-|(T h-T (w i*h)) ∞|) < 2*R := by
  have ht := small hw (fun i => (hs i).unit) T ∞
  have hprod : Apart (fun i => w i*h) := by
    intro i j hij x hnz
    rw [ContinuousMap.mul_apply,hw i j hij x (fun hh => hnz (by simp [hh])),zero_mul]
  have hv := small hprod (fun j => (norm_mul_le ..).trans
    ((mul_le_mul (hs j).unit hh (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))) T ∞
  have hf : Tendsto (fun i => 2*|T (f+a • w i) ∞|) cofinite (𝓝 (2*|T f ∞|)) := by
    simpa only [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      mul_zero,add_zero] using (((ht.const_mul a).const_add (T f ∞)).abs.const_mul 2)
  have hh' : Tendsto (fun i => b*(r+|T (w i) ∞|-|(T h-T (w i*h)) ∞|))
      cofinite (𝓝 (b*(r-|T h ∞|))) := by
    simpa only [ContinuousMap.sub_apply,abs_zero,add_zero,sub_zero] using
      (((ht.abs.const_add r).sub ((hv.const_sub (T h ∞)).abs)).const_mul b)
  exact ((hf.add_const _).eventually (gt_mem_nhds hc)).and
    ((hf.add hh').eventually (gt_mem_nhds hc))
variable [Finite J] {L : J → Op K I}
def Tests (L : J → Op K I) (r : ℝ) :=
  (∀ j x, ‖x‖ ≤ 1 → ‖L j x‖ ≤ r) ∧
  (∀ x R, 0 < R → (∀ j, ‖L j x‖ < R) → ‖x‖ < R)

theorem gain {n : ℕ} (ht : Tests L r) (hr : 0 < R)
    {u : Cc K} {y : J → Cc K} (hy : ∀ j, ‖y j‖ ≤ 1)
    {U H : J → Out I} (d : Depth (n+1) v) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ x, v x = 1 → u x = s) (hu : ∀ j, ‖L j u‖ < R)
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
    have hh (x) (hx : w i x = 1) : (u+a • w i) x = s+a := by
      have hv1 : v x = 1 := (vb x).resolve_left (fun h => by linarith [(hd i).1 x h])
      simp [hv x hv1,hx]
    have hn := fun j => (hi j).1
    first
    | obtain ⟨_,x,hx⟩ := (hd i).2
      have hbnd := (pt _ x).trans_lt (ht.2 _ R hr hn)
      rw [hh x hx] at hbnd
      simpa using (le_abs_self _).trans_lt hbnd
    | rename_i n ih
      have hnext := ih (U:=fun j => L j (w i)) (H:=fun j => L j (y j)-L j (w i*y j))
        (hd i).2 hb hh hn (fun j => innerCap (ht.1 j) (hd i).2.bit (hy j))
        (fun j => (hi j).2.2) (fun j => (hi j).2.1)
      push_cast; linarith

theorem gainStart {n : ℕ} (ht : Tests L r) (hr : 0 < R)
    {u : Cc K} {y : J → Cc K} (hy : ∀ j, ‖y j‖ ≤ 1)
    (d : Depth (n+1) v) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ x, v x = 1 → u x = s) (hu : ∀ j, ‖L j u‖ < R)
    (h0 : ∀ j, L j u ∞ = 0)
    (hh : ‖h‖ ≤ 1) (hz : ∀ x, v x = 1 → h x = 1)
    (c : ∀ j, a*(r+|L j h ∞|) < 2*R) (c' : ∀ j, b*(r-|L j (y j) ∞|) < 2*R) :
    s+a+n*b < R := by
  exact gain ht hr hy (U:=fun j => L j h) (H:=fun _ => 0) d ha hb hv hu
    (fun j => initialCap (ht.1 j) d.bit hh hz)
    (fun j => by simpa [h0] using c j) (fun j => by simpa [h0] using c' j)
/-- R_{n+1} and E_{n+1} in the notes. -/
def Rval (n : ℕ) : ℝ := n+1+Real.sqrt ((n:ℝ)*(n+2))
def Eval (n : ℕ) : ℝ := n+2+Real.sqrt (((n:ℝ)+2)^2-3)

lemma smallPrice {n : ℕ} (ht : 1 < R) (k : ℝ) (hk : k=1 ∨ k=3)
    (hc : R < (if k=1 then Rval n else Eval n)) :
    R ≤ k+n*(2*R/(R-1)) := by
  have hp := sub_pos.mpr ht
  rw [← sub_le_iff_le_add', ← mul_div_assoc,le_div_iff₀ hp]
  rcases hk with h|h
  · subst k
    simp only [↓reduceIte,Rval] at hc
    have hh := Real.sq_sqrt (show 0 ≤ (n:ℝ)*(n+2) by positivity)
    have hq := Real.sqrt_nonneg ((n:ℝ)*(n+2))
    by_cases h : R ≤ n+1
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le]
    · nlinarith [mul_pos (sub_pos.mpr hc)
        (show 0 < (R - (n+1)) + Real.sqrt ((n:ℝ)*(n+2)) by linarith)]
  · subst k
    norm_num [Eval] at hc
    have hh := Real.sq_sqrt (show 0 ≤ ((n:ℝ)+2)^2-3 by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)])
    have hq := Real.sqrt_nonneg (((n:ℝ)+2)^2-3)
    by_cases h : R ≤ n+2
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le,(Nat.cast_nonneg (α:=ℝ) n)]
    · nlinarith [mul_pos (sub_pos.mpr hc)
        (show 0 < (R - (n+2)) + Real.sqrt (((n:ℝ)+2)^2-3) by linarith)]

lemma discount (ht : 1 < R) (hr : r < R) {p : ℝ} (hp : 1 ≤ |p|) :
    2*R/(R-1)*(r-|p|) < 2*R := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr ht)]
  exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

theorem universal {n : ℕ} (ht : Tests L r) (d : Depth (n+1) v)
    (hr : 1 ≤ r) (hy : ‖h‖ ≤ 1) (hq : ∀ j, 1 ≤ |L j h ∞|) :
    Rval n ≤ r := by
  by_contra! hbad
  obtain ⟨t,hrt,hc⟩ := exists_between hbad
  have ht1 := hr.trans_lt hrt
  have ht0 := zero_lt_one.trans ht1
  have hg := gainStart ht ht0 (y:=fun _ => h) (fun _ => hy) d
    (a:=1) zero_lt_one (b:=2*t/(t-1)) (div_pos (by linarith) (sub_pos.mpr ht1))
    (u:=0) (s:=0) (fun _ _ => rfl) (fun j => by simpa using ht0)
    (fun j => by simp) (h:=(1:Cc K)) one_bound (fun _ _ => rfl)
    (fun j => by linarith [(pt _ ∞).trans (ht.1 j 1 one_bound)])
    (fun j => discount ht1 hrt (hq j))
  exact not_lt_of_ge (smallPrice ht1 1 (Or.inl rfl) (by simpa using hc)) (by simpa using hg)

theorem surplus {n : ℕ} (ht : Tests L r) (d : Depth (n+1) v)
    (hr : 1 ≤ r) (hy : ‖h‖ ≤ 1) (hq : ∀ j, 1 ≤ |L j h ∞|)
    (hf : ‖f‖ ≤ 1) (hv : ∀ x, v x = 1 → f x = 1) (hz : ∀ j, L j f ∞ = 0) :
    Eval n ≤ r := by
  by_contra! hbad
  obtain ⟨t,hrt,hc⟩ := exists_between hbad
  have ht1 := hr.trans_lt hrt
  have ht0 := zero_lt_one.trans ht1
  have hg := gainStart ht ht0 (y:=fun _ => h) (fun _ => hy) d
    (a:=2) (by norm_num) (b:=2*t/(t-1)) (div_pos (by linarith) (sub_pos.mpr ht1))
    hv (fun j => (ht.1 j _ hf).trans_lt hrt) hz hf hv
    (fun j => by rw [hz,abs_zero];linarith)
    (fun j => discount ht1 hrt (hq j))
  have hprice := smallPrice (n:=n) ht1 3 (Or.inr rfl) (by norm_num;exact hc)
  linarith

theorem balanced {n : ℕ} (hn : 1 ≤ n) (ht : Tests L r)
    (d : Depth (n+1) v) {q : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r)
    {y : J → Cc K} (hy : ∀ j, ‖y j‖ ≤ 1) (hm : ∀ j, q ≤ |L j (y j) ∞|)
    (hf : ‖f‖ ≤ 1) (hv : ∀ x, v x = 1 → f x = 1) (hz : ∀ j, |L j f ∞| ≤ q) :
    A n ≤ r := by
  by_contra! hbad
  obtain ⟨t,hrt,hc⟩ := exists_between hbad
  have hqt := hqr.trans_lt hrt
  have hp := sub_pos.mpr hqt
  have hm' : 0 < t+q := by linarith
  let R := (t-q)*(t+q)/2
  have hR : 0 < R := by unfold R; positivity
  have hg := gainStart ht hR hy d hp hm' (u:=0) (s:=0)
    (fun _ _ => rfl) (fun j => by simpa using hR) (fun j => by simp) hf hv
    (fun j => by unfold R; nlinarith [mul_pos hp (show 0 < (t+q)-(r+|L j f ∞|) by linarith [hz j])])
    (fun j => by unfold R; nlinarith [mul_pos hm' (show 0 < (t-q)-(r-|L j (y j) ∞|) by linarith [hm j])])
  exact not_lt_of_ge (price hn hc hq hqt) (by simpa [R] using hg)
end Forest
end
