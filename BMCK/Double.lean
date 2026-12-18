import BMCK.TwoLower
open Filter Topology
open scoped OnePoint ZeroAtInfty
noncomputable section
namespace Forest
set_option linter.unusedSectionVars false

structure Plan (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (t q : ℝ) where
  root : E →ₗ[ℝ] ℝ
  code : E →ₗ[ℝ] (ℕ → ℝ)
  null : ∀ x, Tendsto (code x) cofinite (𝓝 0)
  top : ∀ x, |root x| ≤ ‖x‖
  onto : ∀ r d, Tendsto d cofinite (𝓝 0) → ∃ x, root x = r ∧ ∀ j, code x j = d j
  hi : ∀ x y i, |q/2*(root x+root y)+code x i| ≤ t*max ‖x‖ ‖y‖
  lo : ∀ x p M, 0 ≤ M → |p| ≤ M → |root x - p/q| ≤ M/t →
       (∀ i, |p+code x i| ≤ M) → ‖x‖ ≤ M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t q : ℝ}
namespace Plan
variable (P : Plan E t q)

def mid (x : Bool → E) := q/2*(P.root (x true)+P.root (x false))
def num (x : Bool → E) := t/2*(P.root (x true)-P.root (x false))
def merge : (Bool → E) →ₗ[ℝ] (ℝ × Coordinates.Paired) where
  toFun x := (P.num x,OnePoint.continuousMapMkDiscrete
    (fun p : Bool × ℕ => P.mid x+P.code (x p.1) p.2) (P.mid x) (by
      apply finiteRows
      intro i
      simpa only [add_zero] using (P.null (x i)).const_add (P.mid x)))
  map_add' x y := by
    apply Prod.ext
    · change P.num (x+y) = P.num x+P.num y
      simp [num];ring
    · ext p
      induction p using OnePoint.rec with
      | infty =>
        change P.mid (x+y) = P.mid x+P.mid y
        simp [mid];ring
      | coe p =>
        change P.mid (x+y)+P.code ((x+y) p.1) p.2 =
          (P.mid x + P.code (x p.1) p.2)+(P.mid y + P.code (y p.1) p.2)
        simp [mid];ring
  map_smul' c x := by
    apply Prod.ext
    · change P.num (c • x) = c*P.num x
      simp [num];ring
    · ext p
      induction p using OnePoint.rec with
      | infty =>
        change P.mid (c • x) = c*P.mid x
        simp [mid];ring
      | coe p =>
        change P.mid (c • x)+P.code ((c • x) p.1) p.2 =
          c*(P.mid x + P.code (x p.1) p.2)
        simp [mid];ring

lemma above (hq : 0 < q) (hqt : q ≤ t) (x : Bool → E) : ‖P.merge x‖ ≤ t*‖x‖ := by
  have ht := hq.trans_le hqt
  have hh (i : Bool) := (P.top (x i)).trans (norm_le_pi_norm x i)
  apply max_le
  · change ‖P.num x‖ ≤ _
    rw [Real.norm_eq_abs,num,abs_mul,abs_of_pos (by positivity : 0 < t/2)]
    nlinarith [mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hh true) (hh false))) ht.le]
  · apply sup_le (by positivity)
    intro z
    induction z using OnePoint.rec with
    | infty =>
      change |P.mid x| ≤ _
      rw [mid,abs_mul,abs_of_pos (by positivity : 0 < q/2)]
      nlinarith [mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (hh true) (hh false))) hq.le,
        mul_le_mul_of_nonneg_right hqt (norm_nonneg x)]
    | coe p =>
      have h (i j : Bool) (l : ℕ) := (P.hi (x i) (x j) l).trans (mul_le_mul_of_nonneg_left
        (max_le (norm_le_pi_norm x i) (norm_le_pi_norm x j)) ht.le)
      rcases p with ⟨i,l⟩
      change |P.mid x+P.code (x i) l| ≤ _
      cases i
      · unfold mid;rw [add_comm (P.root (x true))]; exact h false true l
      · exact h true false l

lemma below (ht : 0 < t) (hq : 0 < q) (x : Bool → E) : ‖x‖ ≤ ‖P.merge x‖ := by
  let M := ‖P.merge x‖
  have hm : |P.mid x| ≤ M := (pt (P.merge x).2 ∞).trans (le_max_right ..)
  have hn : |P.num x| ≤ M := (Real.norm_eq_abs _).symm.trans_le (le_max_left ..)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply P.lo (x i) (P.mid x) M (norm_nonneg _) hm
  · have he : P.root (x i)-P.mid x/q = signB i*P.num x/t := by
      cases i <;> simp [signB,mid,num] <;> field_simp <;> ring
    rw [he,abs_div,abs_mul,signAbs,one_mul,abs_of_pos ht]
    exact div_le_div_of_nonneg_right hn ht.le
  · intro j
    exact (pt (P.merge x).2 (↑(i,j))).trans (le_max_right ..)

lemma surj (ht : 0 < t) (hq : 0 < q) : Function.Surjective P.merge := by
  rintro ⟨a,z⟩
  have hz (i : Bool) : Tendsto (fun j : ℕ => z (i,j) - z ∞) cofinite (𝓝 0) := by
    have hh : Tendsto (fun j : ℕ => z (i,j)) cofinite (𝓝 (z ∞)) :=
      ((OnePoint.continuous_iff_from_discrete _).mp z.continuous).comp
        (cofInj (g:=fun j : ℕ => (i,j)) (by simp [Function.Injective]))
    simpa using hh.sub_const (z ∞)
  choose x hx hd using fun i => P.onto (z ∞/q+signB i*a/t) _ (hz i)
  have hm : P.mid x=z ∞ := by
    simp [mid,hx,signB];field_simp;ring
  refine ⟨x,Prod.ext ?_ ?_⟩
  · change P.num x = a
    simp [num,hx,signB];field_simp;ring
  · ext p
    induction p using OnePoint.rec with
    | infty => exact hm
    | coe p =>
      change P.mid x+P.code (x p.1) p.2 = z p
      rw [hm,hd];ring

def scalar : (Fin 1 → ℝ) ≃ₗᵢ[ℝ] ℝ where
  toFun f := f 0
  invFun x := fun _ => x
  left_inv f := by funext i;rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine le_antisymm (norm_le_pi_norm f 0) ?_
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i;rw [Subsingleton.elim i 0];exact le_rfl

include P in
theorem upper (hq : 0 < q) (hqt : q ≤ t) : Upper (Bool → E) Seq t :=
  (upperOfLinear P.merge (P.above hq hqt) (P.below (hq.trans_le hqt) hq)
    (P.surj (hq.trans_le hqt) hq)).move (LinearIsometryEquiv.refl ℝ _)
      ((pack 1).trans (pairIso scalar (LinearIsometryEquiv.refl ℝ _)))
end Plan
lemma firstHi {x y z M : ℝ} (hq : 0 < q) (hqt : q ≤ t)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    |q/2*(x+y)+t/2*(z-x)| ≤ t*M := by
  rw [show q/2*(x+y)+t/2*(z-x)=q/2*y+t/2*z-(t-q)/2*x by ring]
  apply (abs_sub ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < q/2),
    abs_of_pos (by linarith : 0 < t/2),abs_of_nonneg (by linarith : 0 ≤ (t-q)/2)]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (by linarith))
    (mul_le_mul_of_nonneg_left hz (by linarith))) (mul_le_mul_of_nonneg_left hx
      (by linarith))).trans_eq (by ring)

lemma firstLo {x z p M l b : ℝ} (ht : 0 < t) (hq : 0 < q)
    (hp : |p| ≤ M) (hx : |x-p/q| ≤ M/t)
    (hz : |p+t/2*(z-x)| ≤ M)
    (hb : 0 < b) (hl : 1/(t/2)+l/b ≤ 1/q) (hc : 1/t+1/q=1)
    {w : ℝ} (hw : |w-z-l*(-p/b)| ≤ l*(M/b)) : |w| ≤ M := by
  have he : w = ((x-p/q)+(1/q-1/(t/2)-l/b)*p)+
      ((1/(t/2))*(p+t/2*(z-x))+(w-z-l*(-p/b))) := by field_simp;ring
  have h1 : |(1/q-1/(t/2)-l/b)*p| ≤ (1/q-1/(t/2)-l/b)*M := by
    have hh : 0 ≤ 1/q-1/(t/2)-l/b := by linarith
    rw [abs_mul,abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left hp hh
  have h2 : |(1/(t/2))*(p+t/2*(z-x))| ≤ 1/(t/2)*M := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(t/2))]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have he' := congrArg abs he
  apply he'.trans_le
  apply (abs_add_le ..).trans
  exact (add_le_add ((abs_add_le ..).trans (add_le_add hx h1))
     ((abs_add_le ..).trans (add_le_add h2 hw))).trans_eq (by
       linear_combination M * hc)

def smallPlan : Plan Seq 3 (3/2) where
  root := (ContinuousMap.evalCLM ℝ ∞).toLinearMap
  code := {
    toFun := fun x j => 3/2*(x j-x ∞)
    map_add' := by intro x y;funext i;simp;ring
    map_smul' := by intro c x;funext i;simp;ring }
  null x := by simpa using (Chart.first.null x).const_mul (3/2)
  top x := pt x ∞
  onto r d hd := by
    obtain ⟨x,hx,he⟩ := Chart.first.lift r (fun i => (2/3)*d i)
      (by simpa using hd.const_mul (2/3))
    refine ⟨x,hx,fun i => ?_⟩
    change 3/2*(x i-x ∞)=d i
    have h : x i-x ∞ = (2/3)*d i := he i
    rw [h];ring
  hi x y i := firstHi (by norm_num) (by norm_num)
    ((pt x ∞).trans (le_max_left ..)) ((pt y ∞).trans (le_max_right ..))
    ((pt x (↑i)).trans (le_max_left ..))
  lo x p M hM hp hx hh := by
    change |x ∞-p/(3/2)| ≤ M/3 at hx
    apply sup_le hM
    intro z
    induction z using OnePoint.rec with
    | infty => rw [abs_le] at *; constructor <;> linarith
    | coe j =>
      have h : |p+3/2*(x j-x ∞)| ≤ M := hh j
      rw [abs_le] at h hx ⊢
      constructor <;> linarith

def bool2 : Bool ≃ₜ Fin 2 := discreteCongr (Fintype.equivOfCardEq (by simp))
def oneBool : Cc (Many 1 2) ≃ₗᵢ[ℝ] (Bool → Seq) :=
  ((pull (Segments.finite (W^1) 2)).trans (pull (bool2.prodCongr sequenceHomeo))).trans (read _ _)

theorem exactC2 : Exact (Cc (Many 1 2)) (Cc (Many 1 1)) 3 := by
  have h : Bval 0 = 3 := by norm_num [Bval]
  have hl := lowerOne (show 2≤2 by decide) 0
  rw [h] at hl
  exact closeBounds (by norm_num)
    ((smallPlan.upper (by norm_num) (by norm_num)).move oneBool single) hl
variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B] {n : ℕ}

def Chart.makePlan (C : Chart B n) (hq : 0 < q) (hqt : q < t)
    (hc : 1/t+1/q=1) (hm : 1/(t/2)+n/((t-q)/2) ≤ 1/q) :
    Plan (Cc (Up ℕ B)) t q := by
  let a := t/2
  let b := (t-q)/2
  have ht := hq.trans hqt
  have ha : 0 < a := by unfold a;linarith
  have hb : 0 < b := by unfold b;linarith
  let e := Nat.pairEquiv
  let h (p : ℕ × ℕ) := if p.2 = 0 then a else b
  let d : Cc (Up ℕ B) →ₗ[ℝ] (ℕ → ℝ) := {
    toFun := fun x j => h (e.symm j)*C.raw x (e.symm j)
    map_add' := by
      intro x y;funext i
      simp only [Pi.add_apply,← C.raw_eq,ContinuousMap.add_apply];ring
    map_smul' := by
      intro c x;funext i
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,← C.raw_eq,ContinuousMap.smul_apply];ring }
  have hd (x) (p) : d x (e p) = h p*C.raw x p := by
    change h (e.symm (e p))*C.raw x (e.symm (e p)) = _
    rw [e.symm_apply_apply]
  refine {
    root := (ContinuousMap.evalCLM ℝ ∞).toLinearMap
    code := d
    null := fun x => (twolim (C.raw_null x) a b).comp (cofInj e.symm.injective)
    top := fun x => pt x ∞
    onto := ?_
    hi := ?_
    lo := ?_ }
  · intro r v hv
    obtain ⟨x,hx,he⟩ := C.realize r _ (twolim (hv.comp (cofInj e.injective)) a⁻¹ b⁻¹)
    refine ⟨x,hx,fun j => ?_⟩
    obtain ⟨p,rfl⟩ := e.surjective j
    rw [hd,he]
    simp only [h,Function.comp_apply]
    split <;> field_simp
  · intro x y i
    obtain ⟨p,rfl⟩ := e.surjective i
    rw [hd]
    change |q/2*(x ∞+y ∞)+h p*C.raw x p| ≤ _
    by_cases hz : p.2=0
    · simp only [h,hz,↓reduceIte,Chart.raw]
      exact firstHi hq hqt.le ((pt x ∞).trans (le_max_left ..)) ((pt y ∞).trans (le_max_right ..))
        ((pt x (↑(p.1,C.root))).trans (le_max_left ..))
    · rw [show h p=b by simp [h,hz],← C.raw_eq]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < q/2),abs_of_pos hb]
      have h1 := (abs_add_le ..).trans (add_le_add
        ((pt x ∞).trans (le_max_left ‖x‖ ‖y‖)) ((pt y ∞).trans (le_max_right ‖x‖ ‖y‖)))
      have h2 := (diffLe x (C.child p) (C.parent p)).trans
        (mul_le_mul_of_nonneg_left (le_max_left ‖x‖ ‖y‖) (by norm_num))
      exact (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 hb.le)).trans_eq (by unfold b;ring)
  · intro x p M hM hp hx hh
    change |x ∞ - p/q| ≤ _ at hx
    apply sup_le hM
    intro z
    induction z using OnePoint.rec with
    | infty =>
      have h := abs_sub_le (x ∞) (p/q) 0
      rw [sub_zero,sub_zero,abs_div,abs_of_pos hq] at h
      exact h.trans ((add_le_add hx (div_le_div_of_nonneg_right hp hq.le)).trans_eq
        (by linear_combination M * hc))
    | coe u =>
      have h1 : |p+t/2*((row x u.1) C.root-x ∞)| ≤ M := by
        have h' := hh (e (u.1,0))
        rw [hd] at h';exact h'
      have h2 (j : ℕ) : |(row x u.1) (C.dst j) - (row x u.1) (C.src j) - (-p/b)| ≤ M/b := by
        have h' := hh (e (u.1,j+1))
        rw [hd] at h'
        change |p+b*C.edge (row x u.1) j| ≤ _ at h'
        change |C.edge (row x u.1) j - (-p/b)| ≤ _
        rw [le_div_iff₀ hb,← abs_of_pos hb,← abs_mul,abs_of_pos hb]
        convert h' using 2; field_simp;ring
      obtain ⟨l,_,hl,hz⟩ := C.path (row x u.1) _ _ (by positivity) h2 u.2
      exact firstLo ht hq hp hx h1 hb
        ((add_le_add_left (div_le_div_of_nonneg_right hl hb.le) _).trans hm) hc hz

theorem upperTwo (hn : 1 ≤ n) : Upper (Cc (Many (n+1) 2)) Seq (Bval n) := by
  obtain ⟨⟨C⟩,_⟩ := ordinalModel hn
  let t := Bval n
  let q := t/(t-1)
  have ht : 2 < t := Bpos n
  have ht0 : 0 < t := by linarith
  have hp : 0 < t-1 := by linarith
  have hq : 0 < q := div_pos ht0 hp
  have hqt : q < t := (div_lt_iff₀ hp).mpr (by nlinarith)
  have h1 : 1/t+1/q=1 := by unfold q;field_simp
  have h2 : 1/(t/2)+n/((t-q)/2) ≤ 1/q := by
    have hu : 0 < t-2 := by linarith
    have he : t-q = t*(t-2)/(t-1) := by unfold q;field_simp;ring
    rw [he];unfold q
    apply le_of_eq
    field_simp
    have H : (t-3)*(t-2) = 2*n*(t-1) := Bpoly n
    linear_combination -t^2 * H
  let i := ((pull (Segments.finite (W^(n+1)) 2)).trans (pull (bool2.prodCongr (ordStep n)))).trans (read _ _)
  exact ((C.makePlan hq hqt h1 h2).upper hq hqt.le).move i (LinearIsometryEquiv.refl ℝ _)

theorem exactTwo (hn : 1 ≤ n) :
    Exact (Cc (Many (n+1) 2)) (Cc (Many 1 1)) (Bval n) :=
  closeBounds (by linarith [Bpos n])
    ((upperTwo hn).move (LinearIsometryEquiv.refl ℝ _) single) (lowerOne le_rfl n)
end Forest
end
#print axioms Forest.exactC2
#print axioms Forest.exactTwo
