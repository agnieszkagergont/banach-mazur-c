import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Feasibility of the systems in Appendix A of arXiv:2511.03435v2

The letters x, y and z denote the three ordered coefficients. The symbol c
is a real parameter. We transcribe the systems as printed in version 2, A.2, A.3 and A.4,
including the repeated term -y + y in (A.3.4). The fourth system is unnecessary
for the disjunction. These values only witness feasibility of the systems.
-/

noncomputable section
namespace KP

def A2 (t c x y z a : ℝ) : Prop :=
  t ≥ 2*t/(t-1)+z+a ∧
  t ≥ 2*(c-x)/(c-1)-x+y+z+a ∧
  t ≥ 2*((t+c)/2-(x-(y+z)/2))/((t+c)/2-1)-x+y+z+a ∧
  x+y+z+a ≥ 1 ∧
  0 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ 0 ≤ a

def A3 (t c x y z a : ℝ) : Prop :=
  t ≥ 2*t/(t-1)+z+a ∧
  t ≥ 2*(t-x)/(t-1)-x+y+z+a ∧
  t ≥ 2*(c-y)/(c-1)-y+x+z+a ∧
  t ≥ 2*((t+c)/2-(y-(x+z)/2))/((t+c)/2-1)-y+y+z+a ∧
  (t-c-1)/c*x+y+z+a ≥ 1 ∧
  0 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ 0 ≤ a

def A4 (t c x y z a : ℝ) : Prop :=
  t ≥ 2*t/(t-1)+z+a ∧
  t ≥ 2*(t-x)/(t-1)-x+y+z+a ∧
  t ≥ 2*(c-z)/(c-1)-z+x+y+a ∧
  t ≥ 2*((t+c)/2-(z-(x+y)/2))/((t+c)/2-1)-z+x+y+a ∧
  (t-c-1)/c*(x+y)+z+a ≥ 1 ∧
  0 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ 0 ≤ a

theorem first_range (c : ℝ) (lo : 7/4 ≤ c) (hi : c ≤ 19/10) :
    A4 (7/2) c (1/2) (1/2) (7/10) 0 := by
  have hc : 0 < c := by linarith
  have hd : 0 < c - 1 := by linarith
  have he : 0 < ((7:ℝ)/2 + c)/2 - 1 := by linarith
  unfold A4
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · have h : 2*(c-7/10)/(c-1) ≤ 16/5 := (div_le_iff₀ hd).mpr (by linarith)
    linarith only [h]
  · have h : 2*((7/2+c)/2-(7/10-(1/2+1/2)/2))/((7/2+c)/2-1) ≤ 31/10 := (div_le_iff₀ he).mpr (by linarith)
    linarith only [h]
  · have h : 3/10 ≤ (7/2-c-1)/c := (le_div_iff₀ hc).mpr (by linarith)
    linarith only [h]

theorem middle_range (c : ℝ) (lo : 19/10 ≤ c) (hi : c ≤ 5/2) :
    A3 (7/2) c (1/6) (1/2) (1/2) 0 := by
  have hc : 0 < c := by linarith
  have hd : 0 < c - 1 := by linarith
  have he : 0 < ((7:ℝ)/2 + c)/2 - 1 := by linarith
  unfold A3
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · have h : 2*(c-1/2)/(c-1) ≤ 10/3 := (div_le_iff₀ hd).mpr (by linarith)
    linarith only [h]
  · have h : 2*((7/2+c)/2-(1/2-(1/6+1/2)/2))/((7/2+c)/2-1) ≤ 3 := (div_le_iff₀ he).mpr (by linarith)
    linarith only [h]
  · have h : 0 ≤ (7/2-c-1)/c := (le_div_iff₀ hc).mpr (by linarith)
    linarith only [h]

theorem last_range (c : ℝ) (lo : 5/2 ≤ c) :
    A2 (7/2) c (1/3) (1/3) (1/3) 0 := by
  have hd : 0 < c - 1 := by linarith
  have he : 0 < ((7:ℝ)/2 + c)/2 - 1 := by linarith
  unfold A2
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · have h : 2*(c-1/3)/(c-1) ≤ 19/6 := (div_le_iff₀ hd).mpr (by linarith)
    linarith only [h]
  · have h : 2*((7/2+c)/2-(1/3-(1/3+1/3)/2))/((7/2+c)/2-1) ≤ 19/6 := (div_le_iff₀ he).mpr (by linarith)
    linarith only [h]

/-- At least one system has a solution for every admissible parameter. -/
theorem feasible :
    (7:ℝ)/2 < 113/32 ∧
    ∀ c : ℝ, 7/4 ≤ c → c ≤ 7/2 →
      ∃ x y z a : ℝ, A2 (7/2) c x y z a ∨ A3 (7/2) c x y z a ∨ A4 (7/2) c x y z a := by
  refine ⟨by norm_num, ?_⟩
  intro c lo _
  rcases le_total c (19/10) with h | h
  · exact ⟨1/2, 1/2, 7/10, 0, Or.inr (Or.inr (first_range c lo h))⟩
  rcases le_total c (5/2) with g | g
  · exact ⟨1/6, 1/2, 1/2, 0, Or.inr (Or.inl (middle_range c h g))⟩
  · exact ⟨1/3, 1/3, 1/3, 0, Or.inl (last_range c g)⟩

#print axioms KP.feasible
end KP
end
