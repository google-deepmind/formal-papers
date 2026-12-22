module

public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Operators
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# One-Dimensional Uniform-Mesh `P₁` Interpolation and `L²` Galerkin Projection

Reusable one-dimensional uniform-mesh piecewise-linear (`P₁`) nodal interpolation on
`C(Set.Icc a b, ℝ)` and `L²`-orthogonal Galerkin projection on
`MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc a b))`:

1. **Grid & hat basis**: step `FiniteElement.p1Step`, nodes `FiniteElement.p1Node`, and hat basis
   `FiniteElement.p1HatFun` (`x ↦ max 0 (1 - |x - x_i| / h)`), with nonnegativity, cardinal
   Lagrange duality, and partition of unity.
2. **`P₁` interpolator on `C([a, b], ℝ)`**: `FiniteElement.p1InterpCLM` via
   `IntegralEquation.lagrangeProjectorCLM`, with nodal exactness, idempotence, norm `1`, and
   cell-wise `AffineMap.lineMap` formula.
3. **Modulus & sharp `C²` uniform error**: `FiniteElement.uniformModulus`, uniform convergence on
   `C([a, b], ℝ)`, and Rolle-theorem `h² / 8 * M` bound `FiniteElement.norm_sub_p1InterpCLM_le_sq`
   with exact sharpness witness on `[-1, 1]`.
4. **`L²([a, b])` `P₁` Galerkin projection**: dense injective embedding
   `FiniteElement.continuousToL2Icc`, `(n + 1)`-dimensional subspace `FiniteElement.p1L2Submodule`,
   orthogonal projector `FiniteElement.p1OrthProjCLM` (`‖p1OrthProjCLM‖ = 1`), minimization, modulus
   and `C²` quadratic `L²` error bounds, and strong convergence on all of `L²([a, b])`.

## Main declarations

* `FiniteElement.p1Step`, `FiniteElement.p1Node`, `FiniteElement.p1HatFun`,
  `FiniteElement.p1HatFun_nonneg`, `FiniteElement.isCardinalLagrangeBasis_p1HatFun`,
  `FiniteElement.sum_p1HatFun_eq_one`.
* `FiniteElement.p1InterpCLM`, `FiniteElement.p1InterpCLM_def`,
  `FiniteElement.p1InterpCLM_apply_node`, `FiniteElement.p1InterpCLM_comp_self`,
  `FiniteElement.norm_p1InterpCLM_eq_one`, `FiniteElement.p1InterpCLM_eq_lineMap`.
* `FiniteElement.uniformModulus`, `FiniteElement.uniformModulus_def`,
  `FiniteElement.uniformModulus_nonneg`, `FiniteElement.tendsto_uniformModulus_zero`,
  `FiniteElement.norm_sub_p1InterpCLM_le_uniformModulus`, `FiniteElement.tendsto_p1InterpCLM`,
  `FiniteElement.abs_sub_lineMap_le_of_iteratedDeriv_two`,
  `FiniteElement.norm_sub_p1InterpCLM_le_sq`,
  `FiniteElement.norm_sub_p1InterpCLM_le_sq_of_contDiffOn`,
  `FiniteElement.norm_sub_p1InterpCLM_sq_sharp_witness`.
* `FiniteElement.continuousToL2Icc`, `FiniteElement.opNorm_continuousToL2Icc_le`,
  `FiniteElement.norm_continuousToL2Icc_le`, `FiniteElement.continuousToL2Icc_injective`,
  `FiniteElement.denseRange_continuousToL2Icc`, `FiniteElement.p1L2Submodule`,
  `FiniteElement.finiteDimensional_p1L2Submodule`, `FiniteElement.finrank_p1L2Submodule`,
  `FiniteElement.nontrivial_p1L2Submodule`, `FiniteElement.p1OrthProjCLM`,
  `FiniteElement.p1OrthProjCLM_def`, `FiniteElement.norm_p1OrthProjCLM_eq_one`,
  `FiniteElement.norm_sub_p1OrthProjCLM_le`,
  `FiniteElement.norm_sub_p1OrthProjCLM_le_uniformModulus`, `FiniteElement.tendsto_p1OrthProjCLM`,
  `FiniteElement.norm_sub_p1OrthProjCLM_le_sq`,
  `FiniteElement.norm_sub_p1OrthProjCLM_le_sq_of_contDiffOn`.

## References

* Daniele Avitabile, *Projection methods for Neural Field equations*, arXiv:2112.03244 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace FiniteElement

/-! ### Uniform grid and hat basis -/

/-- Uniform mesh step `h = (b - a) / n` on `[a, b]`. -/
def p1Step (a b : ℝ) (n : ℕ) : ℝ := (b - a) / n

/-- Definitional formula for `FiniteElement.p1Step`. -/
theorem p1Step_def (a b : ℝ) (n : ℕ) : p1Step a b n = (b - a) / n := rfl

/-- Strict positivity of `p1Step` when `a < b` and `0 < n`. -/
theorem p1Step_pos {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) : 0 < p1Step a b n :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)

/-- Nonnegativity of `p1Step` when `a ≤ b`. -/
theorem p1Step_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) : 0 ≤ p1Step a b n :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)

/-- Every uniform grid coordinate `a + i * ((b - a) / n)` (`i : Fin (n + 1)`) lies in `[a, b]`. -/
theorem p1Node_mem_Icc {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    a + (i : ℝ) * ((b - a) / n) ∈ Icc a b := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  have hi_le : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hba hn'.le)), ?_⟩
  have hmul : (i : ℝ) * ((b - a) / n) ≤ b - a :=
    (mul_le_mul_of_nonneg_right hi_le (div_nonneg hba hn'.le)).trans_eq (mul_div_cancel₀ _ hn'.ne')
  linarith

/-- The `i`-th uniform grid node `a + i * ((b - a) / n)` in `Set.Icc a b` for `i : Fin (n + 1)`. -/
def p1Node (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) : Icc a b :=
  ⟨a + (i : ℝ) * ((b - a) / n), p1Node_mem_Icc hab hn i⟩

/-- Definitional formula for `FiniteElement.p1Node`. -/
theorem p1Node_def (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    p1Node a b hab n hn i = ⟨a + (i : ℝ) * ((b - a) / n), p1Node_mem_Icc hab hn i⟩ := rfl

@[simp, grind =]
theorem coe_p1Node (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    (p1Node a b hab n hn i : ℝ) = a + (i : ℝ) * ((b - a) / n) := rfl

@[grind =]
theorem coe_p1Node_zero (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    (p1Node a b hab n hn 0 : ℝ) = a := by simp

@[grind =]
theorem coe_p1Node_last (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    (p1Node a b hab n hn (Fin.last n) : ℝ) = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [Fin.val_last, mul_div_cancel₀ _ hn']

/-- Consecutive uniform grid nodes differ by `p1Step a b n`. -/
theorem coe_p1Node_succ_sub_castSucc (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (p1Node a b hab n hn k.succ : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ) = p1Step a b n := by
  simp only [coe_p1Node, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, p1Step_def]
  ring

/-- Strict monotonicity of `FiniteElement.p1Node`. -/
theorem strictMono_p1Node (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    StrictMono (p1Node a b hab n hn) := by
  intro i j hij
  change (p1Node a b hab n hn i : ℝ) < (p1Node a b hab n hn j : ℝ)
  simp only [coe_p1Node]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (p1Step_pos hab hn)) a

/-- The `i`-th continuous nodal hat basis function `x ↦ max 0 (1 - |x - x_i| / h)` on
`C(Set.Icc a b, ℝ)`. -/
def p1HatFun (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) : C(Icc a b, ℝ) :=
  ⟨fun x ↦ max 0 (1 - |(x : ℝ) - (p1Node a b hab n hn i : ℝ)| / p1Step a b n),
    continuous_const.max (continuous_const.sub
      ((continuous_subtypeVal.sub continuous_const).abs.div_const (p1Step a b n)))⟩

/-- Definitional formula for `FiniteElement.p1HatFun`. -/
theorem p1HatFun_def (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    (p1HatFun a b hab n hn i : Icc a b → ℝ) =
      fun x : Icc a b ↦ max 0 (1 - |(x : ℝ) - (p1Node a b hab n hn i : ℝ)| / p1Step a b n) := rfl

@[simp, grind =]
theorem p1HatFun_apply (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1))
    (x : Icc a b) : p1HatFun a b hab n hn i x =
      max 0 (1 - |(x : ℝ) - (p1Node a b hab n hn i : ℝ)| / p1Step a b n) := rfl

/-- Pointwise nonnegativity of `FiniteElement.p1HatFun`. -/
theorem p1HatFun_nonneg (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1))
    (x : Icc a b) : 0 ≤ p1HatFun a b hab n hn i x := le_max_left _ _

/-- Pointwise upper bound `p1HatFun a b hab n hn i x ≤ 1`. -/
theorem p1HatFun_le_one (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1))
    (x : Icc a b) : p1HatFun a b hab n hn i x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (p1Step_pos hab hn).le))

/-- Support vanishing of `p1HatFun` when `|(x : ℝ) - x_i| ≥ h`. -/
theorem p1HatFun_eq_zero_of_step_le_abs (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (i : Fin (n + 1)) {x : Icc a b}
    (hx : p1Step a b n ≤ |(x : ℝ) - (p1Node a b hab n hn i : ℝ)|) :
    p1HatFun a b hab n hn i x = 0 := by
  rwa [p1HatFun_apply, max_eq_left_iff, sub_nonpos, one_le_div (p1Step_pos hab hn)]

/-- Cardinal Lagrange property of `FiniteElement.p1HatFun` at `FiniteElement.p1Node`. -/
theorem isCardinalLagrangeBasis_p1HatFun (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    IntegralEquation.IsCardinalLagrangeBasis (p1Node a b hab n hn) (p1HatFun a b hab n hn) := by
  refine ⟨fun i ↦ by simp, fun i j hij ↦ p1HatFun_eq_zero_of_step_le_abs a b hab n hn j ?_⟩
  have hh : 0 < p1Step a b n := p1Step_pos hab hn
  have hdiff : |(p1Node a b hab n hn i : ℝ) - (p1Node a b hab n hn j : ℝ)| =
      |(i : ℝ) - (j : ℝ)| * p1Step a b n := by
    simp only [coe_p1Node, ← p1Step_def]
    rw [show a + (i : ℝ) * p1Step a b n - (a + (j : ℝ) * p1Step a b n) =
      ((i : ℝ) - (j : ℝ)) * p1Step a b n by ring, abs_mul, abs_of_pos hh]
  rw [hdiff]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  simpa using mul_le_mul_of_nonneg_right h1 hh.le

/-- Covering of `Set.Icc a b` by the `n` uniform subintervals `[x_k, x_{k+1}]`. -/
theorem exists_cell_of_mem_Icc (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (x : Icc a b) :
    ∃ k : Fin n, (p1Node a b hab n hn k.castSucc : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ (p1Node a b hab n hn k.succ : ℝ) := by
  have hh : 0 < p1Step a b n := p1Step_pos hab hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hxb : (x : ℝ) = b
  · refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ?_, ?_⟩
    · simp only [coe_p1Node, Fin.val_castSucc, ← p1Step_def]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hmul := (mul_le_mul_of_nonneg_right hle hh.le).trans_eq (mul_div_cancel₀ _ hn'.ne')
      linarith
    · have hsucc : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).succ = Fin.last n := by
        ext; simp [Fin.val_last]; omega
      rw [hsucc, coe_p1Node_last, hxb]
  · set t : ℝ := ((x : ℝ) - a) / p1Step a b n
    have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr x.property.1) hh.le
    have ht_lt : t < n := by
      have hlt_b : (x : ℝ) < b := lt_of_le_of_ne x.property.2 hxb
      rw [div_lt_iff₀ hh, p1Step_def, mul_div_cancel₀ _ hn'.ne']; linarith
    refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht_nonneg).mpr ht_lt⟩, ?_, ?_⟩
    · simp only [coe_p1Node, Fin.val_castSucc, ← p1Step_def]
      linarith [(le_div_iff₀ hh).mp (Nat.floor_le ht_nonneg)]
    · simp only [coe_p1Node, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← p1Step_def]
      linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one t)]

private lemma p1HatFun_cell_values (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (k : Fin n)
    {x : Icc a b} (hx1 : (p1Node a b hab n hn k.castSucc : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) ≤ (p1Node a b hab n hn k.succ : ℝ)) :
    p1HatFun a b hab n hn k.castSucc x =
        ((p1Node a b hab n hn k.succ : ℝ) - (x : ℝ)) / p1Step a b n ∧
      p1HatFun a b hab n hn k.succ x =
        ((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) / p1Step a b n ∧
      ∀ i : Fin (n + 1), i ≠ k.castSucc → i ≠ k.succ → p1HatFun a b hab n hn i x = 0 := by
  have hh : 0 < p1Step a b n := p1Step_pos hab hn
  have hstep := coe_p1Node_succ_sub_castSucc a b hab n hn k
  refine ⟨?_, ?_, fun i hi1 hi2 ↦ p1HatFun_eq_zero_of_step_le_abs a b hab n hn i ?_⟩
  · rw [p1HatFun_apply, abs_of_nonneg (sub_nonneg.mpr hx1)]
    have hval : 1 - ((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) / p1Step a b n =
        ((p1Node a b hab n hn k.succ : ℝ) - (x : ℝ)) / p1Step a b n := by
      rw [eq_div_iff hh.ne']
      linarith [div_mul_cancel₀ ((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) hh.ne']
    rw [hval, max_eq_right (div_nonneg (sub_nonneg.mpr hx2) hh.le)]
  · rw [p1HatFun_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx2)]
    have hval : 1 - ((p1Node a b hab n hn k.succ : ℝ) - (x : ℝ)) / p1Step a b n =
        ((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) / p1Step a b n := by
      rw [eq_div_iff hh.ne']
      linarith [div_mul_cancel₀ ((p1Node a b hab n hn k.succ : ℝ) - (x : ℝ)) hh.ne']
    rw [hval, max_eq_right (div_nonneg (sub_nonneg.mpr hx1) hh.le)]
  · have hne1 : i.val ≠ k.val := fun heq ↦ hi1 (Fin.ext heq)
    have hne2 : i.val ≠ k.val + 1 := fun heq ↦ hi2 (Fin.ext heq)
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hi_le : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt
      have hmul := mul_le_mul_of_nonneg_right hi_le hh.le
      have hnode_le : (p1Node a b hab n hn i : ℝ) + p1Step a b n ≤
          (p1Node a b hab n hn k.castSucc : ℝ) := by
        simp only [coe_p1Node, Fin.val_castSucc, ← p1Step_def]; linarith
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk_le' : (k.val : ℝ) + 2 ≤ (i.val : ℝ) := by
        exact_mod_cast (by omega : k.val + 2 ≤ i.val)
      have hmul := mul_le_mul_of_nonneg_right hk_le' hh.le
      have hnode_ge : (p1Node a b hab n hn k.succ : ℝ) + p1Step a b n ≤
          (p1Node a b hab n hn i : ℝ) := by
        simp only [coe_p1Node, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← p1Step_def]; linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- Partition of unity for `FiniteElement.p1HatFun` on `Set.Icc a b`. -/
theorem sum_p1HatFun_eq_one (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (x : Icc a b) :
    ∑ i : Fin (n + 1), p1HatFun a b hab n hn i x = 1 := by
  obtain ⟨k, hx1, hx2⟩ := exists_cell_of_mem_Icc a b hab n hn x
  obtain ⟨h0, h1, hrest⟩ := p1HatFun_cell_values a b hab n hn k hx1 hx2
  have hne : k.castSucc ≠ k.succ := fun heq ↦ by simpa using congrArg Fin.val heq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)]
  have hzero : ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ,
      p1HatFun a b hab n hn i x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi; exact hrest i hi.2.1 hi.1
  rw [hzero, add_zero, h0, h1, ← add_div,
    show (p1Node a b hab n hn k.succ : ℝ) - (x : ℝ) +
        ((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) = p1Step a b n by
      linarith [coe_p1Node_succ_sub_castSucc a b hab n hn k]]
  exact div_self (p1Step_pos hab hn).ne'

/-! ### `P₁` interpolatory projector on `C([a, b], ℝ)` -/

/-- Uniform-mesh `P₁` nodal interpolation operator on `C(Set.Icc a b, ℝ)`, constructed as the
Lagrange projector for `(p1Node, p1HatFun)`. -/
def p1InterpCLM (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    C(Icc a b, ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  IntegralEquation.lagrangeProjectorCLM (p1Node a b hab n hn) (p1HatFun a b hab n hn)

/-- Definitional formula for `FiniteElement.p1InterpCLM`. -/
theorem p1InterpCLM_def (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    p1InterpCLM a b hab n hn =
      IntegralEquation.lagrangeProjectorCLM (p1Node a b hab n hn) (p1HatFun a b hab n hn) := rfl

@[simp, grind =]
theorem p1InterpCLM_apply_eval (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (v : C(Icc a b, ℝ)) (x : Icc a b) : p1InterpCLM a b hab n hn v x =
      ∑ i : Fin (n + 1), v (p1Node a b hab n hn i) * p1HatFun a b hab n hn i x := by
  rw [p1InterpCLM_def, IntegralEquation.lagrangeProjectorCLM_apply_eval]

@[grind =]
theorem p1InterpCLM_apply_node (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (v : C(Icc a b, ℝ)) (i : Fin (n + 1)) :
    p1InterpCLM a b hab n hn v (p1Node a b hab n hn i) = v (p1Node a b hab n hn i) :=
  (isCardinalLagrangeBasis_p1HatFun a b hab n hn).lagrangeProjectorCLM_node v i

/-- Idempotence of `FiniteElement.p1InterpCLM`. -/
theorem p1InterpCLM_comp_self (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    (p1InterpCLM a b hab n hn).comp (p1InterpCLM a b hab n hn) = p1InterpCLM a b hab n hn :=
  (isCardinalLagrangeBasis_p1HatFun a b hab n hn).lagrangeProjectorCLM_comp_self

/-- Exact reproduction of constant functions by `FiniteElement.p1InterpCLM`. -/
@[simp]
theorem p1InterpCLM_const (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (c : ℝ) :
    p1InterpCLM a b hab n hn (ContinuousMap.const (Icc a b) c) =
      ContinuousMap.const (Icc a b) c := by
  ext x
  simp only [p1InterpCLM_apply_eval, ContinuousMap.const_apply, ← Finset.mul_sum,
    sum_p1HatFun_eq_one, mul_one]

/-- Operator norm identity `‖p1InterpCLM a b hab n hn‖ = 1`. -/
theorem norm_p1InterpCLM_eq_one (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    ‖p1InterpCLM a b hab n hn‖ = 1 := by
  apply le_antisymm
  · rw [p1InterpCLM_def]
    refine IntegralEquation.opNorm_lagrangeProjectorCLM_le_of_lebesgue _ _ zero_le_one fun x ↦ ?_
    rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (p1HatFun_nonneg a b hab n hn i x),
      sum_p1HatFun_eq_one]
  · let oneMap : C(Icc a b, ℝ) := ContinuousMap.const (Icc a b) 1
    have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
    have hle := ContinuousLinearMap.le_opNorm (p1InterpCLM a b hab n hn) oneMap
    rwa [p1InterpCLM_const, show ‖oneMap‖ = 1 by simp [oneMap], mul_one] at hle

/-- Cell-wise affine formula for `FiniteElement.p1InterpCLM` on `[x_k, x_{k+1}]` in terms of
`AffineMap.lineMap`. -/
theorem p1InterpCLM_eq_lineMap (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (v : C(Icc a b, ℝ)) (k : Fin n) {x : Icc a b}
    (hx1 : (p1Node a b hab n hn k.castSucc : ℝ) ≤ (x : ℝ))
    (hx2 : (x : ℝ) ≤ (p1Node a b hab n hn k.succ : ℝ)) :
    p1InterpCLM a b hab n hn v x =
      AffineMap.lineMap (v (p1Node a b hab n hn k.castSucc)) (v (p1Node a b hab n hn k.succ))
        (((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) / p1Step a b n) := by
  obtain ⟨h0, h1, hrest⟩ := p1HatFun_cell_values a b hab n hn k hx1 hx2
  have hne : k.castSucc ≠ k.succ := fun heq ↦ by simpa using congrArg Fin.val heq
  rw [p1InterpCLM_apply_eval,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)]
  have hzero : ∑ i ∈ (Finset.univ.erase k.castSucc).erase k.succ,
      v (p1Node a b hab n hn i) * p1HatFun a b hab n hn i x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi; rw [hrest i hi.2.1 hi.1, mul_zero]
  rw [hzero, add_zero, h0, h1, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  have hh : p1Step a b n ≠ 0 := (p1Step_pos hab hn).ne'
  have h1sub : 1 - ((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) / p1Step a b n =
      ((p1Node a b hab n hn k.succ : ℝ) - (x : ℝ)) / p1Step a b n := by
    rw [eq_div_iff hh]
    linarith [coe_p1Node_succ_sub_castSucc a b hab n hn k,
      div_mul_cancel₀ ((x : ℝ) - (p1Node a b hab n hn k.castSucc : ℝ)) hh]
  rw [h1sub]; ring

/-! ### Modulus of continuity and `C²` uniform error bounds -/

/-- Uniform modulus of continuity of `v : C(Set.Icc a b, ℝ)` at scale `h : ℝ`. -/
def uniformModulus {a b : ℝ} (v : C(Icc a b, ℝ)) (h : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x y : Icc a b, |x.val - y.val| ≤ h ∧ r = |v x - v y| }

/-- Definitional formula for `FiniteElement.uniformModulus`. -/
theorem uniformModulus_def {a b : ℝ} (v : C(Icc a b, ℝ)) (h : ℝ) :
    uniformModulus v h =
      sSup { r : ℝ | ∃ x y : Icc a b, |x.val - y.val| ≤ h ∧ r = |v x - v y| } := rfl

private lemma bddAbove_uniformModulus_set {a b : ℝ} (v : C(Icc a b, ℝ)) (h : ℝ) :
    BddAbove { r : ℝ | ∃ x y : Icc a b, |x.val - y.val| ≤ h ∧ r = |v x - v y| } := by
  refine ⟨2 * ‖v‖, ?_⟩
  rintro _ ⟨x, y, _, rfl⟩
  have hx : |v x| ≤ ‖v‖ := Real.norm_eq_abs (v x) ▸ ContinuousMap.norm_coe_le_norm v x
  have hy : |v y| ≤ ‖v‖ := Real.norm_eq_abs (v y) ▸ ContinuousMap.norm_coe_le_norm v y
  linarith [abs_sub (v x) (v y)]

/-- Nonnegativity of `FiniteElement.uniformModulus`. -/
theorem uniformModulus_nonneg {a b : ℝ} (v : C(Icc a b, ℝ)) (h : ℝ) : 0 ≤ uniformModulus v h :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Pointwise difference bound `|v x - v y| ≤ uniformModulus v h` when `|x - y| ≤ h`. -/
theorem abs_sub_le_uniformModulus {a b : ℝ} (v : C(Icc a b, ℝ)) {h : ℝ} {x y : Icc a b}
    (hxy : |x.val - y.val| ≤ h) : |v x - v y| ≤ uniformModulus v h :=
  le_csSup (bddAbove_uniformModulus_set v h) ⟨x, y, hxy, rfl⟩

/-- Vanishing of `uniformModulus v h` as `h → 0⁺` for any `v : C(Set.Icc a b, ℝ)`. -/
theorem tendsto_uniformModulus_zero {a b : ℝ} (v : C(Icc a b, ℝ)) :
    Tendsto (uniformModulus v) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous v.continuous) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (uniformModulus_nonneg v h)]
  have hle : uniformModulus v h ≤ ε / 2 := by
    rw [uniformModulus_def]
    rcases Set.eq_empty_or_nonempty
        { r : ℝ | ∃ x y : Icc a b, |x.val - y.val| ≤ h ∧ r = |v x - v y| } with hemp | hne
    · rw [hemp, Real.sSup_empty]; linarith
    · refine csSup_le hne fun _ ⟨x, y, hxy, hr⟩ ↦ hr ▸ ?_
      have hlt : dist x y < δ := by rw [Subtype.dist_eq, Real.dist_eq]; exact hxy.trans_lt hh.2
      exact (Real.dist_eq (v x) (v y) ▸ hδ hlt).le
  linarith

private lemma tendsto_step_nhdsGT_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ (b - a) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦
    Set.mem_Ioi.mpr (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos n)))⟩
  simpa [Nat.cast_add, Nat.cast_one] using
    (tendsto_const_nhds (x := b - a)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Uniform `P₁` interpolation error bound in terms of the modulus of continuity:
`‖v - p1InterpCLM a b hab n hn v‖ ≤ uniformModulus v ((b - a) / n)`. -/
theorem norm_sub_p1InterpCLM_le_uniformModulus (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (v : C(Icc a b, ℝ)) :
    ‖v - p1InterpCLM a b hab n hn v‖ ≤ uniformModulus v ((b - a) / n) := by
  refine (ContinuousMap.norm_le _ (uniformModulus_nonneg v _)).mpr fun x ↦ ?_
  obtain ⟨k, hx1, hx2⟩ := exists_cell_of_mem_Icc a b hab n hn x
  have hstep := coe_p1Node_succ_sub_castSucc a b hab n hn k
  have hh_pos : 0 < p1Step a b n := p1Step_pos hab hn
  set x₀ := p1Node a b hab n hn k.castSucc
  set x₁ := p1Node a b hab n hn k.succ
  set θ : ℝ := (x.val - x₀.val) / p1Step a b n
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx1) hh_pos.le
  have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hh_pos).mpr (by linarith))
  rw [sub_apply, p1InterpCLM_eq_lineMap a b hab n hn v k hx1 hx2,
    AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
  have hd0 : |x.val - x₀.val| ≤ (b - a) / n := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx1), ← p1Step_def]; linarith
  have hd1 : |x.val - x₁.val| ≤ (b - a) / n := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx2), ← p1Step_def]; linarith
  calc |v x - ((1 - θ) * v x₀ + θ * v x₁)|
      = |(1 - θ) * (v x - v x₀) + θ * (v x - v x₁)| := by ring_nf
    _ ≤ |(1 - θ) * (v x - v x₀)| + |θ * (v x - v x₁)| := abs_add_le _ _
    _ = (1 - θ) * |v x - v x₀| + θ * |v x - v x₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1θ0, abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * uniformModulus v ((b - a) / n) + θ * uniformModulus v ((b - a) / n) :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_sub_le_uniformModulus v hd0) h1θ0)
          (mul_le_mul_of_nonneg_left (abs_sub_le_uniformModulus v hd1) hθ0)
    _ = uniformModulus v ((b - a) / n) := by ring

/-- Uniform convergence `p1InterpCLM a b hab (n + 1) _ v → v` in `C(Set.Icc a b, ℝ)` as
`n → ∞`. -/
theorem tendsto_p1InterpCLM (a b : ℝ) (hab : a < b) (v : C(Icc a b, ℝ)) :
    Tendsto (fun n ↦ p1InterpCLM a b hab (n + 1) (Nat.succ_pos n) v) atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_sub_rev _ _).trans_le
      (norm_sub_p1InterpCLM_le_uniformModulus a b hab (n + 1) (Nat.succ_pos n) v))
    ((tendsto_uniformModulus_zero v).comp (tendsto_step_nhdsGT_zero hab))

/-- Local Rolle's-theorem error bound on `[c, d]`: if `v` is continuous on `[c, d]`, twice
differentiable on `(c, d)`, and `|v''(t)| ≤ M` on `(c, d)`, then the affine endpoint interpolant
error at any `x ∈ [c, d]` is at most `(d - c) ^ 2 / 8 * M`. -/
theorem abs_sub_lineMap_le_of_iteratedDeriv_two {c d M : ℝ} (hcd : c < d) (hM : 0 ≤ M)
    {v : ℝ → ℝ} (hvc : ContinuousOn v (Icc c d)) (hvd : DifferentiableOn ℝ v (Ioo c d))
    (hvd2 : DifferentiableOn ℝ (deriv v) (Ioo c d))
    (hbdd : ∀ t ∈ Ioo c d, |iteratedDeriv 2 v t| ≤ M) {x : ℝ} (hx : x ∈ Icc c d) :
    |v x - AffineMap.lineMap (v c) (v d) ((x - c) / (d - c))| ≤ (d - c) ^ 2 / 8 * M := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hprod_le : (x - c) * (d - x) ≤ (d - c) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((x - c) - (d - x))]
  by_cases hxc : x = c
  · subst hxc; simp only [sub_self, zero_div, AffineMap.lineMap_apply_zero, abs_zero]; positivity
  by_cases hxd : x = d
  · subst hxd; rw [div_self hdc.ne', AffineMap.lineMap_apply_one, sub_self, abs_zero]; positivity
  have hx_ioo : x ∈ Ioo c d := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxc), lt_of_le_of_ne hx.2 hxd⟩
  set L : ℝ → ℝ := fun t ↦ AffineMap.lineMap (v c) (v d) ((t - c) / (d - c))
  set e : ℝ → ℝ := fun t ↦ v t - L t
  set w : ℝ → ℝ := fun t ↦ (t - c) * (d - t)
  have hwx_pos : 0 < w x := mul_pos (sub_pos.mpr hx_ioo.1) (sub_pos.mpr hx_ioo.2)
  set K : ℝ := e x / w x
  set g : ℝ → ℝ := fun t ↦ e t - K * w t
  have hgc : g c = 0 := by simp [g, e, L, w]
  have hgd : g d = 0 := by simp [g, e, L, w, div_self hdc.ne']
  have hgx : g x = 0 := by simp [g, K, div_mul_cancel₀ _ hwx_pos.ne']
  have hL_diff : ∀ t : ℝ, HasDerivAt L ((v d - v c) / (d - c)) t := fun t ↦ by
    have hlin : L = fun s ↦ v c + ((v d - v c) / (d - c)) * (s - c) := by
      ext s; simp only [L, AffineMap.lineMap_apply_module, smul_eq_mul]; field_simp [hdc.ne']; ring
    rw [hlin]
    simpa using (HasDerivAt.const_mul ((v d - v c) / (d - c))
      ((hasDerivAt_id' t).sub_const c)).const_add (v c)
  have hw_diff : ∀ t : ℝ, HasDerivAt w (c + d - 2 * t) t := fun t ↦ by
    have hd2 : HasDerivAt (fun s : ℝ ↦ d - s) (-1) t := by
      have h := (hasDerivAt_const t d).fun_sub (hasDerivAt_id' t); rwa [zero_sub] at h
    have hmul := ((hasDerivAt_id' t).sub_const c).fun_mul hd2
    rwa [show (1 : ℝ) * (d - t) + (t - c) * (-1) = c + d - 2 * t by ring] at hmul
  have hg_cont : ContinuousOn g (Icc c d) := by
    have hL_cont : Continuous L := by
      simp only [L, AffineMap.lineMap_apply_module, smul_eq_mul]; fun_prop
    have hw_cont : Continuous w := by simp only [w]; fun_prop
    exact (hvc.sub hL_cont.continuousOn).sub (continuousOn_const.mul hw_cont.continuousOn)
  set g' : ℝ → ℝ := fun t ↦ deriv v t - (v d - v c) / (d - c) - K * (c + d - 2 * t)
  have hg_deriv : ∀ t ∈ Ioo c d, HasDerivAt g (g' t) t := fun t ht ↦
    (((hvd.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt).fun_sub (hL_diff t)).fun_sub
      (HasDerivAt.const_mul K (hw_diff t))
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_zero hx_ioo.1
    (hg_cont.mono (Icc_subset_Icc_right hx_ioo.2.le)) (hgc.trans hgx.symm)
    (fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans hx_ioo.2⟩)
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_zero hx_ioo.2
    (hg_cont.mono (Icc_subset_Icc_left hx_ioo.1.le)) (hgx.trans hgd.symm)
    (fun t ht ↦ hg_deriv t ⟨hx_ioo.1.trans ht.1, ht.2⟩)
  have hsub_ioo : Icc ξ₁ ξ₂ ⊆ Ioo c d := fun t ht ↦ ⟨hξ₁.1.trans_le ht.1, ht.2.trans_lt hξ₂.2⟩
  have hg'_deriv : ∀ t ∈ Ioo ξ₁ ξ₂, HasDerivAt g' (deriv (deriv v) t + 2 * K) t := fun t ht ↦ by
    have ht_ioo : t ∈ Ioo c d := hsub_ioo ⟨ht.1.le, ht.2.le⟩
    have hv2t := (hvd2.differentiableAt (Ioo_mem_nhds ht_ioo.1 ht_ioo.2)).hasDerivAt
    have haff0 : HasDerivAt (fun s : ℝ ↦ c + d - 2 * s) (-2) t := by
      have h := (hasDerivAt_const t (c + d)).fun_sub (HasDerivAt.const_mul 2 (hasDerivAt_id' t))
      rwa [show (0 : ℝ) - 2 * 1 = -2 by ring] at h
    have haff : HasDerivAt (fun s : ℝ ↦ K * (c + d - 2 * s)) (-2 * K) t := by
      have h := HasDerivAt.const_mul K haff0; rwa [show K * (-2) = -2 * K by ring] at h
    have hsub := (hv2t.sub_const ((v d - v c) / (d - c))).fun_sub haff
    rwa [show deriv (deriv v) t - -2 * K = deriv (deriv v) t + 2 * K by ring] at hsub
  have hg'_cont : ContinuousOn g' (Icc ξ₁ ξ₂) := fun t ht ↦ by
    have ht_ioo : t ∈ Ioo c d := hsub_ioo ht
    have hv2_cont := (hvd2.differentiableAt (Ioo_mem_nhds ht_ioo.1 ht_ioo.2)).continuousAt
    have hrest_cont : ContinuousAt (fun s ↦ (v d - v c) / (d - c) + K * (c + d - 2 * s)) t := by
      fun_prop
    rw [show g' = fun s ↦ deriv v s - ((v d - v c) / (d - c) + K * (c + d - 2 * s)) by
      ext s; simp only [g']; ring]
    exact (hv2_cont.sub hrest_cont).continuousWithinAt
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1) hg'_cont
    (hξ₁_eq.trans hξ₂_eq.symm) hg'_deriv
  have hiter : iteratedDeriv 2 v η = deriv (deriv v) η := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hK_abs : |K| ≤ M / 2 := by
    rw [show K = -iteratedDeriv 2 v η / 2 by linarith, abs_div, abs_neg,
      show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (hbdd η (hsub_ioo ⟨hη.1.le, hη.2.le⟩)) two_pos.le
  calc |e x|
      = |K| * w x := by
        rw [show e x = K * w x from (div_mul_cancel₀ _ hwx_pos.ne').symm, abs_mul,
          abs_of_pos hwx_pos]
    _ ≤ (M / 2) * ((d - c) ^ 2 / 4) :=
        mul_le_mul hK_abs hprod_le hwx_pos.le (div_nonneg hM two_pos.le)
    _ = (d - c) ^ 2 / 8 * M := by ring

/-- Sharp `C²` quadratic uniform error bound for `FiniteElement.p1InterpCLM` under interior twice
differentiability on `(a, b)`:
`‖v - p1InterpCLM a b hab n hn v‖ ≤ ((b - a) / n) ^ 2 / 8 * M`. -/
theorem norm_sub_p1InterpCLM_le_sq (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    {v : ℝ → ℝ} (hvc : ContinuousOn v (Icc a b)) (hvd : DifferentiableOn ℝ v (Ioo a b))
    (hvd2 : DifferentiableOn ℝ (deriv v) (Ioo a b)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ Ioo a b, |iteratedDeriv 2 v x| ≤ M) :
    ‖(⟨fun x : Icc a b ↦ v x.val, hvc.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
        C(Icc a b, ℝ)) -
      p1InterpCLM a b hab n hn
        ⟨fun x : Icc a b ↦ v x.val, hvc.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
      ((b - a) / n) ^ 2 / 8 * M := by
  let vMap : C(Icc a b, ℝ) :=
    ⟨fun x : Icc a b ↦ v x.val, hvc.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  obtain ⟨k, hx1, hx2⟩ := exists_cell_of_mem_Icc a b hab n hn x
  set c : ℝ := (p1Node a b hab n hn k.castSucc : ℝ)
  set d : ℝ := (p1Node a b hab n hn k.succ : ℝ)
  have hstep : d - c = p1Step a b n := coe_p1Node_succ_sub_castSucc a b hab n hn k
  have hcd : c < d := by linarith [p1Step_pos hab hn]
  have hc_mem : c ∈ Icc a b := (p1Node a b hab n hn k.castSucc).property
  have hd_mem : d ∈ Icc a b := (p1Node a b hab n hn k.succ).property
  have hsub_ioo : Ioo c d ⊆ Ioo a b := fun t ht ↦ ⟨hc_mem.1.trans_lt ht.1, ht.2.trans_le hd_mem.2⟩
  change ‖vMap x - p1InterpCLM a b hab n hn vMap x‖ ≤ ((b - a) / n) ^ 2 / 8 * M
  rw [p1InterpCLM_eq_lineMap a b hab n hn vMap k hx1 hx2, Real.norm_eq_abs]
  change |v (x : ℝ) - AffineMap.lineMap (v c) (v d) (((x : ℝ) - c) / p1Step a b n)| ≤
    ((b - a) / n) ^ 2 / 8 * M
  rw [p1Step_def]
  have hbound := abs_sub_lineMap_le_of_iteratedDeriv_two hcd hM
    (hvc.mono (Icc_subset_Icc hc_mem.1 hd_mem.2)) (hvd.mono hsub_ioo) (hvd2.mono hsub_ioo)
    (fun t ht ↦ hbdd t (hsub_ioo ht)) ⟨hx1, hx2⟩
  rwa [hstep, p1Step_def] at hbound

/-- Convenience `ContDiffOn ℝ 2 v (Set.Icc a b)` version of
`FiniteElement.norm_sub_p1InterpCLM_le_sq`. -/
theorem norm_sub_p1InterpCLM_le_sq_of_contDiffOn (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Icc a b)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ Ioo a b, |iteratedDeriv 2 v x| ≤ M) :
    ‖(⟨fun x : Icc a b ↦ v x.val,
          hv.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
        C(Icc a b, ℝ)) -
      p1InterpCLM a b hab n hn
        ⟨fun x : Icc a b ↦ v x.val,
          hv.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
      ((b - a) / n) ^ 2 / 8 * M := by
  have hv_ioo : ContDiffOn ℝ 2 v (Ioo a b) := hv.mono Ioo_subset_Icc_self
  have hvd : DifferentiableOn ℝ v (Ioo a b) := by
    simpa [iteratedDerivWithin_zero] using
      hv_ioo.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) isOpen_Ioo.uniqueDiffOn
  have hvd2 : DifferentiableOn ℝ (deriv v) (Ioo a b) :=
    (hv_ioo.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
      isOpen_Ioo.uniqueDiffOn).congr fun x hx ↦ by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_one]
  exact norm_sub_p1InterpCLM_le_sq a b hab n hn hv.continuousOn hvd hvd2 hM hbdd

/-! ### `L²([a, b])` `P₁` Galerkin orthogonal projection -/

/-- Extension of `v : C(Set.Icc a b, ℝ)` to `ℝ` via `Set.IccExtend` when `a ≤ b` (and `0` when
`b < a`) belongs to `ℒ²` on `volume.restrict (Set.Icc a b)`. -/
theorem continuousExtendIcc_memLp (a b : ℝ) (v : C(Icc a b, ℝ)) :
    MemLp (fun t : ℝ ↦ if h : a ≤ b then IccExtend h v t else 0) 2
      (volume.restrict (Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.2 (by simp)
  have hcont : Continuous (fun t : ℝ ↦ if h : a ≤ b then IccExtend h v t else 0) := by
    by_cases hab : a ≤ b
    · simp only [dite_eq_left hab]
      exact v.continuous.comp (continuous_projIcc (a := a) (b := b) (h := hab))
    · simp only [dite_eq_right hab]; exact continuous_const
  refine MemLp.of_bound hcont.aestronglyMeasurable ‖v‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hab : a ≤ b := ht.1.trans ht.2
  simp only [dite_eq_left hab, IccExtend_of_mem hab v ht]
  exact ContinuousMap.norm_coe_le_norm v ⟨t, ht⟩

/-- Norm bound `‖(continuousExtendIcc_memLp a b v).toLp _‖ ≤ √(b - a) * ‖v‖` (for `a ≤ b`, and `0`
otherwise). -/
theorem norm_continuousExtendIcc_toLp_le (a b : ℝ) (v : C(Icc a b, ℝ)) :
    ‖(continuousExtendIcc_memLp a b v).toLp _‖ ≤
      (if a ≤ b then Real.sqrt (b - a) else 0) * ‖v‖ := by
  set f : ℝ → ℝ := fun t ↦ if h : a ≤ b then IccExtend h v t else 0
  set μ : Measure ℝ := volume.restrict (Icc a b)
  by_cases hab : a ≤ b
  · simp only [ite_eq_left hab]
    rw [Lp.norm_toLp]
    have hbound : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖v‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [f, dite_eq_left hab, IccExtend_of_mem hab v ht]
      exact ContinuousMap.norm_coe_le_norm v ⟨t, ht⟩
    have heLp :=
      eLpNorm_le_of_ae_bound (p := 2) (continuousExtendIcc_memLp a b v).aestronglyMeasurable hbound
    have hμ : μ univ = ENNReal.ofReal (b - a) := by simp [μ, Real.volume_Icc]
    have hfin : (μ univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal ‖v‖) ≠ ⊤ := by
      rw [hμ]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    calc ENNReal.toReal (eLpNorm f 2 μ)
        ≤ ENNReal.toReal (μ univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal ‖v‖) :=
          ENNReal.toReal_mono hfin heLp
      _ = (ENNReal.toReal (μ univ)) ^ ((2 : ℝ)⁻¹) * ‖v‖ := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg v)]
          simp
      _ = Real.sqrt (b - a) * ‖v‖ := by
          rw [hμ, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.sqrt_eq_rpow, one_div]
  · simp only [ite_eq_right hab, zero_mul]
    rw [Lp.norm_toLp]
    have hμ0 : μ = 0 := by simp [μ, Icc_eq_empty hab]
    change ENNReal.toReal (eLpNorm f 2 μ) ≤ 0
    simp [hμ0]

/-- Continuous linear embedding `C(Set.Icc a b, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Icc a b))`
sending a continuous function on `[a, b]` to its `L²([a, b])` equivalence class. -/
def continuousToL2Icc (a b : ℝ) :
    C(Icc a b, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (continuousExtendIcc_memLp a b v).toLp _
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add (continuousExtendIcc_memLp a b u) (continuousExtendIcc_memLp a b v)]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hab : a ≤ b := ht.1.trans ht.2
        simp [dite_eq_left hab, IccExtend_of_mem hab _ ht]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c (continuousExtendIcc_memLp a b v)]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hab : a ≤ b := ht.1.trans ht.2
        simp [dite_eq_left hab, IccExtend_of_mem hab _ ht] }
    (if a ≤ b then Real.sqrt (b - a) else 0)
    (norm_continuousExtendIcc_toLp_le a b)

/-- Definitional formula for `FiniteElement.continuousToL2Icc`. -/
theorem continuousToL2Icc_def (a b : ℝ) (v : C(Icc a b, ℝ)) :
    continuousToL2Icc a b v = (continuousExtendIcc_memLp a b v).toLp _ := rfl

/-- Almost-everywhere evaluation identity for `FiniteElement.continuousToL2Icc` on `Set.Icc a b`. -/
theorem coeFn_continuousToL2Icc (a b : ℝ) (hab : a ≤ b) (v : C(Icc a b, ℝ)) :
    (continuousToL2Icc a b v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] IccExtend hab v := by
  refine (MemLp.coeFn_toLp (continuousExtendIcc_memLp a b v)).trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
  simp [dite_eq_left hab]

/-- Operator norm bound `‖continuousToL2Icc a b‖ ≤ Real.sqrt (b - a)` for `a ≤ b`. -/
theorem opNorm_continuousToL2Icc_le {a b : ℝ} (hab : a ≤ b) :
    ‖continuousToL2Icc a b‖ ≤ Real.sqrt (b - a) := by
  have h0 : 0 ≤ if a ≤ b then Real.sqrt (b - a) else 0 := by rw [ite_eq_left hab]; positivity
  have h := LinearMap.mkContinuous_norm_le
    (continuousToL2Icc a b).toLinearMap h0 (norm_continuousExtendIcc_toLp_le a b)
  simpa [continuousToL2Icc, ite_eq_left hab] using h

/-- `L²` norm bound `‖continuousToL2Icc a b v‖ ≤ Real.sqrt (b - a) * ‖v‖` for `a ≤ b`. -/
theorem norm_continuousToL2Icc_le {a b : ℝ} (hab : a ≤ b) (v : C(Icc a b, ℝ)) :
    ‖continuousToL2Icc a b v‖ ≤ Real.sqrt (b - a) * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (opNorm_continuousToL2Icc_le hab) (norm_nonneg v))

/-- Injectivity of `FiniteElement.continuousToL2Icc` when `a < b`. -/
theorem continuousToL2Icc_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (continuousToL2Icc a b) := by
  intro u v huv
  have hsub : continuousToL2Icc a b (u - v) = 0 := by rw [map_sub, huv, sub_self]
  set w : C(Icc a b, ℝ) := u - v
  suffices hw : w = 0 from sub_eq_zero.mp hw
  by_contra hw_ne
  obtain ⟨x₀, hx₀⟩ : ∃ x : Icc a b, w x ≠ 0 := by
    by_contra! hall; exact hw_ne (ContinuousMap.ext hall)
  have h_at : ContinuousAt (fun t : ℝ ↦ |IccExtend hab.le w t|) (x₀ : ℝ) :=
    (continuous_abs.comp (w.continuous.comp
      (continuous_projIcc (a := a) (b := b) (h := hab.le)))).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp h_at (|w x₀| / 2) (half_pos (abs_pos.mpr hx₀))
  set c : ℝ := max a ((x₀ : ℝ) - δ / 2)
  set d : ℝ := min b ((x₀ : ℝ) + δ / 2)
  have hc_lt_d : c < d := by
    simp only [c, d, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [x₀.property.2]⟩, ⟨by linarith [x₀.property.1], by linarith⟩⟩
  have hcd_sub_icc : Ioo c d ⊆ Icc a b := fun t ht ↦
    ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
  have hae0 : IccExtend hab.le w =ᵐ[volume.restrict (Icc a b)] (0 : ℝ → ℝ) :=
    (coeFn_continuousToL2Icc a b hab.le w).symm.trans
      (hsub ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Icc a b)))
  have hnull : (volume.restrict (Icc a b)) {t : ℝ | IccExtend hab.le w t ≠ 0} = 0 := by
    rw [← ae_iff]; filter_upwards [hae0] with t ht; simpa using ht
  have hsub_set : Ioo c d ⊆ {t : ℝ | IccExtend hab.le w t ≠ 0} := fun t ht ↦ by
    have hdist : dist t (x₀ : ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a ((x₀ : ℝ) - δ / 2)).trans_lt ht.1],
        by linarith [ht.2.trans_le (min_le_right b ((x₀ : ℝ) + δ / 2))]⟩
    have hclose := hδ hdist
    rw [Real.dist_eq, show |IccExtend hab.le w (x₀ : ℝ)| = |w x₀| by simp] at hclose
    exact abs_pos.mp (by linarith [abs_lt.mp hclose])
  have hmeas_pos : 0 < (volume.restrict (Icc a b)) (Ioo c d) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hcd_sub_icc,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hc_lt_d)
  exact (hmeas_pos.trans_le (measure_mono hsub_set)).ne' hnull

/-- Dense range of `FiniteElement.continuousToL2Icc` in `Lp ℝ 2 (volume.restrict (Set.Icc a b))`. -/
theorem denseRange_continuousToL2Icc (a b : ℝ) :
    DenseRange (continuousToL2Icc a b) := by
  by_cases hab : a ≤ b
  · rw [Metric.denseRange_iff]
    intro v ε hε
    let μ : Measure ℝ := volume.restrict (Icc a b)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
    obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp
      (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := 2) (by norm_num)) v ε hε
    let g_icc : C(Icc a b, ℝ) := g.toContinuousMap.restrict (Icc a b)
    refine ⟨g_icc, ?_⟩
    have heq : continuousToL2Icc a b g_icc = BoundedContinuousFunction.toLp 2 μ ℝ g := by
      apply Lp.ext
      refine (coeFn_continuousToL2Icc a b hab g_icc).trans ?_
      refine EventuallyEq.trans ?_ (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ g).symm
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp [g_icc, IccExtend_of_mem hab _ ht]
    rwa [heq]
  · rw [Metric.denseRange_iff]
    intro v ε hε
    have hv0 : v = 0 := Lp.ext (by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (Set.subset_univ _) (by simp [Icc_eq_empty hab]))
    exact ⟨0, by simpa [hv0] using hε⟩

/-- Uniform-mesh `P₁` finite element subspace inside `Lp ℝ 2 (volume.restrict (Set.Icc a b))`,
spanned by the `L²` images of `FiniteElement.p1HatFun`. -/
def p1L2Submodule (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Icc a b))) :=
  Submodule.span ℝ (Set.range fun i ↦ continuousToL2Icc a b (p1HatFun a b hab n hn i))

/-- Definitional formula for `FiniteElement.p1L2Submodule`. -/
theorem p1L2Submodule_def (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    p1L2Submodule a b hab n hn =
      Submodule.span ℝ (Set.range fun i ↦ continuousToL2Icc a b (p1HatFun a b hab n hn i)) := rfl

/-- Linear independence of the `L²` hat basis `i ↦ continuousToL2Icc a b (p1HatFun ... i)`. -/
theorem linearIndependent_continuousToL2Icc_p1HatFun (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    LinearIndependent ℝ (fun i ↦ continuousToL2Icc a b (p1HatFun a b hab n hn i)) :=
  ((isCardinalLagrangeBasis_p1HatFun a b hab n hn).linearIndependent).map'
    (continuousToL2Icc a b).toLinearMap
    (LinearMap.ker_eq_bot.mpr (continuousToL2Icc_injective hab))

/-- Finite-dimensionality of `FiniteElement.p1L2Submodule`. -/
instance finiteDimensional_p1L2Submodule (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    FiniteDimensional ℝ (p1L2Submodule a b hab n hn) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Dimension identity `Module.finrank ℝ (p1L2Submodule a b hab n hn) = n + 1`. -/
theorem finrank_p1L2Submodule (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (p1L2Submodule a b hab n hn) = n + 1 := by
  rw [p1L2Submodule_def,
    finrank_span_eq_card (linearIndependent_continuousToL2Icc_p1HatFun a b hab n hn),
    Fintype.card_fin]

/-- Nontriviality of `FiniteElement.p1L2Submodule`. -/
instance nontrivial_p1L2Submodule (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    Nontrivial (p1L2Submodule a b hab n hn) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_p1L2Submodule]; exact Nat.succ_pos n)

/-- Every `L²`-embedded `P₁` interpolant belongs to `FiniteElement.p1L2Submodule`. -/
theorem continuousToL2Icc_p1InterpCLM_mem (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (v : C(Icc a b, ℝ)) :
    continuousToL2Icc a b (p1InterpCLM a b hab n hn v) ∈ p1L2Submodule a b hab n hn := by
  rw [p1InterpCLM_def, IntegralEquation.lagrangeProjectorCLM_apply, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `L²([a, b])`-orthogonal `P₁` Galerkin projection operator onto `FiniteElement.p1L2Submodule`. -/
def p1OrthProjCLM (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    Lp ℝ 2 (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc a b)) :=
  (p1L2Submodule a b hab n hn).starProjection

/-- Definitional formula for `FiniteElement.p1OrthProjCLM`. -/
theorem p1OrthProjCLM_def (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    p1OrthProjCLM a b hab n hn = (p1L2Submodule a b hab n hn).starProjection := rfl

/-- Operator norm identity `‖p1OrthProjCLM a b hab n hn‖ = 1`. -/
theorem norm_p1OrthProjCLM_eq_one (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    ‖p1OrthProjCLM a b hab n hn‖ = 1 := by
  rw [p1OrthProjCLM_def]
  refine (p1L2Submodule a b hab n hn).norm_starProjection fun hbot ↦ ?_
  have h0 : Module.finrank ℝ (p1L2Submodule a b hab n hn) = 0 := by simp [hbot]
  rw [finrank_p1L2Submodule] at h0
  exact Nat.succ_ne_zero n h0

/-- Best-approximation minimization property of `FiniteElement.p1OrthProjCLM` over
`FiniteElement.p1L2Submodule`: `‖v - p1OrthProjCLM a b hab n hn v‖ ≤ ‖v - z‖` for all
`z ∈ p1L2Submodule a b hab n hn`. -/
theorem norm_sub_p1OrthProjCLM_le (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (v : Lp ℝ 2 (volume.restrict (Icc a b)))
    {z : Lp ℝ 2 (volume.restrict (Icc a b))} (hz : z ∈ p1L2Submodule a b hab n hn) :
    ‖v - p1OrthProjCLM a b hab n hn v‖ ≤ ‖v - z‖ := by
  rw [p1OrthProjCLM_def, ← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem hz

/-- `L²` `P₁` Galerkin projection error bound via the uniform modulus of continuity:
`‖continuousToL2Icc a b v - p1OrthProjCLM a b hab n hn (continuousToL2Icc a b v)‖ ≤
  Real.sqrt (b - a) * uniformModulus v ((b - a) / n)`. -/
theorem norm_sub_p1OrthProjCLM_le_uniformModulus (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (v : C(Icc a b, ℝ)) :
    ‖continuousToL2Icc a b v - p1OrthProjCLM a b hab n hn (continuousToL2Icc a b v)‖ ≤
      Real.sqrt (b - a) * uniformModulus v ((b - a) / n) := by
  calc ‖continuousToL2Icc a b v - p1OrthProjCLM a b hab n hn (continuousToL2Icc a b v)‖
      ≤ ‖continuousToL2Icc a b v - continuousToL2Icc a b (p1InterpCLM a b hab n hn v)‖ :=
        norm_sub_p1OrthProjCLM_le a b hab n hn _ (continuousToL2Icc_p1InterpCLM_mem a b hab n hn v)
    _ = ‖continuousToL2Icc a b (v - p1InterpCLM a b hab n hn v)‖ := by rw [← map_sub]
    _ ≤ Real.sqrt (b - a) * ‖v - p1InterpCLM a b hab n hn v‖ := norm_continuousToL2Icc_le hab.le _
    _ ≤ Real.sqrt (b - a) * uniformModulus v ((b - a) / n) :=
        mul_le_mul_of_nonneg_left (norm_sub_p1InterpCLM_le_uniformModulus a b hab n hn v)
          (Real.sqrt_nonneg _)

/-- Strong `L²([a, b])` convergence `p1OrthProjCLM a b hab (n + 1) _ v → v` as `n → ∞` for every
`v : Lp ℝ 2 (volume.restrict (Set.Icc a b))`. -/
theorem tendsto_p1OrthProjCLM (a b : ℝ) (hab : a < b)
    (v : Lp ℝ 2 (volume.restrict (Icc a b))) :
    Tendsto (fun n ↦ p1OrthProjCLM a b hab (n + 1) (Nat.succ_pos n) v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hvg⟩ := Metric.denseRange_iff.mp (denseRange_continuousToL2Icc a b) v (ε / 3)
    (by positivity)
  rw [dist_eq_norm] at hvg
  have hmod : Tendsto (fun n : ℕ ↦
      Real.sqrt (b - a) * uniformModulus g ((b - a) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_uniformModulus_zero g).comp (tendsto_step_nhdsGT_zero hab))
  have hcont_tendsto := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_sub_p1OrthProjCLM_le_uniformModulus a b hab (n + 1) (Nat.succ_pos n) g) hmod
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcont_tendsto) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  set P := p1OrthProjCLM a b hab (n + 1) (Nat.succ_pos n)
  set gL2 := continuousToL2Icc a b g
  have hgn : ‖gL2 - P gL2‖ < ε / 3 := by
    simpa [P, gL2, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
  have hP_diff : ‖P gL2 - P v‖ ≤ ‖v - gL2‖ := by
    rw [← map_sub, norm_sub_rev v gL2]
    exact Submodule.norm_starProjection_apply_le _ (gL2 - v)
  rw [dist_eq_norm, norm_sub_rev, show v - P v = (v - gL2) + (gL2 - P gL2) + (P gL2 - P v) by abel]
  calc ‖(v - gL2) + (gL2 - P gL2) + (P gL2 - P v)‖
      ≤ ‖(v - gL2) + (gL2 - P gL2)‖ + ‖P gL2 - P v‖ := norm_add_le _ _
    _ ≤ (‖v - gL2‖ + ‖gL2 - P gL2‖) + ‖v - gL2‖ := add_le_add (norm_add_le _ _) hP_diff
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Quadratic `C²` `L²([a, b])` error bound for `FiniteElement.p1OrthProjCLM`:
`‖continuousToL2Icc a b v - p1OrthProjCLM a b hab n hn (continuousToL2Icc a b v)‖ ≤
  Real.sqrt (b - a) * (((b - a) / n) ^ 2 / 8 * M)`. -/
theorem norm_sub_p1OrthProjCLM_le_sq (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    {v : ℝ → ℝ} (hvc : ContinuousOn v (Icc a b)) (hvd : DifferentiableOn ℝ v (Ioo a b))
    (hvd2 : DifferentiableOn ℝ (deriv v) (Ioo a b)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ Ioo a b, |iteratedDeriv 2 v x| ≤ M) :
    ‖continuousToL2Icc a b
        ⟨fun x : Icc a b ↦ v x.val, hvc.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ -
      p1OrthProjCLM a b hab n hn
        (continuousToL2Icc a b
          ⟨fun x : Icc a b ↦ v x.val, hvc.comp_continuous continuous_subtypeVal fun x ↦
              x.property⟩)‖ ≤
      Real.sqrt (b - a) * (((b - a) / n) ^ 2 / 8 * M) := by
  let vMap : C(Icc a b, ℝ) :=
    ⟨fun x : Icc a b ↦ v x.val, hvc.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  calc ‖continuousToL2Icc a b vMap - p1OrthProjCLM a b hab n hn (continuousToL2Icc a b vMap)‖
      ≤ ‖continuousToL2Icc a b vMap - continuousToL2Icc a b (p1InterpCLM a b hab n hn vMap)‖ :=
        norm_sub_p1OrthProjCLM_le a b hab n hn _
          (continuousToL2Icc_p1InterpCLM_mem a b hab n hn vMap)
    _ = ‖continuousToL2Icc a b (vMap - p1InterpCLM a b hab n hn vMap)‖ := by rw [← map_sub]
    _ ≤ Real.sqrt (b - a) * ‖vMap - p1InterpCLM a b hab n hn vMap‖ :=
        norm_continuousToL2Icc_le hab.le _
    _ ≤ Real.sqrt (b - a) * (((b - a) / n) ^ 2 / 8 * M) :=
        mul_le_mul_of_nonneg_left (norm_sub_p1InterpCLM_le_sq a b hab n hn hvc hvd hvd2 hM hbdd)
          (Real.sqrt_nonneg _)

/-- Convenience `ContDiffOn ℝ 2 v (Set.Icc a b)` version of
`FiniteElement.norm_sub_p1OrthProjCLM_le_sq`. -/
theorem norm_sub_p1OrthProjCLM_le_sq_of_contDiffOn (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Icc a b)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ Ioo a b, |iteratedDeriv 2 v x| ≤ M) :
    ‖continuousToL2Icc a b
        ⟨fun x : Icc a b ↦ v x.val,
          hv.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ -
      p1OrthProjCLM a b hab n hn
        (continuousToL2Icc a b
          ⟨fun x : Icc a b ↦ v x.val,
            hv.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩)‖ ≤
      Real.sqrt (b - a) * (((b - a) / n) ^ 2 / 8 * M) := by
  let vMap : C(Icc a b, ℝ) :=
    ⟨fun x : Icc a b ↦ v x.val, hv.continuousOn.comp_continuous continuous_subtypeVal fun x ↦
        x.property⟩
  calc ‖continuousToL2Icc a b vMap - p1OrthProjCLM a b hab n hn (continuousToL2Icc a b vMap)‖
      ≤ ‖continuousToL2Icc a b vMap - continuousToL2Icc a b (p1InterpCLM a b hab n hn vMap)‖ :=
        norm_sub_p1OrthProjCLM_le a b hab n hn _
          (continuousToL2Icc_p1InterpCLM_mem a b hab n hn vMap)
    _ = ‖continuousToL2Icc a b (vMap - p1InterpCLM a b hab n hn vMap)‖ := by rw [← map_sub]
    _ ≤ Real.sqrt (b - a) * ‖vMap - p1InterpCLM a b hab n hn vMap‖ :=
        norm_continuousToL2Icc_le hab.le _
    _ ≤ Real.sqrt (b - a) * (((b - a) / n) ^ 2 / 8 * M) :=
        mul_le_mul_of_nonneg_left (norm_sub_p1InterpCLM_le_sq_of_contDiffOn a b hab n hn hv hM hbdd)
          (Real.sqrt_nonneg _)

/-! ### Sharpness witness on `[-1, 1]` -/

/-- Sharpness witness on `[-1, 1]` at `n = 1` (`h = 2`): for `v(x) = x ^ 2` (`|v''| = 2`), the
uniform `P₁` interpolation error equals `1 = h ^ 2 / 8 * 2`, attaining exact equality in
`FiniteElement.norm_sub_p1InterpCLM_le_sq`. -/
theorem norm_sub_p1InterpCLM_sq_sharp_witness :
    (∀ x ∈ Ioo (-1 : ℝ) 1, |iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) x| = 2) ∧
      ‖(⟨fun x : Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ 2, continuous_subtypeVal.pow 2⟩ :
          C(Icc (-1 : ℝ) 1, ℝ)) -
        p1InterpCLM (-1) 1 (by norm_num) 1 Nat.one_pos
          ⟨fun x : Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ 2, continuous_subtypeVal.pow 2⟩‖ = 1 ∧
      (((1 : ℝ) - (-1)) / (1 : ℕ)) ^ 2 / 8 * 2 = 1 := by
  let hab : (-1 : ℝ) < 1 := by norm_num
  let vMap : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ (x : ℝ) ^ 2, continuous_subtypeVal.pow 2⟩
  have hderiv1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
    ext t; have h := (hasDerivAt_pow 2 t).deriv; rwa [Nat.cast_ofNat, pow_one] at h
  have hderiv2 : ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) x = 2 := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    have h := (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' x)).deriv; rwa [mul_one] at h
  refine ⟨fun x _ ↦ by rw [hderiv2 x]; norm_num, ?_, by norm_num⟩
  apply le_antisymm
  · exact (norm_sub_p1InterpCLM_le_sq (-1) 1 hab 1 Nat.one_pos
      (continuous_pow 2).continuousOn (differentiable_pow 2).differentiableOn
      (by rw [hderiv1]; exact (differentiable_id.const_mul 2).differentiableOn)
      (M := 2) (by norm_num) (fun x _ ↦ by rw [hderiv2 x]; norm_num)).trans (by norm_num)
  · let mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    have h0 : p1Node (-1) 1 hab 1 Nat.one_pos (0 : Fin 1).castSucc = ⟨-1, by norm_num⟩ := by
      ext; simp
    have h1 : p1Node (-1) 1 hab 1 Nat.one_pos (0 : Fin 1).succ = ⟨1, by norm_num⟩ := by ext; simp
    have hmid_interp : p1InterpCLM (-1) 1 hab 1 Nat.one_pos vMap mid = 1 := by
      rw [p1InterpCLM_eq_lineMap (-1) 1 hab 1 Nat.one_pos vMap 0 (by simp [mid]) (by simp [mid]),
        h0, h1]
      simp [vMap, mid, p1Step_def]
    have hmid_err : ‖(vMap - p1InterpCLM (-1) 1 hab 1 Nat.one_pos vMap) mid‖ = 1 := by
      rw [sub_apply, hmid_interp]; simp [vMap, mid]
    have hpt := ContinuousMap.norm_coe_le_norm
      (vMap - p1InterpCLM (-1) 1 hab 1 Nat.one_pos vMap) mid
    rwa [hmid_err] at hpt

end FiniteElement

end
