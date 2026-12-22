module

public import PaperLib.Analysis.Approximation.BarronRidge

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Uniform-Grid Piecewise Multilinear and Trilinear Interpolation

Develops uniform tensor-product piecewise multilinear interpolation on hypercubes `[a, b]^d`
(`a < b`, `N ≥ 1` subintervals per coordinate axis, `(N + 1)^d` grid nodes
`fun r ↦ Real.gridKnot a b N (α r)`) with values in an arbitrary real vector space or normed
space `E : Type*`, together with its 3D trilinear specialization `trilinearGridInterp` (`d = 3`).

## Main declarations

* 1D uniform-grid hat basis (`NumericalAnalysis`): `unitHat`, `unitHat_eq_relu`,
  `continuous_unitHat`, `hatBasis1D`, `hatBasis1D_nonneg`, `hatBasis1D_le_one`,
  `hatBasis1D_gridKnot`, `sum_hatBasis1D_eq_one`, `continuous_hatBasis1D`,
  `hatBasis1D_eq_zero_of_not_mem`, `hatBasis1D_eq_zero_of_not_mem_Ioo`,
  `sum_hatBasis1D_smul_eq_linearInterp_on_cell`.
* Tensor-product multilinear & trilinear grid interpolation (`NumericalAnalysis`): `box`,
  `tensorGridNode`, `tensorGridRecon`, `tensorGridInterp`, `trilinearGridRecon`,
  `trilinearGridInterp`, `gridEvalLM`, `tensorGridReconLM`, `tensorGridInterpLM`,
  `tensorGridInterpLM_eq_comp`, `tensorGridReconCLM`, `tensorGridInterp_add`,
  `tensorGridInterp_smul`, `tensorGridInterp_zero`, `tensorGridInterp_sub`,
  `tensorGridInterp_apply_gridKnot`, `continuous_tensorGridInterp`,
  `norm_tensorGridInterp_le`, `norm_tensorGridInterp_le_sup`, `norm_tensorGridInterp_sub_le`.
* `O(h^2)` / `O(N^{-2})` second-derivative error estimates (`NumericalAnalysis`):
  `abs_sub_linearInterp_le_of_second_deriv`, `norm_sub_linearInterp_le_of_second_deriv`,
  `norm_sub_tensorGridInterp_le_of_contDiffOn`, `norm_sub_tensorGridInterp_le`,
  `exists_bound_norm_sub_tensorGridInterp_of_contDiffOn`,
  `exists_bound_norm_sub_tensorGridInterp`, `norm_sub_trilinearGridInterp_le_of_contDiffOn`,
  `norm_sub_trilinearGridInterp_le`.
* Sharpness and non-vacuity witnesses (`NumericalAnalysis`): `trilinearGridInterp_sq_witness`,
  `trilinearGridInterp_sum_sq_sharp_witness`, `trilinearGridInterp_trig_cube_witness`.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NumericalAnalysis

/-! ### 1. One-Dimensional Uniform-Grid Hat Basis -/

section HatBasis1D

/-- Unit tent function `u ↦ max 0 (1 - |u|)` on `ℝ`. -/
def unitHat (u : ℝ) : ℝ := max 0 (1 - |u|)

/-- Definitional unfolding of `unitHat`. -/
theorem unitHat_def (u : ℝ) : unitHat u = max 0 (1 - |u|) := by rfl

/-- Representation of `unitHat` in terms of `Real.relu`. -/
theorem unitHat_eq_relu (u : ℝ) :
    unitHat u = Real.relu (u + 1) - 2 * Real.relu u + Real.relu (u - 1) := by
  rw [unitHat_def, Real.relu_def, Real.relu_def, Real.relu_def]
  rcases le_total u 0 with hu | hu
  · rw [abs_of_nonpos hu, max_eq_left hu, max_eq_left (show u - 1 ≤ 0 by linarith)]
    rcases le_total u (-1) with hm | hm
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg hu, max_eq_right hu, max_eq_right (show (0 : ℝ) ≤ u + 1 by linarith)]
    rcases le_total u 1 with hp | hp
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- Nonnegativity of `unitHat`. -/
theorem unitHat_nonneg (u : ℝ) : 0 ≤ unitHat u := le_max_left 0 _

/-- Upper bound `unitHat u ≤ 1`. -/
theorem unitHat_le_one (u : ℝ) : unitHat u ≤ 1 := by
  rw [unitHat_def]
  exact max_le zero_le_one (sub_le_self 1 (abs_nonneg u))

/-- Value of `unitHat` at the origin. -/
@[simp, grind =]
theorem unitHat_zero : unitHat 0 = 1 := by simp [unitHat_def]

/-- Evenness of `unitHat`. -/
theorem unitHat_neg (u : ℝ) : unitHat (-u) = unitHat u := by
  simp [unitHat_def, abs_neg]

/-- Vanishing of `unitHat` outside `(-1, 1)`. -/
theorem unitHat_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : unitHat u = 0 := by
  rw [unitHat_def, max_eq_left_iff, sub_nonpos]
  exact hu

/-- Value of `unitHat` on `[0, 1]`. -/
theorem unitHat_of_mem_Icc_zero_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    unitHat u = 1 - u := by
  rw [unitHat_def, abs_of_nonneg hu0, max_eq_right (by linarith)]

/-- Value of `unitHat` on `[-1, 0]`. -/
theorem unitHat_of_mem_Icc_neg_one_zero {u : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 0) :
    unitHat u = 1 + u := by
  rw [unitHat_def, abs_of_nonpos hu1, max_eq_right (by linarith)]
  ring

/-- Continuity of `unitHat`. -/
@[fun_prop]
theorem continuous_unitHat : Continuous unitHat := by
  rw [show unitHat = fun u ↦ max 0 (1 - |u|) from funext unitHat_def]
  fun_prop

/-- Nodal piecewise-linear hat basis function at knot `Real.gridKnot a b N j` on `[a, b]`. -/
def hatBasis1D (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) (t : ℝ) : ℝ :=
  unitHat ((t - Real.gridKnot a b N j) / ((b - a) / (N : ℝ)))

/-- Definitional unfolding of `hatBasis1D`. -/
theorem hatBasis1D_def (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) (t : ℝ) :
    hatBasis1D a b N j t = unitHat ((t - Real.gridKnot a b N j) / ((b - a) / (N : ℝ))) := by rfl

/-- Nonnegativity of `hatBasis1D`. -/
theorem hatBasis1D_nonneg (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) (t : ℝ) :
    0 ≤ hatBasis1D a b N j t :=
  unitHat_nonneg _

/-- Upper bound `hatBasis1D a b N j t ≤ 1`. -/
theorem hatBasis1D_le_one (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) (t : ℝ) :
    hatBasis1D a b N j t ≤ 1 :=
  unitHat_le_one _

/-- Continuity of `hatBasis1D a b N j`. -/
@[fun_prop]
theorem continuous_hatBasis1D (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    Continuous (hatBasis1D a b N j) := by
  rw [show hatBasis1D a b N j =
      fun t ↦ unitHat ((t - Real.gridKnot a b N j) / ((b - a) / (N : ℝ))) from
    funext (hatBasis1D_def a b N j)]
  fun_prop

/-- Diagonal knot value `hatBasis1D a b N j (Real.gridKnot a b N j) = 1`. -/
@[simp, grind =]
theorem hatBasis1D_self (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    hatBasis1D a b N j (Real.gridKnot a b N j) = 1 := by
  simp [hatBasis1D_def]

/-- Kronecker-delta identity at uniform grid knots when `a < b` and `0 < N`. -/
theorem hatBasis1D_gridKnot {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (j k : Fin (N + 1)) :
    hatBasis1D a b N j (Real.gridKnot a b N k) = if j = k then 1 else 0 := by
  have hhpos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ↓reduceIte, hatBasis1D_def]
    refine unitHat_eq_zero_of_one_le_abs ?_
    rw [abs_div, abs_of_pos hhpos, one_le_div hhpos, Real.gridKnot_def, Real.gridKnot_def]
    have hdiff : a + (k : ℝ) * (b - a) / (N : ℝ) - (a + (j : ℝ) * (b - a) / (N : ℝ)) =
        ((k : ℝ) - (j : ℝ)) * ((b - a) / (N : ℝ)) := by ring
    rw [hdiff, abs_mul, abs_of_pos hhpos]
    refine le_mul_of_one_le_left hhpos.le ?_
    have hne : (j : ℕ) ≠ k := Fin.val_ne_of_ne hjk
    have h1 : (1 : ℤ) ≤ |(k : ℤ) - (j : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
    exact_mod_cast h1

/-- Support vanishing outside the open neighborhood `(t_j - h, t_{j+1})`. -/
theorem hatBasis1D_eq_zero_of_not_mem {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (j : Fin (N + 1)) {t : ℝ}
    (ht : t ∉ Set.Ioo (Real.gridKnot a b N j - (b - a) / (N : ℝ))
      (Real.gridKnot a b N (j + 1))) :
    hatBasis1D a b N j t = 0 := by
  have hhpos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hsucc : Real.gridKnot a b N (j + 1) = Real.gridKnot a b N j + (b - a) / (N : ℝ) := by
    linarith [Real.gridKnot_succ_sub a b N j]
  rw [hatBasis1D_def]
  refine unitHat_eq_zero_of_one_le_abs ?_
  rw [abs_div, abs_of_pos hhpos, one_le_div hhpos]
  simp only [Set.mem_Ioo, not_and, not_lt] at ht
  rcases le_or_gt t (Real.gridKnot a b N j - (b - a) / (N : ℝ)) with hle | hgt
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith [ht hgt, hsucc]) (le_abs_self _)

/-- Support vanishing outside `(t_{j-1}, t_{j+1})` for interior indices `1 ≤ (j : ℕ)`. -/
theorem hatBasis1D_eq_zero_of_not_mem_Ioo {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {j : Fin (N + 1)} (hj : 1 ≤ (j : ℕ)) {t : ℝ}
    (ht : t ∉ Set.Ioo (Real.gridKnot a b N ((j : ℕ) - 1)) (Real.gridKnot a b N (j + 1))) :
    hatBasis1D a b N j t = 0 := by
  refine hatBasis1D_eq_zero_of_not_mem hab hN j ?_
  have hs := Real.gridKnot_succ_sub a b N ((j : ℕ) - 1)
  rw [Nat.sub_add_cancel hj] at hs
  rw [show Real.gridKnot a b N j - (b - a) / (N : ℝ) = Real.gridKnot a b N ((j : ℕ) - 1) by
    linarith]
  exact ht

private lemma exists_cell_of_mem_Icc {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ k < N, t ∈ Set.Icc (Real.gridKnot a b N k) (Real.gridKnot a b N (k + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hhpos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hNpos
  set s : ℝ := (t - a) / ((b - a) / (N : ℝ))
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hhpos.le
  by_cases htop : t = b
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_⟩
    rw [htop, show N - 1 + 1 = N from Nat.sub_add_cancel hN, Real.gridKnot_self hN.ne']
    exact ⟨(Real.gridKnot_mem_Icc hab.le hN (Nat.sub_le N 1)).2, le_rfl⟩
  · have hs_lt : s < N := (div_lt_iff₀ hhpos).mpr <| by
      linarith [lt_of_le_of_ne ht.2 htop, mul_div_cancel₀ (b - a) hNpos.ne']
    refine ⟨Nat.floor s, (Nat.floor_lt hs0).mpr hs_lt, ?_, ?_⟩
    · rw [Real.gridKnot_def]
      have h1 : (Nat.floor s : ℝ) * ((b - a) / (N : ℝ)) ≤ t - a :=
        (le_div_iff₀ hhpos).mp (Nat.floor_le hs0)
      linarith [show (Nat.floor s : ℝ) * (b - a) / (N : ℝ) =
        (Nat.floor s : ℝ) * ((b - a) / (N : ℝ)) by ring]
    · rw [Real.gridKnot_def]
      have h2 : t - a < ((Nat.floor s : ℝ) + 1) * ((b - a) / (N : ℝ)) :=
        (div_lt_iff₀ hhpos).mp (Nat.lt_floor_add_one s)
      linarith [show ((Nat.floor s + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ) =
        ((Nat.floor s : ℝ) + 1) * ((b - a) / (N : ℝ)) by push_cast; ring]

private lemma hatBasis1D_cell_split {a b : ℝ} {N k : ℕ} (hab : a < b) (hN : 0 < N)
    (hk : k < N) {t : ℝ}
    (ht : t ∈ Set.Icc (Real.gridKnot a b N k) (Real.gridKnot a b N (k + 1))) :
    let h : ℝ := (b - a) / (N : ℝ)
    hatBasis1D a b N ⟨k, Nat.lt_succ_of_lt hk⟩ t = (Real.gridKnot a b N (k + 1) - t) / h ∧
    hatBasis1D a b N ⟨k + 1, Nat.succ_lt_succ hk⟩ t = (t - Real.gridKnot a b N k) / h ∧
    ∀ j : Fin (N + 1), (j : ℕ) ≠ k → (j : ℕ) ≠ k + 1 → hatBasis1D a b N j t = 0 := by
  intro h
  have hhpos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hstep : Real.gridKnot a b N (k + 1) - Real.gridKnot a b N k = h :=
    Real.gridKnot_succ_sub a b N k
  have hmono : Monotone (Real.gridKnot a b N) := (Real.strictMono_gridKnot hab hN).monotone
  refine ⟨?_, ?_, fun j hjk hjk1 ↦ ?_⟩
  · rw [hatBasis1D_def, unitHat_of_mem_Icc_zero_one
      (div_nonneg (sub_nonneg.mpr ht.1) hhpos.le)
      ((div_le_one hhpos).mpr (by linarith [ht.2, hstep]))]
    field_simp [hhpos.ne']; linarith
  · rw [hatBasis1D_def, unitHat_of_mem_Icc_neg_one_zero
      ((le_div_iff₀ hhpos).mpr (by linarith [ht.1, hstep]))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hhpos.le)]
    field_simp [hhpos.ne']; linarith
  · refine hatBasis1D_eq_zero_of_not_mem hab hN j ?_
    simp only [Set.mem_Ioo, not_and, not_lt]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact fun _ ↦ (hmono (Nat.succ_le_of_lt hlt)).trans ht.1
    · have hs := Real.gridKnot_succ_sub a b N (k + 1)
      have hm := hmono (by omega : k + 2 ≤ (j : ℕ))
      rw [show k + 1 + 1 = k + 2 by omega] at hs
      intro hlt'; linarith [ht.2]

/-- Exact cellwise linear-interpolation identity for `hatBasis1D` in any `ℝ`-module `E`. -/
theorem sum_hatBasis1D_smul_eq_linearInterp_on_cell {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {a b : ℝ} {N k : ℕ} (hab : a < b) (hN : 0 < N) (hk : k < N) {t : ℝ}
    (ht : t ∈ Set.Icc (Real.gridKnot a b N k) (Real.gridKnot a b N (k + 1)))
    (c : Fin (N + 1) → E) :
    ∑ j : Fin (N + 1), hatBasis1D a b N j t • c j =
      ((Real.gridKnot a b N (k + 1) - t) /
          (Real.gridKnot a b N (k + 1) - Real.gridKnot a b N k)) •
        c ⟨k, Nat.lt_succ_of_lt hk⟩ +
      ((t - Real.gridKnot a b N k) /
          (Real.gridKnot a b N (k + 1) - Real.gridKnot a b N k)) •
        c ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  obtain ⟨hl, hr, hzero⟩ := hatBasis1D_cell_split hab hN hk ht
  let j₀ : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  let j₁ : Fin (N + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hne : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩),
    Finset.sum_eq_zero fun j hj ↦ by
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [hzero j (fun h ↦ hj0 (Fin.ext h)) (fun h ↦ hj1 (Fin.ext h)), zero_smul],
    add_zero]
  dsimp [j₀, j₁]
  rw [Real.gridKnot_succ_sub, hl, hr]

/-- Partition-of-unity identity on `[a, b]`: `∑ j, hatBasis1D a b N j t = 1`. -/
theorem sum_hatBasis1D_eq_one {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ∑ j : Fin (N + 1), hatBasis1D a b N j t = 1 := by
  obtain ⟨k, hk, hkt⟩ := exists_cell_of_mem_Icc hab hN ht
  have hsum := sum_hatBasis1D_smul_eq_linearInterp_on_cell hab hN hk hkt (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hsum
  have hhne : Real.gridKnot a b N (k + 1) - Real.gridKnot a b N k ≠ 0 := by
    rw [Real.gridKnot_succ_sub]
    exact (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)).ne'
  rw [hsum]; field_simp [hhne]; ring

end HatBasis1D

/-! ### 2. Tensor-Product Multilinear and Trilinear Grid Interpolation -/

section TensorGridInterp

/-- Closed coordinate hypercube `[a, b]^d` in `Fin d → ℝ`. -/
def box (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ r, x r ∈ Set.Icc a b}

/-- Definitional unfolding of `box`. -/
theorem box_def (d : ℕ) (a b : ℝ) :
    box d a b = {x : Fin d → ℝ | ∀ r, x r ∈ Set.Icc a b} := by rfl

/-- Membership characterization for `box d a b`. -/
@[simp, grind =]
theorem mem_box_iff {d : ℕ} {a b : ℝ} {x : Fin d → ℝ} :
    x ∈ box d a b ↔ ∀ r, x r ∈ Set.Icc a b := by rfl

/-- Compactness of `box d a b`. -/
theorem isCompact_box (d : ℕ) (a b : ℝ) : IsCompact (box d a b) :=
  isCompact_pi_infinite fun _ ↦ isCompact_Icc

/-- Nonemptiness of `box d a b` when `a ≤ b`. -/
theorem box_nonempty (d : ℕ) {a b : ℝ} (hab : a ≤ b) : (box d a b).Nonempty :=
  ⟨fun _ ↦ a, fun _ ↦ ⟨le_rfl, hab⟩⟩

/-- `box d a b` is a set of unique differentiability when `a < b`. -/
theorem uniqueDiffOn_box (d : ℕ) {a b : ℝ} (hab : a < b) : UniqueDiffOn ℝ (box d a b) := by
  rw [show box d a b = Set.univ.pi fun _ ↦ Set.Icc a b by
    ext x; simp only [mem_box_iff, Set.mem_univ_pi]]
  exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc hab

/-- Tensor-product grid node `fun r ↦ Real.gridKnot a b N (α r)` in `Fin d → ℝ`. -/
def tensorGridNode {d : ℕ} (a b : ℝ) (N : ℕ) (α : Fin d → Fin (N + 1)) : Fin d → ℝ :=
  fun r ↦ Real.gridKnot a b N (α r)

/-- Definitional unfolding of `tensorGridNode`. -/
theorem tensorGridNode_def {d : ℕ} (a b : ℝ) (N : ℕ) (α : Fin d → Fin (N + 1)) :
    tensorGridNode a b N α = fun r ↦ Real.gridKnot a b N (α r) := by rfl

/-- Coordinatewise evaluation of `tensorGridNode`. -/
@[simp, grind =]
theorem tensorGridNode_apply {d : ℕ} (a b : ℝ) (N : ℕ) (α : Fin d → Fin (N + 1)) (r : Fin d) :
    tensorGridNode a b N α r = Real.gridKnot a b N (α r) := by rfl

/-- Every tensor-product grid node lies in `box d a b` when `a ≤ b` and `0 < N`. -/
theorem tensorGridNode_mem_box {d : ℕ} {a b : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 0 < N)
    (α : Fin d → Fin (N + 1)) :
    tensorGridNode a b N α ∈ box d a b := fun r ↦
  Real.gridKnot_mem_Icc hab hN (Nat.le_of_lt_succ (α r).isLt)

/-- Multilinear grid reconstruction from finite sensor values `c : (Fin d → Fin (N + 1)) → E`. -/
def tensorGridRecon {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (c : (Fin d → Fin (N + 1)) → E) (x : Fin d → ℝ) : E :=
  ∑ α : Fin d → Fin (N + 1), (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • c α

/-- Definitional unfolding of `tensorGridRecon`. -/
theorem tensorGridRecon_def {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (c : (Fin d → Fin (N + 1)) → E) (x : Fin d → ℝ) :
    tensorGridRecon a b N c x =
      ∑ α : Fin d → Fin (N + 1), (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • c α := by rfl

/-- Tensor-product piecewise multilinear grid interpolant of `f : (Fin d → ℝ) → E` on
`[a, b]^d`. -/
def tensorGridInterp {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) : E :=
  ∑ α : Fin d → Fin (N + 1),
    (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • f (fun r ↦ Real.gridKnot a b N (α r))

/-- Definitional unfolding of `tensorGridInterp`. -/
theorem tensorGridInterp_def {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    tensorGridInterp a b N f x =
      ∑ α : Fin d → Fin (N + 1),
        (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) •
          f (fun r ↦ Real.gridKnot a b N (α r)) := by rfl

/-- Function-level factorization of `tensorGridInterp` through `tensorGridRecon` applied to grid
sensor evaluations. -/
theorem tensorGridInterp_eq_tensorGridRecon {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin d → ℝ) → E) :
    tensorGridInterp a b N f =
      tensorGridRecon a b N (fun α ↦ f (tensorGridNode a b N α)) := by
  funext x
  rw [tensorGridInterp_def, tensorGridRecon_def]; simp only [tensorGridNode_def]

/-- `tensorGridInterp` factors through `tensorGridRecon` applied to grid sensor evaluations. -/
theorem tensorGridInterp_eq_recon {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    tensorGridInterp a b N f x =
      tensorGridRecon a b N (fun α ↦ f (tensorGridNode a b N α)) x := by
  rw [tensorGridInterp_def, tensorGridRecon_def]; simp only [tensorGridNode_def]

/-- Three-dimensional trilinear reconstruction from finite grid-node sensor values
`c : (Fin 3 → Fin (N + 1)) → E`. -/
def trilinearGridRecon {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (c : (Fin 3 → Fin (N + 1)) → E) (x : Fin 3 → ℝ) : E :=
  tensorGridRecon a b N c x

/-- Definitional unfolding of `trilinearGridRecon`. -/
theorem trilinearGridRecon_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (c : (Fin 3 → Fin (N + 1)) → E) (x : Fin 3 → ℝ) :
    trilinearGridRecon a b N c x = tensorGridRecon a b N c x := by rfl

/-- Three-dimensional trilinear grid interpolation (`d = 3`). -/
def trilinearGridInterp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  tensorGridInterp a b N f x

/-- Definitional unfolding of `trilinearGridInterp`. -/
theorem trilinearGridInterp_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    trilinearGridInterp a b N f x = tensorGridInterp a b N f x := by rfl

/-- Function-level factorization of `trilinearGridInterp` through `trilinearGridRecon` applied to
grid sensor evaluations. -/
theorem trilinearGridInterp_eq_trilinearGridRecon {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin 3 → ℝ) → E) :
    trilinearGridInterp a b N f =
      trilinearGridRecon a b N (fun α ↦ f (tensorGridNode a b N α)) := by
  funext x; rw [trilinearGridInterp_def, trilinearGridRecon_def, tensorGridInterp_eq_recon]

/-- `trilinearGridInterp` factors through `trilinearGridRecon` applied to grid sensor
evaluations. -/
theorem trilinearGridInterp_eq_recon {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    trilinearGridInterp a b N f x =
      trilinearGridRecon a b N (fun α ↦ f (tensorGridNode a b N α)) x := by
  rw [trilinearGridInterp_def, trilinearGridRecon_def, tensorGridInterp_eq_recon]

/-- Additivity of `tensorGridInterp` in the target function `f`. -/
theorem tensorGridInterp_add {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f g : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    tensorGridInterp a b N (f + g) x =
      tensorGridInterp a b N f x + tensorGridInterp a b N g x := by
  simp only [tensorGridInterp_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `tensorGridInterp` in `f`. -/
theorem tensorGridInterp_smul {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (c : ℝ) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    tensorGridInterp a b N (c • f) x = c • tensorGridInterp a b N f x := by
  simp only [tensorGridInterp_def, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- Vanishing of `tensorGridInterp` on the zero function. -/
@[simp, grind =]
theorem tensorGridInterp_zero {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (x : Fin d → ℝ) :
    tensorGridInterp a b N (0 : (Fin d → ℝ) → E) x = 0 := by
  simp only [tensorGridInterp_def, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

/-- Subtraction linearity of `tensorGridInterp` in `f`. -/
theorem tensorGridInterp_sub {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f g : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    tensorGridInterp a b N (f - g) x =
      tensorGridInterp a b N f x - tensorGridInterp a b N g x := by
  simp only [tensorGridInterp_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- Exact nodal interpolation at every tensor-product grid knot `fun r ↦ Real.gridKnot a b N (α r)`.
-/
theorem tensorGridInterp_apply_gridKnot {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (f : (Fin d → ℝ) → E)
    (α : Fin d → Fin (N + 1)) :
    tensorGridInterp a b N f (fun r ↦ Real.gridKnot a b N (α r)) =
      f (fun r ↦ Real.gridKnot a b N (α r)) := by
  rw [tensorGridInterp_def, Finset.sum_eq_single α]
  · have h1 : ∏ r : Fin d, hatBasis1D a b N (α r) (Real.gridKnot a b N (α r)) = 1 :=
      Finset.prod_eq_one fun r _ ↦ hatBasis1D_self a b N (α r)
    rw [h1, one_smul]
  · intro β _ hβα
    have hex : ∃ r : Fin d, β r ≠ α r := by
      by_contra h
      push Not at h
      exact hβα (funext h)
    obtain ⟨r₀, hr₀⟩ := hex
    have hz : hatBasis1D a b N (β r₀) (Real.gridKnot a b N (α r₀)) = 0 := by
      rw [hatBasis1D_gridKnot hab hN (β r₀) (α r₀), ite_eq_right_iff.mpr fun h ↦ absurd h hr₀]
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hz, zero_smul]
  · intro hmem
    exact absurd (Finset.mem_univ α) hmem

/-- Exact nodal interpolation of `tensorGridInterp` at `tensorGridNode a b N α`. -/
theorem tensorGridInterp_tensorGridNode {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (f : (Fin d → ℝ) → E)
    (α : Fin d → Fin (N + 1)) :
    tensorGridInterp a b N f (tensorGridNode a b N α) = f (tensorGridNode a b N α) := by
  rw [tensorGridNode_def]; exact tensorGridInterp_apply_gridKnot hab hN f α

/-- Exact nodal interpolation of `trilinearGridInterp` at `tensorGridNode a b N α`. -/
theorem trilinearGridInterp_tensorGridNode {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (f : (Fin 3 → ℝ) → E)
    (α : Fin 3 → Fin (N + 1)) :
    trilinearGridInterp a b N f (tensorGridNode a b N α) = f (tensorGridNode a b N α) := by
  rw [trilinearGridInterp_def]; exact tensorGridInterp_tensorGridNode hab hN f α

/-- Continuity of `tensorGridRecon a b N c` in `x`. -/
@[fun_prop]
theorem continuous_tensorGridRecon {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (a b : ℝ) (N : ℕ) (c : (Fin d → Fin (N + 1)) → E) :
    Continuous (tensorGridRecon a b N c) := by
  rw [show tensorGridRecon a b N c = fun x ↦
      ∑ α : Fin d → Fin (N + 1), (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • c α from
    funext (tensorGridRecon_def a b N c)]
  fun_prop

/-- Continuity of `trilinearGridRecon a b N c` in `x`. -/
@[fun_prop]
theorem continuous_trilinearGridRecon {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (a b : ℝ) (N : ℕ) (c : (Fin 3 → Fin (N + 1)) → E) :
    Continuous (trilinearGridRecon a b N c) := by
  rw [show trilinearGridRecon a b N c = tensorGridRecon a b N c from
    funext (trilinearGridRecon_def a b N c)]; exact continuous_tensorGridRecon a b N c

/-- Continuity of `tensorGridInterp a b N f` in `x`. -/
@[fun_prop]
theorem continuous_tensorGridInterp {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin d → ℝ) → E) :
    Continuous (tensorGridInterp a b N f) := by
  rw [tensorGridInterp_eq_tensorGridRecon]
  exact continuous_tensorGridRecon a b N (fun α ↦ f (tensorGridNode a b N α))

/-- Continuity of `trilinearGridInterp a b N f` in `x`. -/
@[fun_prop]
theorem continuous_trilinearGridInterp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin 3 → ℝ) → E) :
    Continuous (trilinearGridInterp a b N f) := by
  rw [show trilinearGridInterp a b N f = tensorGridInterp a b N f from
    funext (trilinearGridInterp_def a b N f)]; exact continuous_tensorGridInterp a b N f

/-- Tensor-product partition-of-unity identity on `box d a b`. -/
theorem sum_prod_hatBasis1D_eq_one {d : ℕ} {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ∑ α : Fin d → Fin (N + 1), ∏ r : Fin d, hatBasis1D a b N (α r) (x r) = 1 := by
  rw [← Fintype.prod_sum (fun r (j : Fin (N + 1)) ↦ hatBasis1D a b N j (x r))]
  exact Finset.prod_eq_one fun r _ ↦ sum_hatBasis1D_eq_one hab hN (hx r)

/-- Exact reproduction of constant functions on `box d a b`. -/
theorem tensorGridInterp_const {d : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) (v : E) {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    tensorGridInterp a b N (fun _ ↦ v) x = v := by
  rw [tensorGridInterp_def, ← Finset.sum_smul, sum_prod_hatBasis1D_eq_one hab hN hx, one_smul]

/-- Uniform stability bound for `tensorGridRecon` in terms of a sensor-value bound `M`. -/
theorem norm_tensorGridRecon_le {d : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) {c : (Fin d → Fin (N + 1)) → E} {M : ℝ}
    (hM : ∀ α, ‖c α‖ ≤ M) {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ‖tensorGridRecon a b N c x‖ ≤ M := by
  rw [tensorGridRecon_def]
  calc ‖∑ α : Fin d → Fin (N + 1), (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • c α‖
      ≤ ∑ α : Fin d → Fin (N + 1),
          ‖(∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • c α‖ := norm_sum_le _ _
    _ = ∑ α : Fin d → Fin (N + 1),
          (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) * ‖c α‖ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hnn : 0 ≤ ∏ r : Fin d, hatBasis1D a b N (α r) (x r) :=
          Finset.prod_nonneg fun r _ ↦ hatBasis1D_nonneg a b N (α r) (x r)
        rw [norm_smul, Real.norm_of_nonneg hnn]
    _ ≤ ∑ α : Fin d → Fin (N + 1), (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) * M := by
        refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hM α) ?_
        exact Finset.prod_nonneg fun r _ ↦ hatBasis1D_nonneg a b N (α r) (x r)
    _ = (∑ α : Fin d → Fin (N + 1), ∏ r : Fin d, hatBasis1D a b N (α r) (x r)) * M :=
        (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_prod_hatBasis1D_eq_one hab hN hx, one_mul]

/-- Uniform bound for `tensorGridInterp` on `box d a b` given a nodal bound `M`. -/
theorem norm_tensorGridInterp_le {d : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) {f : (Fin d → ℝ) → E} {M : ℝ}
    (hM : ∀ α : Fin d → Fin (N + 1), ‖f (tensorGridNode a b N α)‖ ≤ M)
    {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ‖tensorGridInterp a b N f x‖ ≤ M := by
  rw [tensorGridInterp_eq_recon]; exact norm_tensorGridRecon_le hab hN hM hx

/-- Sup-norm stability bound `‖tensorGridInterp a b N f x‖ ≤ ⨆ α, ‖f (tensorGridNode a b N α)‖`
on `box d a b`. -/
theorem norm_tensorGridInterp_le_sup {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (f : (Fin d → ℝ) → E) {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ‖tensorGridInterp a b N f x‖ ≤ ⨆ α : Fin d → Fin (N + 1), ‖f (tensorGridNode a b N α)‖ :=
  norm_tensorGridInterp_le hab hN
    (fun α ↦ le_ciSup (f := fun β : Fin d → Fin (N + 1) ↦ ‖f (tensorGridNode a b N β)‖)
      (Set.Finite.bddAbove (Set.finite_range _)) α) hx

/-- Lipschitz stability in nodal sensor values on `box d a b`: if
`∀ α, ‖f (tensorGridNode a b N α) - g (tensorGridNode a b N α)‖ ≤ η`, then
`‖tensorGridInterp a b N f x - tensorGridInterp a b N g x‖ ≤ η` for all `x ∈ box d a b`. -/
theorem norm_tensorGridInterp_sub_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {f g : (Fin d → ℝ) → E} {η : ℝ}
    (hη : ∀ α : Fin d → Fin (N + 1),
      ‖f (tensorGridNode a b N α) - g (tensorGridNode a b N α)‖ ≤ η)
    {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ‖tensorGridInterp a b N f x - tensorGridInterp a b N g x‖ ≤ η := by
  rw [← tensorGridInterp_sub]
  exact norm_tensorGridInterp_le hab hN (fun α ↦ by simpa [Pi.sub_apply] using hη α) hx

/-- Lipschitz stability in nodal sensor values for `trilinearGridInterp` on `box 3 a b`. -/
theorem norm_trilinearGridInterp_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {f g : (Fin 3 → ℝ) → E} {η : ℝ}
    (hη : ∀ α : Fin 3 → Fin (N + 1),
      ‖f (tensorGridNode a b N α) - g (tensorGridNode a b N α)‖ ≤ η)
    {x : Fin 3 → ℝ} (hx : x ∈ box 3 a b) :
    ‖trilinearGridInterp a b N f x - trilinearGridInterp a b N g x‖ ≤ η := by
  rw [trilinearGridInterp_def, trilinearGridInterp_def]
  exact norm_tensorGridInterp_sub_le hab hN hη hx

/-- Grid sensor evaluation linear map `f ↦ (fun α ↦ f (tensorGridNode a b N α))`. -/
def gridEvalLM (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) : ((Fin d → ℝ) → E) →ₗ[ℝ] ((Fin d → Fin (N + 1)) → E) where
  toFun f α := f (tensorGridNode a b N α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `gridEvalLM`. -/
@[simp, grind =]
theorem gridEvalLM_apply (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin d → ℝ) → E) (α : Fin d → Fin (N + 1)) :
    gridEvalLM d E a b N f α = f (tensorGridNode a b N α) := by rfl

/-- Tensor-product multilinear reconstruction as a linear map on finite sensor arrays. -/
def tensorGridReconLM (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) : ((Fin d → Fin (N + 1)) → E) →ₗ[ℝ] ((Fin d → ℝ) → E) where
  toFun c := tensorGridRecon a b N c
  map_add' c₁ c₂ := funext fun x ↦ by
    simp only [tensorGridRecon_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r c := funext fun x ↦ by
    simp only [tensorGridRecon_def, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
      smul_comm r]

/-- Evaluation of `tensorGridReconLM`. -/
@[simp, grind =]
theorem tensorGridReconLM_apply (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (c : (Fin d → Fin (N + 1)) → E) (x : Fin d → ℝ) :
    tensorGridReconLM d E a b N c x = tensorGridRecon a b N c x := by rfl

/-- Tensor-product multilinear grid interpolation as a linear operator on `(Fin d → ℝ) → E`. -/
def tensorGridInterpLM (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) : ((Fin d → ℝ) → E) →ₗ[ℝ] ((Fin d → ℝ) → E) where
  toFun f := tensorGridInterp a b N f
  map_add' f g := funext fun x ↦ tensorGridInterp_add a b N f g x
  map_smul' c f := funext fun x ↦ tensorGridInterp_smul a b N c f x

/-- Evaluation of `tensorGridInterpLM`. -/
@[simp, grind =]
theorem tensorGridInterpLM_apply (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    tensorGridInterpLM d E a b N f x = tensorGridInterp a b N f x := by rfl

/-- Factorization of `tensorGridInterpLM` through the finite sensor evaluation `gridEvalLM`. -/
theorem tensorGridInterpLM_eq_comp (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (N : ℕ) :
    tensorGridInterpLM d E a b N = (tensorGridReconLM d E a b N).comp (gridEvalLM d E a b N) := by
  ext f x
  rfl

/-- Continuous linear evaluation of tensor-grid reconstruction at a fixed point `x : Fin d → ℝ`,
with operator norm `≤ 1` whenever `a < b`, `0 < N`, and `x ∈ box d a b`. -/
def tensorGridReconCLM (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N : ℕ) (x : Fin d → ℝ) : ((Fin d → Fin (N + 1)) → E) →L[ℝ] E :=
  let L : ((Fin d → Fin (N + 1)) → E) →ₗ[ℝ] E :=
    { toFun := fun c ↦ tensorGridRecon a b N c x
      map_add' := fun c₁ c₂ ↦ by
        simp only [tensorGridRecon_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [tensorGridRecon_def, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
          smul_comm r] }
  L.mkContinuous (∑ α : Fin d → Fin (N + 1), |∏ r : Fin d, hatBasis1D a b N (α r) (x r)|)
    fun c ↦ by
      change ‖tensorGridRecon a b N c x‖ ≤ _
      rw [tensorGridRecon_def]
      calc ‖∑ α : Fin d → Fin (N + 1), (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • c α‖
          ≤ ∑ α : Fin d → Fin (N + 1),
              ‖(∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • c α‖ := norm_sum_le _ _
        _ = ∑ α : Fin d → Fin (N + 1),
              |∏ r : Fin d, hatBasis1D a b N (α r) (x r)| * ‖c α‖ := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ α : Fin d → Fin (N + 1),
              |∏ r : Fin d, hatBasis1D a b N (α r) (x r)| * ‖c‖ :=
            Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (norm_le_pi_norm c α) (abs_nonneg _)
        _ = (∑ α : Fin d → Fin (N + 1), |∏ r : Fin d, hatBasis1D a b N (α r) (x r)|) * ‖c‖ :=
            (Finset.sum_mul _ _ _).symm

/-- Evaluation of `tensorGridReconCLM`. -/
@[simp, grind =]
theorem tensorGridReconCLM_apply (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N : ℕ) (x : Fin d → ℝ) (c : (Fin d → Fin (N + 1)) → E) :
    tensorGridReconCLM d E a b N x c = tensorGridRecon a b N c x := by rfl

/-- Operator norm bound `‖tensorGridReconCLM d E a b N x‖ ≤ 1` on `box d a b`. -/
theorem norm_tensorGridReconCLM_le_one {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ‖tensorGridReconCLM d E a b N x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  rw [tensorGridReconCLM_apply, one_mul]
  exact norm_tensorGridRecon_le hab hN (fun α ↦ norm_le_pi_norm c α) hx

end TensorGridInterp

/-! ### 3. Second-Derivative `O(h^2)` / `O(N^{-2})` Uniform Error Bounds -/

section SecondDerivativeError

/-- Scalar 1D Rolle's-theorem error bound for linear interpolation on `[u, v]`:
`|φ t - ((v - t)/(v - u) * φ u + (t - u)/(v - u) * φ v)| ≤ M₂ * (v - u)^2 / 8`. -/
theorem abs_sub_linearInterp_le_of_second_deriv {u v M₂ : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (huv : u < v) (hφ_cont : ContinuousOn φ (Set.Icc u v))
    (hφ_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt φ (φ' s) s)
    (hφ'_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt φ' (φ'' s) s)
    (hM₂ : ∀ s ∈ Set.Ioo u v, |φ'' s| ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc u v) :
    |φ t - ((v - t) / (v - u) * φ u + (t - u) / (v - u) * φ v)| ≤ M₂ * (v - u) ^ 2 / 8 := by
  have huv_ne : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg _).trans (hM₂ ((u + v) / 2) ⟨by linarith, by linarith⟩)
  by_cases htu : t = u
  · rw [htu]
    have hL : (v - u) / (v - u) * φ u + (u - u) / (v - u) * φ v = φ u := by
      rw [div_self huv_ne, sub_self, zero_div]; ring
    rw [hL, sub_self, abs_zero]
    positivity
  · by_cases htv : t = v
    · rw [htv]
      have hL : (v - v) / (v - u) * φ u + (v - u) / (v - u) * φ v = φ v := by
        rw [sub_self, zero_div, div_self huv_ne]; ring
      rw [hL, sub_self, abs_zero]
      positivity
    · have hut : u < t := lt_of_le_of_ne ht.1 (Ne.symm htu)
      have htv' : t < v := lt_of_le_of_ne ht.2 htv
      let L : ℝ → ℝ := fun s ↦ (v - s) / (v - u) * φ u + (s - u) / (v - u) * φ v
      let L' : ℝ := (φ v - φ u) / (v - u)
      let w : ℝ → ℝ := fun s ↦ (s - u) * (v - s)
      have hwt_pos : 0 < w t := mul_pos (sub_pos.mpr hut) (sub_pos.mpr htv')
      let C : ℝ := (φ t - L t) / w t
      let ψ : ℝ → ℝ := fun s ↦ φ s - L s - C * w s
      let ψ' : ℝ → ℝ := fun s ↦ φ' s - L' - C * (u + v - 2 * s)
      let ψ'' : ℝ → ℝ := fun s ↦ φ'' s + 2 * C
      have hL_deriv : ∀ s : ℝ, HasDerivAt L L' s := fun s ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (v - s) / (v - u) * φ u)
            ((0 - 1) / (v - u) * φ u) s :=
          (((hasDerivAt_const s v).fun_sub (hasDerivAt_id' s)).div_const (v - u)).mul_const (φ u)
        have h2 : HasDerivAt (fun s : ℝ ↦ (s - u) / (v - u) * φ v)
            ((1 - 0) / (v - u) * φ v) s :=
          (((hasDerivAt_id' s).fun_sub (hasDerivAt_const s u)).div_const (v - u)).mul_const (φ v)
        convert h1.fun_add h2 using 1
        dsimp [L']; ring
      have hw_deriv : ∀ s : ℝ, HasDerivAt w (u + v - 2 * s) s := fun s ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - u) (1 - 0) s :=
          (hasDerivAt_id' s).fun_sub (hasDerivAt_const s u)
        have h2 : HasDerivAt (fun s : ℝ ↦ v - s) (0 - 1) s :=
          (hasDerivAt_const s v).fun_sub (hasDerivAt_id' s)
        convert h1.fun_mul h2 using 1
        ring
      have hψ_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt ψ (ψ' s) s := fun s hs ↦
        ((hφ_deriv s hs).fun_sub (hL_deriv s)).fun_sub ((hw_deriv s).const_mul C)
      have hψ'_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt ψ' (ψ'' s) s := fun s hs ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ C * (u + v - 2 * s)) (C * (-2)) s := by
          have hsub : HasDerivAt (fun s : ℝ ↦ u + v - 2 * s) (0 - 2 * 1) s :=
            (hasDerivAt_const s (u + v)).fun_sub ((hasDerivAt_id' s).const_mul 2)
          convert hsub.const_mul C using 1
          ring
        convert ((hφ'_deriv s hs).fun_sub (hasDerivAt_const s L')).fun_sub hlin using 1
        dsimp [ψ'']; ring
      have hψ_cont : ContinuousOn ψ (Set.Icc u v) := by
        have hLc : Continuous L := by dsimp [L]; fun_prop
        have hwc : Continuous w := by dsimp [w]; fun_prop
        exact (hφ_cont.sub hLc.continuousOn).sub (continuous_const.mul hwc).continuousOn
      have hψ_u : ψ u = 0 := by
        dsimp [ψ, L, w]; rw [div_self huv_ne, sub_self, zero_div]; ring
      have hψ_v : ψ v = 0 := by
        dsimp [ψ, L, w]; rw [sub_self, zero_div, div_self huv_ne]; ring
      have hψ_t : ψ t = 0 := by
        dsimp [ψ, C]; rw [div_mul_cancel₀ _ hwt_pos.ne', sub_self]
      obtain ⟨c₁, hc₁, hψ'c₁⟩ := exists_hasDerivAt_eq_zero hut
        (hψ_cont.mono (Set.Icc_subset_Icc_right htv'.le)) (hψ_u.trans hψ_t.symm)
        (fun s hs ↦ hψ_deriv s ⟨hs.1, hs.2.trans htv'⟩)
      obtain ⟨c₂, hc₂, hψ'c₂⟩ := exists_hasDerivAt_eq_zero htv'
        (hψ_cont.mono (Set.Icc_subset_Icc_left hut.le)) (hψ_t.trans hψ_v.symm)
        (fun s hs ↦ hψ_deriv s ⟨hut.trans hs.1, hs.2⟩)
      have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
      have hsub_oo : Set.Icc c₁ c₂ ⊆ Set.Ioo u v := fun s hs ↦
        ⟨hc₁.1.trans_le hs.1, hs.2.trans_lt hc₂.2⟩
      have hψ'_cont : ContinuousOn ψ' (Set.Icc c₁ c₂) := fun s hs ↦
        (hψ'_deriv s (hsub_oo hs)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hψ''ξ⟩ := exists_hasDerivAt_eq_zero hc₁₂ hψ'_cont (hψ'c₁.trans hψ'c₂.symm)
        (fun s hs ↦ hψ'_deriv s (hsub_oo ⟨hs.1.le, hs.2.le⟩))
      have hξ_oo : ξ ∈ Set.Ioo u v := hsub_oo ⟨hξ.1.le, hξ.2.le⟩
      have hC_eq : C = -φ'' ξ / 2 := by dsimp [ψ''] at hψ''ξ; linarith
      have hC_abs : |C| ≤ M₂ / 2 := by
        rw [hC_eq, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
        exact div_le_div_of_nonneg_right (hM₂ ξ hξ_oo) zero_le_two
      have hw_le : w t ≤ (v - u) ^ 2 / 4 := by
        dsimp [w]; nlinarith [sq_nonneg (2 * t - u - v)]
      have hdiff_eq : φ t - L t = C * w t := by
        dsimp [C]; exact (div_mul_cancel₀ _ hwt_pos.ne').symm
      rw [show (v - t) / (v - u) * φ u + (t - u) / (v - u) * φ v = L t from rfl,
        hdiff_eq, abs_mul, abs_of_pos hwt_pos]
      calc |C| * w t ≤ (M₂ / 2) * ((v - u) ^ 2 / 4) :=
            mul_le_mul hC_abs hw_le hwt_pos.le (div_nonneg hM₂_nn zero_le_two)
        _ = M₂ * (v - u) ^ 2 / 8 := by ring

/-- Normed-space 1D Rolle's-theorem error bound for linear interpolation on `[u, v]`, lifted
from the scalar case via Hahn–Banach (`exists_dual_vector''`). -/
theorem norm_sub_linearInterp_le_of_second_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v M₂ : ℝ} {φ φ' φ'' : ℝ → E}
    (huv : u < v) (hφ_cont : ContinuousOn φ (Set.Icc u v))
    (hφ_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt φ (φ' s) s)
    (hφ'_deriv : ∀ s ∈ Set.Ioo u v, HasDerivAt φ' (φ'' s) s)
    (hM₂ : ∀ s ∈ Set.Ioo u v, ‖φ'' s‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc u v) :
    ‖φ t - (((v - t) / (v - u)) • φ u + ((t - u) / (v - u)) • φ v)‖ ≤ M₂ * (v - u) ^ 2 / 8 := by
  set err : E := φ t - (((v - t) / (v - u)) • φ u + ((t - u) / (v - u)) • φ v)
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' ℝ err
  have hℓ_real : ℓ err = ‖err‖ := by simpa using hℓ_eq
  have h1 : ContinuousOn (fun s ↦ ℓ (φ s)) (Set.Icc u v) := ℓ.continuous.comp_continuousOn hφ_cont
  have h2 : ∀ s ∈ Set.Ioo u v, HasDerivAt (fun s ↦ ℓ (φ s)) (ℓ (φ' s)) s := fun s hs ↦
    ℓ.hasFDerivAt.comp_hasDerivAt s (hφ_deriv s hs)
  have h3 : ∀ s ∈ Set.Ioo u v, HasDerivAt (fun s ↦ ℓ (φ' s)) (ℓ (φ'' s)) s := fun s hs ↦
    ℓ.hasFDerivAt.comp_hasDerivAt s (hφ'_deriv s hs)
  have h4 : ∀ s ∈ Set.Ioo u v, |ℓ (φ'' s)| ≤ M₂ := fun s hs ↦
    calc |ℓ (φ'' s)| = ‖ℓ (φ'' s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖φ'' s‖ := ℓ.le_opNorm _
      _ ≤ 1 * M₂ := mul_le_mul hℓ_norm (hM₂ s hs) (norm_nonneg _) zero_le_one
      _ = M₂ := one_mul M₂
  have hscalar := abs_sub_linearInterp_le_of_second_deriv huv h1 h2 h3 h4 ht
  have hlin : ℓ err =
      ℓ (φ t) - ((v - t) / (v - u) * ℓ (φ u) + (t - u) / (v - u) * ℓ (φ v)) := by
    dsimp [err]
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc ‖err‖ = ℓ err := hℓ_real.symm
    _ ≤ |ℓ err| := le_abs_self _
    _ ≤ M₂ * (v - u) ^ 2 / 8 := by rwa [hlin]

private lemma norm_sub_hatBasis1D_interp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M₂ : ℝ} {N : ℕ} {φ φ' φ'' : ℝ → E} (hab : a < b) (hN : 0 < N)
    (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hφ_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt φ (φ' s) s)
    (hφ'_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt φ' (φ'' s) s)
    (hM₂ : ∀ s ∈ Set.Ioo a b, ‖φ'' s‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖φ t - ∑ j : Fin (N + 1), hatBasis1D a b N j t • φ (Real.gridKnot a b N j)‖ ≤
      M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := by
  obtain ⟨k, hk, hkt⟩ := exists_cell_of_mem_Icc hab hN ht
  have hcell := sum_hatBasis1D_smul_eq_linearInterp_on_cell hab hN hk hkt
    (fun j : Fin (N + 1) ↦ φ (Real.gridKnot a b N j))
  simp only at hcell
  rw [hcell]
  have hk_lt : Real.gridKnot a b N k < Real.gridKnot a b N (k + 1) :=
    Real.strictMono_gridKnot hab hN (Nat.lt_succ_self k)
  have hsub_icc : Set.Icc (Real.gridKnot a b N k) (Real.gridKnot a b N (k + 1)) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (Real.gridKnot_mem_Icc hab.le hN hk.le).1
      (Real.gridKnot_mem_Icc hab.le hN hk).2
  have hsub_ioo : Set.Ioo (Real.gridKnot a b N k) (Real.gridKnot a b N (k + 1)) ⊆ Set.Ioo a b :=
    fun s hs ↦ ⟨(Real.gridKnot_mem_Icc hab.le hN hk.le).1.trans_lt hs.1,
      hs.2.trans_le (Real.gridKnot_mem_Icc hab.le hN hk).2⟩
  have hbd := norm_sub_linearInterp_le_of_second_deriv hk_lt (hφ_cont.mono hsub_icc)
    (fun s hs ↦ hφ_deriv s (hsub_ioo hs)) (fun s hs ↦ hφ'_deriv s (hsub_ioo hs))
    (fun s hs ↦ hM₂ s (hsub_ioo hs)) hkt
  rw [Real.gridKnot_succ_sub] at hbd ⊢
  exact hbd

private def hybridPoint {d : ℕ} (a b : ℝ) (N : ℕ) (x : Fin d → ℝ)
    (α : Fin d → Fin (N + 1)) (m : ℕ) (r : Fin d) : ℝ :=
  if (r : ℕ) < m then Real.gridKnot a b N (α r) else x r

private lemma hybridPoint_mem_box {d : ℕ} {a b : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 0 < N)
    {x : Fin d → ℝ} (hx : x ∈ box d a b) (α : Fin d → Fin (N + 1)) (m : ℕ) :
    hybridPoint a b N x α m ∈ box d a b := fun r ↦ by
  dsimp [hybridPoint]
  split_ifs
  · exact Real.gridKnot_mem_Icc hab hN (Nat.le_of_lt_succ (α r).isLt)
  · exact hx r

private lemma hasDerivAt_coordLine_second {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f : (Fin d → ℝ) → E} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (box d a b)) (z : Fin d → ℝ) {r : Fin d}
    (hz : ∀ q : Fin d, q ≠ r → z q ∈ Set.Icc a b) :
    ContinuousOn (fun s ↦ f (Function.update z r s)) (Set.Icc a b) ∧
    (∀ s ∈ Set.Ioo a b, HasDerivAt (fun s ↦ f (Function.update z r s))
      (fderivWithin ℝ f (box d a b) (Function.update z r s) (Pi.single r 1)) s) ∧
    (∀ s ∈ Set.Ioo a b, HasDerivAt
      (fun s ↦ fderivWithin ℝ f (box d a b) (Function.update z r s) (Pi.single r 1))
      (iteratedFDerivWithin ℝ 2 f (box d a b) (Function.update z r s) (fun _ ↦ Pi.single r 1))
      s) := by
  let γ : ℝ → (Fin d → ℝ) := Function.update z r
  have hmaps : Set.MapsTo γ (Set.Icc a b) (box d a b) := fun s hs q ↦ by
    dsimp [γ]
    by_cases hqr : q = r
    · subst hqr; simpa using hs
    · simpa [Function.update_of_ne hqr] using hz q hqr
  have hγ_eq : γ = fun s ↦ Function.update z r 0 + s • (Pi.single r (1 : ℝ) : Fin d → ℝ) := by
    ext s q
    by_cases hqr : q = r
    · subst hqr; simp [γ]
    · simp [γ, Function.update_of_ne hqr, Pi.single_eq_of_ne hqr]
  have hγ_cont : Continuous γ := by rw [hγ_eq]; fun_prop
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (Pi.single r (1 : ℝ)) s := fun s ↦ by
    rw [hγ_eq]
    have hs1 : HasDerivAt (fun s : ℝ ↦ s • (Pi.single r (1 : ℝ) : Fin d → ℝ))
        (Pi.single r (1 : ℝ)) s := by
      simpa using (hasDerivAt_id' s).smul_const (Pi.single r (1 : ℝ) : Fin d → ℝ)
    convert (hasDerivAt_const s (Function.update z r 0)).fun_add hs1 using 1
    simp
  have hu : UniqueDiffOn ℝ (box d a b) := uniqueDiffOn_box d hab
  have hdiff1 : DifferentiableOn ℝ f (box d a b) := hf.differentiableOn (by decide)
  have hdiff2 : DifferentiableOn ℝ (fderivWithin ℝ f (box d a b)) (box d a b) :=
    (hf.fderivWithin hu (m := (1 : ℕ)) (by decide)).differentiableOn (by decide)
  refine ⟨hf.continuousOn.comp hγ_cont.continuousOn hmaps, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hmem : γ s ∈ box d a b := hmaps ⟨hs.1.le, hs.2.le⟩
    have hf_at : HasFDerivWithinAt f (fderivWithin ℝ f (box d a b) (γ s)) (box d a b) (γ s) :=
      (hdiff1 (γ s) hmem).hasFDerivWithinAt
    have hwd := hf_at.comp_hasDerivWithinAt s (hγ_deriv s).hasDerivWithinAt hmaps
    exact hwd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  · have hmem : γ s ∈ box d a b := hmaps ⟨hs.1.le, hs.2.le⟩
    have hf'_at : HasFDerivWithinAt (fderivWithin ℝ f (box d a b))
        (fderivWithin ℝ (fderivWithin ℝ f (box d a b)) (box d a b) (γ s)) (box d a b) (γ s) :=
      (hdiff2 (γ s) hmem).hasFDerivWithinAt
    let ev : ((Fin d → ℝ) →L[ℝ] E) →L[ℝ] E :=
      ContinuousLinearMap.apply ℝ E (Pi.single r (1 : ℝ))
    have hev : HasFDerivWithinAt (fun y ↦ fderivWithin ℝ f (box d a b) y (Pi.single r 1))
        (ev.comp (fderivWithin ℝ (fderivWithin ℝ f (box d a b)) (box d a b) (γ s)))
        (box d a b) (γ s) :=
      ev.hasFDerivAt.comp_hasFDerivWithinAt (γ s) hf'_at
    have hwd := hev.comp_hasDerivWithinAt s (hγ_deriv s).hasDerivWithinAt hmaps
    have hderiv_eq : (ev.comp (fderivWithin ℝ (fderivWithin ℝ f (box d a b)) (box d a b) (γ s)))
        (Pi.single r (1 : ℝ)) =
          iteratedFDerivWithin ℝ 2 f (box d a b) (γ s) (fun _ ↦ Pi.single r 1) := by
      dsimp [ev]
      rw [iteratedFDerivWithin_two_apply f hu hmem]
    rw [hderiv_eq] at hwd
    exact hwd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)

private lemma telescope_fin_sub {E : Type*} [AddCommGroup E] (T : ℕ → E) :
    ∀ d : ℕ, T 0 - T d = ∑ m : Fin d, (T m.val - T (m.val + 1))
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← telescope_fin_sub T k]
    abel

/-- **`O(h^2)` / `O(N^{-2})` error bound for `tensorGridInterp` under `ContDiffOn ℝ 2` on
`box d a b`**. -/
theorem norm_sub_tensorGridInterp_le_of_contDiffOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b M₂ : ℝ} {N : ℕ} {f : (Fin d → ℝ) → E}
    (hab : a < b) (hN : 0 < N) (hf : ContDiffOn ℝ 2 f (box d a b))
    (hM₂ : ∀ x ∈ box d a b, ∀ r : Fin d,
      ‖iteratedFDerivWithin ℝ 2 f (box d a b) x (fun _ ↦ Pi.single r 1)‖ ≤ M₂)
    {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ‖f x - tensorGridInterp a b N f x‖ ≤ (d : ℝ) * M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := by
  classical
  let T : ℕ → E := fun m ↦ ∑ α : Fin d → Fin (N + 1),
    (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • f (hybridPoint a b N x α m)
  have hT0 : T 0 = f x := by
    have hpt : ∀ α : Fin d → Fin (N + 1), hybridPoint a b N x α 0 = x := fun α ↦ by
      ext r; simp [hybridPoint]
    calc T 0 = ∑ α : Fin d → Fin (N + 1),
          (∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • f x :=
          Finset.sum_congr rfl fun α _ ↦ by rw [hpt α]
      _ = (∑ α : Fin d → Fin (N + 1), ∏ r : Fin d, hatBasis1D a b N (α r) (x r)) • f x :=
          Finset.sum_smul.symm
      _ = f x := by rw [sum_prod_hatBasis1D_eq_one hab hN hx, one_smul]
  have hTd : T d = tensorGridInterp a b N f x := by
    rw [tensorGridInterp_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hpt : hybridPoint a b N x α d = fun r ↦ Real.gridKnot a b N (α r) := by
      ext r; simp [hybridPoint, r.isLt]
    rw [hpt]
  have htele : T 0 - T d = ∑ m : Fin d, (T m.val - T (m.val + 1)) := telescope_fin_sub T d
  have hstep : ∀ m : Fin d,
      ‖T m.val - T (m.val + 1)‖ ≤ M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := fun m ↦ by
    let r₀ : Fin d := m
    let e : (Fin d → Fin (N + 1)) ≃ Fin (N + 1) × ({r : Fin d // r ≠ r₀} → Fin (N + 1)) :=
      Equiv.piSplitAt r₀ (fun _ ↦ Fin (N + 1))
    let w : ({r : Fin d // r ≠ r₀} → Fin (N + 1)) → ℝ := fun α' ↦
      ∏ r : {r : Fin d // r ≠ r₀}, hatBasis1D a b N (α' r) (x r.val)
    let zOf : ({r : Fin d // r ≠ r₀} → Fin (N + 1)) → Fin d → ℝ := fun α' ↦
      hybridPoint a b N x (e.symm (0, α')) m.val
    have hsplit_prod : ∀ j α',
        (∏ r : Fin d, hatBasis1D a b N (e.symm (j, α') r) (x r)) =
          hatBasis1D a b N j (x r₀) * w α' := fun j α' ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      congr 1
      · simp [e]
      · refine Finset.prod_bij (fun r hr ↦ ⟨r, (Finset.mem_erase.mp hr).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun r _ ↦ ⟨r.val, Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩, rfl⟩)
          (fun r hr ↦ by
            have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
            simp [e, Equiv.piSplitAt_symm_apply, hne])
    have hz_m : ∀ j α', hybridPoint a b N x (e.symm (j, α')) m.val = zOf α' := fun j α' ↦ by
      ext q
      dsimp [zOf, hybridPoint]
      by_cases hqm : (q : ℕ) < m.val
      · have hqr : q ≠ r₀ := fun h ↦ by subst h; omega
        simp [hqm, e, Equiv.piSplitAt_symm_apply, hqr]
      · simp [hqm]
    have hz_m1 : ∀ j α',
        hybridPoint a b N x (e.symm (j, α')) (m.val + 1) =
          Function.update (zOf α') r₀ (Real.gridKnot a b N j) := fun j α' ↦ by
      ext q
      by_cases hqr : q = r₀
      · rw [hqr, Function.update_self]
        dsimp [hybridPoint]
        simp [r₀, e, Equiv.piSplitAt_symm_apply]
      · have hiff : (q : ℕ) < m.val + 1 ↔ (q : ℕ) < m.val := by
          have : (q : ℕ) ≠ m.val := fun h ↦ hqr (Fin.ext h)
          omega
        rw [Function.update_of_ne hqr]
        dsimp [zOf, hybridPoint]
        simp only [hiff]
        split_ifs with hq
        · simp [e, Equiv.piSplitAt_symm_apply, hqr]
        · rfl
    have hz_box : ∀ α' q, q ≠ r₀ → zOf α' q ∈ Set.Icc a b := fun α' q _ ↦
      hybridPoint_mem_box hab.le hN hx (e.symm (0, α')) m.val q
    have hTm : T m.val = ∑ α', w α' • f (zOf α') := by
      dsimp [T]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      simp_rw [hsplit_prod, hz_m, mul_comm _ (w α'), mul_smul, ← Finset.smul_sum,
        ← Finset.sum_smul, sum_hatBasis1D_eq_one hab hN (hx r₀), one_smul]
    have hTm1 : T (m.val + 1) = ∑ α', w α' •
        (∑ j : Fin (N + 1), hatBasis1D a b N j (x r₀) •
          f (Function.update (zOf α') r₀ (Real.gridKnot a b N j))) := by
      dsimp [T]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsplit_prod, hz_m1, mul_comm _ (w _), mul_smul]
    have hsub_eq : T m.val - T (m.val + 1) = ∑ α', w α' •
        (f (Function.update (zOf α') r₀ (x r₀)) -
          ∑ j : Fin (N + 1), hatBasis1D a b N j (x r₀) •
            f (Function.update (zOf α') r₀ (Real.gridKnot a b N j))) := by
      rw [hTm, hTm1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      have hzr₀ : Function.update (zOf α') r₀ (x r₀) = zOf α' := by
        ext q
        by_cases hqr : q = r₀
        · rw [hqr, Function.update_self]; dsimp [zOf, hybridPoint]; simp [r₀]
        · rw [Function.update_of_ne hqr]
      rw [hzr₀, smul_sub]
    have hw_nn : ∀ α', 0 ≤ w α' := fun α' ↦
      Finset.prod_nonneg fun r _ ↦ hatBasis1D_nonneg a b N (α' r) (x r.val)
    have hw_sum : ∑ α', w α' = 1 := by
      dsimp [w]
      rw [← Fintype.prod_sum (fun (r : {r : Fin d // r ≠ r₀}) (j : Fin (N + 1)) ↦
        hatBasis1D a b N j (x r.val))]
      exact Finset.prod_eq_one fun (r : {r : Fin d // r ≠ r₀}) _ ↦
        sum_hatBasis1D_eq_one hab hN (hx r.val)
    have herr_bd : ∀ α',
        ‖f (Function.update (zOf α') r₀ (x r₀)) -
          ∑ j : Fin (N + 1), hatBasis1D a b N j (x r₀) •
            f (Function.update (zOf α') r₀ (Real.gridKnot a b N j))‖ ≤
          M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := fun α' ↦ by
      obtain ⟨hc, hd1, hd2⟩ := hasDerivAt_coordLine_second hab hf (zOf α') (hz_box α')
      refine norm_sub_hatBasis1D_interp_le hab hN hc hd1 hd2 (fun s hs ↦ ?_) (hx r₀)
      have hmem : Function.update (zOf α') r₀ s ∈ box d a b := fun q ↦ by
        by_cases hqr : q = r₀
        · rw [hqr, Function.update_self]; exact ⟨hs.1.le, hs.2.le⟩
        · rw [Function.update_of_ne hqr]; exact hz_box α' q hqr
      exact hM₂ _ hmem r₀
    rw [hsub_eq]
    calc ‖∑ α', w α' • _‖ ≤ ∑ α', ‖w α' • _‖ := norm_sum_le _ _
      _ = ∑ α', w α' * ‖_‖ := Finset.sum_congr rfl fun α' _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hw_nn α')]
      _ ≤ ∑ α', w α' * (M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8) :=
            Finset.sum_le_sum fun α' _ ↦ mul_le_mul_of_nonneg_left (herr_bd α') (hw_nn α')
      _ = (∑ α', w α') * (M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8) := (Finset.sum_mul _ _ _).symm
      _ = M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := by rw [hw_sum, one_mul]
  rw [← hT0, ← hTd, htele]
  calc ‖∑ m : Fin d, (T m.val - T (m.val + 1))‖
      ≤ ∑ m : Fin d, ‖T m.val - T (m.val + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin d, (M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8) :=
        Finset.sum_le_sum fun m _ ↦ hstep m
    _ = (d : ℝ) * M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- **`O(h^2)` / `O(N^{-2})` error bound for `tensorGridInterp` under global `ContDiff ℝ 2`**. -/
theorem norm_sub_tensorGridInterp_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M₂ : ℝ} {N : ℕ} {f : (Fin d → ℝ) → E}
    (hab : a < b) (hN : 0 < N) (hf : ContDiff ℝ 2 f)
    (hM₂ : ∀ x ∈ box d a b, ∀ r : Fin d,
      ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ M₂)
    {x : Fin d → ℝ} (hx : x ∈ box d a b) :
    ‖f x - tensorGridInterp a b N f x‖ ≤ (d : ℝ) * M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := by
  refine norm_sub_tensorGridInterp_le_of_contDiffOn hab hN hf.contDiffOn (fun y hy r ↦ ?_) hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_box d hab) hf.contDiffAt hy]
  exact hM₂ y hy r

/-- Compactness-based `O(N^{-2})` uniform convergence corollary for any `ContDiffOn ℝ 2` function
on `box d a b`, without supplying an explicit derivative bound `M₂`. -/
theorem exists_bound_norm_sub_tensorGridInterp_of_contDiffOn {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {f : (Fin d → ℝ) → E}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (box d a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ x ∈ box d a b,
      ‖f x - tensorGridInterp a b N f x‖ ≤ C / (N : ℝ) ^ 2 := by
  have hu : UniqueDiffOn ℝ (box d a b) := uniqueDiffOn_box d hab
  have hcont : ContinuousOn (fun y ↦ ‖iteratedFDerivWithin ℝ 2 f (box d a b) y‖) (box d a b) :=
    (hf.continuousOn_iteratedFDerivWithin le_rfl hu).norm
  obtain ⟨x₀, _, hmax⟩ := (isCompact_box d a b).exists_isMaxOn (box_nonempty d hab.le) hcont
  set M₂ : ℝ := ‖iteratedFDerivWithin ℝ 2 f (box d a b) x₀‖
  have hM₂_nn : 0 ≤ M₂ := norm_nonneg _
  have hM₂ : ∀ y ∈ box d a b, ∀ r : Fin d,
      ‖iteratedFDerivWithin ℝ 2 f (box d a b) y (fun _ ↦ Pi.single r 1)‖ ≤ M₂ := by
    classical
    intro y hy r
    have hnorm_single : ‖(Pi.single r (1 : ℝ) : Fin d → ℝ)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    calc ‖iteratedFDerivWithin ℝ 2 f (box d a b) y (fun _ ↦ Pi.single r 1)‖
        ≤ ‖iteratedFDerivWithin ℝ 2 f (box d a b) y‖ *
            ∏ _i : Fin 2, ‖(Pi.single r (1 : ℝ) : Fin d → ℝ)‖ :=
          (iteratedFDerivWithin ℝ 2 f (box d a b) y).le_opNorm
            (fun _ : Fin 2 ↦ Pi.single r (1 : ℝ))
      _ = ‖iteratedFDerivWithin ℝ 2 f (box d a b) y‖ := by simp [hnorm_single]
      _ ≤ M₂ := hmax hy
  refine ⟨(d : ℝ) * M₂ * (b - a) ^ 2 / 8, by positivity, fun {N} hN x hx ↦ ?_⟩
  have hbd := norm_sub_tensorGridInterp_le_of_contDiffOn hab (by omega : 0 < N) hf hM₂ hx
  exact hbd.trans_eq (by ring)

/-- Compactness-based `O(N^{-2})` uniform convergence corollary for any globally `ContDiff ℝ 2`
function on `box d a b`. -/
theorem exists_bound_norm_sub_tensorGridInterp {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f : (Fin d → ℝ) → E}
    (hab : a < b) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ x ∈ box d a b,
      ‖f x - tensorGridInterp a b N f x‖ ≤ C / (N : ℝ) ^ 2 :=
  exists_bound_norm_sub_tensorGridInterp_of_contDiffOn hab hf.contDiffOn

/-- Three-dimensional `O(h^2)` error bound `3 * M₂ * ((b - a) / N)^2 / 8` for
`trilinearGridInterp` under `ContDiffOn ℝ 2` on `box 3 a b`. -/
theorem norm_sub_trilinearGridInterp_le_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b M₂ : ℝ} {N : ℕ} {f : (Fin 3 → ℝ) → E}
    (hab : a < b) (hN : 0 < N) (hf : ContDiffOn ℝ 2 f (box 3 a b))
    (hM₂ : ∀ x ∈ box 3 a b, ∀ r : Fin 3,
      ‖iteratedFDerivWithin ℝ 2 f (box 3 a b) x (fun _ ↦ Pi.single r 1)‖ ≤ M₂)
    {x : Fin 3 → ℝ} (hx : x ∈ box 3 a b) :
    ‖f x - trilinearGridInterp a b N f x‖ ≤ 3 * M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := by
  simpa [trilinearGridInterp_def] using
    norm_sub_tensorGridInterp_le_of_contDiffOn hab hN hf hM₂ hx

/-- Three-dimensional `O(h^2)` error bound `3 * M₂ * ((b - a) / N)^2 / 8` for
`trilinearGridInterp` under global `ContDiff ℝ 2`. -/
theorem norm_sub_trilinearGridInterp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M₂ : ℝ} {N : ℕ} {f : (Fin 3 → ℝ) → E}
    (hab : a < b) (hN : 0 < N) (hf : ContDiff ℝ 2 f)
    (hM₂ : ∀ x ∈ box 3 a b, ∀ r : Fin 3,
      ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ M₂)
    {x : Fin 3 → ℝ} (hx : x ∈ box 3 a b) :
    ‖f x - trilinearGridInterp a b N f x‖ ≤ 3 * M₂ * ((b - a) / (N : ℝ)) ^ 2 / 8 := by
  simpa [trilinearGridInterp_def] using norm_sub_tensorGridInterp_le hab hN hf hM₂ hx

/-- Compactness-based `O(N^{-2})` uniform convergence corollary for `trilinearGridInterp` under
`ContDiffOn ℝ 2` on `box 3 a b`. -/
theorem exists_bound_norm_sub_trilinearGridInterp_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {f : (Fin 3 → ℝ) → E}
    (hab : a < b) (hf : ContDiffOn ℝ 2 f (box 3 a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ x ∈ box 3 a b,
      ‖f x - trilinearGridInterp a b N f x‖ ≤ C / (N : ℝ) ^ 2 :=
  exists_bound_norm_sub_tensorGridInterp_of_contDiffOn hab hf

/-- Compactness-based `O(N^{-2})` uniform convergence corollary for `trilinearGridInterp` under
global `ContDiff ℝ 2` on `box 3 a b`. -/
theorem exists_bound_norm_sub_trilinearGridInterp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f : (Fin 3 → ℝ) → E}
    (hab : a < b) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ x ∈ box 3 a b,
      ‖f x - trilinearGridInterp a b N f x‖ ≤ C / (N : ℝ) ^ 2 :=
  exists_bound_norm_sub_tensorGridInterp hab hf

/-- Three-dimensional `O(N^{-2})` error bound on the periodic cube `[-π, π]^3` (`box 3 (-π) π`)
for any normed-space-valued `ContDiff ℝ 2` field `f : (Fin 3 → ℝ) → E`. -/
theorem norm_sub_trilinearGridInterp_neg_pi_pi_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M₂ : ℝ} {N : ℕ} {f : (Fin 3 → ℝ) → E}
    (hN : 0 < N) (hf : ContDiff ℝ 2 f)
    (hM₂ : ∀ x ∈ box 3 (-Real.pi) Real.pi, ∀ r : Fin 3,
      ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ M₂)
    {x : Fin 3 → ℝ} (hx : x ∈ box 3 (-Real.pi) Real.pi) :
    ‖f x - trilinearGridInterp (-Real.pi) Real.pi N f x‖ ≤
      3 * M₂ * ((2 * Real.pi) / (N : ℝ)) ^ 2 / 8 := by
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hbd := norm_sub_trilinearGridInterp_le hpi hN hf hM₂ hx
  exact hbd.trans_eq (by ring)

/-- Compactness-based `O(N^{-2})` uniform convergence on `[-π, π]^3` (`box 3 (-π) π`) for any
normed-space-valued `ContDiff ℝ 2` field `f : (Fin 3 → ℝ) → E`. -/
theorem exists_bound_norm_sub_trilinearGridInterp_neg_pi_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin 3 → ℝ) → E} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ x ∈ box 3 (-Real.pi) Real.pi,
      ‖f x - trilinearGridInterp (-Real.pi) Real.pi N f x‖ ≤ C / (N : ℝ) ^ 2 :=
  exists_bound_norm_sub_trilinearGridInterp (by linarith [Real.pi_pos]) hf

end SecondDerivativeError

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

private lemma contDiff_coord_sq (d : ℕ) (r : Fin d) :
    ContDiff ℝ 2 (fun x : Fin d → ℝ ↦ (x r) ^ 2) :=
  (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) r).pow 2

private lemma iteratedFDeriv_two_coord_sq (d : ℕ) (r₀ r : Fin d) (x : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 (fun y : Fin d → ℝ ↦ (y r₀) ^ 2) x (fun _ ↦ Pi.single r 1) =
      if r = r₀ then 2 else 0 := by
  have h1 : ∀ y : Fin d → ℝ, fderiv ℝ (fun z : Fin d → ℝ ↦ (z r₀) ^ 2) y =
      ((2 : ℝ) * y r₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀ :=
    fun y ↦ by
      have hp : HasFDerivAt (fun z : Fin d → ℝ ↦ z r₀)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀) y :=
        hasFDerivAt_apply r₀ y
      have hsq : HasFDerivAt (fun z : Fin d → ℝ ↦ (z r₀) ^ 2)
          (((2 : ℝ) * y r₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀) y := by
        rw [show (fun z : Fin d → ℝ ↦ (z r₀) ^ 2) = fun z ↦ z r₀ * z r₀ by ext z; ring]
        convert hp.fun_mul hp using 1
        ext v; simp; ring
      exact hsq.fderiv
  have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦
        ((2 : ℝ) * y r₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀)
      (((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀)) x := by
    have hp : HasFDerivAt (fun y : Fin d → ℝ ↦ y r₀)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀) x :=
      hasFDerivAt_apply r₀ x
    exact (hp.const_mul (2 : ℝ)).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀)
  rw [iteratedFDeriv_two_apply]
  have hfun : fderiv ℝ (fun z : Fin d → ℝ ↦ (z r₀) ^ 2) =
      fun y : Fin d → ℝ ↦
        ((2 : ℝ) * y r₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r₀ :=
    funext h1
  rw [hfun, h2.fderiv]
  by_cases hrr₀ : r = r₀
  · subst hrr₀; simp
  · simp [hrr₀]

private lemma trilinearGridInterp_coord_sq_midpoint {N : ℕ} (hN : 0 < N) (r₀ : Fin 3) :
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1 / (2 * (N : ℝ))
    trilinearGridInterp 0 1 N (fun x ↦ (x r₀) ^ 2) x₀ = 1 / (2 * (N : ℝ) ^ 2) := by
  intro x₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx₀_box : x₀ ∈ box 3 0 1 := fun _ ↦ ⟨by positivity,
    (div_le_one (by positivity)).mpr (by linarith)⟩
  have h0_cell : x₀ r₀ ∈ Set.Icc (Real.gridKnot 0 1 N 0) (Real.gridKnot 0 1 N 1) := by
    rw [Real.gridKnot_def, Real.gridKnot_def]; dsimp [x₀]
    refine ⟨by norm_num, ?_⟩
    rw [show (0 : ℝ) + ↑(1 : ℕ) * (1 - 0) / (N : ℝ) = 1 / (N : ℝ) by norm_num,
      div_le_div_iff₀ (by positivity) hNpos]; linarith
  have hsplit : ∀ α : Fin 3 → Fin (N + 1),
      (∏ r : Fin 3, hatBasis1D 0 1 N (α r) (x₀ r)) * (Real.gridKnot 0 1 N (α r₀)) ^ 2 =
        (∏ r : {r : Fin 3 // r ≠ r₀}, hatBasis1D 0 1 N (α r.val) (x₀ r.val)) *
          (hatBasis1D 0 1 N (α r₀) (x₀ r₀) * (Real.gridKnot 0 1 N (α r₀)) ^ 2) := fun α ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hrest : (∏ r ∈ Finset.univ.erase r₀, hatBasis1D 0 1 N (α r) (x₀ r)) =
        ∏ r : {r : Fin 3 // r ≠ r₀}, hatBasis1D 0 1 N (α r.val) (x₀ r.val) :=
      Finset.prod_bij (fun r hr ↦ ⟨r, (Finset.mem_erase.mp hr).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun r _ ↦ ⟨r.val, Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hrest]; ring
  let e := Equiv.piSplitAt r₀ (fun _ : Fin 3 ↦ Fin (N + 1))
  rw [trilinearGridInterp_def, tensorGridInterp_def]
  simp_rw [smul_eq_mul]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin (N + 1), ∀ α' : {r : Fin 3 // r ≠ r₀} → Fin (N + 1),
      (∏ r : Fin 3, hatBasis1D 0 1 N (e.symm (j, α') r) (x₀ r)) *
          (Real.gridKnot 0 1 N (e.symm (j, α') r₀)) ^ 2 =
        (∏ r : {r : Fin 3 // r ≠ r₀}, hatBasis1D 0 1 N (α' r) (x₀ r.val)) *
          (hatBasis1D 0 1 N j (x₀ r₀) * (Real.gridKnot 0 1 N j) ^ 2) := fun j α' ↦ by
    rw [hsplit (e.symm (j, α'))]
    simp only [e, Equiv.piSplitAt_symm_apply]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_; simp [r.property]
  have hprod_sum : (∑ α' : {r : Fin 3 // r ≠ r₀} → Fin (N + 1),
      ∏ r : {r : Fin 3 // r ≠ r₀}, hatBasis1D 0 1 N (α' r) (x₀ r.val)) = 1 := by
    rw [← Fintype.prod_sum (fun (r : {r : Fin 3 // r ≠ r₀}) (j : Fin (N + 1)) ↦
      hatBasis1D 0 1 N j (x₀ r.val))]
    exact Finset.prod_eq_one fun (r : {r : Fin 3 // r ≠ r₀}) _ ↦
      sum_hatBasis1D_eq_one h01 hN (hx₀_box r.val)
  have h1d : (∑ j : Fin (N + 1), hatBasis1D 0 1 N j (x₀ r₀) * (Real.gridKnot 0 1 N j) ^ 2) =
      1 / (2 * (N : ℝ) ^ 2) := by
    have hcell := sum_hatBasis1D_smul_eq_linearInterp_on_cell h01 hN hN h0_cell
      (fun j : Fin (N + 1) ↦ (Real.gridKnot 0 1 N j) ^ 2)
    simp only [smul_eq_mul] at hcell
    rw [hcell]; dsimp [x₀]; rw [Real.gridKnot_def, Real.gridKnot_def]
    push_cast; field_simp [hNpos.ne']; ring
  simp_rw [hinner]
  have hfactor : ∀ j : Fin (N + 1),
      (∑ α' : {r : Fin 3 // r ≠ r₀} → Fin (N + 1),
        (∏ r : {r : Fin 3 // r ≠ r₀}, hatBasis1D 0 1 N (α' r) (x₀ r.val)) *
          (hatBasis1D 0 1 N j (x₀ r₀) * (Real.gridKnot 0 1 N j) ^ 2)) =
      (∑ α' : {r : Fin 3 // r ≠ r₀} → Fin (N + 1),
        ∏ r : {r : Fin 3 // r ≠ r₀}, hatBasis1D 0 1 N (α' r) (x₀ r.val)) *
          (hatBasis1D 0 1 N j (x₀ r₀) * (Real.gridKnot 0 1 N j) ^ 2) := fun j ↦
    (Finset.sum_mul _ _ _).symm
  simp_rw [hfactor, hprod_sum, one_mul, h1d]

/-- **Quadratic non-vacuity and sharpness witness on `[0, 1]^3`**: for `f x = (x 0) ^ 2` and any
`N ≥ 1`, the cell midpoint `x₀ = (1/(2N), 1/(2N), 1/(2N))` has exact positive trilinear
interpolation error `1 / (4 N^2) = 2 * (1 / N)^2 / 8` (and `((1/2) * (x 0)^2)` attains
`(1 / N)^2 / 8`), matching the 1D second-derivative bound sharply. -/
theorem trilinearGridInterp_sq_witness {N : ℕ} (hN : 0 < N) :
    let f : (Fin 3 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    let g : (Fin 3 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1 / (2 * (N : ℝ))
    x₀ ∈ box 3 0 1 ∧
    (∀ x ∈ box 3 0 1, ∀ r : Fin 3, ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ 2) ∧
    0 < ‖f x₀ - trilinearGridInterp 0 1 N f x₀‖ ∧
    ‖f x₀ - trilinearGridInterp 0 1 N f x₀‖ = 2 * ((1 - 0) / (N : ℝ)) ^ 2 / 8 ∧
    ‖g x₀ - trilinearGridInterp 0 1 N g x₀‖ = ((1 - 0) / (N : ℝ)) ^ 2 / 8 := by
  intro f g x₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx₀ : x₀ ∈ box 3 0 1 := fun _ ↦ ⟨by positivity,
    (div_le_one (by positivity)).mpr (by linarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N)])⟩
  have hM₂ : ∀ x ∈ box 3 0 1, ∀ r : Fin 3,
      ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ 2 := fun x _ r ↦ by
    rw [show f = fun y : Fin 3 → ℝ ↦ (y 0) ^ 2 from rfl, iteratedFDeriv_two_coord_sq 3 0 r x]
    split_ifs <;> norm_num
  have hf_val : trilinearGridInterp 0 1 N f x₀ = 1 / (2 * (N : ℝ) ^ 2) :=
    trilinearGridInterp_coord_sq_midpoint hN 0
  have hg_val : trilinearGridInterp 0 1 N g x₀ = 1 / (4 * (N : ℝ) ^ 2) := by
    have hsm : g = (1 / 2 : ℝ) • f := rfl
    rw [trilinearGridInterp_def, hsm, tensorGridInterp_smul, ← trilinearGridInterp_def, hf_val,
      smul_eq_mul]; ring
  have hf_err : ‖f x₀ - trilinearGridInterp 0 1 N f x₀‖ = 2 * ((1 - 0) / (N : ℝ)) ^ 2 / 8 := by
    rw [hf_val, Real.norm_eq_abs]
    have hdiff : f x₀ - 1 / (2 * (N : ℝ) ^ 2) = -(1 / (4 * (N : ℝ) ^ 2)) := by
      dsimp [f, x₀]; field_simp [hNpos.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]; ring
  have hg_err : ‖g x₀ - trilinearGridInterp 0 1 N g x₀‖ = ((1 - 0) / (N : ℝ)) ^ 2 / 8 := by
    rw [hg_val, Real.norm_eq_abs]
    have hdiff : g x₀ - 1 / (4 * (N : ℝ) ^ 2) = -(1 / (8 * (N : ℝ) ^ 2)) := by
      dsimp [g, x₀]; field_simp [hNpos.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]; ring
  refine ⟨hx₀, hM₂, ?_, hf_err, hg_err⟩; rw [hf_err]; positivity

/-- **Full 3D sharpness witness**: on `[0, 1]^3`, `f x = (1/2) * ((x 0)^2 + (x 1)^2 + (x 2)^2)`
has directional second derivatives bounded by `M₂ = 1` along every coordinate axis and attains the
exact 3D upper bound `3 * 1 * ((1 - 0) / N)^2 / 8` at the midpoint `x₀ = (1/(2N), 1/(2N), 1/(2N))`.
-/
theorem trilinearGridInterp_sum_sq_sharp_witness {N : ℕ} (hN : 0 < N) :
    let f : (Fin 3 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * ∑ r : Fin 3, (x r) ^ 2
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1 / (2 * (N : ℝ))
    x₀ ∈ box 3 0 1 ∧
    ContDiff ℝ 2 f ∧
    (∀ x ∈ box 3 0 1, ∀ r : Fin 3, ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ 1) ∧
    ‖f x₀ - trilinearGridInterp 0 1 N f x₀‖ = 3 * 1 * ((1 - 0) / (N : ℝ)) ^ 2 / 8 := by
  intro f x₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx₀ : x₀ ∈ box 3 0 1 := fun _ ↦ ⟨by positivity,
    (div_le_one (by positivity)).mpr (by linarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N)])⟩
  have hcd : ContDiff ℝ 2 f :=
    contDiff_const.mul (ContDiff.sum fun r _ ↦ contDiff_coord_sq 3 r)
  have hM₂ : ∀ x ∈ box 3 0 1, ∀ r : Fin 3,
      ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ 1 := by
    classical
    intro x _ r
    have h1 : ∀ y : Fin 3 → ℝ, fderiv ℝ f y =
        ∑ r₀ : Fin 3, (y r₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r₀ :=
      fun y ↦ by
        have hterm : ∀ r₀ : Fin 3,
            HasFDerivAt (fun z : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (z r₀) ^ 2)
              ((y r₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r₀) y := by
          intro r₀
          have hp : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z r₀)
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r₀) y :=
            hasFDerivAt_apply r₀ y
          rw [show (fun z : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * (z r₀) ^ 2) =
              fun z ↦ (1 / 2 : ℝ) * (z r₀ * z r₀) by ext z; ring]
          convert (hp.fun_mul hp).const_mul (1 / 2 : ℝ) using 1
          ext v; simp; ring
        have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun r₀ _ ↦ hterm r₀
        have hf_eq : f = fun z : Fin 3 → ℝ ↦ ∑ r₀ : Fin 3, (1 / 2 : ℝ) * (z r₀) ^ 2 := by
          ext z; simp [f, Finset.mul_sum]
        rw [hf_eq]; exact hsum.fderiv
    have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦
        ∑ r₀ : Fin 3, (y r₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r₀)
        (∑ r₀ : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r₀).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r₀)) x :=
      HasFDerivAt.fun_sum fun r₀ _ ↦
        (hasFDerivAt_apply r₀ x).smul_const
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r₀)
    rw [iteratedFDeriv_two_apply, show fderiv ℝ f = _ from funext h1, h2.fderiv,
      FunLike.coe_sum, Finset.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    fin_cases r <;> simp
  have hinterp : trilinearGridInterp 0 1 N f x₀ = 3 / (4 * (N : ℝ) ^ 2) := by
    have hf_eq : f = (1 / 2 : ℝ) •
        (fun x ↦ (x 0) ^ 2) + ((1 / 2 : ℝ) • (fun x ↦ (x 1) ^ 2) +
          (1 / 2 : ℝ) • (fun x ↦ (x 2) ^ 2)) := by
      ext x
      simp only [f, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [trilinearGridInterp_def, hf_eq, tensorGridInterp_add, tensorGridInterp_add,
      tensorGridInterp_smul, tensorGridInterp_smul, tensorGridInterp_smul,
      ← trilinearGridInterp_def, ← trilinearGridInterp_def, ← trilinearGridInterp_def,
      trilinearGridInterp_coord_sq_midpoint hN 0,
      trilinearGridInterp_coord_sq_midpoint hN 1,
      trilinearGridInterp_coord_sq_midpoint hN 2, smul_eq_mul]
    ring
  refine ⟨hx₀, hcd, hM₂, ?_⟩
  rw [hinterp, Real.norm_eq_abs]
  have hval : f x₀ = 3 / (8 * (N : ℝ) ^ 2) := by dsimp [f, x₀]; rw [Fin.sum_univ_three]; ring
  rw [hval, show 3 / (8 * (N : ℝ) ^ 2) - 3 / (4 * (N : ℝ) ^ 2) =
    -(3 / (8 * (N : ℝ) ^ 2)) by ring, abs_neg, abs_of_nonneg (by positivity)]; ring

/-- **Periodic cube `[-π, π]^3` nodal exactness and `O(N^{-2})` convergence witness**:
on `[-π, π]^3`, trilinear interpolation agrees exactly at all `(N + 1)^3` grid knots and
converges uniformly at rate `O(N^{-2})` for any `ContDiff ℝ 2` function. -/
theorem trilinearGridInterp_trig_cube_witness {N : ℕ} (hN : 0 < N)
    (α : Fin 3 → Fin (N + 1)) :
    let f : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 * x 1 + x 2
    tensorGridNode (-Real.pi) Real.pi N α ∈ box 3 (-Real.pi) Real.pi ∧
    trilinearGridInterp (-Real.pi) Real.pi N f (tensorGridNode (-Real.pi) Real.pi N α) =
      f (tensorGridNode (-Real.pi) Real.pi N α) ∧
    (∀ x ∈ box 3 (-Real.pi) Real.pi,
      ‖f x - trilinearGridInterp (-Real.pi) Real.pi N f x‖ ≤
        3 * 0 * ((Real.pi - (-Real.pi)) / (N : ℝ)) ^ 2 / 8) := by
  intro f
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hcd : ContDiff ℝ 2 f :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).mul
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)).add
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
  have hM₂ : ∀ x ∈ box 3 (-Real.pi) Real.pi, ∀ r : Fin 3,
      ‖iteratedFDeriv ℝ 2 f x (fun _ ↦ Pi.single r 1)‖ ≤ 0 := by
    intro x _ r
    let P : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
      fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have h1 : ∀ y : Fin 3 → ℝ, fderiv ℝ f y = (y 0) • P 1 + (y 1) • P 0 + P 2 := fun y ↦ by
      have p0 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 0) (P 0) y := hasFDerivAt_apply 0 y
      have p1 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 1) (P 1) y := hasFDerivAt_apply 1 y
      have p2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 2) (P 2) y := hasFDerivAt_apply 2 y
      exact ((p0.fun_mul p1).fun_add p2).fderiv
    have h2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 0) • P 1 + (y 1) • P 0 + P 2)
        ((P 0).smulRight (P 1) + (P 1).smulRight (P 0) + 0) x :=
      (((hasFDerivAt_apply 0 x).smul_const (P 1)).fun_add
        ((hasFDerivAt_apply 1 x).smul_const (P 0))).fun_add (hasFDerivAt_const (P 2) x)
    rw [iteratedFDeriv_two_apply, show fderiv ℝ f = _ from funext h1, h2.fderiv]
    fin_cases r <;> simp [P]
  exact ⟨tensorGridNode_mem_box hpi.le hN α,
    trilinearGridInterp_tensorGridNode hpi hN f α,
    fun x hx ↦ norm_sub_trilinearGridInterp_le hpi hN hcd hM₂ hx⟩

end Witnesses

end NumericalAnalysis
