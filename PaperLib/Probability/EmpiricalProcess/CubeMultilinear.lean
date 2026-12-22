module

public import PaperLib.Probability.EmpiricalProcess.PinnedBridge

import PaperLib.Probability.Moments.Rosenthal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Cube Empirical Processes, Multilinear Grid Interpolation, and Rosenthal Moment Bounds

This module defines the multivariate empirical distribution function `cubeEmpiricalCdf`, the
$\sqrt{k}$-normalized multivariate empirical process `cubeEmpiricalProcess` on
`Cube01 l := Fin l → unitInterval`, the tensor-product hat basis `cubeHatBasis` and multilinear grid
interpolant `cubeMultilinearInterp : C(Cube01 l, ℝ)` on `{0, 1/k, ..., 1}^l`, and proves the
uniform $(2l + 2)$-moment increment inequality `integral_abs_cubeMultilinearInterp_sub_pow_le` via
tensor-product hat factorization and Rosenthal's inequality under $1$-Lipschitz marginals.

## Main declarations

- **Hypercube empirical distribution functions and processes**:
  `ProbabilityTheory.cubeEmpiricalCdf`, `ProbabilityTheory.cubeEmpiricalProcess`,
  `ProbabilityTheory.cubeEmpiricalProcess_eq_inv_sqrt_mul_sum`.
- **Tensor-product multilinear grid interpolation**:
  `ProbabilityTheory.cubeGridPt`, `ProbabilityTheory.cubeHatBasis`,
  `ProbabilityTheory.sum_cubeHatBasis_eq_one`, `ProbabilityTheory.cubeMultilinearInterp`,
  `ProbabilityTheory.cubeMultilinearInterp_gridPt`,
  `ProbabilityTheory.abs_cubeMultilinearInterp_le`.
- **Uniform $(2l + 2)$-moment increment inequality**:
  `ProbabilityTheory.integral_abs_cubeMultilinearInterp_sub_pow_le`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Hypercube Empirical CDFs and Normalized Empirical Processes -/

section CubeEmpiricalProcess

/-- Empirical cube distribution function
$H_{k, Y}(\omega, x) = k^{-1} \sum_{i=0}^{k-1} \mathbf{1}_{[0, x]}(Y_i(\omega))$ on `Cube01 l`. -/
def cubeEmpiricalCdf {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ω : Ω)
    (x : Cube01 l) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, cubeQuadrantIndicator x (Y i ω)

theorem cubeEmpiricalCdf_def {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ω : Ω)
    (x : Cube01 l) :
    cubeEmpiricalCdf k Y ω x =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, cubeQuadrantIndicator x (Y i ω) := rfl

@[simp, grind =]
theorem cubeEmpiricalCdf_zero {l : ℕ} {Ω : Type*} (Y : ℕ → Ω → Cube01 l) (ω : Ω)
    (x : Cube01 l) : cubeEmpiricalCdf 0 Y ω x = 0 := by simp [cubeEmpiricalCdf]

theorem cubeEmpiricalCdf_nonneg {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ω : Ω)
    (x : Cube01 l) : 0 ≤ cubeEmpiricalCdf k Y ω x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun _ _ ↦ cubeQuadrantIndicator_nonneg x _)

theorem cubeEmpiricalCdf_le_one {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ω : Ω)
    (x : Cube01 l) : cubeEmpiricalCdf k Y ω x ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · calc (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, cubeQuadrantIndicator x (Y i ω)
      _ ≤ (k : ℝ)⁻¹ * ∑ _i ∈ Finset.range k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ cubeQuadrantIndicator_le_one x _) (by positivity)
      _ = 1 := by simp [hk.ne']

theorem monotone_cubeEmpiricalCdf {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l) (ω : Ω) :
    Monotone (cubeEmpiricalCdf k Y ω) :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ cubeQuadrantIndicator_mono hxy _)
    (inv_nonneg.mpr (Nat.cast_nonneg k))

theorem cubeEmpiricalCdf_one {l : ℕ} {Ω : Type*} {k : ℕ} (hk : 1 ≤ k) (Y : ℕ → Ω → Cube01 l)
    (ω : Ω) : cubeEmpiricalCdf k Y ω 1 = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  simp [cubeEmpiricalCdf, hk0]

/-- Centered and $\sqrt{k}$-normalized multivariate empirical process
$V_{k, Y, J}(\omega, x) = \sqrt{k}(H_{k, Y}(\omega, x) - J(x))$ on `Cube01 l`. -/
def cubeEmpiricalProcess {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l)
    (J : Cube01 l → ℝ) (ω : Ω) (x : Cube01 l) : ℝ :=
  √(k : ℝ) * (cubeEmpiricalCdf k Y ω x - J x)

theorem cubeEmpiricalProcess_def {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l)
    (J : Cube01 l → ℝ) (ω : Ω) (x : Cube01 l) :
    cubeEmpiricalProcess k Y J ω x = √(k : ℝ) * (cubeEmpiricalCdf k Y ω x - J x) := rfl

@[simp, grind =]
theorem cubeEmpiricalProcess_zero {l : ℕ} {Ω : Type*} (Y : ℕ → Ω → Cube01 l)
    (J : Cube01 l → ℝ) (ω : Ω) (x : Cube01 l) :
    cubeEmpiricalProcess 0 Y J ω x = 0 := by simp [cubeEmpiricalProcess]

theorem cubeEmpiricalProcess_eq_inv_sqrt_mul_sum {l : ℕ} {Ω : Type*} (k : ℕ)
    (Y : ℕ → Ω → Cube01 l) (J : Cube01 l → ℝ) (ω : Ω) (x : Cube01 l) :
    cubeEmpiricalProcess k Y J ω x =
      (√(k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, (cubeQuadrantIndicator x (Y i ω) - J x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsq : √(k : ℝ) * (k : ℝ)⁻¹ = (√(k : ℝ))⁻¹ := by
      calc √(k : ℝ) * (k : ℝ)⁻¹
        _ = √(k : ℝ) * (√(k : ℝ) * √(k : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hk_pos.le]
        _ = (√(k : ℝ))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hk_pos), one_mul]
    rw [cubeEmpiricalProcess, cubeEmpiricalCdf]
    calc √(k : ℝ) * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, cubeQuadrantIndicator x (Y i ω) - J x)
      _ = √(k : ℝ) * (k : ℝ)⁻¹ *
            (∑ i ∈ Finset.range k, cubeQuadrantIndicator x (Y i ω) - (k : ℝ) * J x) := by
          field_simp [hk_pos.ne']
      _ = (√(k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, (cubeQuadrantIndicator x (Y i ω) - J x) := by
          rw [hsq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

@[simp, grind =]
theorem cubeEmpiricalProcess_one {l : ℕ} {Ω : Type*} (k : ℕ) (Y : ℕ → Ω → Cube01 l)
    {J : Cube01 l → ℝ} (hJ1 : J 1 = 1) (ω : Ω) :
    cubeEmpiricalProcess k Y J ω 1 = 0 := by
  rw [cubeEmpiricalProcess_eq_inv_sqrt_mul_sum, hJ1]
  simp

end CubeEmpiricalProcess

/-! ### 2. Tensor-Product Multilinear Grid Interpolation -/

section MultilinearGrid

/-- Regular grid vertex $v_{k, m} = (m_1 / k, \dots, m_l / k) \in [0, 1]^l$ (equal to `0` when
`k = 0`). -/
def cubeGridPt {l : ℕ} (k : ℕ) (m : Fin l → Fin (k + 1)) : Cube01 l :=
  fun r ↦ ⟨(m r : ℝ) / (k : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hk)).mpr
        (by exact_mod_cast Nat.le_of_lt_succ (m r).isLt)⟩

@[simp, grind =]
theorem cubeGridPt_coe_apply {l : ℕ} (k : ℕ) (m : Fin l → Fin (k + 1)) (r : Fin l) :
    (cubeGridPt k m r : ℝ) = (m r : ℝ) / (k : ℝ) := rfl

@[simp, grind =]
theorem cubeGridPt_zero {l : ℕ} (m : Fin l → Fin 1) : cubeGridPt 0 m = 0 := by
  ext r; simp [cubeGridPt]

/-- Continuous hat basis function $\phi_{k, j}(t) = \max(0, 1 - |k t - j|)$ on `unitInterval`. -/
def cubeHatBasis (k j : ℕ) (t : I) : ℝ :=
  max 0 (1 - |(k : ℝ) * (t : ℝ) - (j : ℝ)|)

theorem cubeHatBasis_def (k j : ℕ) (t : I) :
    cubeHatBasis k j t = max 0 (1 - |(k : ℝ) * (t : ℝ) - (j : ℝ)|) := rfl

theorem cubeHatBasis_nonneg (k j : ℕ) (t : I) : 0 ≤ cubeHatBasis k j t := le_max_left 0 _

theorem cubeHatBasis_le_one (k j : ℕ) (t : I) : cubeHatBasis k j t ≤ 1 := by
  rw [cubeHatBasis_def]; exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

@[fun_prop]
theorem continuous_cubeHatBasis (k j : ℕ) : Continuous (cubeHatBasis k j) := by
  unfold cubeHatBasis; fun_prop

/-- Cell localization of `cubeHatBasis k · t` to the unique pair of active grid indices
`a = min (k - 1) ⌊k t⌋₊` and `a + 1`. -/
lemma cubeHatBasis_cell_split {k : ℕ} (hk : 1 ≤ k) (t : I) :
    let a : ℕ := min (k - 1) ⌊(k : ℝ) * (t : ℝ)⌋₊
    a + 1 ≤ k ∧ (a : ℝ) ≤ (k : ℝ) * (t : ℝ) ∧ (k : ℝ) * (t : ℝ) ≤ (a : ℝ) + 1 ∧
      cubeHatBasis k a t = (a : ℝ) + 1 - (k : ℝ) * (t : ℝ) ∧
      cubeHatBasis k (a + 1) t = (k : ℝ) * (t : ℝ) - (a : ℝ) ∧
      ∀ j : Fin (k + 1), j.val ≠ a → j.val ≠ a + 1 → cubeHatBasis k j.val t = 0 := by
  intro a
  have ha_lt : a + 1 ≤ k := by have := min_le_left (k - 1) ⌊(k : ℝ) * (t : ℝ)⌋₊; omega
  have hu_nn : 0 ≤ (k : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg k) t.property.1
  have hu_le_k : (k : ℝ) * (t : ℝ) ≤ (k : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg k)
  have ha_le : (a : ℝ) ≤ (k : ℝ) * (t : ℝ) := by
    rcases le_or_gt (k - 1) ⌊(k : ℝ) * (t : ℝ)⌋₊ with h | h
    · rw [show a = k - 1 from min_eq_left h]
      exact ((Nat.cast_le.mpr h).trans (Nat.floor_le hu_nn))
    · rw [show a = ⌊(k : ℝ) * (t : ℝ)⌋₊ from min_eq_right h.le]
      exact Nat.floor_le hu_nn
  have hu_le : (k : ℝ) * (t : ℝ) ≤ (a : ℝ) + 1 := by
    rcases le_or_gt (k - 1) ⌊(k : ℝ) * (t : ℝ)⌋₊ with h | h
    · rw [show a = k - 1 from min_eq_left h, Nat.cast_sub hk]; push_cast; linarith
    · rw [show a = ⌊(k : ℝ) * (t : ℝ)⌋₊ from min_eq_right h.le]
      exact (Nat.lt_floor_add_one _).le
  refine ⟨ha_lt, ha_le, hu_le, ?_, ?_, fun j hja hja1 ↦ ?_⟩
  · rw [cubeHatBasis, abs_of_nonneg (sub_nonneg.mpr ha_le), max_eq_right (by linarith)]; ring
  · rw [cubeHatBasis, Nat.cast_add, Nat.cast_one,
      abs_of_nonpos (by linarith), neg_sub, max_eq_right (by linarith)]; ring
  · rw [cubeHatBasis, max_eq_left_iff, sub_nonpos]
    rcases lt_or_gt_of_ne hja with hlt | hgt
    · have hj_le : (j.val : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact le_trans (by linarith) (le_abs_self _)
    · have hj_ge : (a : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast (by omega : a + 2 ≤ j.val)
      exact le_trans (by linarith) (neg_le_abs _)

theorem sum_cubeHatBasis_eq_one (k : ℕ) (t : I) :
    ∑ j : Fin (k + 1), cubeHatBasis k j.val t = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [cubeHatBasis]
  · obtain ⟨ha_lt, _, _, h_a, h_a1, h_zero⟩ := cubeHatBasis_cell_split hk t
    set a : ℕ := min (k - 1) ⌊(k : ℝ) * (t : ℝ)⌋₊
    let i₀ : Fin (k + 1) := ⟨a, by omega⟩
    let i₁ : Fin (k + 1) := ⟨a + 1, by omega⟩
    have hne : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩),
      Finset.sum_eq_zero fun j hj ↦ h_zero j
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h))
        (fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))]
    change cubeHatBasis k a t + (cubeHatBasis k (a + 1) t + 0) = 1
    rw [h_a, h_a1]; ring

/-- Tensor-product multilinear grid interpolant
$\mathcal{I}_k(g) \in C(\mathrm{Cube01}\;l, \mathbb{R})$ on the regular grid
$\{0, 1/k, \dots, 1\}^l$ (reducing to the constant `g 0` when `k = 0`). -/
def cubeMultilinearInterp {l : ℕ} (k : ℕ) (g : Cube01 l → ℝ) : C(Cube01 l, ℝ) :=
  ⟨fun x ↦ ∑ m : Fin l → Fin (k + 1),
      (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * g (cubeGridPt k m),
    by fun_prop⟩

theorem cubeMultilinearInterp_apply {l : ℕ} (k : ℕ) (g : Cube01 l → ℝ) (x : Cube01 l) :
    cubeMultilinearInterp k g x =
      ∑ m : Fin l → Fin (k + 1),
        (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * g (cubeGridPt k m) := rfl

@[simp, grind =]
theorem cubeMultilinearInterp_zero {l : ℕ} (g : Cube01 l → ℝ) (x : Cube01 l) :
    cubeMultilinearInterp 0 g x = g 0 := by
  have huniv : (Finset.univ : Finset (Fin l → Fin (0 + 1))) = {0} := by
    ext m
    refine ⟨fun _ ↦ Finset.mem_singleton.mpr (funext fun r ↦ Fin.ext ?_), fun _ ↦ Finset.mem_univ _⟩
    exact Nat.lt_one_iff.mp (m r).isLt
  rw [cubeMultilinearInterp_apply, huniv, Finset.sum_singleton]
  simp [cubeHatBasis]

theorem cubeMultilinearInterp_gridPt {l : ℕ} {k : ℕ} (hk : 1 ≤ k) (g : Cube01 l → ℝ)
    (m : Fin l → Fin (k + 1)) :
    cubeMultilinearInterp k g (cubeGridPt k m) = g (cubeGridPt k m) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhat (i j : Fin (k + 1)) :
      cubeHatBasis k j.val (⟨(i.val : ℝ) / (k : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩ : I) =
        if i = j then 1 else 0 := by
    rw [cubeHatBasis_def]
    change max 0 (1 - |(k : ℝ) * ((i.val : ℝ) / (k : ℝ)) - (j.val : ℝ)|) = _
    rw [mul_div_cancel₀ _ hk0]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, max_eq_left_iff, sub_nonpos]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact le_trans (by linarith) (neg_le_abs _)
      · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        exact le_trans (by linarith) (le_abs_self _)
  rw [cubeMultilinearInterp_apply, Finset.sum_eq_single m]
  · have h1 : ∏ r : Fin l, cubeHatBasis k (m r).val (cubeGridPt k m r) = 1 :=
      Finset.prod_eq_one fun r _ ↦ by simpa [cubeGridPt] using hhat (m r) (m r)
    rw [h1, one_mul]
  · intro m' _ hm'
    have hex : ∃ r : Fin l, m r ≠ m' r := by
      by_contra! hall; exact hm' (funext fun r ↦ (hall r).symm)
    obtain ⟨r₀, hr₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀)
      (by simpa [cubeGridPt, hr₀] using hhat (m r₀) (m' r₀)), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ m) hm

@[simp, grind =]
theorem cubeMultilinearInterp_one {l : ℕ} {k : ℕ} (hk : 1 ≤ k) (g : Cube01 l → ℝ) :
    cubeMultilinearInterp k g 1 = g 1 := by
  let m₁ : Fin l → Fin (k + 1) := fun _ ↦ Fin.last k
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm₁ : cubeGridPt k m₁ = 1 := by ext r; simp [cubeGridPt, m₁, hk0]
  rw [← hm₁, cubeMultilinearInterp_gridPt hk g m₁]

theorem sum_prod_cubeHatBasis_eq_one {l : ℕ} (k : ℕ) (x : Cube01 l) :
    ∑ m : Fin l → Fin (k + 1), ∏ r : Fin l, cubeHatBasis k (m r).val (x r) = 1 := by
  rw [← Fintype.prod_sum (fun r (j : Fin (k + 1)) ↦ cubeHatBasis k j.val (x r))]
  exact Finset.prod_eq_one fun r _ ↦ sum_cubeHatBasis_eq_one k (x r)

theorem abs_cubeMultilinearInterp_le {l : ℕ} (k : ℕ) {g : Cube01 l → ℝ} {B : ℝ}
    (hB : ∀ m : Fin l → Fin (k + 1), |g (cubeGridPt k m)| ≤ B) (x : Cube01 l) :
    |cubeMultilinearInterp k g x| ≤ B := by
  rw [cubeMultilinearInterp_apply]
  calc |∑ m : Fin l → Fin (k + 1),
          (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * g (cubeGridPt k m)|
    _ ≤ ∑ m : Fin l → Fin (k + 1),
          |(∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * g (cubeGridPt k m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin l → Fin (k + 1),
          (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * B :=
        Finset.sum_le_sum fun m _ ↦ by
          have hnn : 0 ≤ ∏ r : Fin l, cubeHatBasis k (m r).val (x r) :=
            Finset.prod_nonneg fun r _ ↦ cubeHatBasis_nonneg _ _ _
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hB m) hnn
    _ = B := by rw [← Finset.sum_mul, sum_prod_cubeHatBasis_eq_one, one_mul]

end MultilinearGrid

/-! ### 3. Tensor-Product Hat Factorization and Rosenthal $(2l + 2)$-Moment Bound -/

section RosenthalMoments

private def interpInd1 (k : ℕ) (z t : I) : ℝ :=
  ∑ j : Fin (k + 1), (if (z : ℝ) ≤
      (j.val : ℝ) / (k : ℝ) then (1 : ℝ) else 0) * cubeHatBasis k j.val t

private lemma interpInd1_eq_clamp {k : ℕ} (hk : 1 ≤ k) (z t : I) :
    interpInd1 k z t = max 0 (min 1 ((k : ℝ) * (t : ℝ) + 1 - (⌈(k : ℝ) * (z : ℝ)⌉₊ : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  obtain ⟨ha_lt, ha_le, hu_le, h_a, h_a1, h_zero⟩ := cubeHatBasis_cell_split hk t
  set a : ℕ := min (k - 1) ⌊(k : ℝ) * (t : ℝ)⌋₊
  set c : ℕ := ⌈(k : ℝ) * (z : ℝ)⌉₊
  let i₀ : Fin (k + 1) := ⟨a, by omega⟩
  let i₁ : Fin (k + 1) := ⟨a + 1, by omega⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hcond (j : Fin (k + 1)) : ((z : ℝ) ≤ (j.val : ℝ) / (k : ℝ)) ↔ c ≤ j.val := by
    rw [le_div_iff₀ hk_pos, mul_comm, ← Nat.ceil_le]
  rw [interpInd1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩),
    Finset.sum_eq_zero fun j hj ↦ by
      rw [h_zero j (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h))
        (fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)), mul_zero]]
  simp only [i₀, i₁, h_a, h_a1, add_zero]
  change (if (z : ℝ) ≤ ((i₀.val : ℕ) : ℝ) / (k : ℝ) then (1 : ℝ) else 0) * _ +
      (if (z : ℝ) ≤ ((i₁.val : ℕ) : ℝ) / (k : ℝ) then (1 : ℝ) else 0) * _ = _
  simp_rw [hcond]
  dsimp [i₀, i₁]
  by_cases hc0 : c ≤ a
  · have hc_r : (c : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hc0
    have hc1 : c ≤ a + 1 := by omega
    simp only [hc0, hc1, ↓reduceIte, one_mul]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]; ring
  · by_cases hc1 : c ≤ a + 1
    · have hceq : c = a + 1 := by omega
      have hc_r : (c : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hceq
      simp only [hc0, hc1, ↓reduceIte, zero_mul, zero_add, one_mul]
      rw [hc_r, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · have hc_r : (a : ℝ) + 2 ≤ (c : ℝ) := by exact_mod_cast (by omega : a + 2 ≤ c)
      simp only [hc0, hc1, ↓reduceIte, zero_mul, add_zero]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma interpInd1_props {k : ℕ} (hk : 1 ≤ k) (z s t : I) :
    0 ≤ interpInd1 k z s ∧ interpInd1 k z s ≤ 1 ∧
      |interpInd1 k z s - interpInd1 k z t| ≤ min 1 ((k : ℝ) * |(s : ℝ) - (t : ℝ)|) ∧
      (interpInd1 k z s ≠ interpInd1 k z t →
        max 0 ((min s t : I) - (k : ℝ)⁻¹) < (z : ℝ) ∧
          (z : ℝ) ≤ min 1 ((max s t : I) + (k : ℝ)⁻¹)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h0 (u : I) : 0 ≤ interpInd1 k z u := by rw [interpInd1_eq_clamp hk]; positivity
  have h1 (u : I) : interpInd1 k z u ≤ 1 := by
    rw [interpInd1_eq_clamp hk]; exact max_le zero_le_one (min_le_left 1 _)
  have hclamp_lip (u v : ℝ) : |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |u - v| := by
    rcases le_total u v with huv | hvu
    · have hle : max 0 (min 1 u) ≤ max 0 (min 1 v) := max_le_max le_rfl (min_le_min le_rfl huv)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr huv)]
      cases min_cases 1 u <;> cases min_cases 1 v <;> cases max_cases 0 (min 1 u) <;>
        cases max_cases 0 (min 1 v) <;> linarith
    · have hle : max 0 (min 1 v) ≤ max 0 (min 1 u) := max_le_max le_rfl (min_le_min le_rfl hvu)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hvu)]
      cases min_cases 1 u <;> cases min_cases 1 v <;> cases max_cases 0 (min 1 u) <;>
        cases max_cases 0 (min 1 v) <;> linarith
  refine ⟨h0 s, h1 s, le_min ?_ ?_, fun hne ↦ ⟨?_, ?_⟩⟩
  · exact abs_le.mpr ⟨by linarith [h0 s, h1 t], by linarith [h1 s, h0 t]⟩
  · rw [interpInd1_eq_clamp hk, interpInd1_eq_clamp hk]
    refine (hclamp_lip _ _).trans_eq ?_
    rw [show ((k : ℝ) * (s : ℝ) + 1 - (⌈(k : ℝ) * (z : ℝ)⌉₊ : ℝ)) -
        ((k : ℝ) * (t : ℝ) + 1 - (⌈(k : ℝ) * (z : ℝ)⌉₊ : ℝ)) =
        (k : ℝ) * ((s : ℝ) - (t : ℝ)) by ring, abs_mul, abs_of_pos hk_pos]
  · set c : ℕ := ⌈(k : ℝ) * (z : ℝ)⌉₊
    have hz_pos : 0 < (z : ℝ) := by
      refine lt_of_le_of_ne z.property.1 fun hz0 ↦ hne ?_
      rw [interpInd1_eq_clamp hk, interpInd1_eq_clamp hk, ← hz0, mul_zero, Nat.ceil_zero,
        Nat.cast_zero, sub_zero, min_eq_left (by linarith [mul_nonneg hk_pos.le s.property.1]),
        min_eq_left (by linarith [mul_nonneg hk_pos.le t.property.1])]
    have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hk_pos hz_pos))
    have hc_lt : (c : ℝ) < (k : ℝ) * (z : ℝ) + 1 := by
      have hnot : ¬ (k : ℝ) * (z : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by
        rw [← Nat.ceil_le]; change ¬ c ≤ c - 1; omega
      push Not at hnot; rw [Nat.cast_sub hc_pos, Nat.cast_one] at hnot; linarith
    have hgt_min : (k : ℝ) * ((min s t : I) : ℝ) < (c : ℝ) := by
      by_contra! hle
      have hs_ge : (min s t : I) ≤ s := min_le_left s t
      have ht_ge : (min s t : I) ≤ t := min_le_right s t
      apply hne
      rw [interpInd1_eq_clamp hk, interpInd1_eq_clamp hk,
        min_eq_left (by nlinarith [show ((min s t : I) : ℝ) ≤ (s : ℝ) from hs_ge]),
        min_eq_left (by nlinarith [show ((min s t : I) : ℝ) ≤ (t : ℝ) from ht_ge])]
    refine max_lt hz_pos ?_
    rw [sub_lt_iff_lt_add, ← mul_lt_mul_iff_right₀ hk_pos, mul_add, mul_inv_cancel₀ hk_pos.ne']
    linarith
  · refine le_min z.property.2 ?_
    by_contra! hgt
    set c : ℕ := ⌈(k : ℝ) * (z : ℝ)⌉₊
    have hc_ge : (k : ℝ) * ((max s t : I) : ℝ) + 1 < (c : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hgt hk_pos
      rw [mul_add, mul_inv_cancel₀ hk_pos.ne'] at hmul
      exact hmul.trans_le (Nat.le_ceil _)
    have hs_le : s ≤ max s t := le_max_left s t
    have ht_le : t ≤ max s t := le_max_right s t
    apply hne
    rw [interpInd1_eq_clamp hk, interpInd1_eq_clamp hk,
      min_eq_right (by nlinarith [show (s : ℝ) ≤ ((max s t : I) : ℝ) from hs_le]),
      max_eq_left (by nlinarith [show (s : ℝ) ≤ ((max s t : I) : ℝ) from hs_le]),
      min_eq_right (by nlinarith [show (t : ℝ) ≤ ((max s t : I) : ℝ) from ht_le]),
      max_eq_left (by nlinarith [show (t : ℝ) ≤ ((max s t : I) : ℝ) from ht_le])]

private lemma cubeMultilinearInterp_quadrantIndicator_eq_prod {l : ℕ} (k : ℕ) (z x : Cube01 l) :
    cubeMultilinearInterp k (fun w ↦ cubeQuadrantIndicator w z) x =
      ∏ r : Fin l, interpInd1 k (z r) (x r) := by
  simp only [interpInd1, Fintype.prod_sum, cubeMultilinearInterp_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  by_cases hm : z ∈ cubeQuadrant (cubeGridPt k m)
  · rw [cubeQuadrantIndicator_of_mem hm]
    exact (Finset.prod_eq_one fun r _ ↦ ite_eq_left (hm r)).symm
  · rw [cubeQuadrantIndicator_of_notMem hm]
    simp only [mem_cubeQuadrant, not_forall] at hm
    obtain ⟨r₀, hr₀⟩ := hm
    exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)).symm

private lemma abs_prod_sub_prod_le_sum {n : ℕ} (f g : Fin n → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) :
    |∏ i : Fin n, f i - ∏ i : Fin n, g i| ≤ ∑ i : Fin n, |f i - g i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin n, f i.castSucc) * f (Fin.last n) -
        (∏ i : Fin n, g i.castSucc) * g (Fin.last n) =
        (∏ i : Fin n, f i.castSucc - ∏ i : Fin n, g i.castSucc) * f (Fin.last n) +
          (∏ i : Fin n, g i.castSucc) * (f (Fin.last n) - g (Fin.last n)) := by ring
    have hg_prod_le : |∏ i : Fin n, g i.castSucc| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hg0 i.castSucc)]
      exact Finset.prod_le_one₀ (fun i _ ↦ hg0 i.castSucc) (fun i _ ↦ hg1 i.castSucc)
    have hf_last_le : |f (Fin.last n)| ≤ 1 := by
      rw [abs_of_nonneg (hf0 _)]; exact hf1 _
    have h_ih := ih (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc) (fun i ↦ hf0 i.castSucc)
      (fun i ↦ hf1 i.castSucc) (fun i ↦ hg0 i.castSucc) (fun i ↦ hg1 i.castSucc)
    have hsum_nn : 0 ≤ ∑ i : Fin n, |f i.castSucc - g i.castSucc| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [hsplit]
    calc |(∏ i : Fin n, f i.castSucc - ∏ i : Fin n, g i.castSucc) * f (Fin.last n) +
            (∏ i : Fin n, g i.castSucc) * (f (Fin.last n) - g (Fin.last n))|
      _ ≤ |(∏ i : Fin n, f i.castSucc - ∏ i : Fin n, g i.castSucc) * f (Fin.last n)| +
            |(∏ i : Fin n, g i.castSucc) * (f (Fin.last n) - g (Fin.last n))| :=
          abs_add_le _ _
      _ = |∏ i : Fin n, f i.castSucc - ∏ i : Fin n, g i.castSucc| * |f (Fin.last n)| +
            |∏ i : Fin n, g i.castSucc| * |f (Fin.last n) - g (Fin.last n)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (∑ i : Fin n, |f i.castSucc - g i.castSucc|) * 1 +
            1 * |f (Fin.last n) - g (Fin.last n)| := add_le_add
          (mul_le_mul h_ih hf_last_le (abs_nonneg _) hsum_nn)
          (mul_le_mul hg_prod_le le_rfl (abs_nonneg _) zero_le_one)
      _ = (∑ i : Fin n, |f i.castSucc - g i.castSucc|) + |f (Fin.last n) - g (Fin.last n)| := by
          ring

lemma eLpNorm_rpow_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p ∂μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have heq : (fun ω ↦ ‖f ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (‖f ω‖ ^ p) := funext fun ω ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ by positivity)]

/-- **Uniform $(2l + 2)$-moment increment inequality for `cubeMultilinearInterp`** under
$1$-Lipschitz marginals, proved via tensor-product hat factorization and Rosenthal's inequality. -/
theorem integral_abs_cubeMultilinearInterp_sub_pow_le (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (k : ℕ) {U : ℕ → Ω → Cube01 l},
      (∀ i < k, Measurable (U i)) →
      iIndepFun ((Finset.range k).restrict U) P →
      (∀ i < k, P.map (U i) = P.map (U 0)) →
      HasLipschitzCubeMarginals (P.map (U 0)) →
      ∀ (x y : Cube01 l),
      ∫ ω, |cubeMultilinearInterp k (cubeEmpiricalProcess k U (cubeCdf (P.map (U 0))) ω) x -
            cubeMultilinearInterp k (cubeEmpiricalProcess k U (cubeCdf (P.map (U 0))) ω) y| ^
          (2 * l + 2) ∂P ≤
        C * dist x y ^ (l + 1) := by
  let p : ℕ := 2 * l + 2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by dsimp [p]; norm_cast; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp [p]; positivity
  let R : ℝ := (rosenthalConst (p : ℝ)).toReal
  have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
  let K₀ : ℝ := max √(3 * ((l : ℝ) + 1) ^ 3) (2 * (3 * ((l : ℝ) + 1) ^ (p + 1)) ^ (1 / (p : ℝ)))
  let C : ℝ := max 1 ((R * K₀) ^ p)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun {Ω} _ P _ k {U} hU_meas hindep hiid hlip x y ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hV0 (ω : Ω) : cubeEmpiricalProcess 0 U (cubeCdf (P.map (U 0))) ω = 0 :=
      funext (cubeEmpiricalProcess_zero U _ ω)
    have hp_ne : 2 * l + 2 ≠ 0 := by omega
    simp_rw [hV0, cubeMultilinearInterp_zero, sub_self, abs_zero, zero_pow hp_ne, integral_zero]
    exact mul_nonneg hC_pos.le (pow_nonneg dist_nonneg _)
  have hk1 : 1 ≤ k := hk_pos
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let μ₀ : Measure (Cube01 l) := P.map (U 0)
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (hU_meas 0 hk_pos).aemeasurable).mpr inferInstance
  let d : ℝ := dist x y
  have hd_nn : 0 ≤ d := dist_nonneg
  let φ : Cube01 l → ℝ := fun z ↦
    cubeMultilinearInterp k (fun w ↦ cubeQuadrantIndicator w z) x -
      cubeMultilinearInterp k (fun w ↦ cubeQuadrantIndicator w z) y
  have hφ_meas : Measurable φ := by
    refine Measurable.sub ?_ ?_ <;>
      exact Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul (measurable_cubeQuadrantIndicator (cubeGridPt k m))
  let B : ℝ := (l : ℝ) * min 1 ((k : ℝ) * d)
  have hB_nn : 0 ≤ B := by positivity
  let aI : Fin l → I := fun r ↦
    ⟨max 0 (((min (x r) (y r) : I) : ℝ) - (k : ℝ)⁻¹), le_max_left 0 _,
      max_le zero_le_one (sub_le_self _ (inv_nonneg.mpr hk_r.le) |>.trans (min (x r)
          (y r)).property.2)⟩
  let bI : Fin l → I := fun r ↦
    ⟨min 1 (((max (x r) (y r) : I) : ℝ) + (k : ℝ)⁻¹),
      le_min zero_le_one (add_nonneg (max (x r) (y r)).property.1 (inv_nonneg.mpr hk_r.le)),
      min_le_left 1 _⟩
  have habI (r : Fin l) : aI r ≤ bI r := by
    change max 0 _ ≤ min 1 _
    exact max_le (le_min zero_le_one (add_nonneg (max (x r) (y r)).property.1
        (inv_nonneg.mpr hk_r.le)))
      (le_min ((sub_le_self _ (inv_nonneg.mpr hk_r.le)).trans (min (x r) (y r)).property.2)
        (by linarith [show ((min (x r) (y r) : I) : ℝ) ≤ ((max (x r) (y r) : I) : ℝ) from
            min_le_max, inv_nonneg.mpr hk_r.le]))
  let S : Set (Cube01 l) := ⋃ r : Fin l, {z : Cube01 l | aI r < z r ∧ z r ≤ bI r}
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun r ↦
    (measurableSet_lt measurable_const (measurable_pi_apply r)).inter
      (measurableSet_le (measurable_pi_apply r) measurable_const)
  have hφ_bound (z : Cube01 l) : |φ z| ≤ S.indicator (fun _ ↦ B) z := by
    have hpr := fun r ↦ interpInd1_props hk1 (z r) (x r) (y r)
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS]
      dsimp only [φ]
      rw [cubeMultilinearInterp_quadrantIndicator_eq_prod,
        cubeMultilinearInterp_quadrantIndicator_eq_prod]
      calc |∏ r : Fin l, interpInd1 k (z r) (x r) - ∏ r : Fin l, interpInd1 k (z r) (y r)|
        _ ≤ ∑ r : Fin l, |interpInd1 k (z r) (x r) - interpInd1 k (z r) (y r)| :=
            abs_prod_sub_prod_le_sum _ _ (fun r ↦ (hpr r).1) (fun r ↦ (hpr r).2.1)
              (fun r ↦ (interpInd1_props hk1 (z r) (y r) (x r)).1)
              (fun r ↦ (interpInd1_props hk1 (z r) (y r) (x r)).2.1)
        _ ≤ ∑ _r : Fin l, min 1 ((k : ℝ) * d) := Finset.sum_le_sum fun r _ ↦
            (hpr r).2.2.1.trans (min_le_min le_rfl
              (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y r) hk_r.le))
        _ = B := by simp [B]
    · rw [Set.indicator_of_notMem hzS]
      have hall (r : Fin l) : interpInd1 k (z r) (x r) = interpInd1 k (z r) (y r) := by
        by_contra hne
        exact hzS (Set.mem_iUnion.mpr ⟨r, (hpr r).2.2.2 hne⟩)
      dsimp only [φ]
      rw [cubeMultilinearInterp_quadrantIndicator_eq_prod,
        cubeMultilinearInterp_quadrantIndicator_eq_prod,
        Finset.prod_congr rfl fun r _ ↦ hall r, sub_self, abs_zero]
  have hS_prob : μ₀.real S ≤ (l : ℝ) * (d + 2 * (k : ℝ)⁻¹) := by
    calc μ₀.real S
      _ ≤ ∑ r : Fin l, μ₀.real {z : Cube01 l | aI r < z r ∧ z r ≤ bI r} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ r : Fin l, ((bI r : ℝ) - (aI r : ℝ)) := Finset.sum_le_sum fun r _ ↦ hlip r (habI r)
      _ ≤ ∑ _r : Fin l, (d + 2 * (k : ℝ)⁻¹) := Finset.sum_le_sum fun r _ ↦ by
          have hb : (bI r : ℝ) ≤ ((max (x r) (y r) : I) : ℝ) + (k : ℝ)⁻¹ := min_le_right 1 _
          have ha : ((min (x r) (y r) : I) : ℝ) - (k : ℝ)⁻¹ ≤ (aI r : ℝ) := le_max_right 0 _
          have hmx : ((max (x r) (y r) : I) : ℝ) - ((min (x r) (y r) : I) : ℝ) ≤ d := by
            rcases le_total (x r) (y r) with hle | hle
            · have hle' : (x r : ℝ) ≤ (y r : ℝ) := hle
              rw [max_eq_right hle, min_eq_left hle,
                ← abs_of_nonneg (sub_nonneg.mpr hle'), abs_sub_comm]
              exact dist_le_pi_dist x y r
            · have hle' : (y r : ℝ) ≤ (x r : ℝ) := hle
              rw [max_eq_left hle, min_eq_right hle, ← abs_of_nonneg (sub_nonneg.mpr hle')]
              exact dist_le_pi_dist x y r
          linarith
      _ = (l : ℝ) * (d + 2 * (k : ℝ)⁻¹) := by simp [mul_add]
  have hφ_mom (q : ℕ) (hq : 1 ≤ q) :
      ∫ z, |φ z| ^ q ∂μ₀ ≤ B ^ q * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹)) := by
    have hpt (z : Cube01 l) : |φ z| ^ q ≤ S.indicator (fun _ ↦ B ^ q) z := by
      by_cases hzS : z ∈ S
      · rw [Set.indicator_of_mem hzS]
        have hle := hφ_bound z
        rw [Set.indicator_of_mem hzS] at hle
        exact pow_le_pow_left₀ (abs_nonneg _) hle q
      · have h0 : |φ z| = 0 := le_antisymm (by simpa [hzS] using hφ_bound z) (abs_nonneg _)
        rw [h0, zero_pow (by omega), Set.indicator_of_notMem hzS]
    have hφ_Lp : MemLp φ (q : ℝ≥0∞) μ₀ :=
      MemLp.of_bound hφ_meas.aestronglyMeasurable B <| ae_of_all _ fun z ↦
        (Real.norm_eq_abs _).trans_le
          ((hφ_bound z).trans (Set.indicator_le_self' (fun _ _ ↦ hB_nn) z))
    calc ∫ z, |φ z| ^ q ∂μ₀
      _ ≤ ∫ z, S.indicator (fun _ ↦ B ^ q) z ∂μ₀ :=
          integral_mono (hφ_Lp.integrable_norm_pow (by omega))
            ((integrable_const (B ^ q)).indicator hS_meas) hpt
      _ = μ₀.real S * B ^ q := by simp [integral_indicator_const, hS_meas]
      _ ≤ B ^ q * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹)) := by rw [mul_comm]; gcongr
  let mφ : ℝ := ∫ z, φ z ∂μ₀
  let ξ : Finset.range k → Ω → ℝ := fun i ω ↦ φ (U i.val ω) - mφ
  have hξ_meas (i : Finset.range k) : Measurable (ξ i) :=
    (hφ_meas.comp (hU_meas i.val (Finset.mem_range.mp i.property))).sub measurable_const
  have hξ_indep : iIndepFun ξ P :=
    (hindep.comp (fun _ z ↦ φ z - mφ) fun _ ↦ hφ_meas.sub measurable_const)
  have hφ_int : Integrable φ μ₀ :=
    Integrable.mono' (integrable_const B) hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le
        ((hφ_bound z).trans (Set.indicator_le_self' (fun _ _ ↦ hB_nn) z)))
  have hξ_mean (i : Finset.range k) : ∫ ω, ξ i ω ∂P = 0 := by
    have hi_lt : i.val < k := Finset.mem_range.mp i.property
    have hmap_int : ∫ ω, φ (U i.val ω) ∂P = mφ := by
      rw [← integral_map (hU_meas i.val hi_lt).aemeasurable hφ_meas.aestronglyMeasurable,
        hiid i.val hi_lt]
    have hcomp_int : Integrable (fun ω ↦ φ (U i.val ω)) P :=
      (integrable_map_measure hφ_meas.aestronglyMeasurable
        (hU_meas i.val hi_lt).aemeasurable).mp (hiid i.val hi_lt ▸ hφ_int)
    dsimp only [ξ]
    rw [integral_sub hcomp_int (integrable_const mφ), hmap_int, integral_const, probReal_univ,
      one_smul, sub_self]
  have hξ_Lp (i : Finset.range k) (q : ℝ≥0∞) : MemLp (ξ i) q P :=
    MemLp.of_bound (hξ_meas i).aestronglyMeasurable (2 * B) <| ae_of_all _ fun ω ↦ by
      have hmφ : |mφ| ≤ B := (abs_integral_le_integral_abs).trans <| by
        calc ∫ z, |φ z| ∂μ₀ ≤ ∫ _z, B ∂μ₀ := integral_mono hφ_int.abs (integrable_const B)
              fun z ↦ (hφ_bound z).trans (Set.indicator_le_self' (fun _ _ ↦ hB_nn) z)
          _ = B := by simp
      have hU_le : |φ (U i.val ω)| ≤ B :=
        (hφ_bound _).trans (Set.indicator_le_self' (fun _ _ ↦ hB_nn) _)
      rw [Real.norm_eq_abs]; dsimp [ξ]; linarith [abs_sub (φ (U i.val ω)) mφ]
  have hinterp_diff (ω : Ω) :
      cubeMultilinearInterp k (cubeEmpiricalProcess k U (cubeCdf μ₀) ω) x -
        cubeMultilinearInterp k (cubeEmpiricalProcess k U (cubeCdf μ₀) ω) y =
        (√(k : ℝ))⁻¹ * ∑ i : Finset.range k, ξ i ω := by
    have hmφ_eq : mφ = cubeMultilinearInterp k (cubeCdf μ₀) x -
        cubeMultilinearInterp k (cubeCdf μ₀) y := by
      dsimp only [mφ, φ]
      simp only [cubeMultilinearInterp_apply]
      rw [integral_sub (integrable_finsetSum _ fun m _ ↦
            ((memLp_cubeQuadrantIndicator μ₀ (cubeGridPt k m) 1).integrable le_rfl).const_mul _)
          (integrable_finsetSum _ fun m _ ↦
            ((memLp_cubeQuadrantIndicator μ₀ (cubeGridPt k m) 1).integrable le_rfl).const_mul _)]
      congr 1 <;>
        (rw [integral_finsetSum _ fun m _ ↦
           ((memLp_cubeQuadrantIndicator μ₀ (cubeGridPt k m) 1).integrable le_rfl).const_mul _]
         exact Finset.sum_congr rfl fun m _ ↦ by
           rw [integral_const_mul, integral_cubeQuadrantIndicator])
    have hsum_att : ∑ i ∈ Finset.range k, (φ (U i ω) - mφ) = ∑ i : Finset.range k, ξ i ω := by
      simpa only [Finset.univ_eq_attach] using
        (Finset.sum_attach (Finset.range k) (fun i ↦ φ (U i ω) - mφ)).symm
    rw [← hsum_att]
    simp only [cubeMultilinearInterp_apply, cubeEmpiricalProcess_eq_inv_sqrt_mul_sum]
    rw [hmφ_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_comm (u : Cube01 l) :
        (∑ m : Fin l → Fin (k + 1), (∏ r : Fin l, cubeHatBasis k (m r).val (u r)) *
          ((√(k : ℝ))⁻¹ * ∑ i ∈ Finset.range k,
            (cubeQuadrantIndicator (cubeGridPt k m) (U i ω) - cubeCdf μ₀ (cubeGridPt k m)))) =
          (√(k : ℝ))⁻¹ * ((∑ i ∈ Finset.range k,
            cubeMultilinearInterp k (fun w ↦ cubeQuadrantIndicator w (U i ω)) u) -
              (k : ℝ) * cubeMultilinearInterp k (cubeCdf μ₀) u) := by
      simp only [cubeMultilinearInterp_apply]
      calc _ = (√(k : ℝ))⁻¹ * ∑ m : Fin l → Fin (k + 1),
            ((∑ i ∈ Finset.range k, (∏ r : Fin l, cubeHatBasis k (m r).val (u r)) *
              cubeQuadrantIndicator (cubeGridPt k m) (U i ω)) -
              (k : ℝ) * ((∏ r : Fin l, cubeHatBasis k (m r).val (u r)) *
                cubeCdf μ₀ (cubeGridPt k m))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mul_assoc, mul_comm _ (√(k : ℝ))⁻¹, mul_assoc, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, Finset.mul_sum]
            congr 2; ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum]
    rw [hsum_comm x, hsum_comm y]; dsimp only [φ]
    rw [Finset.sum_sub_distrib]; ring
  have hB2_le : (k : ℝ) * (B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))) ≤
      3 * ((l : ℝ) + 1) ^ 3 * ((k : ℝ) * d) := by
    have hl_le : (l : ℝ) ≤ (l : ℝ) + 1 := by linarith
    rcases le_or_gt (k : ℝ)⁻¹ d with hge | hlt
    · have hB_le : B ≤ (l : ℝ) + 1 :=
        (mul_le_of_le_one_right (Nat.cast_nonneg l) (min_le_left 1 _)).trans hl_le
      have hM_le : (l : ℝ) * (d + 2 * (k : ℝ)⁻¹) ≤ 3 * ((l : ℝ) + 1) * d := by nlinarith
      have hprod : B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹)) ≤ 3 * ((l : ℝ) + 1) ^ 3 * d := by
        calc B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))
          _ ≤ ((l : ℝ) + 1) ^ 2 * (3 * ((l : ℝ) + 1) * d) :=
              mul_le_mul (pow_le_pow_left₀ hB_nn hB_le 2) hM_le (by positivity) (by positivity)
          _ = 3 * ((l : ℝ) + 1) ^ 3 * d := by ring
      nlinarith
    · have hkd_lt : (k : ℝ) * d < 1 := by
        have hlt' : d < 1 / (k : ℝ) := by simpa [one_div] using hlt
        rwa [lt_div_iff₀' hk_r] at hlt'
      have hB_eq : B = (l : ℝ) * ((k : ℝ) * d) := by
        dsimp [B]; rw [min_eq_right hkd_lt.le]
      have hM_le : (l : ℝ) * (d + 2 * (k : ℝ)⁻¹) ≤ 3 * ((l : ℝ) + 1) * (k : ℝ)⁻¹ := by
        nlinarith [mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg l)]
      calc (k : ℝ) * (B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹)))
        _ ≤ (k : ℝ) * (((l : ℝ) + 1) ^ 2 * ((k : ℝ) * d) ^ 2 *
              (3 * ((l : ℝ) + 1) * (k : ℝ)⁻¹)) := by
            gcongr
            rw [hB_eq, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg l) hl_le 2)
              (sq_nonneg _)
        _ = 3 * ((l : ℝ) + 1) ^ 3 * ((k : ℝ) * d) * ((k : ℝ) * d) := by
            field_simp [hk_r.ne']
        _ ≤ 3 * ((l : ℝ) + 1) ^ 3 * ((k : ℝ) * d) :=
            mul_le_of_le_one_right (by positivity) hkd_lt.le
  have hBp_le : (k : ℝ) * (2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹)))) ≤
      2 ^ p * (3 * ((l : ℝ) + 1) ^ (p + 1)) * ((k : ℝ) * d) ^ (l + 1) := by
    have hl_le : (l : ℝ) ≤ (l : ℝ) + 1 := by linarith
    rcases le_or_gt (k : ℝ)⁻¹ d with hge | hlt
    · have hkd_ge : 1 ≤ (k : ℝ) * d := mul_comm d (k : ℝ) ▸ (inv_le_iff_one_le_mul₀ hk_r).mp hge
      have hB_le : B ≤ (l : ℝ) + 1 :=
        (mul_le_of_le_one_right (Nat.cast_nonneg l) (min_le_left 1 _)).trans hl_le
      have hM_le : (l : ℝ) * (d + 2 * (k : ℝ)⁻¹) ≤ 3 * ((l : ℝ) + 1) * d := by nlinarith
      have hkd_pow : (k : ℝ) * d ≤ ((k : ℝ) * d) ^ (l + 1) :=
        le_self_pow₀ hkd_ge (by omega)
      calc (k : ℝ) * (2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))))
        _ ≤ (k : ℝ) * (2 ^ p * (((l : ℝ) + 1) ^ p * (3 * ((l : ℝ) + 1) * d))) := by gcongr
        _ = 2 ^ p * (3 * ((l : ℝ) + 1) ^ (p + 1)) * ((k : ℝ) * d) := by
            rw [pow_succ]; ring
        _ ≤ 2 ^ p * (3 * ((l : ℝ) + 1) ^ (p + 1)) * ((k : ℝ) * d) ^ (l + 1) := by gcongr
    · have hkd_lt : (k : ℝ) * d < 1 := by
        have hlt' : d < 1 / (k : ℝ) := by simpa [one_div] using hlt
        rwa [lt_div_iff₀' hk_r] at hlt'
      have hB_eq : B = (l : ℝ) * ((k : ℝ) * d) := by dsimp [B]; rw [min_eq_right hkd_lt.le]
      have hM_le : (l : ℝ) * (d + 2 * (k : ℝ)⁻¹) ≤ 3 * ((l : ℝ) + 1) * (k : ℝ)⁻¹ := by
        nlinarith [mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg l)]
      have hkd_pow : ((k : ℝ) * d) ^ p ≤ ((k : ℝ) * d) ^ (l + 1) :=
        pow_le_pow_of_le_one (by positivity) hkd_lt.le (by dsimp [p]; omega)
      calc (k : ℝ) * (2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))))
        _ ≤ (k : ℝ) * (2 ^ p * ((((l : ℝ) + 1) * ((k : ℝ) * d)) ^ p *
              (3 * ((l : ℝ) + 1) * (k : ℝ)⁻¹))) := by
            gcongr; rw [hB_eq]; gcongr
        _ = 2 ^ p * (3 * ((l : ℝ) + 1) ^ (p + 1)) * ((k : ℝ) * d) ^ p := by
            rw [mul_pow, pow_succ]; field_simp [hk_r.ne']; ring
        _ ≤ 2 ^ p * (3 * ((l : ℝ) + 1) ^ (p + 1)) * ((k : ℝ) * d) ^ (l + 1) := by gcongr
  have hL2_sum : eLpNorm (fun ω ↦ ∑ i : Finset.range k, ξ i ω) 2 P ≤
      ENNReal.ofReal (K₀ * √((k : ℝ) * d)) := by
    rw [hξ_indep.eLpNorm_sum_two_eq (s := Finset.univ) (fun i _ ↦ hξ_mean i)
      (fun i _ ↦ hξ_Lp i 2)]
    have hterm (i : Finset.range k) : (eLpNorm (ξ i) 2 P) ^ (2 : ℝ) ≤
        ENNReal.ofReal (B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))) := by
      have hi_lt : i.val < k := Finset.mem_range.mp i.property
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        eLpNorm_rpow_eq_ofReal_integral (by norm_num) (by simpa using hξ_Lp i 2)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvar_eq : ∫ ω, ‖ξ i ω‖ ^ (2 : ℝ) ∂P = Var[φ; μ₀] := by
        have hsq_eq : (fun ω ↦ ‖ξ i ω‖ ^ (2 : ℝ)) = fun ω ↦ (φ (U i.val ω) - mφ) ^ 2 := by
          ext ω; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        let g : Cube01 l → ℝ := fun z ↦ (φ z - mφ) ^ 2
        have hg_meas : Measurable g := (hφ_meas.sub measurable_const).pow_const 2
        rw [hsq_eq]
        change ∫ ω, g (U i.val ω) ∂P = Var[φ; μ₀]
        rw [← integral_map (hU_meas i.val hi_lt).aemeasurable hg_meas.aestronglyMeasurable,
          hiid i.val hi_lt, variance_eq_integral hφ_meas.aemeasurable]
      have h2eq : (fun z ↦ (φ z) ^ 2) = fun z ↦ |φ z| ^ (2 : ℕ) := by ext z; simp [sq_abs]
      exact hvar_eq.trans_le ((variance_le_expectation_sq hφ_meas.aestronglyMeasurable).trans
        (h2eq ▸ hφ_mom 2 (by omega)))
    calc (∑ i : Finset.range k, (eLpNorm (ξ i) 2 P) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      _ ≤ (∑ _i : Finset.range k,
            ENNReal.ofReal (B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹)))) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = ENNReal.ofReal (√((k : ℝ) * (B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_range,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
      _ ≤ ENNReal.ofReal (K₀ * √((k : ℝ) * d)) := ENNReal.ofReal_le_ofReal <| by
          calc √((k : ℝ) * (B ^ 2 * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))))
            _ ≤ √(3 * ((l : ℝ) + 1) ^ 3 * ((k : ℝ) * d)) := Real.sqrt_le_sqrt hB2_le
            _ = √(3 * ((l : ℝ) + 1) ^ 3) * √((k : ℝ) * d) := Real.sqrt_mul (by positivity) _
            _ ≤ K₀ * √((k : ℝ) * d) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hLp_sum : (∑ i : Finset.range k, (eLpNorm (ξ i) (ENNReal.ofReal (p : ℝ)) P) ^ (p : ℝ)) ^
      (1 / (p : ℝ)) ≤ ENNReal.ofReal (K₀ * √((k : ℝ) * d)) := by
    have hterm (i : Finset.range k) : (eLpNorm (ξ i) (ENNReal.ofReal (p : ℝ)) P) ^ (p : ℝ) ≤
        ENNReal.ofReal (2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹)))) := by
      have hi_lt : i.val < k := Finset.mem_range.mp i.property
      rw [eLpNorm_rpow_eq_ofReal_integral hp_pos (hξ_Lp i _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le (ω : Ω) : ‖ξ i ω‖ ^ (p : ℝ) ≤ 2 ^ (p - 1) * |φ (U i.val ω)| ^ p +
          2 ^ (p - 1) * |mφ| ^ p := by
        rw [Real.rpow_natCast, Real.norm_eq_abs]
        calc |φ (U i.val ω) - mφ| ^ p
          _ ≤ (|φ (U i.val ω)| + |mφ|) ^ p := pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) p
          _ ≤ 2 ^ (p - 1) * |φ (U i.val ω)| ^ p + 2 ^ (p - 1) * |mφ| ^ p := by
              have hconv := add_pow_le (abs_nonneg (φ (U i.val ω))) (abs_nonneg mφ) p
              linarith
      have hφ_abs_meas : Measurable (fun z ↦ |φ z|) := continuous_abs.measurable.comp hφ_meas
      have hmφ_pow : |mφ| ^ p ≤ ∫ z, |φ z| ^ p ∂μ₀ := by
        have h1 : |mφ| ≤ ∫ z, |φ z| ∂μ₀ := abs_integral_le_integral_abs
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by dsimp [p]; norm_cast; omega
        have hφ_Lpp : MemLp (fun z ↦ |φ z|) (ENNReal.ofReal (p : ℝ)) μ₀ :=
          MemLp.of_bound hφ_abs_meas.aestronglyMeasurable B <| ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (hφ_bound z).trans (Set.indicator_le_self' (fun _ _ ↦ hB_nn) z)
        have hle_eLp := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ₀) (f := fun z ↦ |φ z|)
          (p := 1) (q := ENNReal.ofReal (p : ℝ)) (by simpa using ENNReal.ofReal_le_ofReal hp1)
        have he1 : eLpNorm (fun z ↦ |φ z|) 1 μ₀ = ENNReal.ofReal (∫ z, |φ z| ∂μ₀) := by
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
            ← ENNReal.rpow_one (eLpNorm (fun z ↦ |φ z|) (ENNReal.ofReal 1) μ₀),
            eLpNorm_rpow_eq_ofReal_integral zero_lt_one (hφ_Lpp.mono_exponent
              (by simpa using ENNReal.ofReal_le_ofReal hp1))]
          simp
        have hep : (eLpNorm (fun z ↦ |φ z|) (ENNReal.ofReal (p : ℝ)) μ₀) ^ (p : ℝ) =
            ENNReal.ofReal (∫ z, |φ z| ^ p ∂μ₀) := by
          rw [eLpNorm_rpow_eq_ofReal_integral hp_pos hφ_Lpp]
          congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          change ‖|φ z|‖ ^ (p : ℝ) = |φ z| ^ p
          rw [Real.rpow_natCast, Real.norm_of_nonneg (abs_nonneg _)]
        have hrpow := ENNReal.rpow_le_rpow (he1 ▸ hle_eLp) hp_pos.le
        rw [hep, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hp_pos.le,
          Real.rpow_natCast] at hrpow
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 p).trans
          ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p)).mp
            hrpow)
      have hU_int : ∫ ω, |φ (U i.val ω)| ^ p ∂P = ∫ z, |φ z| ^ p ∂μ₀ := by
        change ∫ ω, (fun z ↦ |φ z| ^ p) (U i.val ω) ∂P = ∫ z, |φ z| ^ p ∂μ₀
        rw [← integral_map (hU_meas i.val hi_lt).aemeasurable
          (hφ_abs_meas.pow_const p).aestronglyMeasurable, hiid i.val hi_lt]
      have hU_int_ok : Integrable (fun ω ↦ |φ (U i.val ω)| ^ p) P :=
        Integrable.mono' (integrable_const (B ^ p))
          ((hφ_abs_meas.comp (hU_meas i.val hi_lt)).pow_const p).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((hφ_bound _).trans (Set.indicator_le_self' (fun _ _ ↦ hB_nn) _)) p)
      have h2pow : 2 * 2 ^ (p - 1) = 2 ^ p := by
        have hp1 : 1 ≤ p := by dsimp [p]; omega
        conv_rhs => rw [← Nat.sub_add_cancel hp1, pow_succ, mul_comm]
      have hξ_int_rpow : Integrable (fun ω ↦ ‖ξ i ω‖ ^ (p : ℝ)) P := by
        simpa [ENNReal.toReal_ofReal hp_pos.le] using
          (hξ_Lp i (ENNReal.ofReal (p : ℝ))).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
      calc ∫ ω, ‖ξ i ω‖ ^ (p : ℝ) ∂P
        _ ≤ ∫ ω, (2 ^ (p - 1) * |φ (U i.val ω)| ^ p + 2 ^ (p - 1) * |mφ| ^ p) ∂P :=
            integral_mono hξ_int_rpow ((hU_int_ok.const_mul _).add (integrable_const _)) hpow_le
        _ = 2 ^ (p - 1) * (∫ z, |φ z| ^ p ∂μ₀) + 2 ^ (p - 1) * |mφ| ^ p := by
            rw [integral_add (hU_int_ok.const_mul _) (integrable_const _), integral_const_mul,
              hU_int, integral_const, probReal_univ, one_smul]
        _ ≤ 2 ^ (p - 1) * (∫ z, |φ z| ^ p ∂μ₀) + 2 ^ (p - 1) * (∫ z, |φ z| ^ p ∂μ₀) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hmφ_pow (by positivity))
        _ = 2 ^ p * ∫ z, |φ z| ^ p ∂μ₀ := by
            have h2p_cast : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by exact_mod_cast h2pow
            rw [← two_mul, ← mul_assoc, h2p_cast]
        _ ≤ 2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))) :=
            mul_le_mul_of_nonneg_left (hφ_mom p (by dsimp [p]; omega)) (by positivity)
    calc (∑ i : Finset.range k, (eLpNorm (ξ i) (ENNReal.ofReal (p : ℝ)) P) ^ (p : ℝ)) ^
          (1 / (p : ℝ))
      _ ≤ (∑ _i : Finset.range k,
            ENNReal.ofReal (2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))))) ^ (1 / (p : ℝ)) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = ENNReal.ofReal (((k : ℝ) * (2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))))) ^
            (1 / (p : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_range,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (K₀ * √((k : ℝ) * d)) := ENNReal.ofReal_le_ofReal <| by
          have hexp : (((k : ℝ) * d) ^ (l + 1)) ^ (1 / (p : ℝ)) = √((k : ℝ) * d) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
            congr 1; dsimp [p]; push_cast; field_simp
          calc ((k : ℝ) * (2 ^ p * (B ^ p * ((l : ℝ) * (d + 2 * (k : ℝ)⁻¹))))) ^ (1 / (p : ℝ))
            _ ≤ (2 ^ p * (3 * ((l : ℝ) + 1) ^ (p + 1)) * ((k : ℝ) * d) ^ (l + 1)) ^
                  (1 / (p : ℝ)) := Real.rpow_le_rpow (by positivity) hBp_le (by positivity)
            _ = (2 ^ p : ℝ) ^ (1 / (p : ℝ)) *
                  (3 * ((l : ℝ) + 1) ^ (p + 1)) ^ (1 / (p : ℝ)) *
                  (((k : ℝ) * d) ^ (l + 1)) ^ (1 / (p : ℝ)) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]
            _ = 2 * (3 * ((l : ℝ) + 1) ^ (p + 1)) ^ (1 / (p : ℝ)) * √((k : ℝ) * d) := by
                rw [hexp, ← Real.rpow_natCast 2 p, ← Real.rpow_mul zero_le_two,
                  mul_one_div_cancel hp_pos.ne', Real.rpow_one]
            _ ≤ K₀ * √((k : ℝ) * d) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hros := eLpNorm_sum_le_rosenthalConst hp2 hξ_indep (s := Finset.univ)
    (fun i _ ↦ hξ_mean i) (fun i _ ↦ hξ_Lp i _)
  have hR_eq : rosenthalConst (p : ℝ) = ENNReal.ofReal R :=
    (ENNReal.ofReal_toReal (rosenthalConst_lt_top hp2).ne).symm
  have hsum_bound : eLpNorm (fun ω ↦ ∑ i : Finset.range k, ξ i ω) (ENNReal.ofReal (p : ℝ)) P ≤
      ENNReal.ofReal (R * K₀ * √((k : ℝ) * d)) := by
    refine hros.trans ?_
    rw [hR_eq, mul_assoc, ENNReal.ofReal_mul hR_nn]
    exact mul_le_mul_of_nonneg_left (max_le hL2_sum hLp_sum) bot_le
  let Zdiff : Ω → ℝ := fun ω ↦
    cubeMultilinearInterp k (cubeEmpiricalProcess k U (cubeCdf μ₀) ω) x -
      cubeMultilinearInterp k (cubeEmpiricalProcess k U (cubeCdf μ₀) ω) y
  have hZdiff_eq : Zdiff = (√(k : ℝ))⁻¹ • fun ω ↦ ∑ i : Finset.range k, ξ i ω :=
    funext hinterp_diff
  have hZdiff_Lp : MemLp Zdiff (ENNReal.ofReal (p : ℝ)) P := by
    rw [hZdiff_eq]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hξ_Lp i _).const_smul (√(k : ℝ))⁻¹
  have hZdiff_eLp : eLpNorm Zdiff (ENNReal.ofReal (p : ℝ)) P ≤ ENNReal.ofReal (R * K₀ * √d) := by
    rw [hZdiff_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
    calc ENNReal.ofReal (√(k : ℝ))⁻¹ *
          eLpNorm (fun ω ↦ ∑ i : Finset.range k, ξ i ω) (ENNReal.ofReal (p : ℝ)) P
      _ ≤ ENNReal.ofReal (√(k : ℝ))⁻¹ * ENNReal.ofReal (R * K₀ * √((k : ℝ) * d)) :=
          mul_le_mul_of_nonneg_left hsum_bound bot_le
      _ = ENNReal.ofReal (R * K₀ * √d) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_mul hk_r.le]
          congr 1; field_simp [(Real.sqrt_ne_zero'.mpr hk_r)]
  have hpow := ENNReal.rpow_le_rpow hZdiff_eLp hp_pos.le
  rw [eLpNorm_rpow_eq_ofReal_integral hp_pos hZdiff_Lp,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at hpow
  have h_int_eq : ∫ ω, ‖Zdiff ω‖ ^ (p : ℝ) ∂P = ∫ ω, |Zdiff ω| ^ p ∂P :=
    integral_congr_ae <| ae_of_all _ fun ω ↦ by
      change ‖Zdiff ω‖ ^ (p : ℝ) = |Zdiff ω| ^ p; rw [Real.rpow_natCast, Real.norm_eq_abs]
  have hd_pow : (R * K₀ * √d) ^ (p : ℝ) = (R * K₀) ^ p * d ^ (l + 1) := by
    rw [Real.rpow_natCast, mul_pow, show p = 2 * (l + 1) from rfl, pow_mul, pow_mul,
      Real.sq_sqrt hd_nn]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_int_eq ▸ hd_pow ▸ hpow)
  exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))

end RosenthalMoments

end ProbabilityTheory
