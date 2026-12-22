/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Positivity

/-!
# Discrete Divergence Flows on Integer Lattices: Box Kernels and Dyadic Construction

Constructive realization under standard Lean axioms of the coordinatewise tensor-product dyadic
discrete divergence flow `Ψ_ℓ` (`latticeFlow`) on `ℤ^d` (`Fin d → ℤ`) connecting the Dirac mass
`δ₀` to the uniform box kernel `p_ℓ` (`boxUniform`), together with the self-convolved box kernel
`q_ℓ = p_ℓ * p_ℓ` (`boxUniformConv`), the Jara–Menezes dimension-dependent `L²` flow gauge
`g_d(ℓ)` (`jaraMenezesGauge`), exact divergence identities, compact support inside nonnegative
lattice boxes, and dyadic-shell pointwise decay bounds.

## Main declarations

In `namespace ProbabilityTheory`:
- **Lattice geometry and box kernels**: `latticeBasis`, `latticeBlock`, `boxUniform`,
  `boxUniformConv`, `jaraMenezesGauge`, `flowDiv`, with cardinality, translation inclusion
  `image_add_latticeBlock_subset`, support, nonnegativity, mass-one, and pointwise upper-bound
  lemmas.
- **Coordinatewise dyadic tensor-product flow**: `boxUniform1D`, `flow1D`, `flow1D_closed_form`,
  `boxStepFlowDir`, `boxStepFlow`, and `latticeFlow` (`Ψ_ℓ`), satisfying antisymmetry, forward-bond
  nonnegativity, exact divergence
  `flowDiv (latticeFlow d ℓ) x = (if x = 0 then 1 else 0) - boxUniform d ℓ x`, support inside
  `latticeBlock d ℓ`, and dyadic-shell pointwise decay `latticeFlow_le_shell_sum` /
  `latticeFlow_le_full_sum`.

## References

* Florent Barret, Niccolo Torri, *Hydrodynamic limit of the Schelling model with spontaneous
  Glauber and Kawasaki dynamics*, arXiv:2302.09866 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-! ### 1. Lattice Basis, Nonnegative Boxes, Box Kernels, and Divergence -/

section LatticeKernels

/-- The `k`-th standard unit basis vector `e_k` in `ℤ^d` (`Fin d → ℤ`). -/
def latticeBasis {d : ℕ} (k : Fin d) : Fin d → ℤ :=
  Pi.single k 1

/-- Definitional expansion of `latticeBasis`. -/
theorem latticeBasis_def {d : ℕ} (k : Fin d) :
    latticeBasis k = Pi.single k 1 := rfl

@[simp, grind =]
theorem latticeBasis_apply {d : ℕ} (k j : Fin d) :
    latticeBasis k j = if j = k then 1 else 0 := by
  simp [latticeBasis, Pi.single_apply]

/-- Coordinate `k` of `latticeBasis k` equals `1`. -/
@[grind =]
theorem latticeBasis_self {d : ℕ} (k : Fin d) :
    latticeBasis k k = 1 := by simp

/-- Coordinate `j` of `latticeBasis k` vanishes whenever `j ≠ k`. -/
theorem latticeBasis_ne {d : ℕ} {k j : Fin d} (h : j ≠ k) :
    latticeBasis k j = 0 := by simp [h]

@[simp]
theorem latticeBasis_ne_zero {d : ℕ} (k : Fin d) :
    latticeBasis k ≠ 0 := fun h ↦ by
  have := congrFun h k; simp at this

/-- Distinct coordinate indices yield distinct standard basis vectors in `Fin d → ℤ`. -/
theorem latticeBasis_injective (d : ℕ) :
    Function.Injective (latticeBasis (d := d)) := by
  intro k j hkj
  have h := congrFun hkj k
  simp only [latticeBasis_self, latticeBasis_apply] at h
  by_contra hne; simp [hne] at h

/-- The nonnegative lattice box `Λ_ℓ = {0, ..., ℓ - 1}^d` in `Fin d → ℤ`. -/
def latticeBlock (d ℓ : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) (ℓ : ℤ)

/-- Definitional expansion of `latticeBlock`. -/
theorem latticeBlock_def (d ℓ : ℕ) :
    latticeBlock d ℓ = Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) (ℓ : ℤ) := rfl

@[simp, grind =]
theorem mem_latticeBlock {d ℓ : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeBlock d ℓ ↔ ∀ j : Fin d, 0 ≤ x j ∧ x j < (ℓ : ℤ) := by
  simp [latticeBlock, Fintype.mem_piFinset, Finset.mem_Ico]

@[simp, grind =]
theorem card_latticeBlock (d ℓ : ℕ) :
    (latticeBlock d ℓ).card = ℓ ^ d := by
  rw [latticeBlock, Fintype.card_piFinset_const, Int.card_Ico]; simp

/-- Nonnegative lattice boxes `latticeBlock d ℓ` are monotone in the side length `ℓ`. -/
theorem latticeBlock_mono {d m n : ℕ} (hmn : m ≤ n) :
    latticeBlock d m ⊆ latticeBlock d n := fun _ hx ↦
  mem_latticeBlock.mpr fun j ↦
    ⟨(mem_latticeBlock.mp hx j).1,
      lt_of_lt_of_le (mem_latticeBlock.mp hx j).2 (Int.ofNat_le.mpr hmn)⟩

/-- The origin `0` belongs to `latticeBlock d ℓ` whenever `1 ≤ ℓ`. -/
theorem zero_mem_latticeBlock {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (0 : Fin d → ℤ) ∈ latticeBlock d ℓ :=
  mem_latticeBlock.mpr fun _ ↦ ⟨le_rfl, by simp only [Pi.zero_apply]; omega⟩

/-- The uniform probability kernel `p_ℓ` supported on `Λ_ℓ = {0, ..., ℓ - 1}^d`. -/
def boxUniform (d ℓ : ℕ) (x : Fin d → ℤ) : ℝ :=
  if x ∈ latticeBlock d ℓ then ((ℓ : ℝ) ^ d)⁻¹ else 0

/-- Definitional expansion of `boxUniform`. -/
theorem boxUniform_def (d ℓ : ℕ) (x : Fin d → ℤ) :
    boxUniform d ℓ x = if x ∈ latticeBlock d ℓ then ((ℓ : ℝ) ^ d)⁻¹ else 0 := rfl

@[simp, grind =]
theorem boxUniform_of_mem {d ℓ : ℕ} {x : Fin d → ℤ} (hx : x ∈ latticeBlock d ℓ) :
    boxUniform d ℓ x = ((ℓ : ℝ) ^ d)⁻¹ := by simp [boxUniform, hx]

@[simp, grind =]
theorem boxUniform_of_not_mem {d ℓ : ℕ} {x : Fin d → ℤ} (hx : x ∉ latticeBlock d ℓ) :
    boxUniform d ℓ x = 0 := by simp [boxUniform, hx]

/-- Nonnegativity of the uniform box kernel `boxUniform d ℓ`. -/
theorem boxUniform_nonneg (d ℓ : ℕ) (x : Fin d → ℤ) : 0 ≤ boxUniform d ℓ x := by
  rw [boxUniform_def]; split_ifs <;> positivity

/-- Pointwise upper bound `boxUniform d ℓ x ≤ ℓ^(-d)`. -/
theorem boxUniform_le_inv_pow (d ℓ : ℕ) (x : Fin d → ℤ) :
    boxUniform d ℓ x ≤ ((ℓ : ℝ) ^ d)⁻¹ := by
  rw [boxUniform_def]; split_ifs <;> [exact le_rfl; positivity]

/-- For `ℓ = 1`, `boxUniform d 1` is the Dirac mass `δ₀`. -/
theorem boxUniform_one (d : ℕ) (x : Fin d → ℤ) :
    boxUniform d 1 x = if x = 0 then 1 else 0 := by
  have hx : x ∈ latticeBlock d 1 ↔ x = 0 := by
    rw [mem_latticeBlock, funext_iff]
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · have ⟨h0, h1⟩ := h j; simp only [Pi.zero_apply]; omega
    · rw [h j]; simp
  rw [boxUniform_def, if_congr hx rfl rfl]; simp

/-- The uniform box kernel `p_ℓ` has total mass `1` on `Λ_ℓ` for every `ℓ ≥ 1`. -/
theorem sum_boxUniform {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ x ∈ latticeBlock d ℓ, boxUniform d ℓ x = 1 := by
  rw [Finset.sum_congr rfl fun _ hx ↦ boxUniform_of_mem hx, Finset.sum_const,
    card_latticeBlock, nsmul_eq_mul, Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega)))

/-- Self-convolution `q_ℓ = p_ℓ * p_ℓ` of the uniform box kernel on `ℤ^d`. -/
def boxUniformConv (d ℓ : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ y ∈ latticeBlock d ℓ, boxUniform d ℓ y * boxUniform d ℓ (x - y)

/-- Definitional expansion of `boxUniformConv`. -/
theorem boxUniformConv_def (d ℓ : ℕ) (x : Fin d → ℤ) :
    boxUniformConv d ℓ x =
      ∑ y ∈ latticeBlock d ℓ, boxUniform d ℓ y * boxUniform d ℓ (x - y) := rfl

/-- Nonnegativity of the self-convolved box kernel `boxUniformConv d ℓ`. -/
theorem boxUniformConv_nonneg (d ℓ : ℕ) (x : Fin d → ℤ) : 0 ≤ boxUniformConv d ℓ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (boxUniform_nonneg _ _ _) (boxUniform_nonneg _ _ _)

/-- Pointwise upper bound `q_ℓ(x) ≤ ℓ^(-d)` for all `ℓ ≥ 1`. -/
theorem boxUniformConv_le {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin d → ℤ) :
    boxUniformConv d ℓ x ≤ ((ℓ : ℝ) ^ d)⁻¹ := by
  calc
    boxUniformConv d ℓ x
        ≤ ∑ y ∈ latticeBlock d ℓ, boxUniform d ℓ y * ((ℓ : ℝ) ^ d)⁻¹ :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (boxUniform_le_inv_pow d ℓ (x - y))
              (boxUniform_nonneg d ℓ y)
    _ = (∑ y ∈ latticeBlock d ℓ, boxUniform d ℓ y) * ((ℓ : ℝ) ^ d)⁻¹ :=
          (Finset.sum_mul _ _ _).symm
    _ = ((ℓ : ℝ) ^ d)⁻¹ := by rw [sum_boxUniform hℓ, one_mul]

/-- Translating `Λ_ℓ` by any `y ∈ Λ_ℓ` lands inside `Λ_{2ℓ - 1}`. -/
theorem image_add_latticeBlock_subset {d ℓ : ℕ} {y : Fin d → ℤ}
    (hy : y ∈ latticeBlock d ℓ) :
    (latticeBlock d ℓ).image (fun z ↦ z + y) ⊆ latticeBlock d (2 * ℓ - 1) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
  rw [mem_latticeBlock] at hy hz ⊢
  intro j; have := hy j; have := hz j; simp only [Pi.add_apply]; omega

/-- The self-convolution `q_ℓ` vanishes outside `Λ_{2ℓ - 1}`. -/
theorem boxUniformConv_eq_zero_of_not_mem {d ℓ : ℕ} {x : Fin d → ℤ}
    (hx : x ∉ latticeBlock d (2 * ℓ - 1)) :
    boxUniformConv d ℓ x = 0 := by
  rw [boxUniformConv_def]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hxy : x - y ∉ latticeBlock d ℓ := fun hmem ↦
    hx (image_add_latticeBlock_subset hy (Finset.mem_image.mpr ⟨x - y, hmem, sub_add_cancel x y⟩))
  rw [boxUniform_of_not_mem hxy, mul_zero]

/-- Total mass of `q_ℓ = p_ℓ * p_ℓ` on `Λ_{2ℓ - 1}` equals `1` for every `ℓ ≥ 1`. -/
theorem sum_boxUniformConv {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ x ∈ latticeBlock d (2 * ℓ - 1), boxUniformConv d ℓ x = 1 := by
  simp_rw [boxUniformConv_def]
  rw [Finset.sum_comm]
  have hinner : ∀ y ∈ latticeBlock d ℓ,
      ∑ x ∈ latticeBlock d (2 * ℓ - 1), boxUniform d ℓ y * boxUniform d ℓ (x - y) =
        boxUniform d ℓ y := fun y hy ↦ by
    rw [← Finset.mul_sum]
    suffices ∑ x ∈ latticeBlock d (2 * ℓ - 1), boxUniform d ℓ (x - y) = 1 by rw [this, mul_one]
    rw [← Finset.sum_subset (image_add_latticeBlock_subset hy)]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]
      simp_rw [add_sub_cancel_right]; exact sum_boxUniform hℓ
    · intro x _ hxnot
      exact boxUniform_of_not_mem fun hmem ↦
        hxnot (Finset.mem_image.mpr ⟨x - y, hmem, sub_add_cancel x y⟩)
  rw [Finset.sum_congr rfl hinner, sum_boxUniform hℓ]

/-- The Jara–Menezes dimension-dependent `L²` flow gauge `g_d(ℓ)`:
`ℓ` for `d = 1`, `1 + log(max(1, ℓ))` for `d = 2`, and `1` for `d ≥ 3`. -/
def jaraMenezesGauge (d ℓ : ℕ) : ℝ :=
  if d = 1 then (ℓ : ℝ) else if d = 2 then 1 + Real.log (max 1 (ℓ : ℝ)) else 1

/-- Definitional expansion of `jaraMenezesGauge`. -/
theorem jaraMenezesGauge_def (d ℓ : ℕ) :
    jaraMenezesGauge d ℓ =
      if d = 1 then (ℓ : ℝ) else if d = 2 then 1 + Real.log (max 1 (ℓ : ℝ)) else 1 := rfl

@[simp, grind =]
theorem jaraMenezesGauge_one (ℓ : ℕ) : jaraMenezesGauge 1 ℓ = (ℓ : ℝ) := by
  simp [jaraMenezesGauge]

@[simp, grind =]
theorem jaraMenezesGauge_two (ℓ : ℕ) :
    jaraMenezesGauge 2 ℓ = 1 + Real.log (max 1 (ℓ : ℝ)) := by simp [jaraMenezesGauge]

/-- For `d ≥ 3`, the Jara–Menezes flow gauge `jaraMenezesGauge d ℓ` is identically `1`. -/
theorem jaraMenezesGauge_of_three_le {d : ℕ} (hd : 3 ≤ d) (ℓ : ℕ) :
    jaraMenezesGauge d ℓ = 1 := by
  have h1 : d ≠ 1 := by omega
  have h2 : d ≠ 2 := by omega
  simp [jaraMenezesGauge, h1, h2]

/-- Strict positivity of `jaraMenezesGauge d ℓ` for every `1 ≤ ℓ`. -/
theorem jaraMenezesGauge_pos {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < jaraMenezesGauge d ℓ := by
  rw [jaraMenezesGauge_def]
  split_ifs
  · positivity
  · linarith [Real.log_nonneg (le_max_left (1 : ℝ) (ℓ : ℝ))]
  · positivity

/-- Discrete divergence of a nearest-neighbor lattice flow `Φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ`. -/
def flowDiv {d : ℕ} (Φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ k : Fin d, (Φ x (x + latticeBasis k) - Φ (x - latticeBasis k) x)

/-- Definitional expansion of `flowDiv`. -/
theorem flowDiv_def {d : ℕ} (Φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    flowDiv Φ x = ∑ k : Fin d, (Φ x (x + latticeBasis k) - Φ (x - latticeBasis k) x) := rfl

@[simp, grind =]
theorem flowDiv_zero {d : ℕ} (x : Fin d → ℤ) :
    flowDiv (d := d) (fun _ _ ↦ 0) x = 0 := by simp [flowDiv]

/-- Additivity of the discrete divergence operator `flowDiv`. -/
theorem flowDiv_add {d : ℕ} (Φ Ψ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    flowDiv (fun u v ↦ Φ u v + Ψ u v) x = flowDiv Φ x + flowDiv Ψ x := by
  simp only [flowDiv_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-sum linearity of the discrete divergence operator `flowDiv`. -/
theorem flowDiv_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (Φ : ι → (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    flowDiv (fun u v ↦ ∑ i ∈ s, Φ i u v) x = ∑ i ∈ s, flowDiv (Φ i) x := by
  simp only [flowDiv_def, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]

/-- Right scalar homogeneity of the discrete divergence operator `flowDiv`. -/
theorem flowDiv_mul_const {d : ℕ} (Φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (c : ℝ) (x : Fin d → ℤ) :
    flowDiv (fun u v ↦ Φ u v * c) x = flowDiv Φ x * c := by
  simp only [flowDiv_def, Finset.sum_mul, sub_mul]

end LatticeKernels

/-! ### 2. One-Dimensional Monotone Flow and Tensor-Product Dyadic Steps -/

section DyadicFlow

/-- One-dimensional uniform kernel `p_n^{(1)}(a)` supported on `{0, ..., n - 1}`. -/
def boxUniform1D (n : ℕ) (a : ℤ) : ℝ :=
  if 0 ≤ a ∧ a < (n : ℤ) then (n : ℝ)⁻¹ else 0

/-- Definitional expansion of `boxUniform1D`. -/
theorem boxUniform1D_def (n : ℕ) (a : ℤ) :
    boxUniform1D n a = if 0 ≤ a ∧ a < (n : ℤ) then (n : ℝ)⁻¹ else 0 := rfl

@[simp, grind =]
theorem boxUniform1D_of_mem {n : ℕ} {a : ℤ} (h0 : 0 ≤ a) (hn : a < (n : ℤ)) :
    boxUniform1D n a = (n : ℝ)⁻¹ := by simp [boxUniform1D, h0, hn]

/-- `boxUniform1D n a` vanishes outside `{0, ..., n - 1}`. -/
theorem boxUniform1D_of_not_mem {n : ℕ} {a : ℤ} (ha : ¬ (0 ≤ a ∧ a < (n : ℤ))) :
    boxUniform1D n a = 0 := by simp [boxUniform1D, ha]

/-- Nonnegativity of `boxUniform1D n a`. -/
theorem boxUniform1D_nonneg (n : ℕ) (a : ℤ) : 0 ≤ boxUniform1D n a := by
  rw [boxUniform1D_def]; split_ifs <;> positivity

/-- Pointwise upper bound `boxUniform1D n a ≤ n⁻¹`. -/
theorem boxUniform1D_le_inv (n : ℕ) (a : ℤ) : boxUniform1D n a ≤ (n : ℝ)⁻¹ := by
  rw [boxUniform1D_def]; split_ifs <;> [exact le_rfl; positivity]

/-- Product of `boxUniform1D` over all coordinates reproduces `boxUniform`. -/
theorem prod_boxUniform1D (d n : ℕ) (x : Fin d → ℤ) :
    ∏ j : Fin d, boxUniform1D n (x j) = boxUniform d n x := by
  by_cases hx : x ∈ latticeBlock d n
  · rw [boxUniform_of_mem hx]
    have hterm : ∀ j : Fin d, boxUniform1D n (x j) = (n : ℝ)⁻¹ := fun j ↦
      boxUniform1D_of_mem (mem_latticeBlock.mp hx j).1 (mem_latticeBlock.mp hx j).2
    simp [hterm]
  · rw [boxUniform_of_not_mem hx]
    rw [mem_latticeBlock] at hx; push Not at hx
    rcases hx with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (boxUniform1D_of_not_mem fun h ↦ not_lt.mpr (hj h.1) h.2)

/-- Sum of `boxUniform1D n` over `{0, ..., n - 1}` equals `1` for `n ≥ 1`. -/
theorem sum_boxUniform1D {n : ℕ} (hn : 1 ≤ n) :
    ∑ b ∈ Finset.Ico (0 : ℤ) (n : ℤ), boxUniform1D n b = 1 := by
  have hterm : ∀ b ∈ Finset.Ico (0 : ℤ) (n : ℤ), boxUniform1D n b = (n : ℝ)⁻¹ := fun _ hb ↦
    boxUniform1D_of_mem (Finset.mem_Ico.mp hb).1 (Finset.mem_Ico.mp hb).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- One-dimensional monotone flow transporting `p_m^{(1)}` to `p_n^{(1)}` along directed bonds
`a → a + 1`. -/
def flow1D (m n : ℕ) (a : ℤ) : ℝ :=
  if 0 ≤ a ∧ a < (n : ℤ) then
    ∑ b ∈ Finset.Icc (0 : ℤ) a, (boxUniform1D m b - boxUniform1D n b)
  else 0

/-- Definitional expansion of `flow1D`. -/
theorem flow1D_def (m n : ℕ) (a : ℤ) :
    flow1D m n a =
      if 0 ≤ a ∧ a < (n : ℤ) then
        ∑ b ∈ Finset.Icc (0 : ℤ) a, (boxUniform1D m b - boxUniform1D n b)
      else 0 := rfl

/-- Closed-form expression for `flow1D m n a` when `1 ≤ m` and `0 ≤ a < n`. -/
theorem flow1D_closed_form {m n : ℕ} (hm : 1 ≤ m) {a : ℤ}
    (ha0 : 0 ≤ a) (han : a < (n : ℤ)) :
    flow1D m n a = min 1 (((a + 1 : ℤ) : ℝ) * (m : ℝ)⁻¹) - ((a + 1 : ℤ) : ℝ) * (n : ℝ)⁻¹ := by
  have hcast_toNat : (((a + 1).toNat : ℕ) : ℝ) = ((a + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ a + 1 by omega)
  rw [flow1D_def, ite_eq_left ⟨ha0, han⟩, Finset.sum_sub_distrib]
  have hsum_n : ∑ b ∈ Finset.Icc (0 : ℤ) a, boxUniform1D n b = ((a + 1 : ℤ) : ℝ) * (n : ℝ)⁻¹ := by
    have hterm : ∀ b ∈ Finset.Icc (0 : ℤ) a, boxUniform1D n b = (n : ℝ)⁻¹ := fun _ hb ↦
      boxUniform1D_of_mem (Finset.mem_Icc.mp hb).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 han)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc, sub_zero, nsmul_eq_mul,
      hcast_toNat]
  have hsum_m : ∑ b ∈ Finset.Icc (0 : ℤ) a, boxUniform1D m b =
      min 1 (((a + 1 : ℤ) : ℝ) * (m : ℝ)⁻¹) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases ham : a < (m : ℤ)
    · have hterm : ∀ b ∈ Finset.Icc (0 : ℤ) a, boxUniform1D m b = (m : ℝ)⁻¹ := fun _ hb ↦
        boxUniform1D_of_mem (Finset.mem_Icc.mp hb).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 ham)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Icc, sub_zero, nsmul_eq_mul,
        hcast_toNat]
      have hle1 : ((a + 1 : ℤ) : ℝ) * (m : ℝ)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hmpos, one_mul]
        exact_mod_cast (show a + 1 ≤ (m : ℤ) by omega)
      exact (min_eq_right hle1).symm
    · have hsub : Finset.Ico (0 : ℤ) (m : ℤ) ⊆ Finset.Icc (0 : ℤ) a := fun _ hb ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hb).1, by have := (Finset.mem_Ico.mp hb).2; omega⟩
      rw [← Finset.sum_subset hsub]
      · rw [sum_boxUniform1D hm]
        have hge1 : 1 ≤ ((a + 1 : ℤ) : ℝ) * (m : ℝ)⁻¹ := by
          rw [le_mul_inv_iff₀ hmpos, one_mul]
          exact_mod_cast (show (m : ℤ) ≤ a + 1 by omega)
        exact (min_eq_left hge1).symm
      · intro _ _ hbnot
        exact boxUniform1D_of_not_mem fun h ↦ hbnot (Finset.mem_Ico.mpr h)
  rw [hsum_m, hsum_n]

/-- For `1 ≤ m ≤ n`, `flow1D m n a` is nonnegative everywhere. -/
theorem flow1D_nonneg {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : ℤ) : 0 ≤ flow1D m n a := by
  by_cases ha : 0 ≤ a ∧ a < (n : ℤ)
  · rw [flow1D_closed_form hm ha.1 ha.2, sub_nonneg]
    have ha1 : (0 : ℝ) ≤ ((a + 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ a + 1 by omega)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmn)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine le_min ?_ (mul_le_mul_of_nonneg_left (inv_anti₀ hmpos (Nat.cast_le.mpr hmn)) ha1)
    rw [mul_inv_le_iff₀ hnpos, one_mul]
    exact_mod_cast (show a + 1 ≤ (n : ℤ) by omega)
  · simp [flow1D_def, ha]

/-- For `1 ≤ m`, `flow1D m n a ≤ 1` everywhere. -/
theorem flow1D_le_one {m n : ℕ} (hm : 1 ≤ m) (a : ℤ) : flow1D m n a ≤ 1 := by
  by_cases ha : 0 ≤ a ∧ a < (n : ℤ)
  · rw [flow1D_closed_form hm ha.1 ha.2]
    have ha1 : (0 : ℝ) ≤ ((a + 1 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ a + 1 by omega)
    have hterm : 0 ≤ ((a + 1 : ℤ) : ℝ) * (n : ℝ)⁻¹ := by positivity
    linarith [min_le_left (1 : ℝ) (((a + 1 : ℤ) : ℝ) * (m : ℝ)⁻¹)]
  · simp [flow1D_def, ha]

/-- `flow1D m n a` vanishes whenever `a < 0` or `a ≥ n - 1` (for `1 ≤ m ≤ n`). -/
theorem flow1D_eq_zero_of_not_mem {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {a : ℤ}
    (ha : a < 0 ∨ (n : ℤ) - 1 ≤ a) : flow1D m n a = 0 := by
  rcases ha with hlt | hge
  · have hneg : ¬ (0 ≤ a ∧ a < (n : ℤ)) := by omega
    simp [flow1D_def, hneg]
  · by_cases hlt' : a < (n : ℤ)
    · have haeq : a = (n : ℤ) - 1 := by omega
      rw [flow1D_closed_form hm (by omega) hlt', haeq]
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmn)
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hcast : (((n : ℤ) - 1 + 1 : ℤ) : ℝ) = (n : ℝ) := by push_cast; ring
      rw [hcast, mul_inv_cancel₀ hnpos.ne']
      have hge1 : 1 ≤ (n : ℝ) * (m : ℝ)⁻¹ := by
        rw [le_mul_inv_iff₀ hmpos, one_mul]; exact Nat.cast_le.mpr hmn
      rw [min_eq_left hge1, sub_self]
    · have hneg : ¬ (0 ≤ a ∧ a < (n : ℤ)) := by omega
      simp [flow1D_def, hneg]

/-- Exact one-dimensional divergence identity `flow1D m n a - flow1D m n (a - 1) =
boxUniform1D m a - boxUniform1D n a` for `1 ≤ m ≤ n`. -/
theorem flow1D_sub_pred {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : ℤ) :
    flow1D m n a - flow1D m n (a - 1) = boxUniform1D m a - boxUniform1D n a := by
  by_cases ha0 : a < 0
  · rw [flow1D_eq_zero_of_not_mem hm hmn (Or.inl ha0),
      flow1D_eq_zero_of_not_mem hm hmn (Or.inl (by omega)),
      boxUniform1D_of_not_mem (by omega), boxUniform1D_of_not_mem (by omega)]
  · by_cases han : (n : ℤ) ≤ a
    · rw [flow1D_eq_zero_of_not_mem hm hmn (Or.inr (by omega)),
        flow1D_eq_zero_of_not_mem hm hmn (Or.inr (by omega)),
        boxUniform1D_of_not_mem (by omega), boxUniform1D_of_not_mem (by omega)]
    · by_cases ha_eq : a = 0
      · subst ha_eq
        have hmem : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (n : ℤ) := ⟨le_rfl, by omega⟩
        rw [flow1D_def, ite_eq_left hmem,
          flow1D_eq_zero_of_not_mem hm hmn (Or.inl (by omega)), sub_zero]
        simp
      · have h1 : 0 ≤ a ∧ a < (n : ℤ) := by omega
        have h2 : 0 ≤ a - 1 ∧ a - 1 < (n : ℤ) := by omega
        rw [flow1D_def, ite_eq_left h1, flow1D_def, ite_eq_left h2]
        have hinsert : Finset.Icc (0 : ℤ) a = insert a (Finset.Icc (0 : ℤ) (a - 1)) := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : a ∉ Finset.Icc (0 : ℤ) (a - 1) := by simp only [Finset.mem_Icc]; omega
        rw [hinsert, Finset.sum_insert hnotmem]; ring

/-- Directed `d`-dimensional coordinate-by-coordinate tensor-product scale-step flow along
coordinate `r : Fin d` transporting `boxUniform d m` to `boxUniform d n`. -/
def boxStepFlowDir (d m n : ℕ) (x : Fin d → ℤ) (r : Fin d) : ℝ :=
  (∏ j ∈ Finset.univ.filter (· < r), boxUniform1D n (x j)) *
    (∏ j ∈ Finset.univ.filter (r < ·), boxUniform1D m (x j)) *
    flow1D m n (x r)

/-- Definitional expansion of `boxStepFlowDir`. -/
theorem boxStepFlowDir_def (d m n : ℕ) (x : Fin d → ℤ) (r : Fin d) :
    boxStepFlowDir d m n x r =
      (∏ j ∈ Finset.univ.filter (· < r), boxUniform1D n (x j)) *
        (∏ j ∈ Finset.univ.filter (r < ·), boxUniform1D m (x j)) *
        flow1D m n (x r) := rfl

/-- Nonnegativity of `boxStepFlowDir d m n x r` for `1 ≤ m ≤ n`. -/
theorem boxStepFlowDir_nonneg {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (x : Fin d → ℤ) (r : Fin d) : 0 ≤ boxStepFlowDir d m n x r :=
  mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ boxUniform1D_nonneg _ _)
      (Finset.prod_nonneg fun _ _ ↦ boxUniform1D_nonneg _ _))
    (flow1D_nonneg hm hmn _)

/-- Support of `boxStepFlowDir`: vanishes unless both `x` and `x + e_r` lie in `Λ_n`. -/
theorem boxStepFlowDir_eq_zero_of_not_mem {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {x : Fin d → ℤ} {r : Fin d}
    (hx : ¬ (x ∈ latticeBlock d n ∧ x + latticeBasis r ∈ latticeBlock d n)) :
    boxStepFlowDir d m n x r = 0 := by
  by_cases hxr : 0 ≤ x r ∧ x r < (n : ℤ) - 1
  · have hother : ∃ j : Fin d, j ≠ r ∧ ¬ (0 ≤ x j ∧ x j < (n : ℤ)) := by
      by_contra hall; push Not at hall; apply hx
      refine ⟨mem_latticeBlock.mpr fun j ↦ ?_, mem_latticeBlock.mpr fun j ↦ ?_⟩
      · by_cases hjr : j = r
        · subst hjr; exact ⟨hxr.1, by omega⟩
        · exact hall j hjr
      · simp only [Pi.add_apply, latticeBasis_apply]
        by_cases hjr : j = r
        · subst hjr; simp only [↓reduceIte]; omega
        · simp only [hjr, ↓reduceIte, add_zero]; exact hall j hjr
    rcases hother with ⟨j, hjr, hxj⟩
    rw [boxStepFlowDir_def]
    rcases lt_or_gt_of_ne hjr with hlt | hgt
    · rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        (boxUniform1D_of_not_mem hxj), zero_mul, zero_mul]
    · have hxj_m : ¬ (0 ≤ x j ∧ x j < (m : ℤ)) := fun h ↦
        hxj ⟨h.1, lt_of_lt_of_le h.2 (Int.ofNat_le.mpr hmn)⟩
      rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
        (boxUniform1D_of_not_mem hxj_m), mul_zero, zero_mul]
  · rw [boxStepFlowDir_def, flow1D_eq_zero_of_not_mem hm hmn (by omega), mul_zero]

/-- Pointwise upper bound `boxStepFlowDir d m n x r ≤ m^(-(d - 1))` for `1 ≤ m ≤ n`. -/
theorem boxStepFlowDir_le {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (x : Fin d → ℤ) (r : Fin d) :
    boxStepFlowDir d m n x r ≤ ((m : ℝ) ^ (d - 1))⁻¹ := by
  rw [boxStepFlowDir_def]
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv : (n : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hmpos (Nat.cast_le.mpr hmn)
  have h1 : ∏ j ∈ Finset.univ.filter (· < r), boxUniform1D n (x j) ≤
      ((m : ℝ)⁻¹) ^ (Finset.univ.filter (· < r)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ ↦ boxUniform1D_nonneg n (x j))
      fun j _ ↦ (boxUniform1D_le_inv n (x j)).trans hinv
  have h2 : ∏ j ∈ Finset.univ.filter (r < ·), boxUniform1D m (x j) ≤
      ((m : ℝ)⁻¹) ^ (Finset.univ.filter (r < ·)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun j _ ↦ boxUniform1D_nonneg m (x j))
      fun j _ ↦ boxUniform1D_le_inv m (x j)
  have hcard : (Finset.univ.filter (· < r)).card + (Finset.univ.filter (r < ·)).card = d - 1 := by
    have hdisj : Disjoint (Finset.univ.filter (· < r)) (Finset.univ.filter (r < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ hlt hgt ↦ lt_asymm hlt hgt
    have hunion : Finset.univ.filter (· < r) ∪ Finset.univ.filter (r < ·) =
        Finset.univ.erase r := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      exact ne_iff_lt_or_gt.symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
  have hprod_nonneg : 0 ≤ (∏ j ∈ Finset.univ.filter (· < r), boxUniform1D n (x j)) *
      (∏ j ∈ Finset.univ.filter (r < ·), boxUniform1D m (x j)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ boxUniform1D_nonneg _ _)
      (Finset.prod_nonneg fun _ _ ↦ boxUniform1D_nonneg _ _)
  calc
    (∏ j ∈ Finset.univ.filter (· < r), boxUniform1D n (x j)) *
        (∏ j ∈ Finset.univ.filter (r < ·), boxUniform1D m (x j)) * flow1D m n (x r)
        ≤ (∏ j ∈ Finset.univ.filter (· < r), boxUniform1D n (x j)) *
            (∏ j ∈ Finset.univ.filter (r < ·), boxUniform1D m (x j)) * 1 :=
          mul_le_mul_of_nonneg_left (flow1D_le_one hm _) hprod_nonneg
    _ = (∏ j ∈ Finset.univ.filter (· < r), boxUniform1D n (x j)) *
          (∏ j ∈ Finset.univ.filter (r < ·), boxUniform1D m (x j)) := mul_one _
    _ ≤ ((m : ℝ)⁻¹) ^ (Finset.univ.filter (· < r)).card *
          ((m : ℝ)⁻¹) ^ (Finset.univ.filter (r < ·)).card :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ boxUniform1D_nonneg _ _) (by positivity)
    _ = ((m : ℝ) ^ (d - 1))⁻¹ := by rw [← pow_add, hcard, inv_pow]

/-- Antisymmetrized nearest-neighbor scale-step flow transporting `boxUniform d m` to
`boxUniform d n`. -/
def boxStepFlow (d m n : ℕ) (x y : Fin d → ℤ) : ℝ :=
  (∑ r : Fin d, if y = x + latticeBasis r then boxStepFlowDir d m n x r else 0) -
    (∑ r : Fin d, if x = y + latticeBasis r then boxStepFlowDir d m n y r else 0)

/-- Definitional expansion of `boxStepFlow`. -/
theorem boxStepFlow_def (d m n : ℕ) (x y : Fin d → ℤ) :
    boxStepFlow d m n x y =
      (∑ r : Fin d, if y = x + latticeBasis r then boxStepFlowDir d m n x r else 0) -
        (∑ r : Fin d, if x = y + latticeBasis r then boxStepFlowDir d m n y r else 0) := rfl

/-- Antisymmetry of the scale-step flow `boxStepFlow d m n`. -/
theorem boxStepFlow_antisymm (d m n : ℕ) (x y : Fin d → ℤ) :
    boxStepFlow d m n y x = -boxStepFlow d m n x y := by
  rw [boxStepFlow_def, boxStepFlow_def, neg_sub]

/-- Evaluation of `boxStepFlow` on a forward directed bond `x → x + e_k`. -/
@[simp, grind =]
theorem boxStepFlow_add_basis (d m n : ℕ) (x : Fin d → ℤ) (k : Fin d) :
    boxStepFlow d m n x (x + latticeBasis k) = boxStepFlowDir d m n x k := by
  rw [boxStepFlow_def]
  have h1 : (∑ r : Fin d, if x + latticeBasis k = x + latticeBasis r then
      boxStepFlowDir d m n x r else 0) = boxStepFlowDir d m n x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk
      have hne : x + latticeBasis k ≠ x + latticeBasis r := fun heq ↦
        hrk (latticeBasis_injective d (add_left_cancel heq)).symm
      simp [hne]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have h2 : (∑ r : Fin d, if x = x + latticeBasis k + latticeBasis r then
      boxStepFlowDir d m n (x + latticeBasis k) r else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : x ≠ x + latticeBasis k + latticeBasis r := fun heq ↦ by
      have hval := congrFun heq k
      simp only [Pi.add_apply, latticeBasis_self, latticeBasis_apply] at hval
      split_ifs at hval <;> omega
    simp [hne]
  rw [h1, h2, sub_zero]

@[simp, grind =]
theorem boxStepFlow_sub_basis (d m n : ℕ) (x : Fin d → ℤ) (k : Fin d) :
    boxStepFlow d m n (x - latticeBasis k) x = boxStepFlowDir d m n (x - latticeBasis k) k := by
  have h := boxStepFlow_add_basis d m n (x - latticeBasis k) k
  rwa [sub_add_cancel] at h

/-- Nonnegativity of `boxStepFlow d m n` on forward directed bonds `x → x + e_k` for
`1 ≤ m ≤ n`. -/
theorem boxStepFlow_nonneg {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (x : Fin d → ℤ) (k : Fin d) : 0 ≤ boxStepFlow d m n x (x + latticeBasis k) := by
  rw [boxStepFlow_add_basis]; exact boxStepFlowDir_nonneg hm hmn x k

/-- Pointwise upper bound `boxStepFlow d m n x (x + e_k) ≤ m^(-(d - 1))` for `1 ≤ m ≤ n`. -/
theorem boxStepFlow_le {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (x : Fin d → ℤ) (k : Fin d) :
    boxStepFlow d m n x (x + latticeBasis k) ≤ ((m : ℝ) ^ (d - 1))⁻¹ := by
  rw [boxStepFlow_add_basis]; exact boxStepFlowDir_le hm hmn x k

/-- Support of `boxStepFlow d m n`: vanishes on forward bond `x → x + e_k` unless both endpoints
belong to `Λ_n` (for `1 ≤ m ≤ n`). -/
theorem boxStepFlow_eq_zero_of_not_mem {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {x : Fin d → ℤ} {k : Fin d}
    (hx : ¬ (x ∈ latticeBlock d n ∧ x + latticeBasis k ∈ latticeBlock d n)) :
    boxStepFlow d m n x (x + latticeBasis k) = 0 := by
  rw [boxStepFlow_add_basis]; exact boxStepFlowDir_eq_zero_of_not_mem hm hmn hx

/-- Exact telescoping divergence
`flowDiv (boxStepFlow d m n) x = boxUniform d m x - boxUniform d n x` for `1 ≤ m ≤ n`. -/
theorem flowDiv_boxStepFlow {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (x : Fin d → ℤ) :
    flowDiv (boxStepFlow d m n) x = boxUniform d m x - boxUniform d n x := by
  rw [flowDiv_def]
  let g : ℕ → ℝ := fun t ↦
    (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < t), boxUniform1D n (x j)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ t ≤ j.val), boxUniform1D m (x j))
  have hterm : ∀ k : Fin d,
      boxStepFlow d m n x (x + latticeBasis k) - boxStepFlow d m n (x - latticeBasis k) x =
        g k.val - g (k.val + 1) := fun k ↦ by
    rw [boxStepFlow_add_basis, boxStepFlow_sub_basis, boxStepFlowDir_def, boxStepFlowDir_def]
    have hlt_eq : ∏ j ∈ Finset.univ.filter (· < k), boxUniform1D n ((x - latticeBasis k) j) =
        ∏ j ∈ Finset.univ.filter (· < k), boxUniform1D n (x j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [ne_of_lt (Finset.mem_filter.mp hj).2]
    have hgt_eq : ∏ j ∈ Finset.univ.filter (k < ·), boxUniform1D m ((x - latticeBasis k) j) =
        ∏ j ∈ Finset.univ.filter (k < ·), boxUniform1D m (x j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [ne_of_gt (Finset.mem_filter.mp hj).2]
    rw [hlt_eq, hgt_eq, ← mul_sub]
    have hxk : (x - latticeBasis k) k = x k - 1 := by simp
    rw [hxk, flow1D_sub_pred hm hmn (x k)]
    have hge_split :
        ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ k.val ≤ j.val), boxUniform1D m (x j) =
          boxUniform1D m (x k) * ∏ j ∈ Finset.univ.filter (k < ·), boxUniform1D m (x j) := by
      have hset : Finset.univ.filter (fun j : Fin d ↦ k.val ≤ j.val) =
          insert k (Finset.univ.filter (k < ·)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff]; omega
      rw [hset, Finset.prod_insert (by simp)]
    have hle_split : ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < k.val + 1),
        boxUniform1D n (x j) =
        boxUniform1D n (x k) * ∏ j ∈ Finset.univ.filter (· < k), boxUniform1D n (x j) := by
      have hset : Finset.univ.filter (fun j : Fin d ↦ j.val < k.val + 1) =
          insert k (Finset.univ.filter (· < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff]; omega
      rw [hset, Finset.prod_insert (by simp)]
    have hlt_f : Finset.univ.filter (fun j : Fin d ↦ j.val < k.val) =
        Finset.univ.filter (· < k) := Finset.filter_congr fun _ _ ↦ Iff.rfl
    have hgt_f : Finset.univ.filter (fun j : Fin d ↦ k.val + 1 ≤ j.val) =
        Finset.univ.filter (k < ·) := Finset.filter_congr fun _ _ ↦ Iff.rfl
    simp only [g, hge_split, hle_split, hlt_f, hgt_f]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
    Fin.sum_univ_eq_sum_range (fun i ↦ g i - g (i + 1)), Finset.sum_range_sub' g d]
  have hg0 : g 0 = boxUniform d m x := by
    simp only [g, Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, one_mul,
      Nat.zero_le, Finset.filter_true, prod_boxUniform1D]
  have hgd : g d = boxUniform d n x := by
    have hlt : Finset.univ.filter (fun j : Fin d ↦ j.val < d) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt
    have hge : Finset.univ.filter (fun j : Fin d ↦ d ≤ j.val) = ∅ :=
      Finset.filter_false_of_mem fun j _ ↦ not_le.mpr j.isLt
    simp only [g, hlt, hge, Finset.prod_empty, mul_one, prod_boxUniform1D]
  rw [hg0, hgd]

/-- Dyadic-telescoping discrete flow `Ψ_ℓ` on `ℤ^d` connecting `δ₀` to `boxUniform d ℓ`. -/
def latticeFlow (d ℓ : ℕ) (x y : Fin d → ℤ) : ℝ :=
  if ℓ = 0 then 0
  else
    (∑ k ∈ Finset.range (Nat.log 2 ℓ), boxStepFlow d (2 ^ k) (2 ^ (k + 1)) x y) +
      boxStepFlow d (2 ^ Nat.log 2 ℓ) ℓ x y

/-- Definitional expansion of `latticeFlow`. -/
theorem latticeFlow_def (d ℓ : ℕ) (x y : Fin d → ℤ) :
    latticeFlow d ℓ x y =
      if ℓ = 0 then 0
      else
        (∑ k ∈ Finset.range (Nat.log 2 ℓ), boxStepFlow d (2 ^ k) (2 ^ (k + 1)) x y) +
          boxStepFlow d (2 ^ Nat.log 2 ℓ) ℓ x y := rfl

@[simp, grind =]
theorem latticeFlow_zero (d : ℕ) (x y : Fin d → ℤ) :
    latticeFlow d 0 x y = 0 := by simp [latticeFlow]

/-- Antisymmetry `Ψ_ℓ(y, x) = -Ψ_ℓ(x, y)`. -/
theorem latticeFlow_antisymm (d ℓ : ℕ) (x y : Fin d → ℤ) :
    latticeFlow d ℓ y x = -latticeFlow d ℓ x y := by
  rw [latticeFlow_def, latticeFlow_def]
  split_ifs
  · simp
  · have hsum : ∑ k ∈ Finset.range (Nat.log 2 ℓ), boxStepFlow d (2 ^ k) (2 ^ (k + 1)) y x =
        -∑ k ∈ Finset.range (Nat.log 2 ℓ), boxStepFlow d (2 ^ k) (2 ^ (k + 1)) x y := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ boxStepFlow_antisymm d (2 ^ k) (2 ^ (k + 1)) x y
    rw [hsum, boxStepFlow_antisymm]; ring

/-- Nonnegativity of `latticeFlow d ℓ` on forward directed bonds `x → x + e_k`. -/
theorem latticeFlow_nonneg (d ℓ : ℕ) (x : Fin d → ℤ) (k : Fin d) :
    0 ≤ latticeFlow d ℓ x (x + latticeBasis k) := by
  rw [latticeFlow_def]
  split_ifs with h0
  · exact le_rfl
  · exact add_nonneg
      (Finset.sum_nonneg fun s _ ↦ boxStepFlow_nonneg (Nat.one_le_pow s 2 (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) x k)
      (boxStepFlow_nonneg (Nat.one_le_pow _ 2 (by norm_num)) (Nat.pow_log_le_self 2 h0) x k)

/-- Exact divergence identity `flowDiv (latticeFlow d ℓ) x = δ₀(x) - p_ℓ(x)` for `ℓ ≥ 1`. -/
theorem flowDiv_latticeFlow {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin d → ℤ) :
    flowDiv (latticeFlow d ℓ) x = (if x = 0 then 1 else 0) - boxUniform d ℓ x := by
  have h0 : ℓ ≠ 0 := by omega
  have hfun : latticeFlow d ℓ = fun u v ↦
      (∑ k ∈ Finset.range (Nat.log 2 ℓ), boxStepFlow d (2 ^ k) (2 ^ (k + 1)) u v) +
        boxStepFlow d (2 ^ Nat.log 2 ℓ) ℓ u v := by
    funext u v; simp [latticeFlow_def, h0]
  rw [hfun, flowDiv_add, flowDiv_sum]
  have hstep : ∀ k ∈ Finset.range (Nat.log 2 ℓ),
      flowDiv (boxStepFlow d (2 ^ k) (2 ^ (k + 1))) x =
        boxUniform d (2 ^ k) x - boxUniform d (2 ^ (k + 1)) x := fun k _ ↦
    flowDiv_boxStepFlow (Nat.one_le_pow k 2 (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) x
  rw [Finset.sum_congr rfl hstep,
    Finset.sum_range_sub' (fun k ↦ boxUniform d (2 ^ k) x) (Nat.log 2 ℓ),
    flowDiv_boxStepFlow (Nat.one_le_pow _ 2 (by norm_num)) (Nat.pow_log_le_self 2 h0) x,
    pow_zero, boxUniform_one]
  ring

/-- Support of `latticeFlow d ℓ`: vanishes on forward bond `x → x + e_k` unless both endpoints
belong to `Λ_ℓ`. -/
theorem latticeFlow_eq_zero_of_not_mem {d ℓ : ℕ} {x : Fin d → ℤ} {k : Fin d}
    (hx : ¬ (x ∈ latticeBlock d ℓ ∧ x + latticeBasis k ∈ latticeBlock d ℓ)) :
    latticeFlow d ℓ x (x + latticeBasis k) = 0 := by
  rw [latticeFlow_def]
  split_ifs with h0
  · rfl
  · have hlast : boxStepFlow d (2 ^ Nat.log 2 ℓ) ℓ x (x + latticeBasis k) = 0 :=
      boxStepFlow_eq_zero_of_not_mem (Nat.one_le_pow _ 2 (by norm_num))
        (Nat.pow_log_le_self 2 h0) hx
    have hsum : ∑ s ∈ Finset.range (Nat.log 2 ℓ),
        boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis k) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hle : 2 ^ (s + 1) ≤ ℓ :=
        (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hs)).trans
          (Nat.pow_log_le_self 2 h0)
      exact boxStepFlow_eq_zero_of_not_mem (Nat.one_le_pow s 2 (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
        fun hmem ↦ hx ⟨latticeBlock_mono hle hmem.1, latticeBlock_mono hle hmem.2⟩
    rw [hsum, hlast, add_zero]

/-- Dyadic-shell pointwise upper bound: if some coordinate satisfies `2 ^ r ≤ x j`, all dyadic
steps `s < r` vanish at `x`, leaving at most the tail sum from `s = r` to `Nat.log 2 ℓ`. -/
theorem latticeFlow_le_shell_sum {d ℓ r : ℕ} (hℓ : 1 ≤ ℓ) {x : Fin d → ℤ}
    (hx : ∃ j : Fin d, ((2 ^ r : ℕ) : ℤ) ≤ x j) (i : Fin d) :
    latticeFlow d ℓ x (x + latticeBasis i) ≤
      ∑ s ∈ Finset.Icc r (Nat.log 2 ℓ), (((2 ^ s : ℕ) : ℝ) ^ (d - 1))⁻¹ := by
  have h0 : ℓ ≠ 0 := by omega
  simp only [latticeFlow_def, h0, ↓reduceIte]
  set K := Nat.log 2 ℓ
  rcases hx with ⟨j, hj⟩
  have hvanish : ∀ s ∈ Finset.range K, s < r →
      boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis i) = 0 := fun s _ hsr ↦
    boxStepFlow_eq_zero_of_not_mem (Nat.one_le_pow s 2 (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) fun hmem ↦ by
        have hlt := (mem_latticeBlock.mp hmem.1 j).2
        have hpow : ((2 ^ (s + 1) : ℕ) : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) :=
          Int.ofNat_le.mpr (Nat.pow_le_pow_right (by norm_num) hsr)
        omega
  by_cases hrK : r ≤ K
  · have hsplit : ∑ s ∈ Finset.range K,
        boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis i) =
        ∑ s ∈ Finset.Ico r K,
          boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis i) := by
      rw [← Finset.sum_subset (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)]
      intro s hs hsnot
      apply hvanish s hs
      have := Finset.mem_range.mp hs; rw [Finset.mem_Ico] at hsnot; omega
    have hIcc : Finset.Icc r K = insert K (Finset.Ico r K) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, hIcc, Finset.sum_insert (by simp), add_comm ((((2 ^ K : ℕ) : ℝ) ^ (d - 1))⁻¹)]
    exact add_le_add
      (Finset.sum_le_sum fun s _ ↦ boxStepFlow_le (Nat.one_le_pow s 2 (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) x i)
      (boxStepFlow_le (Nat.one_le_pow K 2 (by norm_num)) (Nat.pow_log_le_self 2 h0) x i)
  · have hsum0 : ∑ s ∈ Finset.range K,
        boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis i) = 0 :=
      Finset.sum_eq_zero fun s hs ↦
        hvanish s hs (lt_of_lt_of_le (Finset.mem_range.mp hs) (by omega))
    have hlast0 : boxStepFlow d (2 ^ K) ℓ x (x + latticeBasis i) = 0 :=
      boxStepFlow_eq_zero_of_not_mem (Nat.one_le_pow K 2 (by norm_num))
        (Nat.pow_log_le_self 2 h0) fun hmem ↦ by
          have hlt := (mem_latticeBlock.mp hmem.1 j).2
          have hKlt : ℓ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
          have hpow : 2 ^ (K + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hlt' : (ℓ : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) :=
            Int.ofNat_le.mpr (le_of_lt (lt_of_lt_of_le hKlt hpow))
          omega
    rw [hsum0, hlast0, add_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Global pointwise upper bound on `latticeFlow d ℓ` at every site `x`. -/
theorem latticeFlow_le_full_sum {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin d → ℤ) (i : Fin d) :
    latticeFlow d ℓ x (x + latticeBasis i) ≤
      ∑ s ∈ Finset.Icc 0 (Nat.log 2 ℓ), (((2 ^ s : ℕ) : ℝ) ^ (d - 1))⁻¹ := by
  have h0 : ℓ ≠ 0 := by omega
  simp only [latticeFlow_def, h0, ↓reduceIte]
  set K := Nat.log 2 ℓ
  have hIcc : Finset.Icc 0 K = insert K (Finset.range K) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_range, zero_le, true_and]; omega
  rw [hIcc, Finset.sum_insert Finset.notMem_range_self,
    add_comm ((((2 ^ K : ℕ) : ℝ) ^ (d - 1))⁻¹)]
  exact add_le_add
    (Finset.sum_le_sum fun s _ ↦ boxStepFlow_le (Nat.one_le_pow s 2 (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) x i)
    (boxStepFlow_le (Nat.one_le_pow K 2 (by norm_num)) (Nat.pow_log_le_self 2 h0) x i)

end DyadicFlow

end ProbabilityTheory
