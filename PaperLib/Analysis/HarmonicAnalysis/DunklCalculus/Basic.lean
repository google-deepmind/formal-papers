module

public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.LinearAlgebra.QuantumInformation.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinate-Reflection Dunkl Differential-Difference Calculus on Euclidean Space

Geometry and operator algebra of coordinate-reflection (`ℤ₂ᵈ`) Dunkl calculus on the regular
hyperplane complement `Ω_d = {x ∈ ℝᵈ | ∀ i, x_i ≠ 0}` in `EuclideanSpace ℝ (Fin d)`. Reusing
`SmoothMap (regularLocusOpens d) ℂ` (`C^∞(Ω_d, ℂ)`) and `QuantumInformation.commutatorOp` /
`QuantumInformation.anticommutatorOp`, reflections `R_i`, multipliers `X_i`, `X_i⁻¹`, partial
derivatives `∂_i`, Dunkl operators `D_i = ∂_i + μ_i X_i⁻¹ (1 - R_i)`, and radial powers `r^m`,
`r`, `r⁻¹` (`d ≥ 1`) act in `Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)` satisfying the
deformed Weyl relations, twisted Leibniz rule, `[D_i, D_j] = 0`, and `[D_i, r^m] = m X_i r^(m-2)`.

## Main declarations

- `DunklCalculus.coordHyperplane`, `DunklCalculus.coordRefl`, `DunklCalculus.regularLocus`,
  `DunklCalculus.regularLocusOpens`, `DunklCalculus.onesVec`.
- `DunklCalculus.mulBySmooth`, `DunklCalculus.reflOp`, `DunklCalculus.coordOp`,
  `DunklCalculus.coordInvOp`, `DunklCalculus.radialSqOp`, `DunklCalculus.radialOp`,
  `DunklCalculus.radialInvOp`, `DunklCalculus.radialZPowOp`, `DunklCalculus.partialOp`,
  `DunklCalculus.dunklOp`.
- `DunklCalculus.commutatorOp_dunklOp_coordOp`, `DunklCalculus.commutatorOp_dunklOp_coordInvOp`,
  `DunklCalculus.dunklOp_mul`, `DunklCalculus.dunklOp_comm`,
  `DunklCalculus.commutatorOp_dunklOp_dunklOp`, `DunklCalculus.commutatorOp_dunklOp_radialZPowOp`,
  `DunklCalculus.dunklOp_coordOp_one_apply`.

## References

* Christiane Quesne, *Dynamical and invariance algebras of the $d$-dimensional Dunkl-Coulomb
  problem*, arXiv:2410.07862 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped ContDiff

namespace DunklCalculus

open QuantumInformation

/-! ### Coordinate Hyperplanes, Reflections, and Regular Locus -/

/-- The `i`-th coordinate hyperplane `H_i = {x ∈ ℝᵈ | x_i = 0}` in `EuclideanSpace ℝ (Fin d)`. -/
def coordHyperplane (d : ℕ) (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) := {y | y i = 0}

theorem coordHyperplane_def (d : ℕ) (i : Fin d) : coordHyperplane d i = {y | y i = 0} := by rfl

@[simp, grind =] theorem mem_coordHyperplane_iff {d : ℕ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ coordHyperplane d i ↔ x i = 0 := by rfl

/-- The open regular locus `Ω_d = {x ∈ ℝᵈ | ∀ i, x_i ≠ 0}`, complement of the hyperplanes `H_i`. -/
def regularLocus (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, y j ≠ 0}

theorem regularLocus_def (d : ℕ) : regularLocus d = {y | ∀ j : Fin d, y j ≠ 0} := by rfl

@[simp, grind =] theorem mem_regularLocus_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ regularLocus d ↔ ∀ i : Fin d, x i ≠ 0 := by rfl

section Geometry
variable (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))

/-- Orthogonal coordinate reflection `σ_i : ℝᵈ ≃ₗᵢ[ℝ] ℝᵈ` reversing coordinate `i`. -/
def coordRefl : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ if j = i then -y i else y j
  invFun y := (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ if j = i then -y i else y j
  map_add' y z := by ext j; simp only [PiLp.add_apply, WithLp.equiv_symm_apply]; split_ifs <;> ring
  map_smul' c y := by
    ext j; simp only [PiLp.smul_apply, WithLp.equiv_symm_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv y := by ext j; simp only [WithLp.equiv_symm_apply]; split_ifs with h <;> simp [h]
  right_inv y := by ext j; simp only [WithLp.equiv_symm_apply]; split_ifs with h <;> simp [h]
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖if j = i then -y i else y j‖ ^ 2 = ‖y j‖ ^ 2; split_ifs with h <;> simp [h]

theorem coordRefl_def :
    coordRefl d i x = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ if j = i then -x i else x j := by
  rfl

@[simp, grind =] theorem coordRefl_apply (j : Fin d) :
    coordRefl d i x j = if j = i then -x i else x j := by rfl

/-- Coordinate `i` is negated by `coordRefl d i`. -/
theorem coordRefl_apply_self : coordRefl d i x i = -x i := by simp

@[simp] theorem coordRefl_symm : (coordRefl d i).symm = coordRefl d i := by rfl

@[simp] theorem coordRefl_apply_coordRefl : coordRefl d i (coordRefl d i x) = x := by
  ext j; simp only [coordRefl_apply]; split_ifs with h <;> simp [h]

/-- Vector formula `σ_i(x) = x - 2 x_i e_i` for the `i`-th coordinate reflection. -/
theorem coordRefl_eq_sub_two_smul_single :
    coordRefl d i x = x - (2 * x i) • EuclideanSpace.single i 1 := by
  ext j; simp only [coordRefl_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]; split_ifs with h <;> (try subst h) <;> ring

/-- Orthogonal coordinate reflections preserve the Euclidean norm. -/
theorem norm_coordRefl : ‖coordRefl d i x‖ = ‖x‖ := (coordRefl d i).norm_map x

/-- The regular locus `Ω_d` is the complement of `⋃ i, H_i`. -/
theorem regularLocus_eq_compl_iUnion_coordHyperplane :
    regularLocus d = (⋃ j : Fin d, coordHyperplane d j)ᶜ := by ext y; simp

/-- The regular locus `Ω_d` is an open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_regularLocus : IsOpen (regularLocus d) := by
  have h : regularLocus d = ⋂ j : Fin d, {y : EuclideanSpace ℝ (Fin d) | y j ≠ 0} := by ext y; simp
  rw [h]; exact isOpen_iInter_of_finite fun j ↦
    isOpen_ne_fun (EuclideanSpace.proj j).continuous continuous_const

/-- The regular locus `Ω_d` bundled as `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`. -/
def regularLocusOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨regularLocus d, isOpen_regularLocus d⟩

/-- Underlying set coercion `(regularLocusOpens d : Set _) = regularLocus d`. -/
theorem coe_regularLocusOpens :
    (regularLocusOpens d : Set (EuclideanSpace ℝ (Fin d))) = regularLocus d := by rfl

@[simp, grind =] theorem mem_regularLocusOpens_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ regularLocusOpens d ↔ ∀ j : Fin d, y j ≠ 0 := by rfl

/-- Bridge `y ∈ regularLocusOpens d ↔ y ∈ regularLocus d`. -/
theorem mem_regularLocusOpens_iff_mem_regularLocus {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ regularLocusOpens d ↔ y ∈ regularLocus d := by rfl

/-- The all-ones vector `(1, …, 1) ∈ ℝᵈ`, a canonical inhabitant of `regularLocus d`. -/
def onesVec : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1

theorem onesVec_def : onesVec d = (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1 := by rfl

@[simp, grind =] theorem onesVec_apply : onesVec d i = 1 := by rfl

/-- The all-ones vector `onesVec d` belongs to `regularLocus d` for every `d`. -/
theorem onesVec_mem_regularLocus : onesVec d ∈ regularLocus d := fun _ ↦ one_ne_zero

/-- The all-ones vector `onesVec d` belongs to `regularLocusOpens d` for every `d`. -/
theorem onesVec_mem_regularLocusOpens : onesVec d ∈ regularLocusOpens d :=
  onesVec_mem_regularLocus d

/-- For every `d : ℕ`, the open regular locus `regularLocusOpens d` is nonempty. -/
theorem nonempty_regularLocusOpens : Nonempty (regularLocusOpens d) :=
  ⟨⟨onesVec d, onesVec_mem_regularLocusOpens d⟩⟩

end Geometry

/-- Coordinate `j ≠ i` is fixed by `coordRefl d i`. -/
theorem coordRefl_apply_of_ne {d : ℕ} {i j : Fin d} (x : EuclideanSpace ℝ (Fin d)) (h : j ≠ i) :
    coordRefl d i x j = x j := by simp [h]

/-- Coordinate reflections `σ_i` and `σ_j` commute pairwise on `ℝᵈ`. -/
theorem coordRefl_comm (d : ℕ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordRefl d i (coordRefl d j x) = coordRefl d j (coordRefl d i x) := by
  ext k; simp only [coordRefl_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> (try subst hki) <;> (try subst hkj) <;> simp [*]

/-- Membership in `regularLocus d` is invariant under `coordRefl d i`. -/
theorem coordRefl_mem_regularLocus_iff {d : ℕ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} : coordRefl d i x ∈ regularLocus d ↔ x ∈ regularLocus d := by
  simp only [mem_regularLocus_iff, coordRefl_apply]; refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h j; by_cases hji : j = i
    · subst hji; simpa using hj
    · simpa [hji] using hj
  · by_cases hji : j = i <;> simp [hji, h]

/-- Membership in `regularLocusOpens d` is invariant under `coordRefl d i`. -/
theorem coordRefl_mem_regularLocusOpens_iff {d : ℕ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} :
    coordRefl d i x ∈ regularLocusOpens d ↔ x ∈ regularLocusOpens d :=
  coordRefl_mem_regularLocus_iff

/-- Each coordinate reflection `σ_i` maps `Ω_d` into itself. -/
theorem mapsTo_coordRefl_regularLocus (d : ℕ) (i : Fin d) :
    Set.MapsTo (coordRefl d i) (regularLocus d) (regularLocus d) :=
  fun _ hx ↦ coordRefl_mem_regularLocus_iff.mpr hx

/-- Each coordinate reflection `σ_i` maps `regularLocusOpens d` into itself. -/
theorem mapsTo_coordRefl_regularLocusOpens (d : ℕ) (i : Fin d) :
    Set.MapsTo (coordRefl d i) (regularLocusOpens d) (regularLocusOpens d) :=
  mapsTo_coordRefl_regularLocus d i

section RegularNorm
variable {d : ℕ} [NeZero d] {x : EuclideanSpace ℝ (Fin d)}

/-- In positive dimension `d ≥ 1`, every point of `Ω_d` is nonzero. -/
theorem ne_zero_of_mem_regularLocus (hx : x ∈ regularLocus d) : x ≠ 0 :=
  fun h0 ↦ hx ⟨0, NeZero.pos d⟩ (by simp [h0])

/-- In positive dimension `d ≥ 1`, the Euclidean norm is strictly positive on `Ω_d`. -/
theorem norm_pos_of_mem_regularLocus (hx : x ∈ regularLocus d) : 0 < ‖x‖ :=
  norm_pos_iff.mpr (ne_zero_of_mem_regularLocus hx)

/-- In positive dimension `d ≥ 1`, the Euclidean norm is nonvanishing on `Ω_d`. -/
theorem norm_ne_zero_of_mem_regularLocus (hx : x ∈ regularLocus d) : ‖x‖ ≠ 0 :=
  (norm_pos_of_mem_regularLocus hx).ne'

end RegularNorm

/-! ### Multiplicative and Sum API for `QuantumInformation.commutatorOp` / `anticommutatorOp` -/

section EndCommutatorAPI
variable {R : Type*} {V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Operator ordering identity `A * B = B * A + commutatorOp A B` in `Module.End R V`. -/
theorem mul_eq_swap_add_commutatorOp (A B : Module.End R V) :
    A * B = B * A + commutatorOp A B := by
  rw [commutatorOp_eq_mul_sub_mul]; abel

/-- Two endomorphisms in `Module.End R V` have zero commutator iff they commute for `*`. -/
theorem commutatorOp_eq_zero_iff_mul (A B : Module.End R V) :
    commutatorOp A B = 0 ↔ A * B = B * A :=
  sub_eq_zero

/-- Two endomorphisms in `Module.End R V` have zero anticommutator iff `A * B = -(B * A)`. -/
theorem anticommutatorOp_eq_zero_iff_mul (A B : Module.End R V) :
    anticommutatorOp A B = 0 ↔ A * B = -(B * A) :=
  add_eq_zero_iff_eq_neg

@[simp] theorem commutatorOp_one_left (B : Module.End R V) :
    commutatorOp (1 : Module.End R V) B = 0 :=
  commutatorOp_id_left B

@[simp] theorem commutatorOp_one_right (A : Module.End R V) :
    commutatorOp A (1 : Module.End R V) = 0 :=
  commutatorOp_id_right A

/-- Left product derivation rule `[A * B, C] = A * [B, C] + [A, C] * B` in `Module.End R V`. -/
theorem commutatorOp_mul_left (A B C : Module.End R V) :
    commutatorOp (A * B) C = A * commutatorOp B C + commutatorOp A C * B :=
  commutatorOp_comp_left A B C

/-- Right product derivation rule `[A, B * C] = [A, B] * C + B * [A, C]` in `Module.End R V`. -/
theorem commutatorOp_mul_right (A B C : Module.End R V) :
    commutatorOp A (B * C) = commutatorOp A B * C + B * commutatorOp A C :=
  commutatorOp_comp_right A B C

/-- Left square derivation rule `[A ^ 2, B] = A * [A, B] + [A, B] * A` in `Module.End R V`. -/
theorem commutatorOp_sq_left (A B : Module.End R V) :
    commutatorOp (A ^ 2) B = A * commutatorOp A B + commutatorOp A B * A := by
  rw [sq, commutatorOp_mul_left]

/-- Right square derivation rule `[A, B ^ 2] = [A, B] * B + B * [A, B]` in `Module.End R V`. -/
theorem commutatorOp_sq_right (A B : Module.End R V) :
    commutatorOp A (B ^ 2) = commutatorOp A B * B + B * commutatorOp A B := by
  rw [sq, commutatorOp_mul_right]

/-- Finite-sum left linearity `[∑ i ∈ s, A i, B] = ∑ i ∈ s, [A i, B]` in `Module.End R V`. -/
theorem commutatorOp_sum_left {ι : Type*} (s : Finset ι)
    (A : ι → Module.End R V) (B : Module.End R V) :
    commutatorOp (∑ i ∈ s, A i) B = ∑ i ∈ s, commutatorOp (A i) B := by
  simp only [commutatorOp_eq_mul_sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- Finite-sum right linearity `[A, ∑ i ∈ s, B i] = ∑ i ∈ s, [A, B i]` in `Module.End R V`. -/
theorem commutatorOp_sum_right {ι : Type*} (s : Finset ι)
    (A : Module.End R V) (B : ι → Module.End R V) :
    commutatorOp A (∑ i ∈ s, B i) = ∑ i ∈ s, commutatorOp A (B i) := by
  simp only [commutatorOp_eq_mul_sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- If `R` anticommutes with both `A` and `B`, then `R` commutes with `A * B`. -/
theorem commutatorOp_mul_of_anticommutatorOp_eq_zero {P A B : Module.End R V}
    (hA : anticommutatorOp P A = 0) (hB : anticommutatorOp P B = 0) :
    commutatorOp P (A * B) = 0 := by
  rw [commutatorOp_eq_zero_iff_mul]; rw [anticommutatorOp_eq_zero_iff_mul] at hA hB
  rw [← mul_assoc, hA, neg_mul, mul_assoc, hB, mul_neg, neg_neg, mul_assoc]

/-- If `R` anticommutes with `A`, then `R` commutes with `A ^ 2`. -/
theorem commutatorOp_sq_of_anticommutatorOp_eq_zero {P A : Module.End R V}
    (hA : anticommutatorOp P A = 0) : commutatorOp P (A ^ 2) = 0 := by
  rw [sq]; exact commutatorOp_mul_of_anticommutatorOp_eq_zero hA hA

/-- If `R` commutes with `A` and anticommutes with `B`, then `R` anticommutes with `A * B`. -/
theorem anticommutatorOp_mul_of_comm_of_anticomm {P A B : Module.End R V}
    (hA : commutatorOp P A = 0) (hB : anticommutatorOp P B = 0) :
    anticommutatorOp P (A * B) = 0 := by
  rw [anticommutatorOp_eq_zero_iff_mul]; rw [commutatorOp_eq_zero_iff_mul] at hA
  rw [anticommutatorOp_eq_zero_iff_mul] at hB
  rw [← mul_assoc, hA, mul_assoc, hB, mul_neg, mul_assoc]

/-- If `R` anticommutes with `A` and commutes with `B`, then `R` anticommutes with `A * B`. -/
theorem anticommutatorOp_mul_of_anticomm_of_comm {P A B : Module.End R V}
    (hA : anticommutatorOp P A = 0) (hB : commutatorOp P B = 0) :
    anticommutatorOp P (A * B) = 0 := by
  rw [anticommutatorOp_eq_zero_iff_mul]; rw [anticommutatorOp_eq_zero_iff_mul] at hA
  rw [commutatorOp_eq_zero_iff_mul] at hB; rw [← mul_assoc, hA, neg_mul, mul_assoc, hB, mul_assoc]

end EndCommutatorAPI

/-! ### Reflections, Multipliers, Partial Derivatives, and Dunkl Operators -/

section MulBySmooth
variable {d : ℕ} (φ ψ f : SmoothMap (regularLocusOpens d) ℂ) (x : regularLocusOpens d)

/-- Pointwise multiplication endomorphism `M_φ : f ↦ φ · f` on `SmoothMap (regularLocusOpens d) ℂ`,
defined directly via `SmoothMap.mulLeftCLM`. -/
def mulBySmooth : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  (SmoothMap.mulLeftCLM (F := ℂ) φ).toLinearMap

theorem mulBySmooth_def :
    mulBySmooth φ = (SmoothMap.mulLeftCLM (F := ℂ) φ).toLinearMap := by rfl

@[simp, grind =] theorem mulBySmooth_apply : mulBySmooth φ f x = φ x * f x :=
  SmoothMap.mulLeftCLM_apply φ f x

/-- Zero-extension formula `(mulBySmooth φ f).extend y = φ.extend y * f.extend y` on `ℝᵈ`. -/
theorem extend_mulBySmooth (y : EuclideanSpace ℝ (Fin d)) :
    (mulBySmooth φ f).extend y = φ.extend y * f.extend y := by
  by_cases hy : y ∈ regularLocusOpens d
  · simp [SmoothMap.extend_apply_of_mem _ hy]
  · simp [SmoothMap.extend_apply_of_notMem _ hy]

/-- Composition of smooth multiplication operators corresponds to pointwise product of symbols. -/
theorem mulBySmooth_mul : mulBySmooth φ * mulBySmooth ψ = mulBySmooth (φ * ψ) := by
  ext f x; simp [mul_assoc]

@[simp] theorem commutatorOp_mulBySmooth : commutatorOp (mulBySmooth φ) (mulBySmooth ψ) = 0 := by
  ext f x; simp [mul_left_comm]

end MulBySmooth

section CoordAndPartialOps
variable (d : ℕ) (i : Fin d) (f g : SmoothMap (regularLocusOpens d) ℂ) (x : regularLocusOpens d)

/-- The `i`-th coordinate reflection operator `(R_i f)(x) = f(σ_i x)` on
`SmoothMap (regularLocusOpens d) ℂ`, defined via `SmoothMap.compCLM`. -/
def reflOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  (SmoothMap.compCLM ℂ (coordRefl d i) (coordRefl d i).contDiff.contDiffOn
    (mapsTo_coordRefl_regularLocusOpens d i)).toLinearMap

theorem reflOp_def : reflOp d i = (SmoothMap.compCLM ℂ (coordRefl d i)
    (coordRefl d i).contDiff.contDiffOn (mapsTo_coordRefl_regularLocusOpens d i)).toLinearMap := by
  rfl

@[simp, grind =] theorem reflOp_apply :
    reflOp d i f x =
        f ⟨coordRefl d i x.val, coordRefl_mem_regularLocusOpens_iff.mpr x.property⟩ := by
  rw [reflOp_def]
  exact SmoothMap.compCLM_apply ℂ (coordRefl d i) (coordRefl d i).contDiff.contDiffOn
    (mapsTo_coordRefl_regularLocusOpens d i) f x

/-- Zero-extension formula `(reflOp d i f).extend y = f.extend (coordRefl d i y)` on `ℝᵈ`. -/
theorem extend_reflOp (y : EuclideanSpace ℝ (Fin d)) :
    (reflOp d i f).extend y = f.extend (coordRefl d i y) := by
  by_cases hy : y ∈ regularLocusOpens d
  · rw [SmoothMap.extend_apply_of_mem _ hy, reflOp_apply,
      SmoothMap.extend_apply_of_mem _ (coordRefl_mem_regularLocusOpens_iff.mpr hy)]
  · rw [SmoothMap.extend_apply_of_notMem _ hy,
      SmoothMap.extend_apply_of_notMem _ (mt coordRefl_mem_regularLocusOpens_iff.mp hy)]

/-- Each reflection operator `R_i` is multiplicative on `SmoothMap (regularLocusOpens d) ℂ`. -/
theorem reflOp_mul_apply : reflOp d i (f * g) = reflOp d i f * reflOp d i g := by
  ext y; simp

@[simp] theorem reflOp_one : reflOp d i 1 = 1 := by
  ext y; simp

/-- The `i`-th coordinate multiplication operator `(X_i f)(x) = x_i f(x)` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
def coordOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  mulBySmooth (SmoothMap.ofContDiff (fun y ↦ (y i : ℂ))
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))

theorem coordOp_def : coordOp d i = mulBySmooth (SmoothMap.ofContDiff (fun y ↦ (y i : ℂ))
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)) := by rfl

@[simp, grind =] theorem coordOp_apply : coordOp d i f x = (x.val i : ℂ) * f x := by
  rw [coordOp_def, mulBySmooth_apply]; rfl

/-- Zero-extension formula `(coordOp d i f).extend y = (y i : ℂ) * f.extend y` on `ℝᵈ`. -/
theorem extend_coordOp (y : EuclideanSpace ℝ (Fin d)) :
    (coordOp d i f).extend y = (y i : ℂ) * f.extend y := by
  by_cases hy : y ∈ regularLocusOpens d
  · simp [SmoothMap.extend_apply_of_mem _ hy]
  · simp [SmoothMap.extend_apply_of_notMem _ hy]

/-- Inverse-coordinate multiplication operator `(X_i⁻¹ f)(x) = x_i⁻¹ f(x)` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
def coordInvOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ (y i : ℂ)⁻¹)
    (((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffOn
      (s := regularLocusOpens d)).inv fun _ hy ↦
        Complex.ofReal_ne_zero.mpr (mem_regularLocusOpens_iff.mp hy i)))

theorem coordInvOp_def : coordInvOp d i =
    mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ (y i : ℂ)⁻¹)
      (((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffOn
        (s := regularLocusOpens d)).inv fun _ hy ↦
          Complex.ofReal_ne_zero.mpr (mem_regularLocusOpens_iff.mp hy i))) := by rfl

@[simp, grind =] theorem coordInvOp_apply : coordInvOp d i f x = (x.val i : ℂ)⁻¹ * f x := by
  rw [coordInvOp_def, mulBySmooth_apply]; rfl

/-- Zero-extension formula `(coordInvOp d i f).extend y = (y i : ℂ)⁻¹ * f.extend y` on `ℝᵈ`. -/
theorem extend_coordInvOp (y : EuclideanSpace ℝ (Fin d)) :
    (coordInvOp d i f).extend y = (y i : ℂ)⁻¹ * f.extend y := by
  by_cases hy : y ∈ regularLocusOpens d
  · simp [SmoothMap.extend_apply_of_mem _ hy]
  · simp [SmoothMap.extend_apply_of_notMem _ hy]

/-- The squared radial multiplication operator `r² = ∑ i, X_i²` on
`SmoothMap (regularLocusOpens d) ℂ` (`d ≥ 0`). -/
def radialSqOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := ∑ j : Fin d, coordOp d j ^ 2

theorem radialSqOp_def : radialSqOp d = ∑ j : Fin d, coordOp d j ^ 2 := by rfl

@[simp, grind =] theorem radialSqOp_apply :
    radialSqOp d f x = ((‖x.val‖ ^ 2 : ℝ) : ℂ) * f x := by
  let ev : SmoothMap (regularLocusOpens d) ℂ →+ ℂ :=
    { toFun := fun u ↦ u x
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hsum0 : (∑ j : Fin d, (coordOp d j ^ 2) f) x = ∑ j : Fin d, (coordOp d j ^ 2) f x :=
    map_sum ev (fun j ↦ (coordOp d j ^ 2) f) Finset.univ
  rw [radialSqOp_def, LinearMap.sum_apply, hsum0]
  have hsum : ∑ j : Fin d, (coordOp d j ^ 2) f x =
      (∑ j : Fin d, ((x.val j ^ 2 : ℝ) : ℂ)) * f x := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq, mul_apply_eq_comp, mul_assoc]
  rw [hsum, ← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq]; congr 1; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]

/-- Zero-extension formula `(radialSqOp d f).extend y = ((‖y‖ ^ 2 : ℝ) : ℂ) * f.extend y`. -/
theorem extend_radialSqOp (y : EuclideanSpace ℝ (Fin d)) :
    (radialSqOp d f).extend y = ((‖y‖ ^ 2 : ℝ) : ℂ) * f.extend y := by
  by_cases hy : y ∈ regularLocusOpens d
  · simp [SmoothMap.extend_apply_of_mem _ hy]
  · simp [SmoothMap.extend_apply_of_notMem _ hy]

/-- Coordinate partial derivative operator `(∂_i f)(x) = Df(x)(e_i)` on
`SmoothMap (regularLocusOpens d) ℂ`, defined via `SmoothMap.partialDerivCLM`. -/
def partialOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  (SmoothMap.partialDerivCLM (Ω := regularLocusOpens d) (F := ℂ) ℂ i).toLinearMap

theorem partialOp_def : partialOp d i =
    (SmoothMap.partialDerivCLM (Ω := regularLocusOpens d) (F := ℂ) ℂ i).toLinearMap := by rfl

@[simp, grind =] theorem partialOp_apply :
    partialOp d i f x = fderiv ℝ f.extend x.val (EuclideanSpace.single i 1) :=
  SmoothMap.lineDerivCLM_apply_eq_fderiv ℂ (EuclideanSpace.single i 1) f x

/-- Classical product rule `∂_i(f * g) = (∂_i f) * g + f * (∂_i g)` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
theorem partialOp_mul : partialOp d i (f * g) = partialOp d i f * g + f * partialOp d i g := by
  have hmul : f * g = SmoothMap.mulLeftCLM (F := ℂ) f g := by ext y; simp
  have hmul' (a b : SmoothMap (regularLocusOpens d) ℂ) :
      SmoothMap.mulLeftCLM (F := ℂ) a b = a * b := by ext y; simp
  simp only [partialOp_def, ContinuousLinearMap.coe_coe, SmoothMap.partialDerivCLM_def]
  rw [hmul, SmoothMap.lineDerivCLM_mulLeftCLM, hmul', hmul']

@[simp] theorem partialOp_one : partialOp d i 1 = 0 :=
  SmoothMap.lineDerivCLM_const ℂ (EuclideanSpace.single i 1) 1

end CoordAndPartialOps

section RadialOps
variable (d : ℕ) [NeZero d] (m n : ℤ) (f : SmoothMap (regularLocusOpens d) ℂ)
  (x : regularLocusOpens d)

/-- On `regularLocusOpens d` (`d ≥ 1`), the Euclidean norm `y ↦ ‖y‖` is `C^∞`. -/
theorem contDiffOn_norm_real_regularLocusOpens :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (regularLocusOpens d) := by
  have hid : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ y) (regularLocusOpens d) :=
    contDiffOn_id
  exact hid.norm ℝ fun _ hy ↦
    ne_zero_of_mem_regularLocus (mem_regularLocusOpens_iff_mem_regularLocus.mp hy)

/-- On `regularLocusOpens d` (`d ≥ 1`), `y ↦ (‖y‖ : ℂ)` is `C^∞`. -/
theorem contDiffOn_norm_coe_regularLocusOpens :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ : ℂ)) (regularLocusOpens d) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_real_regularLocusOpens d)

/-- On `regularLocusOpens d` (`d ≥ 1`), `y ↦ ((‖y‖ ^ m : ℝ) : ℂ)` is `C^∞` for all `m : ℤ`. -/
theorem contDiffOn_norm_zpow_regularLocusOpens :
    ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ((‖y‖ ^ m : ℝ) : ℂ))
      (regularLocusOpens d) := by
  have hnorm := contDiffOn_norm_real_regularLocusOpens d
  cases m with
  | ofNat k =>
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hnorm.pow k)).congr fun y _ ↦ by
      simp [Int.ofNat_eq_natCast]
  | negSucc k =>
    have hinv := hnorm.inv fun _ hy ↦
      norm_ne_zero_of_mem_regularLocus (mem_regularLocusOpens_iff_mem_regularLocus.mp hy)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hinv.pow (k + 1))).congr fun y _ ↦ by
      simp [zpow_negSucc]

/-- The radial multiplication operator `(r f)(x) = ‖x‖ f(x)` on
`SmoothMap (regularLocusOpens d) ℂ` (`d ≥ 1`). -/
def radialOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ (‖y‖ : ℂ))
    (contDiffOn_norm_coe_regularLocusOpens d))

theorem radialOp_def : radialOp d = mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ (‖y‖ : ℂ))
    (contDiffOn_norm_coe_regularLocusOpens d)) := by rfl

@[simp, grind =] theorem radialOp_apply : radialOp d f x = (‖x.val‖ : ℂ) * f x := by
  rw [radialOp_def, mulBySmooth_apply, SmoothMap.ofContDiffOn_apply]

/-- Zero-extension formula `(radialOp d f).extend y = (‖y‖ : ℂ) * f.extend y` on `ℝᵈ`. -/
theorem extend_radialOp (y : EuclideanSpace ℝ (Fin d)) :
    (radialOp d f).extend y = (‖y‖ : ℂ) * f.extend y := by
  by_cases hy : y ∈ regularLocusOpens d
  · simp [SmoothMap.extend_apply_of_mem _ hy]
  · simp [SmoothMap.extend_apply_of_notMem _ hy]

/-- Inverse-radial multiplier `(r⁻¹ f)(x) = ‖x‖⁻¹ f(x)` on
`SmoothMap (regularLocusOpens d) ℂ` (`d ≥ 1`). -/
def radialInvOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ (‖y‖ : ℂ)⁻¹)
    ((contDiffOn_norm_coe_regularLocusOpens d).inv fun _ hy ↦
      Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_of_mem_regularLocus (mem_regularLocusOpens_iff_mem_regularLocus.mp hy))))

theorem radialInvOp_def : radialInvOp d =
    mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ (‖y‖ : ℂ)⁻¹)
      ((contDiffOn_norm_coe_regularLocusOpens d).inv fun _ hy ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_of_mem_regularLocus
          (mem_regularLocusOpens_iff_mem_regularLocus.mp hy)))) := by
  rfl

@[simp, grind =] theorem radialInvOp_apply : radialInvOp d f x = (‖x.val‖ : ℂ)⁻¹ * f x := by
  rw [radialInvOp_def, mulBySmooth_apply, SmoothMap.ofContDiffOn_apply]

/-- Zero-extension formula `(radialInvOp d f).extend y = (‖y‖ : ℂ)⁻¹ * f.extend y` on `ℝᵈ`. -/
theorem extend_radialInvOp (y : EuclideanSpace ℝ (Fin d)) :
    (radialInvOp d f).extend y = (‖y‖ : ℂ)⁻¹ * f.extend y := by
  by_cases hy : y ∈ regularLocusOpens d
  · simp [SmoothMap.extend_apply_of_mem _ hy]
  · simp [SmoothMap.extend_apply_of_notMem _ hy]

/-- Integer radial power multiplier `(r^m f)(x) = ‖x‖^m f(x)` on
`SmoothMap (regularLocusOpens d) ℂ` (`d ≥ 1`). -/
def radialZPowOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ ((‖y‖ ^ m : ℝ) : ℂ))
    (contDiffOn_norm_zpow_regularLocusOpens d m))

theorem radialZPowOp_def : radialZPowOp d m =
    mulBySmooth (SmoothMap.ofContDiffOn (fun y ↦ ((‖y‖ ^ m : ℝ) : ℂ))
      (contDiffOn_norm_zpow_regularLocusOpens d m)) := by rfl

@[simp, grind =] theorem radialZPowOp_apply :
    radialZPowOp d m f x = ((‖x.val‖ ^ m : ℝ) : ℂ) * f x := by
  rw [radialZPowOp_def, mulBySmooth_apply, SmoothMap.ofContDiffOn_apply]

/-- Zero-extension formula `(radialZPowOp d m f).extend y = ((‖y‖ ^ m : ℝ) : ℂ) * f.extend y`. -/
theorem extend_radialZPowOp (y : EuclideanSpace ℝ (Fin d)) :
    (radialZPowOp d m f).extend y = ((‖y‖ ^ m : ℝ) : ℂ) * f.extend y := by
  by_cases hy : y ∈ regularLocusOpens d
  · simp [SmoothMap.extend_apply_of_mem _ hy]
  · simp [SmoothMap.extend_apply_of_notMem _ hy]

@[simp] theorem radialZPowOp_zero : radialZPowOp d 0 = 1 := by ext f x; simp

@[simp] theorem radialZPowOp_one : radialZPowOp d 1 = radialOp d := by ext f x; simp

@[simp] theorem radialZPowOp_neg_one : radialZPowOp d (-1) = radialInvOp d := by ext f x; simp

/-- Group homomorphism law `r^(m + n) = r^m * r^n` for integer radial power multipliers. -/
theorem radialZPowOp_add : radialZPowOp d (m + n) = radialZPowOp d m * radialZPowOp d n := by
  ext f x
  rw [mul_apply_eq_comp, radialZPowOp_apply, radialZPowOp_apply, radialZPowOp_apply]
  have hn0 : (‖x.val‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_of_mem_regularLocus x.property)
  push_cast; rw [zpow_add₀ hn0, mul_assoc]

/-- Nonnegative integer radial powers agree with operator powers `r^k`. -/
theorem radialZPowOp_natCast (k : ℕ) : radialZPowOp d (k : ℤ) = radialOp d ^ k :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [Nat.cast_succ, radialZPowOp_add, ih, radialZPowOp_one,
    pow_succ]) k

/-- Negative integer radial powers agree with operator powers `(r⁻¹)^k`. -/
theorem radialZPowOp_neg_natCast (k : ℕ) : radialZPowOp d (-(k : ℤ)) = radialInvOp d ^ k :=
  Nat.rec (by simp) (fun l ih ↦ by
    have h : -((l + 1 : ℕ) : ℤ) = -(l : ℤ) + (-1 : ℤ) := by omega
    rw [h, radialZPowOp_add, ih, radialZPowOp_neg_one, pow_succ]) k

/-- When `d ≥ 1`, the operator square `r² = radialOp d ^ 2` equals `radialSqOp d`. -/
theorem radialOp_sq_eq_radialSqOp : radialOp d ^ 2 = radialSqOp d := by
  ext f x; simp [sq, mul_assoc]

end RadialOps

section DunklDef
variable {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)

/-- Coordinate-reflection Dunkl operator `D_i = ∂_i + μ_i X_i⁻¹ (1 - R_i)` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
def dunklOp : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  partialOp d i + (μ i : ℂ) • (coordInvOp d i * (1 - reflOp d i))

theorem dunklOp_def : dunklOp μ i =
    partialOp d i + (μ i : ℂ) • (coordInvOp d i * (1 - reflOp d i)) := by rfl

/-- Explicit pointwise formula `(D_i f)(x) = ∂_i f(x) + μ_i x_i⁻¹ (f(x) - f(σ_i x))` on `Ω_d`. -/
theorem dunklOp_apply (f : SmoothMap (regularLocusOpens d) ℂ) (x : regularLocusOpens d) :
    dunklOp μ i f x = fderiv ℝ f.extend x.val (EuclideanSpace.single i 1) +
      (μ i : ℂ) * (x.val i : ℂ)⁻¹ *
        (f x - f ⟨coordRefl d i x.val, coordRefl_mem_regularLocusOpens_iff.mpr x.property⟩) := by
  simp only [dunklOp_def, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    LinearMap.sub_apply, one_apply_eq_self, IsAddApply.add_apply, IsSMulApply.smul_apply,
    partialOp_apply, coordInvOp_apply, IsSubApply.sub_apply, reflOp_apply]; ring

@[simp] theorem dunklOp_zero_param : dunklOp (0 : Fin d → ℝ) i = partialOp d i := by
  simp [dunklOp_def]

@[simp] theorem dunklOp_one : dunklOp μ i 1 = 0 := by simp [dunklOp_def]

end DunklDef

/-! ### Reflection Parity and Deformed Heisenberg–Weyl Relations -/

section WeylExplicit
variable (d : ℕ) (i j : Fin d)

@[simp] theorem reflOp_mul_self : reflOp d i * reflOp d i = 1 := by ext f x; simp

@[simp] theorem reflOp_sq : reflOp d i ^ 2 = 1 := by rw [sq, reflOp_mul_self]

/-- Reflection operators `R_i` and `R_j` commute pairwise. -/
theorem reflOp_comm : reflOp d i * reflOp d j = reflOp d j * reflOp d i := by
  ext f x; simp [coordRefl_comm]

@[simp] theorem commutatorOp_reflOp_reflOp : commutatorOp (reflOp d i) (reflOp d j) = 0 :=
  (commutatorOp_eq_zero_iff_mul _ _).mpr (reflOp_comm d i j)

/-- Coordinate multipliers `X_i` and `X_j` commute pairwise. -/
theorem coordOp_comm : coordOp d i * coordOp d j = coordOp d j * coordOp d i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_mulBySmooth _ _)

/-- Inverse-coordinate multipliers `X_i⁻¹` and `X_j⁻¹` commute pairwise. -/
theorem coordInvOp_comm : coordInvOp d i * coordInvOp d j = coordInvOp d j * coordInvOp d i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_mulBySmooth _ _)

/-- Coordinate multipliers `X_i` commute with inverse-coordinate multipliers `X_j⁻¹`. -/
theorem coordOp_comm_coordInvOp : coordOp d i * coordInvOp d j = coordInvOp d j * coordOp d i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_mulBySmooth _ _)

@[simp] theorem coordOp_mul_coordInvOp : coordOp d i * coordInvOp d i = 1 := by
  ext f x; have hxi : (x.val i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (x.property i)
  rw [mul_apply_eq_comp, coordOp_apply, coordInvOp_apply, one_apply_eq_self, ← mul_assoc,
    mul_inv_cancel₀ hxi, one_mul]

@[simp] theorem coordInvOp_mul_coordOp : coordInvOp d i * coordOp d i = 1 := by
  rw [← coordOp_comm_coordInvOp, coordOp_mul_coordInvOp]

@[simp] theorem commutatorOp_coordOp_coordOp : commutatorOp (coordOp d i) (coordOp d j) = 0 :=
  commutatorOp_mulBySmooth _ _

@[simp] theorem commutatorOp_coordInvOp_coordInvOp :
    commutatorOp (coordInvOp d i) (coordInvOp d j) = 0 := commutatorOp_mulBySmooth _ _

@[simp] theorem commutatorOp_coordOp_coordInvOp :
    commutatorOp (coordOp d i) (coordInvOp d j) = 0 := commutatorOp_mulBySmooth _ _

@[simp] theorem anticommutatorOp_reflOp_coordOp :
    anticommutatorOp (reflOp d i) (coordOp d i) = 0 := by ext f x; simp [anticommutatorOp_apply]

@[simp] theorem anticommutatorOp_reflOp_coordInvOp :
    anticommutatorOp (reflOp d i) (coordInvOp d i) = 0 := by
  ext f x; simp [anticommutatorOp_apply]

/-- Reflection `R_i` anticommutes with `X_i`: `R_i X_i = -X_i R_i`. -/
theorem reflOp_mul_coordOp_self : reflOp d i * coordOp d i = -(coordOp d i * reflOp d i) :=
  (anticommutatorOp_eq_zero_iff_mul _ _).mp (anticommutatorOp_reflOp_coordOp d i)

/-- Reflection `R_i` anticommutes with `X_i⁻¹`: `R_i X_i⁻¹ = -X_i⁻¹ R_i`. -/
theorem reflOp_mul_coordInvOp_self : reflOp d i * coordInvOp d i = -(coordInvOp d i * reflOp d i) :=
  (anticommutatorOp_eq_zero_iff_mul _ _).mp (anticommutatorOp_reflOp_coordInvOp d i)

end WeylExplicit

section WeylNe
variable {d : ℕ} {i j : Fin d}

/-- Reflection `R_i` commutes with `X_j` for `i ≠ j`. -/
theorem commutatorOp_reflOp_coordOp_of_ne (h : i ≠ j) :
    commutatorOp (reflOp d i) (coordOp d j) = 0 := by
  ext f x; simp [commutatorOp_apply, Ne.symm h]

/-- Reflection `R_i` commutes with `X_j⁻¹` for `i ≠ j`. -/
theorem commutatorOp_reflOp_coordInvOp_of_ne (h : i ≠ j) :
    commutatorOp (reflOp d i) (coordInvOp d j) = 0 := by
  ext f x; simp [commutatorOp_apply, Ne.symm h]

/-- Product commutation `R_i X_j = X_j R_i` for `i ≠ j`. -/
theorem reflOp_mul_coordOp_of_ne (h : i ≠ j) :
    reflOp d i * coordOp d j = coordOp d j * reflOp d i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_coordOp_of_ne h)

/-- Product commutation `R_i X_j⁻¹ = X_j⁻¹ R_i` for `i ≠ j`. -/
theorem reflOp_mul_coordInvOp_of_ne (h : i ≠ j) :
    reflOp d i * coordInvOp d j = coordInvOp d j * reflOp d i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_coordInvOp_of_ne h)

end WeylNe

private theorem partialOp_reflOp_apply (d : ℕ) (i j : Fin d)
    (f : SmoothMap (regularLocusOpens d) ℂ) (x : regularLocusOpens d) :
    partialOp d j (reflOp d i f) x =
      fderiv ℝ f.extend (coordRefl d i x.val) (coordRefl d i (EuclideanSpace.single j 1)) := by
  rw [partialOp_apply]
  let L := (coordRefl d i).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : (reflOp d i f).extend = f.extend ∘ L := by
    funext y; exact extend_reflOp d i f y
  have hdf : HasFDerivAt (f.extend ∘ L) ((fderiv ℝ f.extend (coordRefl d i x.val)).comp L) x.val :=
    ((f.contDiffAt_extend (coordRefl_mem_regularLocusOpens_iff.mpr x.property)).differentiableAt
      (by simp)).hasFDerivAt.comp x.val L.hasFDerivAt
  rw [hcomp, hdf.fderiv]; rfl

private theorem coordRefl_single (d : ℕ) (i j : Fin d) :
    coordRefl d i (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then -EuclideanSpace.single i 1 else EuclideanSpace.single j 1 := by
  ext k; simp only [coordRefl_apply, PiLp.single_apply]
  by_cases hij : i = j
  · subst hij; by_cases hki : k = i <;> simp [hki]
  · by_cases hki : k = i <;> (try subst hki) <;> simp [*]

@[simp] theorem anticommutatorOp_reflOp_partialOp (d : ℕ) (i : Fin d) :
    anticommutatorOp (reflOp d i) (partialOp d i) = 0 := by
  ext f x
  rw [anticommutatorOp_apply, IsAddApply.add_apply, LinearMap.zero_apply, IsZeroApply.zero_apply,
    reflOp_apply, partialOp_apply, partialOp_reflOp_apply, coordRefl_single]
  simp

/-- Reflection `R_i` anticommutes with `∂_i`: `R_i ∂_i = -∂_i R_i`. -/
theorem reflOp_mul_partialOp_self (d : ℕ) (i : Fin d) :
    reflOp d i * partialOp d i = -(partialOp d i * reflOp d i) :=
  (anticommutatorOp_eq_zero_iff_mul _ _).mp (anticommutatorOp_reflOp_partialOp d i)

/-- Reflection `R_i` commutes with `∂_j` for `i ≠ j`. -/
theorem commutatorOp_reflOp_partialOp_of_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    commutatorOp (reflOp d i) (partialOp d j) = 0 := by
  ext f x
  rw [commutatorOp_apply, IsSubApply.sub_apply, LinearMap.zero_apply, IsZeroApply.zero_apply,
    reflOp_apply, partialOp_apply, partialOp_reflOp_apply, coordRefl_single]
  simp [h]

/-- Product commutation `R_i ∂_j = ∂_j R_i` for `i ≠ j`. -/
theorem reflOp_mul_partialOp_of_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    reflOp d i * partialOp d j = partialOp d j * reflOp d i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_partialOp_of_ne h)

/-- Reflection `R_i` commutes with `D_j` for `i ≠ j`. -/
theorem commutatorOp_reflOp_dunklOp_of_ne {d : ℕ} (μ : Fin d → ℝ) {i j : Fin d} (h : i ≠ j) :
    commutatorOp (reflOp d i) (dunklOp μ j) = 0 := by
  rw [dunklOp_def, commutatorOp_add_right, commutatorOp_reflOp_partialOp_of_ne h, zero_add,
    commutatorOp_smul_right, commutatorOp_mul_right, commutatorOp_reflOp_coordInvOp_of_ne h,
    zero_mul, zero_add, commutatorOp_sub_right, commutatorOp_one_right,
    commutatorOp_reflOp_reflOp, sub_zero, mul_zero, smul_zero]

/-- Product commutation `R_i D_j = D_j R_i` for `i ≠ j`. -/
theorem reflOp_mul_dunklOp_of_ne {d : ℕ} (μ : Fin d → ℝ) {i j : Fin d} (h : i ≠ j) :
    reflOp d i * dunklOp μ j = dunklOp μ j * reflOp d i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_reflOp_dunklOp_of_ne μ h)

/-- Classical Heisenberg commutator `[∂_i, X_j] = δ_{i,j} · 1`. -/
theorem commutatorOp_partialOp_coordOp (d : ℕ) (i j : Fin d) :
    commutatorOp (partialOp d i) (coordOp d j) = if i = j then 1 else 0 := by
  ext f x
  let ψ : SmoothMap (regularLocusOpens d) ℂ := coordOp d j 1
  have h1 : coordOp d j f = ψ * f := SmoothMap.ext fun y ↦ by simp [ψ]
  rw [commutatorOp_apply, h1, partialOp_mul]
  have hd : partialOp d i ψ x = if i = j then 1 else 0 := by
    rw [partialOp_apply]
    have heq : ψ.extend =ᶠ[nhds x.val] (Complex.ofRealCLM.comp (EuclideanSpace.proj j)) :=
      Filter.eventuallyEq_of_mem ((regularLocusOpens d).isOpen.mem_nhds x.property)
        fun y hy ↦ by simp [ψ, SmoothMap.extend_apply_of_mem _ hy]
    rw [heq.fderiv_eq, ContinuousLinearMap.fderiv]
    change ((EuclideanSpace.single i (1 : ℝ) j : ℝ) : ℂ) = if i = j then 1 else 0
    simp only [PiLp.single_apply]; by_cases hij : i = j
    · subst hij; simp
    · simp [Ne.symm hij, hij]
  rw [IsSubApply.sub_apply, IsAddApply.add_apply, IsMulApply.mul_apply, IsMulApply.mul_apply,
    coordOp_apply, hd]
  by_cases hij : i = j <;> simp [hij]

private theorem commutatorOp_coordInvOp_eq {d : ℕ}
    (A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) (j : Fin d) :
    commutatorOp A (coordInvOp d j) =
      -(coordInvOp d j * commutatorOp A (coordOp d j) * coordInvOp d j) := by
  have h0 : commutatorOp A (coordOp d j * coordInvOp d j) = 0 := by
    rw [coordOp_mul_coordInvOp, commutatorOp_one_right]
  rw [commutatorOp_mul_right] at h0
  calc commutatorOp A (coordInvOp d j)
      = coordInvOp d j * (coordOp d j * commutatorOp A (coordInvOp d j)) := by
        rw [← mul_assoc, coordInvOp_mul_coordOp, one_mul]
    _ = -(coordInvOp d j * commutatorOp A (coordOp d j) * coordInvOp d j) := by
        rw [eq_neg_of_add_eq_zero_right h0, mul_neg, mul_assoc]

/-- Classical commutator `[∂_i, X_j⁻¹] = -δ_{i,j} X_i⁻²`. -/
theorem commutatorOp_partialOp_coordInvOp (d : ℕ) (i j : Fin d) :
    commutatorOp (partialOp d i) (coordInvOp d j) =
      if i = j then -(coordInvOp d i ^ 2) else 0 := by
  rw [commutatorOp_coordInvOp_eq, commutatorOp_partialOp_coordOp]
  split_ifs with hij <;> (try subst hij) <;> simp [sq]

section DunklWeyl
variable {d : ℕ} (μ : Fin d → ℝ) (i j : Fin d)

@[simp] theorem anticommutatorOp_reflOp_dunklOp :
    anticommutatorOp (reflOp d i) (dunklOp μ i) = 0 := by
  rw [dunklOp_def, anticommutatorOp_add_right, anticommutatorOp_reflOp_partialOp, zero_add,
    anticommutatorOp_smul_right]
  have hT : anticommutatorOp (reflOp d i) (coordInvOp d i * (1 - reflOp d i)) = 0 := by
    rw [anticommutatorOp_eq_mul_add_mul, ← mul_assoc, reflOp_mul_coordInvOp_self, neg_mul,
      mul_assoc, mul_sub, mul_one, reflOp_mul_self, mul_assoc, sub_mul, one_mul, reflOp_mul_self]
    simp only [mul_sub, mul_one]; abel
  rw [hT, smul_zero]

/-- Reflection `R_i` anticommutes with `D_i`: `R_i D_i = -D_i R_i`. -/
theorem reflOp_mul_dunklOp_self : reflOp d i * dunklOp μ i = -(dunklOp μ i * reflOp d i) :=
  (anticommutatorOp_eq_zero_iff_mul _ _).mp (anticommutatorOp_reflOp_dunklOp μ i)

/-- Unified Kronecker-delta commutator `[R_i, D_j] = -2 δ_{i,j} D_i R_i`. -/
theorem commutatorOp_reflOp_dunklOp : commutatorOp (reflOp d i) (dunklOp μ j) =
    if i = j then -((2 : ℂ) • (dunklOp μ i * reflOp d i)) else 0 := by
  split_ifs with h
  · subst h; rw [commutatorOp_eq_mul_sub_mul, reflOp_mul_dunklOp_self, two_smul]; abel
  · exact commutatorOp_reflOp_dunklOp_of_ne μ h

/-- Deformed Heisenberg–Weyl commutator `[D_i, X_j] = δ_{i,j} (1 + 2 μ_i R_i)`. -/
theorem commutatorOp_dunklOp_coordOp : commutatorOp (dunklOp μ i) (coordOp d j) =
    if i = j then 1 + (2 * (μ i : ℂ)) • reflOp d i else 0 := by
  rw [dunklOp_def, commutatorOp_add_left, commutatorOp_partialOp_coordOp, commutatorOp_smul_left]
  split_ifs with hij
  · subst hij
    have hT : commutatorOp (coordInvOp d i * (1 - reflOp d i)) (coordOp d i) =
        (2 : ℂ) • reflOp d i := by
      rw [commutatorOp_eq_mul_sub_mul, mul_assoc, sub_mul, one_mul, reflOp_mul_coordOp_self,
        sub_neg_eq_add, mul_add, ← mul_assoc, coordInvOp_mul_coordOp, one_mul, ← mul_assoc,
        coordOp_mul_coordInvOp, one_mul, two_smul]; abel
    rw [hT, smul_smul, mul_comm (μ i : ℂ) 2]
  · rw [zero_add, commutatorOp_mul_left, commutatorOp_skew (coordInvOp d i),
      commutatorOp_coordOp_coordInvOp, neg_zero, zero_mul, add_zero, commutatorOp_sub_left,
      commutatorOp_one_left, commutatorOp_reflOp_coordOp_of_ne hij, sub_zero, mul_zero, smul_zero]

/-- Product identity `D_i X_j = X_j D_i + δ_{i,j} (1 + 2 μ_i R_i)`. -/
theorem dunklOp_mul_coordOp : dunklOp μ i * coordOp d j = coordOp d j * dunklOp μ i +
    if i = j then 1 + (2 * (μ i : ℂ)) • reflOp d i else 0 := by
  rw [← commutatorOp_dunklOp_coordOp, commutatorOp_eq_mul_sub_mul, add_sub_cancel]

/-- Deformed commutator `[D_i, X_j⁻¹] = -δ_{i,j} X_i⁻² (1 - 2 μ_i R_i)` with inverse coordinates. -/
theorem commutatorOp_dunklOp_coordInvOp : commutatorOp (dunklOp μ i) (coordInvOp d j) =
    if i = j then -(coordInvOp d i ^ 2 * (1 - (2 * (μ i : ℂ)) • reflOp d i)) else 0 := by
  rw [commutatorOp_coordInvOp_eq, commutatorOp_dunklOp_coordOp]; split_ifs with hij
  · subst hij; rw [mul_add, mul_one, mul_smul_comm, add_mul, Algebra.smul_mul_assoc, mul_assoc,
      reflOp_mul_coordInvOp_self, mul_neg, smul_neg, ← sub_eq_add_neg, ← mul_assoc, ← sq, mul_sub,
      mul_one, mul_smul_comm]
  · simp

end DunklWeyl

/-! ### Twisted Dunkl Leibniz Rule and Even-Multiplier Commutators -/

/-- Twisted Dunkl Leibniz rule for `D_i (f * g)` on `SmoothMap (regularLocusOpens d) ℂ`. -/
theorem dunklOp_mul {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    (f g : SmoothMap (regularLocusOpens d) ℂ) :
    dunklOp μ i (f * g) = dunklOp μ i f * g + f * dunklOp μ i g -
      (μ i : ℂ) • coordInvOp d i ((1 - reflOp d i) f * (1 - reflOp d i) g) := by
  ext x
  simp only [dunklOp_def, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    LinearMap.sub_apply, one_apply_eq_self, partialOp_mul, IsAddApply.add_apply,
    IsSubApply.sub_apply, IsMulApply.mul_apply, IsSMulApply.smul_apply, coordInvOp_apply,
    reflOp_apply]
  ring

/-- On a reflection-even function `R_i φ = φ`, `D_i φ` reduces to `∂_i φ`. -/
theorem dunklOp_of_reflOp_eq {d : ℕ} (μ : Fin d → ℝ) {i : Fin d}
    {φ : SmoothMap (regularLocusOpens d) ℂ} (hφ : reflOp d i φ = φ) :
    dunklOp μ i φ = partialOp d i φ := by
  simp [dunklOp_def, hφ]

/-- If `R_i φ = φ`, the commutator `[D_i, M_φ]` equals pointwise multiplication `M_{∂_i φ}`. -/
theorem commutatorOp_dunklOp_mulBySmooth_of_reflOp_eq {d : ℕ} (μ : Fin d → ℝ) {i : Fin d}
    {φ : SmoothMap (regularLocusOpens d) ℂ} (hφ : reflOp d i φ = φ) :
    commutatorOp (dunklOp μ i) (mulBySmooth φ) = mulBySmooth (partialOp d i φ) := by
  ext g x
  have hmul : mulBySmooth φ g = φ * g := by ext _; simp
  have hdiff : (1 - reflOp d i) φ = 0 := by simp [hφ]
  rw [commutatorOp_apply, hmul, dunklOp_mul, hdiff, zero_mul, map_zero, smul_zero, sub_zero,
    dunklOp_of_reflOp_eq μ hφ]
  simp

/-! ### Pairwise Commutativity of Dunkl Operators -/

/-- Coordinate partial derivatives commute pairwise (`∂_i ∂_j = ∂_j ∂_i`) via
`SmoothMap.partialDerivCLM_comm`. -/
theorem partialOp_comm (d : ℕ) (i j : Fin d) :
    partialOp d i * partialOp d j = partialOp d j * partialOp d i := by
  ext f x
  simp only [mul_apply_eq_comp, partialOp_def, ContinuousLinearMap.coe_coe]
  exact congrArg (fun u : SmoothMap (regularLocusOpens d) ℂ ↦ u x)
    (SmoothMap.partialDerivCLM_comm ℂ i j f)

@[simp] theorem commutatorOp_partialOp_partialOp (d : ℕ) (i j : Fin d) :
    commutatorOp (partialOp d i) (partialOp d j) = 0 :=
  (commutatorOp_eq_zero_iff_mul _ _).mpr (partialOp_comm d i j)

private theorem commutatorOp_partialOp_diffTerm_of_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) :
    commutatorOp (partialOp d i) (coordInvOp d j * (1 - reflOp d j)) = 0 := by
  rw [commutatorOp_mul_right, commutatorOp_partialOp_coordInvOp, ite_eq_right_iff.mpr h.elim,
    zero_mul, zero_add, commutatorOp_sub_right, commutatorOp_one_right,
    commutatorOp_skew (partialOp d i) (reflOp d j), commutatorOp_reflOp_partialOp_of_ne (Ne.symm h),
    neg_zero, sub_zero, mul_zero]

/-- Dunkl's commutativity theorem `[D_i, D_j] = 0` on `SmoothMap (regularLocusOpens d) ℂ`. -/
@[simp] theorem commutatorOp_dunklOp_dunklOp {d : ℕ} (μ : Fin d → ℝ) (i j : Fin d) :
    commutatorOp (dunklOp μ i) (dunklOp μ j) = 0 := by
  by_cases hij : i = j
  · subst hij; exact commutatorOp_self _
  · rw [dunklOp_def μ i, dunklOp_def μ j, commutatorOp_add_left, commutatorOp_add_right,
      commutatorOp_add_right, commutatorOp_partialOp_partialOp, zero_add,
      commutatorOp_smul_right, commutatorOp_partialOp_diffTerm_of_ne hij, smul_zero, zero_add,
      commutatorOp_smul_left, commutatorOp_skew _ (partialOp d j),
      commutatorOp_partialOp_diffTerm_of_ne (Ne.symm hij), neg_zero, smul_zero, zero_add,
      commutatorOp_smul_left, commutatorOp_smul_right]
    have hTT : commutatorOp (coordInvOp d i * (1 - reflOp d i))
        (coordInvOp d j * (1 - reflOp d j)) = 0 := by
      rw [commutatorOp_eq_zero_iff_mul]
      have h1 : (1 - reflOp d i) * coordInvOp d j = coordInvOp d j * (1 - reflOp d i) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, reflOp_mul_coordInvOp_of_ne hij]
      have h2 : (1 - reflOp d i) * (1 - reflOp d j) = (1 - reflOp d j) * (1 - reflOp d i) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, reflOp_comm d i j]; abel
      have h3 : coordInvOp d i * (1 - reflOp d j) = (1 - reflOp d j) * coordInvOp d i := by
        rw [mul_sub, sub_mul, mul_one, one_mul, ← reflOp_mul_coordInvOp_of_ne (Ne.symm hij)]
      calc coordInvOp d i * (1 - reflOp d i) * (coordInvOp d j * (1 - reflOp d j))
          = (coordInvOp d i * coordInvOp d j) * ((1 - reflOp d i) * (1 - reflOp d j)) := by
            simp only [mul_assoc]; rw [← mul_assoc (1 - reflOp d i), h1, mul_assoc]
        _ = (coordInvOp d j * coordInvOp d i) * ((1 - reflOp d j) * (1 - reflOp d i)) := by
            rw [coordInvOp_comm d i j, h2]
        _ = coordInvOp d j * (1 - reflOp d j) * (coordInvOp d i * (1 - reflOp d i)) := by
            simp only [mul_assoc]; rw [← mul_assoc (coordInvOp d i), h3, mul_assoc]
    rw [hTT, smul_zero, smul_zero]

/-- Product commutativity `D_i D_j = D_j D_i` of Dunkl operators. -/
theorem dunklOp_comm {d : ℕ} (μ : Fin d → ℝ) (i j : Fin d) :
    dunklOp μ i * dunklOp μ j = dunklOp μ j * dunklOp μ i :=
  (commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_dunklOp_dunklOp μ i j)

/-! ### Radial Multiplier Identities and Dunkl Radial Commutators -/

section RadialCommutators
variable (d : ℕ) [NeZero d] (i : Fin d) (m : ℤ)

@[simp] theorem radialOp_mul_radialInvOp : radialOp d * radialInvOp d = 1 := by
  rw [← radialZPowOp_one, ← radialZPowOp_neg_one, ← radialZPowOp_add, add_neg_cancel,
    radialZPowOp_zero]

@[simp] theorem radialInvOp_mul_radialOp : radialInvOp d * radialOp d = 1 := by
  rw [← radialZPowOp_neg_one, ← radialZPowOp_one, ← radialZPowOp_add, neg_add_cancel,
    radialZPowOp_zero]

/-- Sum-of-squares identity `∑ i, X_i² = r²` (`d ≥ 1`). -/
theorem sum_coordOp_sq_eq_radialOp_sq : ∑ j : Fin d, coordOp d j ^ 2 = radialOp d ^ 2 := by
  rw [← radialSqOp_def, radialOp_sq_eq_radialSqOp]

@[simp] theorem commutatorOp_reflOp_radialZPowOp :
    commutatorOp (reflOp d i) (radialZPowOp d m) = 0 := by ext f x; simp [commutatorOp_apply]

@[simp] theorem commutatorOp_reflOp_radialOp : commutatorOp (reflOp d i) (radialOp d) = 0 := by
  rw [← radialZPowOp_one, commutatorOp_reflOp_radialZPowOp]

@[simp] theorem commutatorOp_reflOp_radialInvOp :
    commutatorOp (reflOp d i) (radialInvOp d) = 0 := by
  rw [← radialZPowOp_neg_one, commutatorOp_reflOp_radialZPowOp]

@[simp] theorem commutatorOp_coordOp_radialZPowOp :
    commutatorOp (coordOp d i) (radialZPowOp d m) = 0 := commutatorOp_mulBySmooth _ _

@[simp] theorem commutatorOp_coordOp_radialOp : commutatorOp (coordOp d i) (radialOp d) = 0 :=
  commutatorOp_mulBySmooth _ _

@[simp] theorem commutatorOp_coordOp_radialInvOp :
    commutatorOp (coordOp d i) (radialInvOp d) = 0 := commutatorOp_mulBySmooth _ _

@[simp] theorem commutatorOp_radialOp_radialInvOp :
    commutatorOp (radialOp d) (radialInvOp d) = 0 := commutatorOp_mulBySmooth _ _

end RadialCommutators

private theorem hasFDerivAt_norm_zpow_real {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (m : ℤ) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ m)
      (((m : ℝ) * ‖x‖ ^ (m - 2)) • innerSL ℝ x) x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h_sqrt := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hnorm)
  have h_norm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ √(‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [heq, Real.sqrt_sq (norm_nonneg x)] at h_sqrt; convert h_sqrt using 1
    ext v; simp only [smul_apply, smul_eq_mul]; field_simp [hnorm]; ring
  have h_zpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ m)
      (((m : ℝ) * ‖x‖ ^ (m - 1)) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_zpow m ‖x‖ (.inl hnorm)).comp_hasFDerivAt x h_norm
  convert h_zpow using 1; ext v; simp only [smul_apply, smul_eq_mul]
  have hsub : m - 2 = (m - 1) - 1 := by omega
  rw [hsub, zpow_sub_one₀ hnorm]; ring

section DunklRadial
variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i : Fin d) (m : ℤ)

/-- Dunkl radial power commutator `[D_i, r^m] = m X_i r^(m - 2)` for all `m ∈ ℤ` (`d ≥ 1`). -/
theorem commutatorOp_dunklOp_radialZPowOp : commutatorOp (dunklOp μ i) (radialZPowOp d m) =
    (m : ℂ) • (coordOp d i * radialZPowOp d (m - 2)) := by
  let φ : SmoothMap (regularLocusOpens d) ℂ := radialZPowOp d m 1
  have hmul : radialZPowOp d m = mulBySmooth φ := by ext g x; simp [φ]
  have hrefl : reflOp d i φ = φ := SmoothMap.ext fun x ↦ by
    rw [reflOp_apply]; simp [φ]
  rw [hmul, commutatorOp_dunklOp_mulBySmooth_of_reflOp_eq μ hrefl]; ext g x
  simp only [mulBySmooth_apply, LinearMap.smul_apply, mul_apply_eq_comp, IsSMulApply.smul_apply,
    coordOp_apply, radialZPowOp_apply, partialOp_apply]
  have heq : φ.extend =ᶠ[nhds x.val]
      (Complex.ofRealCLM ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ m) :=
    Filter.eventuallyEq_of_mem ((regularLocusOpens d).isOpen.mem_nhds x.property)
      fun y hy ↦ by simp [φ, SmoothMap.extend_apply_of_mem _ hy]
  have hdf := Complex.ofRealCLM.hasFDerivAt.comp x.val
    (hasFDerivAt_norm_zpow_real (ne_zero_of_mem_regularLocus x.property) m)
  rw [heq.fderiv_eq, hdf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, smul_eq_mul,
    Complex.ofRealCLM_apply]
  push_cast; ring

/-- Dunkl commutator `[D_i, r] = X_i r⁻¹` with the radial norm multiplier (`d ≥ 1`). -/
theorem commutatorOp_dunklOp_radialOp :
    commutatorOp (dunklOp μ i) (radialOp d) = coordOp d i * radialInvOp d := by
  rw [← radialZPowOp_one, commutatorOp_dunklOp_radialZPowOp]
  have h1 : (1 : ℤ) - 2 = -1 := rfl; rw [h1, radialZPowOp_neg_one, Int.cast_one, one_smul]

/-- Dunkl commutator `[D_i, r⁻¹] = -X_i r⁻³` with the inverse-radial multiplier (`d ≥ 1`). -/
theorem commutatorOp_dunklOp_radialInvOp :
    commutatorOp (dunklOp μ i) (radialInvOp d) = -(coordOp d i * radialInvOp d ^ 3) := by
  have hr : radialInvOp d = radialZPowOp d (-1) := (radialZPowOp_neg_one d).symm
  nth_rw 1 [hr]; rw [commutatorOp_dunklOp_radialZPowOp]
  have h3 : (-1 : ℤ) - 2 = -((3 : ℕ) : ℤ) := rfl
  rw [h3, radialZPowOp_neg_natCast, Int.cast_neg, Int.cast_one, neg_one_smul]

end DunklRadial

/-! ### Non-Vacuity Evaluation on `regularLocusOpens d` -/

/-- Evaluating `D_i (X_i 1)` at `x : regularLocusOpens d` yields `1 + 2 μ_i`. -/
theorem dunklOp_coordOp_one_apply {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    (x : regularLocusOpens d) :
    dunklOp μ i (coordOp d i 1) x = 1 + 2 * (μ i : ℂ) := by
  change (dunklOp μ i * coordOp d i) 1 x = 1 + 2 * (μ i : ℂ)
  rw [dunklOp_mul_coordOp]; simp

/-- Non-vacuity witness: on `ℝ²` with `μ = (1, 1)`, `(D_0 (X_0 1))(1, 1) ≠ 0`. -/
theorem dunklOp_coordOp_one_onesVec_two_ne_zero :
    dunklOp (fun _ : Fin 2 ↦ (1 : ℝ)) 0 (coordOp 2 0 1)
      ⟨onesVec 2, onesVec_mem_regularLocusOpens 2⟩ ≠ 0 := by
  rw [dunklOp_coordOp_one_apply]; norm_num

end DunklCalculus
