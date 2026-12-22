module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Aleksandrov–Fenchel Hyperbolic Bilinear Forms

This module develops the coordinate-free theory of Aleksandrov–Fenchel hyperbolic symmetric
bilinear forms on arbitrary real vector spaces (without any finite-dimensionality assumption),
establishing the equivalence between the reversed Cauchy–Schwarz inequality on nonnegative vectors,
negative semidefiniteness on the orthogonal complement of a single vector, negative
semidefiniteness on a coatomic hyperplane, and negative semidefiniteness on the kernel of a nonzero
linear functional, together with Cauchy–Schwarz radical extraction on the orthogonal hyperplane and
the finite-dimensional bridge to `sigPos B.toQuadraticMap ≤ 1`.

## Main declarations

* `Submodule.isCoatom_iff_exists_ne_zero_ker`, `Submodule.exists_isCoatom`: characterization of
  coatomic subspaces of a real vector space as kernels of nonzero linear functionals, and existence
  of a coatomic subspace when `[Nontrivial X]`.
* `LinearMap.BilinForm.IsHyperbolicForm`, `LinearMap.BilinForm.isHyperbolicForm_def`,
  `LinearMap.BilinForm.isHyperbolicForm_iff`: Aleksandrov–Fenchel hyperbolicity predicate
  `∀ x y, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2` and invariance API.
* `LinearMap.BilinForm.IsSymm.aleksandrovFenchel_tfae`: four-way `List.TFAE` equivalence on a
  nontrivial real vector space between `IsHyperbolicForm`, negative semidefiniteness on a
  one-vector orthogonal complement, negative semidefiniteness on a coatomic hyperplane, and
  negative semidefiniteness on the kernel of a nonzero linear functional.
* `LinearMap.BilinForm.IsSymm.mul_self_le_sq_of_exists_coatom_nonpos`,
  `LinearMap.BilinForm.IsSymm.mul_self_le_sq_of_nonpos_ker`,
  `LinearMap.BilinForm.IsSymm.exists_nonpos_orthogonal_of_forall_mul_self_le_sq`,
  `LinearMap.BilinForm.IsSymm.exists_coatom_nonpos_of_forall_mul_self_le_sq`: one-step directional
  corollaries of the Aleksandrov–Fenchel equivalence.
* `LinearMap.BilinForm.IsSymm.eq_zero_of_nonpos_ker_of_self_eq_zero`: Cauchy–Schwarz radical
  extraction showing that an isotropic vector orthogonal to a strictly positive vector whose
  orthogonal complement is negative semidefinite lies in the radical of `B`.
* `LinearMap.BilinForm.IsSymm.sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm`: finite-dimensional
  bridge `sigPos B.toQuadraticMap ≤ 1 ↔ B.IsHyperbolicForm`.
* `LinearMap.BilinForm.minkowskiFinTwoBilin`, `LinearMap.BilinForm.euclideanFinTwoBilin`,
  `LinearMap.BilinForm.isHyperbolicForm_minkowskiFinTwoBilin`,
  `LinearMap.BilinForm.not_isHyperbolicForm_euclideanFinTwoBilin`: `[Nontrivial]` positive and
  negative witnesses on `Fin 2 → ℝ`.
-/

@[expose] public section

namespace Submodule

section Hyperplanes

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A subspace `H : Submodule ℝ X` of a real vector space is coatomic (a hyperplane) if and only if
it is the kernel of a nonzero `ℝ`-linear functional `φ : X →ₗ[ℝ] ℝ`. -/
theorem isCoatom_iff_exists_ne_zero_ker (H : Submodule ℝ X) :
    IsCoatom H ↔ ∃ φ : X →ₗ[ℝ] ℝ, φ ≠ 0 ∧ H = LinearMap.ker φ := by
  constructor
  · intro hH
    have hex : ∃ v : X, v ∉ H := by
      by_contra! hall
      exact hH.1 (eq_top_iff'.mpr hall)
    obtain ⟨v, hv⟩ := hex
    have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ H.zero_mem)
    have hcompl : IsCompl (ℝ ∙ v) H :=
      (H.isCompl_span_singleton_of_isCoatom_of_notMem hH hv).symm
    let φ : X →ₗ[ℝ] ℝ :=
      (LinearEquiv.toSpanNonzeroSingleton ℝ X v hv0).symm.toLinearMap ∘ₗ
        Submodule.projectionOnto (ℝ ∙ v) H hcompl
    have hφv : φ v = 1 := by
      have hv_mem : v ∈ ℝ ∙ v := mem_span_singleton_self v
      change (LinearEquiv.toSpanNonzeroSingleton ℝ X v hv0).symm
        (Submodule.projectionOnto (ℝ ∙ v) H hcompl v) = 1
      rw [Submodule.projectionOnto_apply_of_mem_left hcompl hv_mem,
        ← LinearEquiv.toSpanNonzeroSingleton_one ℝ X v hv0, LinearEquiv.symm_apply_apply]
    have hφ_ne : φ ≠ 0 := fun h0 ↦ one_ne_zero (hφv.symm.trans (by simp [h0]))
    have hker : LinearMap.ker φ = H := by
      ext x
      simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.map_eq_zero_iff, Submodule.projectionOnto_apply_eq_zero_iff]
    exact ⟨φ, hφ_ne, hker.symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact LinearMap.isCoatom_ker_of_surjective (LinearMap.surjective_of_ne_zero hφ)

/-- Every nontrivial real vector space admits a coatomic subspace (hyperplane). -/
theorem exists_isCoatom [Nontrivial X] : ∃ H : Submodule ℝ X, IsCoatom H := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨H, hcompl⟩ := (ℝ ∙ v).exists_isCompl
  let φ : X →ₗ[ℝ] ℝ :=
    (LinearEquiv.toSpanNonzeroSingleton ℝ X v hv).symm.toLinearMap ∘ₗ
      Submodule.projectionOnto (ℝ ∙ v) H hcompl
  have hφv : φ v = 1 := by
    have hv_mem : v ∈ ℝ ∙ v := mem_span_singleton_self v
    change (LinearEquiv.toSpanNonzeroSingleton ℝ X v hv).symm
      (Submodule.projectionOnto (ℝ ∙ v) H hcompl v) = 1
    rw [Submodule.projectionOnto_apply_of_mem_left hcompl hv_mem,
      ← LinearEquiv.toSpanNonzeroSingleton_one ℝ X v hv, LinearEquiv.symm_apply_apply]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ one_ne_zero (hφv.symm.trans (by simp [h0]))
  exact ⟨LinearMap.ker φ, (isCoatom_iff_exists_ne_zero_ker (LinearMap.ker φ)).mpr ⟨φ, hφ_ne, rfl⟩⟩

end Hyperplanes

end Submodule

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section HyperbolicForm

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A real bilinear form `B : LinearMap.BilinForm ℝ X` is *hyperbolic* (in the Aleksandrov–Fenchel
sense) if it satisfies the reversed Cauchy–Schwarz inequality `B x x * B y y ≤ (B x y) ^ 2` for all
`x, y : X` with `0 ≤ B y y`. -/
def IsHyperbolicForm (B : BilinForm ℝ X) : Prop :=
  ∀ x y : X, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2

/-- Definitional unfolding of `LinearMap.BilinForm.IsHyperbolicForm`. -/
theorem isHyperbolicForm_def (B : BilinForm ℝ X) :
    B.IsHyperbolicForm = ∀ x y : X, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2 :=
  rfl

/-- Pointwise equivalence characterizing `LinearMap.BilinForm.IsHyperbolicForm`. -/
@[simp, grind =]
theorem isHyperbolicForm_iff {B : BilinForm ℝ X} :
    B.IsHyperbolicForm ↔ ∀ x y : X, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2 :=
  Iff.rfl

/-- Applying `IsHyperbolicForm` to a pair of vectors with `0 ≤ B y y`. -/
theorem IsHyperbolicForm.mul_self_le_sq {B : BilinForm ℝ X} (h : B.IsHyperbolicForm) (x : X)
    {y : X} (hy : 0 ≤ B y y) : B x x * B y y ≤ (B x y) ^ 2 :=
  h x y hy

/-- Restricting a hyperbolic bilinear form to any submodule preserves `IsHyperbolicForm`. -/
theorem IsHyperbolicForm.restrict {B : BilinForm ℝ X} (h : B.IsHyperbolicForm)
    (W : Submodule ℝ X) : (B.restrict W).IsHyperbolicForm :=
  fun x y hy ↦ h x.val y.val hy

/-- Pulling back a hyperbolic bilinear form along any linear map preserves `IsHyperbolicForm`. -/
theorem IsHyperbolicForm.comp {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {B : BilinForm ℝ X}
    (h : B.IsHyperbolicForm) (f : Y →ₗ[ℝ] X) : (B.comp f f).IsHyperbolicForm :=
  fun x y hy ↦ h (f x) (f y) hy

/-- Isometric equivalence of real bilinear spaces preserves `IsHyperbolicForm`. -/
theorem IsometryEquiv.isHyperbolicForm_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {B₁ : BilinForm ℝ X} {B₂ : BilinForm ℝ Y} (e : B₁.IsometryEquiv B₂) :
    B₁.IsHyperbolicForm ↔ B₂.IsHyperbolicForm := by
  constructor
  · intro h₁ x y hy
    have hy' : 0 ≤ B₁ (e.symm y) (e.symm y) := by simpa using hy
    simpa using h₁ (e.symm x) (e.symm y) hy'
  · intro h₂ x y hy
    have hy' : 0 ≤ B₂ (e y) (e y) := by simpa using hy
    simpa using h₂ (e x) (e y) hy'

/-- Scaling a hyperbolic bilinear form by a nonnegative real scalar preserves `IsHyperbolicForm`. -/
theorem IsHyperbolicForm.smul_of_nonneg {B : BilinForm ℝ X} (h : B.IsHyperbolicForm) {c : ℝ}
    (hc : 0 ≤ c) : (c • B).IsHyperbolicForm := by
  intro x y hy
  simp only [LinearMap.smul_apply, smul_eq_mul] at hy ⊢
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · norm_num
  · have hyB : 0 ≤ B y y := nonneg_of_mul_nonneg_right hy hc_pos
    have hmul := mul_le_mul_of_nonneg_left (h x y hyB) (sq_nonneg c)
    linarith [show c ^ 2 * (B x x * B y y) = c * B x x * (c * B y y) by ring,
      show c ^ 2 * B x y ^ 2 = (c * B x y) ^ 2 by ring]

/-- Every negative semidefinite bilinear form (`∀ x, B x x ≤ 0`) is hyperbolic. -/
theorem isHyperbolicForm_of_forall_nonpos {B : BilinForm ℝ X} (h : ∀ x : X, B x x ≤ 0) :
    B.IsHyperbolicForm :=
  fun x y hy ↦ (mul_nonpos_of_nonpos_of_nonneg (h x) hy).trans (sq_nonneg (B x y))

/-- If a symmetric bilinear form `B` is nonpositive on the kernel of a linear functional
`φ : X →ₗ[ℝ] ℝ` (not necessarily nonzero), then `B` satisfies the Aleksandrov–Fenchel reversed
Cauchy–Schwarz inequality `B x x * B y y ≤ (B x y) ^ 2` whenever `0 ≤ B y y`. -/
theorem IsSymm.mul_self_le_sq_of_nonpos_ker {B : BilinForm ℝ X} (hB : B.IsSymm)
    {φ : X →ₗ[ℝ] ℝ} (hφ : ∀ x ∈ LinearMap.ker φ, B x x ≤ 0) {x y : X} (hy : 0 ≤ B y y) :
    B x x * B y y ≤ (B x y) ^ 2 := by
  rcases eq_or_lt_of_le hy with hy0 | hy_pos
  · rw [← hy0, mul_zero]
    exact sq_nonneg (B x y)
  · by_cases hφy : φ y = 0
    · linarith [hφ y hφy]
    · have hmem : φ y • x - φ x • y ∈ LinearMap.ker φ := by
        simp [LinearMap.mem_ker, mul_comm]
      have hquad : B (φ y • x - φ x • y) (φ y • x - φ x • y) ≤ 0 := hφ _ hmem
      have hexp : B (φ y • x - φ x • y) (φ y • x - φ x • y) =
          (φ y) ^ 2 * B x x - 2 * φ x * φ y * B x y + (φ x) ^ 2 * B y y := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hB.eq y x]
        ring
      have hid : B y y * ((φ y) ^ 2 * B x x - 2 * φ x * φ y * B x y + (φ x) ^ 2 * B y y) =
          (φ y) ^ 2 * (B x x * B y y - (B x y) ^ 2) + (φ x * B y y - φ y * B x y) ^ 2 := by
        ring
      have hprod_le :
          B y y * ((φ y) ^ 2 * B x x - 2 * φ x * φ y * B x y + (φ x) ^ 2 * B y y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy_pos.le (hexp ▸ hquad)
      have hterm_le : (φ y) ^ 2 * (B x x * B y y - (B x y) ^ 2) ≤ 0 := by
        linarith [sq_nonneg (φ x * B y y - φ y * B x y)]
      linarith [nonpos_of_mul_nonpos_right hterm_le (sq_pos_of_ne_zero hφy)]

/-- If a symmetric bilinear form `B` is nonpositive on a coatomic subspace `H : Submodule ℝ X`,
then `B x x * B y y ≤ (B x y) ^ 2` for all `x, y : X` with `0 ≤ B y y`. -/
theorem IsSymm.mul_self_le_sq_of_exists_coatom_nonpos {B : BilinForm ℝ X} (hB : B.IsSymm)
    (hH : ∃ H : Submodule ℝ X, IsCoatom H ∧ ∀ x ∈ H, B x x ≤ 0) {x y : X} (hy : 0 ≤ B y y) :
    B x x * B y y ≤ (B x y) ^ 2 := by
  obtain ⟨H, hco, hnonpos⟩ := hH
  obtain ⟨φ, _, rfl⟩ := (Submodule.isCoatom_iff_exists_ne_zero_ker H).mp hco
  exact hB.mul_self_le_sq_of_nonpos_ker hnonpos hy

/-- If a symmetric bilinear form `B` satisfies the Aleksandrov–Fenchel reversed Cauchy–Schwarz
inequality on nonnegative vectors, then there exists a vector `z : X` such that `B` is negative
semidefinite on `{x : X | B x z = 0}` (equivalently `{x : X | B z x = 0}`). -/
theorem IsSymm.exists_nonpos_orthogonal_of_forall_mul_self_le_sq {B : BilinForm ℝ X}
    (hB : B.IsSymm) (hAF : ∀ x y : X, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2) :
    ∃ z : X, ∀ x : X, B x z = 0 → B x x ≤ 0 := by
  by_cases hpos : ∃ z : X, 0 < B z z
  · obtain ⟨z, hz⟩ := hpos
    refine ⟨z, fun x hxz ↦ ?_⟩
    have hzx : B z x = 0 := (hB.eq z x).trans hxz
    have hle := hAF x z hz.le
    rw [← hB.eq z x, hzx, zero_pow two_ne_zero] at hle
    exact nonpos_of_mul_nonpos_left hle hz
  · push Not at hpos
    exact ⟨0, fun x _ ↦ hpos x⟩

/-- **Aleksandrov–Fenchel Hyperbolic Bilinear Form Equivalence**: for any symmetric bilinear form
`B` on a nontrivial real vector space `X`, the following four properties are equivalent:
1. `∀ x y : X, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2` (`B.IsHyperbolicForm`);
2. `∃ z : X, ∀ x : X, B x z = 0 → B x x ≤ 0`;
3. `∃ H : Submodule ℝ X, IsCoatom H ∧ ∀ x ∈ H, B x x ≤ 0`;
4. `∃ φ : X →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ x ∈ LinearMap.ker φ, B x x ≤ 0`. -/
theorem IsSymm.aleksandrovFenchel_tfae [Nontrivial X] {B : BilinForm ℝ X} (hB : B.IsSymm) :
    List.TFAE [
      ∀ x y : X, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2,
      ∃ z : X, ∀ x : X, B x z = 0 → B x x ≤ 0,
      ∃ H : Submodule ℝ X, IsCoatom H ∧ ∀ x ∈ H, B x x ≤ 0,
      ∃ φ : X →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ x ∈ LinearMap.ker φ, B x x ≤ 0
    ] := by
  tfae_have 1 → 2 := hB.exists_nonpos_orthogonal_of_forall_mul_self_le_sq
  tfae_have 2 → 3 := fun ⟨z, hz⟩ ↦ by
    let φ : X →ₗ[ℝ] ℝ := B z
    by_cases hφ : φ = 0
    · obtain ⟨H, hH⟩ := Submodule.exists_isCoatom (X := X)
      refine ⟨H, hH, fun x _ ↦ hz x ?_⟩
      rw [hB.eq x z]
      exact LinearMap.congr_fun hφ x
    · refine ⟨LinearMap.ker φ, (Submodule.isCoatom_iff_exists_ne_zero_ker _).mpr ⟨φ, hφ, rfl⟩,
        fun x hx ↦ hz x ?_⟩
      rw [hB.eq x z]
      exact hx
  tfae_have 3 → 4 := fun ⟨H, hco, hH⟩ ↦ by
    obtain ⟨φ, hφ, rfl⟩ := (Submodule.isCoatom_iff_exists_ne_zero_ker H).mp hco
    exact ⟨φ, hφ, hH⟩
  tfae_have 4 → 1 := fun ⟨_, _, hφ⟩ x y hy ↦ hB.mul_self_le_sq_of_nonpos_ker hφ hy
  tfae_finish

/-- On a nontrivial real vector space `X`, any symmetric bilinear form satisfying the
Aleksandrov–Fenchel reversed Cauchy–Schwarz inequality admits a coatomic hyperplane on which `B` is
negative semidefinite. -/
theorem IsSymm.exists_coatom_nonpos_of_forall_mul_self_le_sq [Nontrivial X] {B : BilinForm ℝ X}
    (hB : B.IsSymm) (hAF : ∀ x y : X, 0 ≤ B y y → B x x * B y y ≤ (B x y) ^ 2) :
    ∃ H : Submodule ℝ X, IsCoatom H ∧ ∀ x ∈ H, B x x ≤ 0 :=
  (hB.aleksandrovFenchel_tfae.out 1 3).mp hAF

/-- **Cauchy–Schwarz radical extraction on a negative-semidefinite orthogonal hyperplane**: if `B`
is symmetric, `0 < B z z`, `B` is nonpositive on `{w : X | B w z = 0}`, and `x` satisfies both
`B x z = 0` and `B x x = 0`, then `x` lies in the radical of `B` (`∀ y : X, B x y = 0`). -/
theorem IsSymm.eq_zero_of_nonpos_ker_of_self_eq_zero {B : BilinForm ℝ X} (hB : B.IsSymm)
    {z x : X} (hz : 0 < B z z) (horth : ∀ w : X, B w z = 0 → B w w ≤ 0) (hxz : B x z = 0)
    (hxx : B x x = 0) (y : X) : B x y = 0 := by
  let H : Submodule ℝ X := LinearMap.ker (B z)
  have hxH : x ∈ H := by
    change B z x = 0
    rw [hB.eq z x]
    exact hxz
  let w : X := B z z • y - B y z • z
  have hwH : w ∈ H := by
    change B z (B z z • y - B y z • z) = 0
    simp only [map_sub, map_smul, smul_eq_mul, hB.eq z y]
    ring
  have hnonneg : ∀ u : H, 0 ≤ (-B.restrict H) u u := fun u ↦ by
    simp only [LinearMap.neg_apply, restrict_apply, LinearMap.domRestrict_apply,
      Left.nonneg_neg_iff]
    exact horth u.val ((hB.eq u.val z).trans u.property)
  have hsymm : LinearMap.IsSymm (-B.restrict H) := isSymm_iff.mp (hB.restrict H).neg
  have hcs := (-B.restrict H).apply_sq_le_of_symm hnonneg hsymm ⟨x, hxH⟩ ⟨w, hwH⟩
  simp only [LinearMap.neg_apply, restrict_apply, LinearMap.domRestrict_apply, neg_sq, hxx,
    neg_zero, zero_mul] at hcs
  have hpair0 : B x w = 0 := eq_zero_of_pow_eq_zero (le_antisymm hcs (sq_nonneg _))
  have hexp : B x w = B z z * B x y := by
    simp only [w, map_sub, map_smul, smul_eq_mul, hxz, mul_zero, sub_zero]
  exact (mul_eq_zero.mp (hexp.symm.trans hpair0)).resolve_left hz.ne'

end HyperbolicForm

section FiniteDimensionalBridge

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- **Finite-Dimensional Inertia Bridge**: for a symmetric bilinear form `B` on a
finite-dimensional real vector space `X`, the positive index of inertia `sigPos B.toQuadraticMap` is
at most `1` if and only if `B` is an Aleksandrov–Fenchel hyperbolic form (`B.IsHyperbolicForm`). -/
theorem IsSymm.sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm {B : BilinForm ℝ X}
    (hB : B.IsSymm) :
    _root_.sigPos B.toQuadraticMap ≤ 1 ↔ B.IsHyperbolicForm := by
  classical
  constructor
  · intro hle
    have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares B.toQuadraticMap
    have hcard : {i : Fin (Module.finrank ℝ X) | 0 < w i}.ncard ≤ 1 := by
      rwa [← QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
    have hex_ker : ∃ φ : X →ₗ[ℝ] ℝ, ∀ v ∈ LinearMap.ker φ, B v v ≤ 0 := by
      by_cases hne : {i : Fin (Module.finrank ℝ X) | 0 < w i}.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have honly : ∀ i, 0 < w i → i = i₀ := fun i hi ↦ by
          by_contra hne_i
          have hsub : ({i, i₀} : Set _) ⊆ {j | 0 < w j} := by
            rintro j (rfl | rfl) <;> assumption
          have h2 := (Set.ncard_pair hne_i).symm.trans_le (Set.ncard_le_ncard hsub)
          omega
        refine ⟨(LinearMap.proj i₀).comp e.toLinearEquiv.toLinearMap, fun v hv ↦ ?_⟩
        rw [← LinearMap.BilinMap.toQuadraticMap_apply, ← e.map_app,
          QuadraticMap.weightedSumSquares_apply]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          have hv0 : e v i = 0 := hv
          simp [hv0]
        · exact smul_nonpos_of_nonpos_of_nonneg (not_lt.mp fun hp ↦ hi (honly i hp))
            (mul_self_nonneg _)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, fun v _ ↦ ?_⟩
        rw [← LinearMap.BilinMap.toQuadraticMap_apply, ← e.map_app,
          QuadraticMap.weightedSumSquares_apply]
        exact Finset.sum_nonpos fun i _ ↦ smul_nonpos_of_nonpos_of_nonneg
          (not_lt.mp fun hp ↦ Set.notMem_empty i (hne ▸ hp)) (mul_self_nonneg _)
    obtain ⟨φ, hφ⟩ := hex_ker
    exact fun x y hy ↦ hB.mul_self_le_sq_of_nonpos_ker hφ hy
  · intro hAF
    obtain ⟨z, hz⟩ := hB.exists_nonpos_orthogonal_of_forall_mul_self_le_sq hAF
    let φ : X →ₗ[ℝ] ℝ := B z
    have hker : ∀ v ∈ LinearMap.ker φ, B.toQuadraticMap v ≤ 0 := fun v hv ↦ by
      rw [LinearMap.BilinMap.toQuadraticMap_apply]
      exact hz v ((hB.eq v z).trans hv)
    have hdim := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    have hsig := QuadraticForm.sigPos_add_finrank_le_of_nonpos hker
    omega

end FiniteDimensionalBridge

section Witnesses

/-- The standard two-dimensional Lorentzian (Minkowski) symmetric bilinear form
`(x, y) ↦ x 0 * y 0 - x 1 * y 1` on `Fin 2 → ℝ`. -/
def minkowskiFinTwoBilin : BilinForm ℝ (Fin 2 → ℝ) :=
  ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)) -
    ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1))

/-- Definitional unfolding of `LinearMap.BilinForm.minkowskiFinTwoBilin`. -/
theorem minkowskiFinTwoBilin_def :
    minkowskiFinTwoBilin =
      ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)) -
        ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)) :=
  rfl

@[simp, grind =]
theorem minkowskiFinTwoBilin_apply (x y : Fin 2 → ℝ) :
    minkowskiFinTwoBilin x y = x 0 * y 0 - x 1 * y 1 :=
  rfl

/-- Symmetry of `minkowskiFinTwoBilin`. -/
theorem isSymm_minkowskiFinTwoBilin : minkowskiFinTwoBilin.IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm]⟩

/-- On `Fin 2 → ℝ`, the Minkowski form satisfies the unconditional reversed Cauchy–Schwarz
inequality `minkowskiFinTwoBilin x x * minkowskiFinTwoBilin y y ≤ (minkowskiFinTwoBilin x y) ^ 2`
for all `x, y` by Lagrange's identity. -/
theorem minkowskiFinTwoBilin_mul_self_le_sq (x y : Fin 2 → ℝ) :
    minkowskiFinTwoBilin x x * minkowskiFinTwoBilin y y ≤ (minkowskiFinTwoBilin x y) ^ 2 := by
  simp only [minkowskiFinTwoBilin_apply]
  linarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]

/-- Positive witness: the Minkowski form `minkowskiFinTwoBilin` on `Fin 2 → ℝ` satisfies
`IsHyperbolicForm`. -/
theorem isHyperbolicForm_minkowskiFinTwoBilin : minkowskiFinTwoBilin.IsHyperbolicForm :=
  fun x y ↦ Function.const _ (minkowskiFinTwoBilin_mul_self_le_sq x y)

/-- Active positive inertia witness: `minkowskiFinTwoBilin` has positive index of inertia equal to
`1` on the nontrivial carrier `Fin 2 → ℝ`. -/
theorem sigPos_minkowskiFinTwoBilin_eq_one :
    _root_.sigPos minkowskiFinTwoBilin.toQuadraticMap = 1 := by
  have hle : _root_.sigPos minkowskiFinTwoBilin.toQuadraticMap ≤ 1 :=
    (isSymm_minkowskiFinTwoBilin.sigPos_toQuadraticMap_le_one_iff_isHyperbolicForm).mpr
      isHyperbolicForm_minkowskiFinTwoBilin
  let e₀ : Fin 2 → ℝ := ![1, 0]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hposDef : (minkowskiFinTwoBilin.toQuadraticMap.restrict (ℝ ∙ e₀)).PosDef := by
    rintro ⟨v, hv⟩ hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := by
      rintro rfl
      exact hv0 (by simp)
    rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      minkowskiFinTwoBilin_apply]
    simp only [Pi.smul_apply, smul_eq_mul, e₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_zero, sub_zero]
    exact mul_self_pos.mpr hc
  have hge : 1 ≤ _root_.sigPos minkowskiFinTwoBilin.toQuadraticMap := by
    rw [← finrank_span_singleton (K := ℝ) he₀_ne]
    exact le_sigPos_of_posDef minkowskiFinTwoBilin.toQuadraticMap hposDef
  omega

/-- The standard two-dimensional Euclidean dot-product symmetric bilinear form
`(x, y) ↦ x 0 * y 0 + x 1 * y 1` on `Fin 2 → ℝ`. -/
def euclideanFinTwoBilin : BilinForm ℝ (Fin 2 → ℝ) :=
  ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)) +
    ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1))

/-- Definitional unfolding of `LinearMap.BilinForm.euclideanFinTwoBilin`. -/
theorem euclideanFinTwoBilin_def :
    euclideanFinTwoBilin =
      ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)) +
        ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)) :=
  rfl

@[simp, grind =]
theorem euclideanFinTwoBilin_apply (x y : Fin 2 → ℝ) :
    euclideanFinTwoBilin x y = x 0 * y 0 + x 1 * y 1 :=
  rfl

/-- Symmetry of `euclideanFinTwoBilin`. -/
theorem isSymm_euclideanFinTwoBilin : euclideanFinTwoBilin.IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm]⟩

/-- Negative witness: the Euclidean dot-product form `euclideanFinTwoBilin` on `Fin 2 → ℝ` does NOT
satisfy `IsHyperbolicForm`. -/
theorem not_isHyperbolicForm_euclideanFinTwoBilin : ¬ euclideanFinTwoBilin.IsHyperbolicForm := by
  intro h
  have hle := h ![1, 0] ![0, 1] (by norm_num)
  norm_num at hle

end Witnesses

end LinearMap.BilinForm
