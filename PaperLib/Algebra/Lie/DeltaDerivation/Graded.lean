module

public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Lie.Graded
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Graded $\delta$-Derivations of Lie Algebras

This module develops the theory of homogeneous $\delta$-derivations and graded decomposition on
finitely generated graded Lie algebras over arbitrary commutative rings:

1. **Homogeneous $\delta$-derivations**: `LieAlgebra.IsHomogeneousDeltaDerivation`
   (`φ` is a `δ`-derivation satisfying `φ (ℒ h) ⊆ ℒ (g + h)` for all `h : G`), closure under `0`,
   `+`, `-`, and `R`-scalar multiplication, and the corresponding submodules
   `LieAlgebra.homogeneousDeltaDerivationSubmodule` (inside `deltaDerivationSubmodule R L δ`) and
   `LieAlgebra.homogeneousDeltaDerivationEndSubmodule` (inside `Module.End R L`).
2. **Equalizer Lie subalgebra and homogeneous projections**: for any two `δ`-derivations `φ, ψ`,
   their locus of agreement `{x | φ x = ψ x}` forms a Lie subalgebra
   `LieAlgebra.IsDeltaDerivation.eqSubalgebra`, yielding the generator extensionality principle
   `LieAlgebra.IsDeltaDerivation.ext_of_lieSpan_eq_top`. Given an internal direct-sum
   decomposition `ℒ` graded by an additive group `G`, `LieAlgebra.gradeProj ℒ φ g` extracts the
   degree-`g` homogeneous component of `φ`, and
   `LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj` proves that whenever
   `[GradedLieAlgebra ℒ]` holds, `gradeProj ℒ φ g` is a homogeneous `δ`-derivation of degree `g`.
3. **Finitely generated graded decomposition**: whenever `L` is finitely generated as a Lie
   algebra (`∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤`), every `δ`-derivation is
   a finite sum of its homogeneous projections (`IsDeltaDerivation.exists_finset_sum_gradeProj`),
   and the homogeneous submodules form an internal direct sum
   (`LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule`). Over `ZMod 2`, every
   `δ`-derivation decomposes uniquely into even and odd homogeneous components
   (`IsDeltaDerivation.exists_even_odd_decomp`, `LieAlgebra.even_odd_decomp_unique`).
4. **Nontrivial concrete witness**: equipping `TauCeti.heisenberg R` with its `ZMod 2`-grading
   (`x, y` in degree `1` and `z` in degree `0`), we prove `GradedLieAlgebra` and finite generation
   by `{x, y}`, establish `DirectSum.IsInternal` on its homogeneous `δ`-derivation submodules,
   and exhibit a concrete mixed `(2⁻¹)`-derivation on `TauCeti.heisenberg ℚ` whose degree-`0` and
   degree-`1` components are both nontrivial.

## Main declarations

* `LieAlgebra.IsHomogeneousDeltaDerivation`, `LieAlgebra.isHomogeneousDeltaDerivation_def`,
  `LieAlgebra.isHomogeneousDeltaDerivation_iff`,
  `LieAlgebra.homogeneousDeltaDerivationSubmodule`,
  `LieAlgebra.homogeneousDeltaDerivationEndSubmodule`.
* `LieAlgebra.IsDeltaDerivation.eqSubalgebra`,
  `LieAlgebra.IsDeltaDerivation.ext_of_lieSpan_eq_top`.
* `LieAlgebra.gradeProj`, `LieAlgebra.gradeProj_of_mem`, `LieAlgebra.gradeProj_mem`,
  `LieAlgebra.gradeProj_apply`,
  `LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj`.
* `LieAlgebra.IsDeltaDerivation.exists_finset_sum_gradeProj`,
  `LieAlgebra.iSupIndep_homogeneousDeltaDerivationSubmodule`,
  `LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule`,
  `LieAlgebra.IsDeltaDerivation.sum_gradeProj_of_fintype`,
  `LieAlgebra.IsDeltaDerivation.exists_even_odd_decomp`, `LieAlgebra.even_odd_decomp_unique`,
  `LieAlgebra.IsDeltaDerivation.existsUnique_even_odd_decomp`.
* `LieAlgebra.heisenbergParityGrading`, `LieAlgebra.instGradedLieAlgebraHeisenbergParityGrading`,
  `LieAlgebra.lieSpan_heisenbergX_heisenbergY`,
  `LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule_heisenberg`,
  `LieAlgebra.heisenbergShiftDeriv`, `LieAlgebra.heisenbergMixedDeriv`.

## References

* Yang Yang, Xiaomin Tang, Abror Khudoyberdiyev, *Transposed Poisson structures on Schrodinger
  algebra in (n+1)-dimensional space-time*, arXiv:2303.08180 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped DirectSum

namespace LieAlgebra

/-! ### 1. Homogeneous $\delta$-derivations -/

section HomogeneousDef

variable {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : G → Submodule R L) [Add G]

/-- An `R`-linear endomorphism `φ : L →ₗ[R] L` is a *homogeneous `δ`-derivation of degree `g`*
with respect to a `G`-indexed family of submodules `ℒ` if it is a `δ`-derivation and satisfies
`φ (ℒ h) ⊆ ℒ (g + h)` for all `h : G`. -/
def IsHomogeneousDeltaDerivation (δ : R) (g : G) (φ : L →ₗ[R] L) : Prop :=
  IsDeltaDerivation δ φ ∧ ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → φ x ∈ ℒ (g + h)

/-- Definitional unfolding of `LieAlgebra.IsHomogeneousDeltaDerivation`. -/
theorem isHomogeneousDeltaDerivation_def {δ : R} {g : G} {φ : L →ₗ[R] L} :
    IsHomogeneousDeltaDerivation ℒ δ g φ =
      (IsDeltaDerivation δ φ ∧ ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → φ x ∈ ℒ (g + h)) := rfl

/-- Characterization of `LieAlgebra.IsHomogeneousDeltaDerivation`. -/
@[simp, grind =]
theorem isHomogeneousDeltaDerivation_iff {δ : R} {g : G} {φ : L →ₗ[R] L} :
    IsHomogeneousDeltaDerivation ℒ δ g φ ↔
      IsDeltaDerivation δ φ ∧ ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → φ x ∈ ℒ (g + h) := Iff.rfl

/-- Extract the underlying `IsDeltaDerivation` property from a homogeneous `δ`-derivation. -/
theorem IsHomogeneousDeltaDerivation.isDeltaDerivation {ℒ : G → Submodule R L} {δ : R} {g : G}
    {φ : L →ₗ[R] L} (hφ : IsHomogeneousDeltaDerivation ℒ δ g φ) :
    IsDeltaDerivation δ φ := hφ.1

/-- Apply the degree-shifting property of a homogeneous `δ`-derivation. -/
theorem IsHomogeneousDeltaDerivation.map_mem {ℒ : G → Submodule R L} {δ : R} {g : G}
    {φ : L →ₗ[R] L} (hφ : IsHomogeneousDeltaDerivation ℒ δ g φ) {h : G} {x : L}
    (hx : x ∈ ℒ h) : φ x ∈ ℒ (g + h) := hφ.2 hx

/-- The zero endomorphism is a homogeneous `δ`-derivation of every degree `g`. -/
theorem isHomogeneousDeltaDerivation_zero (δ : R) (g : G) :
    IsHomogeneousDeltaDerivation ℒ δ g (0 : L →ₗ[R] L) :=
  ⟨isDeltaDerivation_zero δ, fun h _ _ ↦ (ℒ (g + h)).zero_mem⟩

/-- The sum of two homogeneous `δ`-derivations of degree `g` is homogeneous of degree `g`. -/
theorem IsHomogeneousDeltaDerivation.add {ℒ : G → Submodule R L} {δ : R} {g : G}
    {φ ψ : L →ₗ[R] L} (hφ : IsHomogeneousDeltaDerivation ℒ δ g φ)
    (hψ : IsHomogeneousDeltaDerivation ℒ δ g ψ) :
    IsHomogeneousDeltaDerivation ℒ δ g (φ + ψ) :=
  ⟨hφ.1.add hψ.1, fun h _ hx ↦ (ℒ (g + h)).add_mem (hφ.2 hx) (hψ.2 hx)⟩

/-- The negation of a homogeneous `δ`-derivation of degree `g` is homogeneous of degree `g`. -/
theorem IsHomogeneousDeltaDerivation.neg {ℒ : G → Submodule R L} {δ : R} {g : G}
    {φ : L →ₗ[R] L} (hφ : IsHomogeneousDeltaDerivation ℒ δ g φ) :
    IsHomogeneousDeltaDerivation ℒ δ g (-φ) :=
  ⟨hφ.1.neg, fun h _ hx ↦ (ℒ (g + h)).neg_mem (hφ.2 hx)⟩

/-- The difference of two homogeneous `δ`-derivations of degree `g` is homogeneous of degree `g`. -/
theorem IsHomogeneousDeltaDerivation.sub {ℒ : G → Submodule R L} {δ : R} {g : G}
    {φ ψ : L →ₗ[R] L} (hφ : IsHomogeneousDeltaDerivation ℒ δ g φ)
    (hψ : IsHomogeneousDeltaDerivation ℒ δ g ψ) :
    IsHomogeneousDeltaDerivation ℒ δ g (φ - ψ) :=
  ⟨hφ.1.sub hψ.1, fun h _ hx ↦ (ℒ (g + h)).sub_mem (hφ.2 hx) (hψ.2 hx)⟩

/-- An `R`-scalar multiple of a homogeneous `δ`-derivation of degree `g` is homogeneous of
degree `g`. -/
theorem IsHomogeneousDeltaDerivation.smul {ℒ : G → Submodule R L} {δ : R} (r : R) {g : G}
    {φ : L →ₗ[R] L} (hφ : IsHomogeneousDeltaDerivation ℒ δ g φ) :
    IsHomogeneousDeltaDerivation ℒ δ g (r • φ) :=
  ⟨hφ.1.smul r, fun h _ hx ↦ (ℒ (g + h)).smul_mem r (hφ.2 hx)⟩

variable (R L) in
/-- The `R`-submodule of degree-`g` homogeneous `δ`-derivations inside
`deltaDerivationSubmodule R L δ`. -/
def homogeneousDeltaDerivationSubmodule (δ : R) (g : G) :
    Submodule R (deltaDerivationSubmodule R L δ) where
  carrier := {φ | IsHomogeneousDeltaDerivation ℒ δ g (φ : L →ₗ[R] L)}
  zero_mem' := isHomogeneousDeltaDerivation_zero ℒ δ g
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

variable (R L) in
/-- Carrier set definition of `LieAlgebra.homogeneousDeltaDerivationSubmodule`. -/
theorem homogeneousDeltaDerivationSubmodule_def (δ : R) (g : G) :
    (homogeneousDeltaDerivationSubmodule R L ℒ δ g : Set (deltaDerivationSubmodule R L δ)) =
      {φ : deltaDerivationSubmodule R L δ |
        IsHomogeneousDeltaDerivation ℒ δ g (φ : L →ₗ[R] L)} := rfl

/-- Membership characterization for `LieAlgebra.homogeneousDeltaDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_homogeneousDeltaDerivationSubmodule_iff {ℒ : G → Submodule R L} {δ : R} {g : G}
    {φ : deltaDerivationSubmodule R L δ} :
    φ ∈ homogeneousDeltaDerivationSubmodule R L ℒ δ g ↔
      ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → (φ : L →ₗ[R] L) x ∈ ℒ (g + h) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨mem_deltaDerivationSubmodule_iff.mp φ.property, h⟩⟩

/-- Equivalence between membership in `homogeneousDeltaDerivationSubmodule` and
`IsHomogeneousDeltaDerivation`. -/
theorem mem_homogeneousDeltaDerivationSubmodule_iff_isHomogeneous {ℒ : G → Submodule R L}
    {δ : R} {g : G} {φ : deltaDerivationSubmodule R L δ} :
    φ ∈ homogeneousDeltaDerivationSubmodule R L ℒ δ g ↔
      IsHomogeneousDeltaDerivation ℒ δ g (φ : L →ₗ[R] L) := Iff.rfl

variable (R L) in
/-- The `R`-submodule of degree-`g` homogeneous `δ`-derivations inside `Module.End R L`. -/
def homogeneousDeltaDerivationEndSubmodule (δ : R) (g : G) :
    Submodule R (Module.End R L) where
  carrier := {φ | IsHomogeneousDeltaDerivation ℒ δ g φ}
  zero_mem' := isHomogeneousDeltaDerivation_zero ℒ δ g
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

variable (R L) in
/-- Carrier set definition of `LieAlgebra.homogeneousDeltaDerivationEndSubmodule`. -/
theorem homogeneousDeltaDerivationEndSubmodule_def (δ : R) (g : G) :
    (homogeneousDeltaDerivationEndSubmodule R L ℒ δ g : Set (Module.End R L)) =
      {φ | IsHomogeneousDeltaDerivation ℒ δ g φ} := rfl

/-- Membership characterization for `LieAlgebra.homogeneousDeltaDerivationEndSubmodule`. -/
@[simp, grind =]
theorem mem_homogeneousDeltaDerivationEndSubmodule_iff {ℒ : G → Submodule R L} {δ : R} {g : G}
    {φ : Module.End R L} :
    φ ∈ homogeneousDeltaDerivationEndSubmodule R L ℒ δ g ↔
      IsHomogeneousDeltaDerivation ℒ δ g φ := Iff.rfl

/-- Every degree-`g` homogeneous `δ`-derivation belongs to `deltaDerivationSubmodule R L δ`. -/
theorem homogeneousDeltaDerivationEndSubmodule_le_deltaDerivationSubmodule (δ : R) (g : G) :
    homogeneousDeltaDerivationEndSubmodule R L ℒ δ g ≤ deltaDerivationSubmodule R L δ :=
  fun _ hφ ↦ mem_deltaDerivationSubmodule_iff.mpr hφ.1

/-- Pushing `homogeneousDeltaDerivationSubmodule` forward along the inclusion into `Module.End R L`
recovers `homogeneousDeltaDerivationEndSubmodule`. -/
theorem map_subtype_homogeneousDeltaDerivationSubmodule (δ : R) (g : G) :
    (homogeneousDeltaDerivationSubmodule R L ℒ δ g).map
      (deltaDerivationSubmodule R L δ).subtype =
        homogeneousDeltaDerivationEndSubmodule R L ℒ δ g := by
  ext φ
  simp only [Submodule.mem_map, Submodule.coe_subtype,
    mem_homogeneousDeltaDerivationSubmodule_iff_isHomogeneous,
    mem_homogeneousDeltaDerivationEndSubmodule_iff]
  exact ⟨fun ⟨ψ, hψ, hEq⟩ ↦ hEq ▸ hψ,
    fun hφ ↦ ⟨⟨φ, mem_deltaDerivationSubmodule_iff.mpr hφ.1⟩, hφ, rfl⟩⟩

end HomogeneousDef

/-! ### 2. Equalizer Lie subalgebra and homogeneous projections -/

section Equalizer

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The equalizer `{x : L | φ x = ψ x}` of two `δ`-derivations is a Lie subalgebra of `L`. -/
def IsDeltaDerivation.eqSubalgebra {δ : R} {φ ψ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) : LieSubalgebra R L where
  toSubmodule := LinearMap.eqLocus φ ψ
  lie_mem' {x y} hx hy := by
    change φ x = ψ x at hx
    change φ y = ψ y at hy
    change φ ⁅x, y⁆ = ψ ⁅x, y⁆
    rw [hφ.map_lie x y, hψ.map_lie x y, hx, hy]

/-- Underlying submodule of `IsDeltaDerivation.eqSubalgebra`. -/
@[simp]
theorem IsDeltaDerivation.eqSubalgebra_toSubmodule {δ : R} {φ ψ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) :
    (hφ.eqSubalgebra hψ).toSubmodule = LinearMap.eqLocus φ ψ := rfl

/-- Membership characterization for `IsDeltaDerivation.eqSubalgebra`. -/
@[simp, grind =]
theorem IsDeltaDerivation.mem_eqSubalgebra_iff {δ : R} {φ ψ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) {x : L} :
    x ∈ hφ.eqSubalgebra hψ ↔ φ x = ψ x := Iff.rfl

/-- Two `δ`-derivations that agree on a Lie-algebra generating set `s` are equal everywhere. -/
theorem IsDeltaDerivation.ext_of_lieSpan_eq_top {δ : R} {φ ψ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) {s : Set L}
    (hs : LieSubalgebra.lieSpan R L s = ⊤) (heq : ∀ x ∈ s, φ x = ψ x) :
    φ = ψ := by
  have hle : LieSubalgebra.lieSpan R L s ≤ hφ.eqSubalgebra hψ :=
    LieSubalgebra.lieSpan_le.mpr fun x hx ↦
      (hφ.mem_eqSubalgebra_iff hψ).mpr (heq x hx)
  rw [hs, top_le_iff] at hle
  refine LinearMap.ext fun x ↦ (hφ.mem_eqSubalgebra_iff hψ).mp ?_
  rw [hle]
  exact LieSubalgebra.mem_top x

end Equalizer

section GradeProj

variable {R L G : Type*} [Semiring R] [AddCommMonoid L] [Module R L] [Add G] [DecidableEq G]

/-- The degree-`g` homogeneous projection of an `R`-linear endomorphism `φ : L →ₗ[R] L` with
respect to a direct-sum decomposition `ℒ : G → Submodule R L`, acting on `x ∈ ℒ h` by
`(DirectSum.decompose ℒ (φ x) (g + h) : L)`. -/
def gradeProj (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ : L →ₗ[R] L) (g : G) : L →ₗ[R] L :=
  (DirectSum.toModule R G L fun m ↦
    (ℒ (g + m)).subtype ∘ₗ
      DirectSum.component R G (fun k ↦ ℒ k) (g + m) ∘ₗ
      (DirectSum.decomposeLinearEquiv ℒ).toLinearMap ∘ₗ
      φ ∘ₗ (ℒ m).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℒ).toLinearMap

/-- Definitional unfolding of `LieAlgebra.gradeProj`. -/
theorem gradeProj_def (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ : L →ₗ[R] L) (g : G) :
    gradeProj ℒ φ g =
      (DirectSum.toModule R G L fun m ↦
        (ℒ (g + m)).subtype ∘ₗ
          DirectSum.component R G (fun k ↦ ℒ k) (g + m) ∘ₗ
          (DirectSum.decomposeLinearEquiv ℒ).toLinearMap ∘ₗ
          φ ∘ₗ (ℒ m).subtype) ∘ₗ
        (DirectSum.decomposeLinearEquiv ℒ).toLinearMap := rfl

/-- Evaluation of `gradeProj ℒ φ g` on a homogeneous element `x ∈ ℒ h`. -/
theorem gradeProj_of_mem (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ : L →ₗ[R] L) (g : G) {h : G} {x : L} (hx : x ∈ ℒ h) :
    gradeProj ℒ φ g x = (DirectSum.decompose ℒ (φ x) (g + h) : L) := by
  change (DirectSum.toModule R G L _) (DirectSum.decomposeLinearEquiv ℒ x) = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℒ hx,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- Evaluation of `gradeProj ℒ φ g` on a coerced element of `ℒ h`. -/
@[simp, grind =]
theorem gradeProj_apply_coe (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ : L →ₗ[R] L) (g : G) {h : G} (x : ℒ h) :
    gradeProj ℒ φ g (x : L) = (DirectSum.decompose ℒ (φ x) (g + h) : L) :=
  gradeProj_of_mem ℒ φ g x.property

/-- For `x ∈ ℒ h`, `gradeProj ℒ φ g x` lies in `ℒ (g + h)`. -/
theorem gradeProj_mem (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ : L →ₗ[R] L) (g : G) {h : G} {x : L} (hx : x ∈ ℒ h) :
    gradeProj ℒ φ g x ∈ ℒ (g + h) := by
  rw [gradeProj_of_mem ℒ φ g hx]
  exact (DirectSum.decompose ℒ (φ x) (g + h)).property

/-- Pointwise sum formula for `gradeProj ℒ φ g` over the decomposition support of `x`. -/
theorem gradeProj_apply (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    [∀ (i : G) (a : ℒ i), Decidable (a ≠ 0)] (φ : L →ₗ[R] L) (g : G) (x : L) :
    gradeProj ℒ φ g x =
      ∑ m ∈ (DirectSum.decompose ℒ x).support,
        (DirectSum.decompose ℒ (φ (DirectSum.decompose ℒ x m : L)) (g + m) : L) := by
  conv_lhs => rw [← DirectSum.sum_support_decompose ℒ x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ gradeProj_of_mem ℒ φ g (DirectSum.decompose ℒ x m).property

/-- `gradeProj` vanishes on the zero endomorphism. -/
@[simp]
theorem gradeProj_zero (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ] (g : G) :
    gradeProj ℒ (0 : L →ₗ[R] L) g = 0 := by
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
  simp

/-- `gradeProj` is additive in the endomorphism argument. -/
@[simp]
theorem gradeProj_add (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ ψ : L →ₗ[R] L) (g : G) :
    gradeProj ℒ (φ + ψ) g = gradeProj ℒ φ g + gradeProj ℒ ψ g := by
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
  simp

/-- A degree-`g` homogeneous linear map is fixed by `gradeProj ℒ · g`. -/
theorem gradeProj_eq_self_of_mapsTo (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    {g : G} {φ : L →ₗ[R] L} (hφ : ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → φ x ∈ ℒ (g + h)) :
    gradeProj ℒ φ g = φ := by
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
  simp [DirectSum.decompose_of_mem_same ℒ (hφ x.property)]

/-- Under right cancellation on `G`, `gradeProj ℒ φ g₀` annihilates every linear map homogeneous
of degree `g ≠ g₀`. -/
theorem gradeProj_eq_zero_of_mapsTo_ne [IsRightCancelAdd G]
    (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ] {g g₀ : G} (hne : g ≠ g₀)
    {φ : L →ₗ[R] L} (hφ : ∀ ⦃h : G⦄ ⦃x : L⦄, x ∈ ℒ h → φ x ∈ ℒ (g + h)) :
    gradeProj ℒ φ g₀ = 0 := by
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, gradeProj_apply_coe, LinearMap.zero_apply]
  exact DirectSum.decompose_of_mem_ne ℒ (hφ x.property) fun hc ↦ hne (add_right_cancel hc)

end GradeProj

section GradeProjAlgebra

/-- `gradeProj` preserves scalar multiplication in the endomorphism argument. -/
@[simp]
theorem gradeProj_smul {R L G : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [Add G] [DecidableEq G] (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (r : R) (φ : L →ₗ[R] L) (g : G) :
    gradeProj ℒ (r • φ) g = r • gradeProj ℒ φ g := by
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
  simp [DirectSum.smul_apply]

/-- `gradeProj` preserves negation in the endomorphism argument (for `AddCommGroup L`). -/
@[simp]
theorem gradeProj_neg {R L G : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [Add G] [DecidableEq G] (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ : L →ₗ[R] L) (g : G) :
    gradeProj ℒ (-φ) g = -gradeProj ℒ φ g := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← gradeProj_add, neg_add_cancel, gradeProj_zero]

/-- `gradeProj` preserves subtraction in the endomorphism argument (for `AddCommGroup L`). -/
@[simp]
theorem gradeProj_sub {R L G : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [Add G] [DecidableEq G] (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (φ ψ : L →ₗ[R] L) (g : G) :
    gradeProj ℒ (φ - ψ) g = gradeProj ℒ φ g - gradeProj ℒ ψ g := by
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
  simp

end GradeProjAlgebra

section GradedBracketProj

variable {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommMonoid G] [IsCancelAdd G] [DecidableEq G]

private lemma coe_decompose_lie_add_of_right_mem (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {u y : L} {m k : G} (hy : y ∈ ℒ k) :
    (DirectSum.decompose ℒ ⁅u, y⁆ (m + k) : L) = ⁅(DirectSum.decompose ℒ u m : L), y⁆ := by
  induction u using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | @homogeneous i u =>
    have hmem : ⁅(u : L), y⁆ ∈ ℒ (i + k) := by
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem u.property hy
    by_cases him : i = m
    · subst him
      rw [DirectSum.decompose_of_mem_same ℒ hmem, DirectSum.decompose_of_mem_same ℒ u.property]
    · rw [DirectSum.decompose_of_mem_ne ℒ hmem fun hc ↦ him (add_right_cancel hc),
        DirectSum.decompose_of_mem_ne ℒ u.property him, zero_lie]
  | add a b ha hb => simp [add_lie, ha, hb]

private lemma coe_decompose_lie_add_of_left_mem (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    {x v : L} {h m : G} (hx : x ∈ ℒ h) :
    (DirectSum.decompose ℒ ⁅x, v⁆ (h + m) : L) = ⁅x, (DirectSum.decompose ℒ v m : L)⁆ := by
  induction v using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | @homogeneous j v =>
    have hmem : ⁅x, (v : L)⁆ ∈ ℒ (h + j) := by
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hx v.property
    by_cases hjm : j = m
    · subst hjm
      rw [DirectSum.decompose_of_mem_same ℒ hmem, DirectSum.decompose_of_mem_same ℒ v.property]
    · rw [DirectSum.decompose_of_mem_ne ℒ hmem fun hc ↦ hjm (add_left_cancel hc),
        DirectSum.decompose_of_mem_ne ℒ v.property hjm, lie_zero]
  | add a b ha hb => simp [lie_add, ha, hb]

/-- If `φ` is a `δ`-derivation of a graded Lie algebra `L`, then for every degree `g : G`, its
homogeneous projection `gradeProj ℒ φ g` is a homogeneous `δ`-derivation of degree `g`. -/
theorem IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
    (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ] {δ : R} {φ : L →ₗ[R] L}
    (hφ : IsDeltaDerivation δ φ) (g : G) :
    IsHomogeneousDeltaDerivation ℒ δ g (gradeProj ℒ φ g) := by
  refine ⟨fun x y ↦ ?_, fun _ _ hx ↦ gradeProj_mem ℒ φ g hx⟩
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_lie, smul_add, ha, hb]
    abel
  | @homogeneous h x =>
    induction y using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add a b ha hb =>
      simp only [lie_add, map_add, smul_add, ha, hb]
      abel
    | @homogeneous k y =>
      have hxy : ⁅(x : L), (y : L)⁆ ∈ ℒ (h + k) := by
        simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem x.property y.property
      rw [gradeProj_of_mem ℒ φ g hxy, hφ.map_lie (x : L) (y : L), DirectSum.decompose_smul,
        DirectSum.decompose_add, DirectSum.smul_apply, DirectSum.add_apply, SetLike.val_smul,
        Submodule.coe_add]
      congr 1
      rw [show g + (h + k) = (g + h) + k by abel,
        coe_decompose_lie_add_of_right_mem ℒ y.property, ← gradeProj_apply_coe ℒ φ g x,
        show (g + h) + k = h + (g + k) by abel,
        coe_decompose_lie_add_of_left_mem ℒ x.property, ← gradeProj_apply_coe ℒ φ g y]

end GradedBracketProj

/-! ### 3. Finitely generated graded decomposition and `ZMod 2` specialization -/

section GradedDecomposition

variable {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Independence of the submodules of homogeneous `δ`-derivations inside
`deltaDerivationSubmodule R L δ` (requires only right cancellation on `G`). -/
theorem iSupIndep_homogeneousDeltaDerivationSubmodule
    [Add G] [IsRightCancelAdd G] [DecidableEq G]
    (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ] (δ : R) :
    iSupIndep (homogeneousDeltaDerivationSubmodule R L ℒ δ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum g₀ hg₀
  apply Subtype.ext
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, ZeroMemClass.coe_zero,
    LinearMap.zero_apply]
  have hx0 : ∑ g ∈ s, (f g : L →ₗ[R] L) (x : L) = 0 := by
    have hcoe : ((∑ g ∈ s, f g : deltaDerivationSubmodule R L δ) : L →ₗ[R] L) = 0 :=
      congrArg Subtype.val hsum
    have hcoe' : (∑ g ∈ s, (f g : L →ₗ[R] L)) = 0 := by
      simpa only [Submodule.coe_sum] using hcoe
    simpa only [LinearMap.sum_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun hcoe' (x : L)
  have hdec := congrArg (fun z : L ↦ (DirectSum.decompose ℒ z (g₀ + h) : L)) hx0
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
    DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero] at hdec
  rw [← hdec, Finset.sum_eq_single g₀]
  · exact (DirectSum.decompose_of_mem_same ℒ
      ((mem_homogeneousDeltaDerivationSubmodule_iff.mp (hf g₀ hg₀)) x.property)).symm
  · intro g hg hne
    exact DirectSum.decompose_of_mem_ne ℒ
      ((mem_homogeneousDeltaDerivationSubmodule_iff.mp (hf g hg)) x.property)
      fun hc ↦ hne (add_right_cancel hc)
  · intro hnot
    exact absurd hg₀ hnot

/-- Independence of the submodules of homogeneous `δ`-derivations inside `Module.End R L`. -/
theorem iSupIndep_homogeneousDeltaDerivationEndSubmodule
    [Add G] [IsRightCancelAdd G] [DecidableEq G]
    (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ] (δ : R) :
    iSupIndep (homogeneousDeltaDerivationEndSubmodule R L ℒ δ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum g₀ hg₀
  let f' : G → deltaDerivationSubmodule R L δ := fun g ↦
    if hg : g ∈ s then ⟨f g, (mem_homogeneousDeltaDerivationEndSubmodule_iff.mp (hf g hg)).1⟩
    else 0
  have hf' : ∀ g ∈ s, f' g ∈ homogeneousDeltaDerivationSubmodule R L ℒ δ g := fun g hg ↦ by
    simp only [f', hg, ↓reduceDIte, mem_homogeneousDeltaDerivationSubmodule_iff_isHomogeneous]
    exact mem_homogeneousDeltaDerivationEndSubmodule_iff.mp (hf g hg)
  have hsum' : ∑ g ∈ s, f' g = 0 := by
    apply Subtype.ext
    have hcoe : ∑ g ∈ s, (f' g : L →ₗ[R] L) = ∑ g ∈ s, f g :=
      Finset.sum_congr rfl fun g hg ↦ by simp only [f', hg, ↓reduceDIte]
    simpa only [Submodule.coe_sum, ZeroMemClass.coe_zero, hcoe] using hsum
  have hg₀' := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (iSupIndep_homogeneousDeltaDerivationSubmodule ℒ δ) s f' hf' hsum' g₀ hg₀
  have hval := congrArg Subtype.val hg₀'
  simpa only [f', hg₀, ↓reduceDIte, ZeroMemClass.coe_zero] using hval

variable [AddCommGroup G] [DecidableEq G]

/-- **Finitely generated graded decomposition**: if `S : Finset L` generates `L` as a Lie algebra
and `φ` is a `δ`-derivation of a `G`-graded Lie algebra `L`, then `φ` is the sum of its
homogeneous projections `gradeProj ℒ φ g` over a finite set `T : Finset G`. -/
theorem IsDeltaDerivation.exists_finset_sum_gradeProj
    (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ] {S : Finset L}
    (hS : LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) :
    ∃ T : Finset G, φ = ∑ g ∈ T, gradeProj ℒ φ g := by
  classical
  let Q : Finset G := S.biUnion fun y ↦ (DirectSum.decompose ℒ y).support
  let R' : Finset G :=
    S.biUnion fun y ↦ Q.biUnion fun m ↦
      (DirectSum.decompose ℒ (φ (DirectSum.decompose ℒ y m : L))).support
  let T : Finset G := Finset.image₂ (· - ·) R' Q
  refine ⟨T, ?_⟩
  have hsum : IsDeltaDerivation δ (∑ g ∈ T, gradeProj ℒ φ g) := by
    have hmem : ∑ g ∈ T, gradeProj ℒ φ g ∈ deltaDerivationSubmodule R L δ :=
      Submodule.sum_mem _ fun g _ ↦
        mem_deltaDerivationSubmodule_iff.mpr (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ g).1
    exact mem_deltaDerivationSubmodule_iff.mp hmem
  refine hφ.ext_of_lieSpan_eq_top hsum hS fun y hy ↦ ?_
  have hyQ : (DirectSum.decompose ℒ y).support ⊆ Q := by
    intro m hm
    exact Finset.mem_biUnion.mpr ⟨y, hy, hm⟩
  have hy_eq : y = ∑ m ∈ Q, (DirectSum.decompose ℒ y m : L) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose ℒ y]
    refine Finset.sum_subset hyQ fun m _ hm ↦ ?_
    rw [DFinsupp.notMem_support_iff.mp hm, ZeroMemClass.coe_zero]
  rw [LinearMap.sum_apply]
  have hRHS : ∑ g ∈ T, gradeProj ℒ φ g y =
      ∑ g ∈ T, ∑ m ∈ Q,
        (DirectSum.decompose ℒ (φ (DirectSum.decompose ℒ y m : L)) (g + m) : L) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    conv_lhs => rw [hy_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ gradeProj_of_mem ℒ φ g (DirectSum.decompose ℒ y m).property
  rw [hRHS, Finset.sum_comm]
  conv_lhs => rw [hy_eq, map_sum]
  refine Finset.sum_congr rfl fun m hmQ ↦ ?_
  set u : L := φ (DirectSum.decompose ℒ y m : L)
  have himg : ∑ g ∈ T, (DirectSum.decompose ℒ u (g + m) : L) =
      ∑ r ∈ T.image (· + m), (DirectSum.decompose ℒ u r : L) := by
    symm
    exact Finset.sum_image fun a _ b _ hab ↦ add_right_cancel hab
  rw [himg]
  have hsub : (DirectSum.decompose ℒ u).support ⊆ T.image (· + m) := by
    intro r hr
    have hrR' : r ∈ R' :=
      Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_biUnion.mpr ⟨m, hmQ, hr⟩⟩
    exact Finset.mem_image.mpr ⟨r - m, Finset.mem_image₂_of_mem hrR' hmQ, sub_add_cancel r m⟩
  conv_lhs => rw [← DirectSum.sum_support_decompose ℒ u]
  refine Finset.sum_subset hsub fun r _ hr ↦ ?_
  rw [DFinsupp.notMem_support_iff.mp hr, ZeroMemClass.coe_zero]

variable (R L) in
/-- On any finitely generated `G`-graded Lie algebra, the submodules of homogeneous `δ`-derivations
form an internal direct sum decomposition of `deltaDerivationSubmodule R L δ`. -/
theorem isInternal_homogeneousDeltaDerivationSubmodule
    (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    (δ : R) (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤) :
    DirectSum.IsInternal (homogeneousDeltaDerivationSubmodule R L ℒ δ) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_homogeneousDeltaDerivationSubmodule ℒ δ, eq_top_iff.mpr fun φ _ ↦ ?_⟩
  obtain ⟨S, hS⟩ := hgen
  have hφ : IsDeltaDerivation δ (φ : L →ₗ[R] L) := mem_deltaDerivationSubmodule_iff.mp φ.property
  obtain ⟨T, hT⟩ := hφ.exists_finset_sum_gradeProj ℒ hS
  let ψ : G → deltaDerivationSubmodule R L δ := fun g ↦
    ⟨gradeProj ℒ (φ : L →ₗ[R] L) g,
      mem_deltaDerivationSubmodule_iff.mpr (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ g).1⟩
  have hφ_eq : φ = ∑ g ∈ T, ψ g := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum] using hT
  rw [hφ_eq]
  refine Submodule.sum_mem (iSup (homogeneousDeltaDerivationSubmodule R L ℒ δ)) fun g _ ↦
    Submodule.mem_iSup_of_mem g ?_
  exact mem_homogeneousDeltaDerivationSubmodule_iff_isHomogeneous.mpr
    (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ g)

/-- On a finitely generated Lie algebra graded by a finite abelian group `G`, every `δ`-derivation
is the sum of all its homogeneous projections `∑ g : G, gradeProj ℒ φ g`. -/
theorem IsDeltaDerivation.sum_gradeProj_of_fintype [Fintype G]
    (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) :
    φ = ∑ g : G, gradeProj ℒ φ g := by
  obtain ⟨S, hS⟩ := hgen
  obtain ⟨T, hT⟩ := hφ.exists_finset_sum_gradeProj ℒ hS
  have hzero : ∀ g₀ : G, g₀ ∉ T → gradeProj ℒ φ g₀ = 0 := by
    intro g₀ hg₀
    conv_lhs => rw [hT]
    have hsum_gp : gradeProj ℒ (∑ g ∈ T, gradeProj ℒ φ g) g₀ =
        ∑ g ∈ T, gradeProj ℒ (gradeProj ℒ φ g) g₀ := by
      refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun x ↦ ?_
      simp
    rw [hsum_gp]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hne : g ≠ g₀ := fun hc ↦ hg₀ (hc ▸ hg)
    exact gradeProj_eq_zero_of_mapsTo_ne ℒ hne fun _ _ hx ↦ gradeProj_mem ℒ φ g hx
  conv_lhs => rw [hT]
  exact Finset.sum_subset (Finset.subset_univ T) fun g _ hg ↦ hzero g hg

/-- Over `ZMod 2`, every `δ`-derivation of a finitely generated graded Lie algebra equals the sum
of its even and odd homogeneous projections `gradeProj ℒ φ 0 + gradeProj ℒ φ 1`. -/
theorem IsDeltaDerivation.eq_gradeProj_zero_add_gradeProj_one
    (ℒ : ZMod 2 → Submodule R L) [GradedLieAlgebra ℒ]
    (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) :
    φ = gradeProj ℒ φ 0 + gradeProj ℒ φ 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum := hφ.sum_gradeProj_of_fintype ℒ hgen
  rwa [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum

/-- Over `ZMod 2`, every `δ`-derivation of a finitely generated graded Lie algebra decomposes as
`φ = φ₀ + φ₁` into a degree-`0` and a degree-`1` homogeneous `δ`-derivation. -/
theorem IsDeltaDerivation.exists_even_odd_decomp
    (ℒ : ZMod 2 → Submodule R L) [GradedLieAlgebra ℒ]
    (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) :
    ∃ φ₀ φ₁ : L →ₗ[R] L,
      IsHomogeneousDeltaDerivation ℒ δ 0 φ₀ ∧
      IsHomogeneousDeltaDerivation ℒ δ 1 φ₁ ∧
      φ = φ₀ + φ₁ :=
  ⟨gradeProj ℒ φ 0, gradeProj ℒ φ 1,
    hφ.isHomogeneousDeltaDerivation_gradeProj ℒ 0,
    hφ.isHomogeneousDeltaDerivation_gradeProj ℒ 1,
    hφ.eq_gradeProj_zero_add_gradeProj_one ℒ hgen⟩

/-- Uniqueness of the `ZMod 2` homogeneous decomposition of a `δ`-derivation. -/
theorem even_odd_decomp_unique
    {ℒ : ZMod 2 → Submodule R L} [GradedLieAlgebra ℒ]
    {δ : R} {φ₀ φ₁ ψ₀ ψ₁ : L →ₗ[R] L}
    (hφ₀ : IsHomogeneousDeltaDerivation ℒ δ 0 φ₀)
    (hφ₁ : IsHomogeneousDeltaDerivation ℒ δ 1 φ₁)
    (hψ₀ : IsHomogeneousDeltaDerivation ℒ δ 0 ψ₀)
    (hψ₁ : IsHomogeneousDeltaDerivation ℒ δ 1 ψ₁)
    (heq : φ₀ + φ₁ = ψ₀ + ψ₁) :
    φ₀ = ψ₀ ∧ φ₁ = ψ₁ := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hp0 := congrArg (fun f : L →ₗ[R] L ↦ gradeProj ℒ f 0) heq
  have hp1 := congrArg (fun f : L →ₗ[R] L ↦ gradeProj ℒ f 1) heq
  simp only [gradeProj_add, gradeProj_eq_self_of_mapsTo ℒ hφ₀.2,
    gradeProj_eq_self_of_mapsTo ℒ hψ₀.2, gradeProj_eq_zero_of_mapsTo_ne ℒ h10 hφ₁.2,
    gradeProj_eq_zero_of_mapsTo_ne ℒ h10 hψ₁.2, add_zero] at hp0
  simp only [gradeProj_add, gradeProj_eq_self_of_mapsTo ℒ hφ₁.2,
    gradeProj_eq_self_of_mapsTo ℒ hψ₁.2, gradeProj_eq_zero_of_mapsTo_ne ℒ h01 hφ₀.2,
    gradeProj_eq_zero_of_mapsTo_ne ℒ h01 hψ₀.2, zero_add] at hp1
  exact ⟨hp0, hp1⟩

/-- Existence and uniqueness of the `ZMod 2` homogeneous decomposition of any `δ`-derivation on a
finitely generated `ZMod 2`-graded Lie algebra. -/
theorem IsDeltaDerivation.existsUnique_even_odd_decomp
    (ℒ : ZMod 2 → Submodule R L) [GradedLieAlgebra ℒ]
    (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : IsDeltaDerivation δ φ) :
    ∃! p : (L →ₗ[R] L) × (L →ₗ[R] L),
      IsHomogeneousDeltaDerivation ℒ δ 0 p.1 ∧
      IsHomogeneousDeltaDerivation ℒ δ 1 p.2 ∧
      φ = p.1 + p.2 := by
  obtain ⟨φ₀, φ₁, h0, h1, hsum⟩ := hφ.exists_even_odd_decomp ℒ hgen
  refine ⟨(φ₀, φ₁), ⟨h0, h1, hsum⟩, ?_⟩
  rintro ⟨ψ₀, ψ₁⟩ ⟨hψ0, hψ1, hsum'⟩
  obtain ⟨e0, e1⟩ := even_odd_decomp_unique hψ0 hψ1 h0 h1 (hsum'.symm.trans hsum)
  exact Prod.ext e0 e1

end GradedDecomposition

/-! ### 4. Nontrivial concrete witness on `TauCeti.heisenberg` -/

section HeisenbergWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical `ZMod 2`-grading on the three-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg R`, placing `x, y` in odd degree `1` and the central element `z` in even
degree `0`. -/
def heisenbergParityGrading (R : Type*) [CommRing R] :
    ZMod 2 → Submodule R (TauCeti.heisenberg R) :=
  fun g ↦ if g = 0 then Submodule.span R {TauCeti.heisenbergZ R}
    else Submodule.span R {TauCeti.heisenbergX R, TauCeti.heisenbergY R}

/-- Definitional unfolding of `LieAlgebra.heisenbergParityGrading`. -/
theorem heisenbergParityGrading_def (R : Type*) [CommRing R] :
    heisenbergParityGrading R = fun g ↦ if g = 0 then Submodule.span R {TauCeti.heisenbergZ R}
      else Submodule.span R {TauCeti.heisenbergX R, TauCeti.heisenbergY R} := rfl

/-- Degree-`0` piece of `LieAlgebra.heisenbergParityGrading`. -/
@[simp, grind =]
theorem heisenbergParityGrading_zero (R : Type*) [CommRing R] :
    heisenbergParityGrading R 0 = Submodule.span R {TauCeti.heisenbergZ R} := rfl

/-- Degree-`1` piece of `LieAlgebra.heisenbergParityGrading`. -/
@[simp, grind =]
theorem heisenbergParityGrading_one (R : Type*) [CommRing R] :
    heisenbergParityGrading R 1 =
      Submodule.span R {TauCeti.heisenbergX R, TauCeti.heisenbergY R} := by
  simp only [heisenbergParityGrading_def]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- Membership in the even piece `heisenbergParityGrading R 0` holds iff both superdiagonal
entries vanish. -/
theorem mem_heisenbergParityGrading_zero_iff {R : Type*} [CommRing R]
    {A : TauCeti.heisenberg R} :
    A ∈ heisenbergParityGrading R 0 ↔
      (A : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 ∧ (A : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := by
  rw [heisenbergParityGrading_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · rintro ⟨h01, h12⟩
    refine ⟨(A : Matrix (Fin 3) (Fin 3) R) 0 2, ?_⟩
    conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    simp [h01, h12]

/-- Membership in the odd piece `heisenbergParityGrading R 1` holds iff the corner entry
vanishes. -/
theorem mem_heisenbergParityGrading_one_iff {R : Type*} [CommRing R]
    {A : TauCeti.heisenberg R} :
    A ∈ heisenbergParityGrading R 1 ↔ (A : Matrix (Fin 3) (Fin 3) R) 0 2 = 0 := by
  rw [heisenbergParityGrading_one, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · intro h02
    refine ⟨(A : Matrix (Fin 3) (Fin 3) R) 0 1, (A : Matrix (Fin 3) (Fin 3) R) 1 2, ?_⟩
    conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    simp [h02]

private lemma zmod_two_eq_zero_or_one (g : ZMod 2) : g = 0 ∨ g = 1 := by
  fin_cases g
  · left; rfl
  · right; rfl

/-- The `ZMod 2`-grading `heisenbergParityGrading R` makes `TauCeti.heisenberg R` a
`GradedLieAlgebra` over any commutative ring `R`. -/
instance instGradedLieAlgebraHeisenbergParityGrading (R : Type*) [CommRing R] :
    GradedLieAlgebra (heisenbergParityGrading R) where
  decompose' A :=
    DirectSum.lof R (ZMod 2) (fun g ↦ heisenbergParityGrading R g) 0
      ⟨(A : Matrix (Fin 3) (Fin 3) R) 0 2 • TauCeti.heisenbergZ R,
        mem_heisenbergParityGrading_zero_iff.mpr (by simp)⟩ +
    DirectSum.lof R (ZMod 2) (fun g ↦ heisenbergParityGrading R g) 1
      ⟨(A : Matrix (Fin 3) (Fin 3) R) 0 1 • TauCeti.heisenbergX R +
          (A : Matrix (Fin 3) (Fin 3) R) 1 2 • TauCeti.heisenbergY R,
        mem_heisenbergParityGrading_one_iff.mpr (by simp)⟩
  left_inv A := by
    dsimp only
    rw [map_add, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    exact add_comm _ _
  right_inv x := by
    let dec : TauCeti.heisenberg R →ₗ[R] ⨁ g : ZMod 2, heisenbergParityGrading R g :=
      { toFun := fun A ↦
          DirectSum.lof R (ZMod 2) (fun g ↦ heisenbergParityGrading R g) 0
            ⟨(A : Matrix (Fin 3) (Fin 3) R) 0 2 • TauCeti.heisenbergZ R,
              mem_heisenbergParityGrading_zero_iff.mpr (by simp)⟩ +
          DirectSum.lof R (ZMod 2) (fun g ↦ heisenbergParityGrading R g) 1
            ⟨(A : Matrix (Fin 3) (Fin 3) R) 0 1 • TauCeti.heisenbergX R +
                (A : Matrix (Fin 3) (Fin 3) R) 1 2 • TauCeti.heisenbergY R,
              mem_heisenbergParityGrading_one_iff.mpr (by simp)⟩
        map_add' := fun A B ↦ by
          refine DirectSum.ext fun g ↦ Subtype.ext ?_
          simp only [DirectSum.add_apply, Submodule.coe_add, DirectSum.lof_eq_of,
            DirectSum.coe_of_apply]
          rcases zmod_two_eq_zero_or_one g with rfl | rfl
          · simp [add_smul]
          · simp [add_smul]; abel
        map_smul' := fun r A ↦ by
          refine DirectSum.ext fun g ↦ Subtype.ext ?_
          simp only [DirectSum.add_apply, Submodule.coe_add, DirectSum.smul_apply,
            SetLike.val_smul, DirectSum.lof_eq_of, DirectSum.coe_of_apply,
            RingHom.id_apply]
          rcases zmod_two_eq_zero_or_one g with rfl | rfl
          · simp [mul_smul]
          · simp [mul_smul, smul_add] }
    change dec (DirectSum.coeLinearMap (heisenbergParityGrading R) x) = x
    suffices h : dec.comp (DirectSum.coeLinearMap (heisenbergParityGrading R)) = LinearMap.id from
      DFunLike.congr_fun h x
    refine DirectSum.linearMap_ext R fun g ↦ LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
    rcases zmod_two_eq_zero_or_one g with rfl | rfl
    · have hv := mem_heisenbergParityGrading_zero_iff.mp v.property
      refine DirectSum.ext fun k ↦ Subtype.ext ?_
      simp only [dec, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.add_apply, Submodule.coe_add,
        DirectSum.lof_eq_of, DirectSum.coe_of_apply]
      rcases zmod_two_eq_zero_or_one k with rfl | rfl
      · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
        conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ v.val]
        simp [hv.1, hv.2]
      · simp [hv.1, hv.2]
    · have hv := mem_heisenbergParityGrading_one_iff.mp v.property
      refine DirectSum.ext fun k ↦ Subtype.ext ?_
      simp only [dec, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.add_apply, Submodule.coe_add,
        DirectSum.lof_eq_of, DirectSum.coe_of_apply]
      rcases zmod_two_eq_zero_or_one k with rfl | rfl
      · simp [hv]
      · simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
        conv_rhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ v.val]
        simp [hv]
  bracket_mem {i j} gi hj hgi hhj := by
    rw [vadd_eq_add]
    rcases zmod_two_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
        (by rwa [heisenbergParityGrading_zero] at hgi)
      rw [smul_lie, TauCeti.heisenbergZ_lie, smul_zero]
      exact (heisenbergParityGrading R _).zero_mem
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
        (by rwa [heisenbergParityGrading_zero] at hgi)
      rw [smul_lie, TauCeti.heisenbergZ_lie, smul_zero]
      exact (heisenbergParityGrading R _).zero_mem
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
        (by rwa [heisenbergParityGrading_zero] at hhj)
      rw [lie_smul, TauCeti.lie_heisenbergZ, smul_zero]
      exact (heisenbergParityGrading R _).zero_mem
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, heisenbergParityGrading_zero,
        TauCeti.lie_eq_smul_heisenbergZ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- The pair `{heisenbergX R, heisenbergY R}` generates `TauCeti.heisenberg R` as a Lie
algebra over any commutative ring `R`. -/
theorem lieSpan_heisenbergX_heisenbergY (R : Type*) [CommRing R] :
    LieSubalgebra.lieSpan R (TauCeti.heisenberg R)
      ({TauCeti.heisenbergX R, TauCeti.heisenbergY R} : Set (TauCeti.heisenberg R)) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  set L0 := LieSubalgebra.lieSpan R (TauCeti.heisenberg R)
    ({TauCeti.heisenbergX R, TauCeti.heisenbergY R} : Set (TauCeti.heisenberg R))
  have hx : TauCeti.heisenbergX R ∈ L0 :=
    LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
  have hy : TauCeti.heisenbergY R ∈ L0 :=
    LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hz : TauCeti.heisenbergZ R ∈ L0 := by
    rw [← TauCeti.lie_heisenbergX_heisenbergY]
    exact L0.lie_mem hx hy
  rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
  exact L0.add_mem (L0.add_mem (L0.smul_mem _ hx) (L0.smul_mem _ hy)) (L0.smul_mem _ hz)

/-- The homogeneous `δ`-derivation submodules of `TauCeti.heisenberg R` with respect to
`heisenbergParityGrading R` form an internal direct sum over every commutative ring `R` and
every `δ : R`. -/
theorem isInternal_homogeneousDeltaDerivationSubmodule_heisenberg (R : Type*) [CommRing R]
    (δ : R) :
    DirectSum.IsInternal
      (homogeneousDeltaDerivationSubmodule R (TauCeti.heisenberg R)
        (heisenbergParityGrading R) δ) := by
  classical
  exact isInternal_homogeneousDeltaDerivationSubmodule R (TauCeti.heisenberg R)
    (heisenbergParityGrading R) δ
    ⟨({TauCeti.heisenbergX R, TauCeti.heisenbergY R} : Finset (TauCeti.heisenberg R)), by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        lieSpan_heisenbergX_heisenbergY R⟩

/-- Explicit degree-`1` endomorphism of `TauCeti.heisenberg R` sending `x ↦ z` and `y, z ↦ 0`. -/
def heisenbergShiftDeriv (R : Type*) [CommRing R] :
    TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R where
  toFun A := (A : Matrix (Fin 3) (Fin 3) R) 0 1 • TauCeti.heisenbergZ R
  map_add' A B := by simp [add_smul]
  map_smul' r A := by simp [mul_smul]

/-- Pointwise formula for `LieAlgebra.heisenbergShiftDeriv`. -/
@[simp, grind =]
theorem heisenbergShiftDeriv_apply (R : Type*) [CommRing R] (A : TauCeti.heisenberg R) :
    heisenbergShiftDeriv R A = (A : Matrix (Fin 3) (Fin 3) R) 0 1 • TauCeti.heisenbergZ R := rfl

/-- `heisenbergShiftDeriv R` is a `δ`-derivation of `TauCeti.heisenberg R` for every `δ : R`. -/
theorem isDeltaDerivation_heisenbergShiftDeriv (R : Type*) [CommRing R] (δ : R) :
    IsDeltaDerivation δ (heisenbergShiftDeriv R) := fun A B ↦ by
  simp only [heisenbergShiftDeriv_apply, TauCeti.lie_eq_smul_heisenbergZ A B,
    SetLike.val_smul, Matrix.smul_apply, TauCeti.coe_heisenbergZ, Matrix.single_apply,
    Fin.isValue, smul_eq_mul, smul_lie, lie_smul, TauCeti.heisenbergZ_lie,
    TauCeti.lie_heisenbergZ, smul_zero, add_zero]
  simp

/-- `heisenbergShiftDeriv R` is a homogeneous `δ`-derivation of degree `1` with respect to
`heisenbergParityGrading R`. -/
theorem isHomogeneousDeltaDerivation_heisenbergShiftDeriv (R : Type*) [CommRing R] (δ : R) :
    IsHomogeneousDeltaDerivation (heisenbergParityGrading R) δ 1 (heisenbergShiftDeriv R) := by
  refine ⟨isDeltaDerivation_heisenbergShiftDeriv R δ, fun h A hA ↦ ?_⟩
  rcases zmod_two_eq_zero_or_one h with rfl | rfl
  · have h01 := (mem_heisenbergParityGrading_zero_iff.mp hA).1
    simp only [heisenbergShiftDeriv_apply, h01, zero_smul]
    exact (heisenbergParityGrading R (1 + 0)).zero_mem
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, heisenbergParityGrading_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Over any nontrivial commutative ring `R`, `heisenbergShiftDeriv R ≠ 0`. -/
theorem heisenbergShiftDeriv_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    heisenbergShiftDeriv R ≠ 0 := by
  intro h0
  have hx := DFunLike.congr_fun h0 (TauCeti.heisenbergX R)
  simp only [heisenbergShiftDeriv_apply, TauCeti.coe_heisenbergX, Matrix.single_apply,
    Fin.isValue, and_self, ↓reduceIte, one_smul, LinearMap.zero_apply] at hx
  exact TauCeti.heisenbergZ_ne_zero hx

/-- Over `ℚ`, `TauCeti.heisenberg ℚ` is nontrivial. -/
theorem nontrivial_heisenberg_rat : Nontrivial (TauCeti.heisenberg ℚ) :=
  ⟨⟨TauCeti.heisenbergZ ℚ, 0, TauCeti.heisenbergZ_ne_zero⟩⟩

/-- Over `ℚ`, the degree-`0` homogeneous `2⁻¹`-derivation submodule of `TauCeti.heisenberg ℚ` is
nontrivial (witnessed by `LinearMap.id`). -/
theorem nontrivial_homogeneousDeltaDerivationSubmodule_heisenberg_zero :
    Nontrivial
      (homogeneousDeltaDerivationSubmodule ℚ (TauCeti.heisenberg ℚ)
        (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 0) := by
  have hidDelta : IsDeltaDerivation (2⁻¹ : ℚ) (LinearMap.id : TauCeti.heisenberg ℚ →ₗ[ℚ] _) := by
    simpa only [one_smul] using
      IsDeltaDerivation.smul_id_of_two_mul_eq_one (L := TauCeti.heisenberg ℚ) (by norm_num) (1 : ℚ)
  have hidHom : IsHomogeneousDeltaDerivation (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 0
      (LinearMap.id : TauCeti.heisenberg ℚ →ₗ[ℚ] _) :=
    ⟨hidDelta, fun h x hx ↦ by simpa only [zero_add, LinearMap.id_apply] using hx⟩
  let w : homogeneousDeltaDerivationSubmodule ℚ (TauCeti.heisenberg ℚ)
      (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 0 :=
    ⟨⟨LinearMap.id, mem_deltaDerivationSubmodule_iff.mpr hidDelta⟩,
      mem_homogeneousDeltaDerivationSubmodule_iff_isHomogeneous.mpr hidHom⟩
  refine ⟨⟨w, 0, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun φ : homogeneousDeltaDerivationSubmodule ℚ (TauCeti.heisenberg ℚ)
      (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 0 ↦
    φ.val.val (TauCeti.heisenbergZ ℚ)) h
  simp only [w, ZeroMemClass.coe_zero, LinearMap.id_apply, LinearMap.zero_apply] at hval
  exact TauCeti.heisenbergZ_ne_zero hval

/-- Over `ℚ`, the degree-`1` homogeneous `2⁻¹`-derivation submodule of `TauCeti.heisenberg ℚ` is
nontrivial (witnessed by `heisenbergShiftDeriv ℚ`). -/
theorem nontrivial_homogeneousDeltaDerivationSubmodule_heisenberg_one :
    Nontrivial
      (homogeneousDeltaDerivationSubmodule ℚ (TauCeti.heisenberg ℚ)
        (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 1) := by
  have hsHom := isHomogeneousDeltaDerivation_heisenbergShiftDeriv ℚ (2⁻¹ : ℚ)
  let w : homogeneousDeltaDerivationSubmodule ℚ (TauCeti.heisenberg ℚ)
      (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 1 :=
    ⟨⟨heisenbergShiftDeriv ℚ, mem_deltaDerivationSubmodule_iff.mpr hsHom.1⟩,
      mem_homogeneousDeltaDerivationSubmodule_iff_isHomogeneous.mpr hsHom⟩
  refine ⟨⟨w, 0, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun φ : homogeneousDeltaDerivationSubmodule ℚ (TauCeti.heisenberg ℚ)
      (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 1 ↦
    φ.val.val (TauCeti.heisenbergX ℚ)) h
  simp only [w, ZeroMemClass.coe_zero, heisenbergShiftDeriv_apply, TauCeti.coe_heisenbergX,
    Matrix.single_apply, Fin.isValue, and_self, ↓reduceIte, one_smul, LinearMap.zero_apply] at hval
  exact TauCeti.heisenbergZ_ne_zero hval

/-- Concrete inhomogeneous `(2⁻¹)`-derivation `LinearMap.id + heisenbergShiftDeriv ℚ` on
`TauCeti.heisenberg ℚ`. -/
def heisenbergMixedDeriv : TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ :=
  LinearMap.id + heisenbergShiftDeriv ℚ

/-- Definitional unfolding of `LieAlgebra.heisenbergMixedDeriv`. -/
theorem heisenbergMixedDeriv_def :
    heisenbergMixedDeriv = LinearMap.id + heisenbergShiftDeriv ℚ := rfl

/-- Pointwise evaluation of `LieAlgebra.heisenbergMixedDeriv`. -/
@[simp, grind =]
theorem heisenbergMixedDeriv_apply (A : TauCeti.heisenberg ℚ) :
    heisenbergMixedDeriv A = A + heisenbergShiftDeriv ℚ A := rfl

/-- `heisenbergMixedDeriv` is a `(2⁻¹)`-derivation of `TauCeti.heisenberg ℚ`. -/
theorem isDeltaDerivation_heisenbergMixedDeriv :
    IsDeltaDerivation (2⁻¹ : ℚ) heisenbergMixedDeriv := by
  have hid : IsDeltaDerivation (2⁻¹ : ℚ) (LinearMap.id : TauCeti.heisenberg ℚ →ₗ[ℚ] _) := by
    simpa only [one_smul] using
      IsDeltaDerivation.smul_id_of_two_mul_eq_one (L := TauCeti.heisenberg ℚ) (by norm_num) (1 : ℚ)
  exact hid.add (isDeltaDerivation_heisenbergShiftDeriv ℚ (2⁻¹ : ℚ))

/-- `heisenbergMixedDeriv` is not homogeneous of degree `0`. -/
theorem not_isHomogeneousDeltaDerivation_heisenbergMixedDeriv_zero :
    ¬ IsHomogeneousDeltaDerivation (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 0
      heisenbergMixedDeriv := by
  intro h
  have hx : TauCeti.heisenbergX ℚ ∈ heisenbergParityGrading ℚ 1 :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hmem := h.2 hx
  rw [zero_add] at hmem
  have h02 := mem_heisenbergParityGrading_one_iff.mp hmem
  simp [heisenbergMixedDeriv_apply] at h02

/-- `heisenbergMixedDeriv` is not homogeneous of degree `1`. -/
theorem not_isHomogeneousDeltaDerivation_heisenbergMixedDeriv_one :
    ¬ IsHomogeneousDeltaDerivation (heisenbergParityGrading ℚ) (2⁻¹ : ℚ) 1
      heisenbergMixedDeriv := by
  intro h
  have hz : TauCeti.heisenbergZ ℚ ∈ heisenbergParityGrading ℚ 0 :=
    Submodule.subset_span (Set.mem_singleton _)
  have hmem := h.2 hz
  rw [add_zero] at hmem
  have h02 := mem_heisenbergParityGrading_one_iff.mp hmem
  simp [heisenbergMixedDeriv_apply] at h02

/-- The degree-`0` homogeneous projection of `heisenbergMixedDeriv` is `LinearMap.id`. -/
@[simp]
theorem gradeProj_heisenbergMixedDeriv_zero :
    gradeProj (heisenbergParityGrading ℚ) heisenbergMixedDeriv 0 = LinearMap.id := by
  rw [heisenbergMixedDeriv_def, gradeProj_add]
  have hid0 :
      gradeProj (heisenbergParityGrading ℚ) (LinearMap.id : TauCeti.heisenberg ℚ →ₗ[ℚ] _) 0 =
        LinearMap.id :=
    gradeProj_eq_self_of_mapsTo (heisenbergParityGrading ℚ) fun h x hx ↦ by
      simpa only [zero_add, LinearMap.id_apply] using hx
  have hs0 : gradeProj (heisenbergParityGrading ℚ) (heisenbergShiftDeriv ℚ) 0 = 0 :=
    gradeProj_eq_zero_of_mapsTo_ne (heisenbergParityGrading ℚ) (by decide : (1 : ZMod 2) ≠ 0)
      (isHomogeneousDeltaDerivation_heisenbergShiftDeriv ℚ (2⁻¹ : ℚ)).2
  rw [hid0, hs0, add_zero]

/-- The degree-`1` homogeneous projection of `heisenbergMixedDeriv` is `heisenbergShiftDeriv ℚ`. -/
@[simp]
theorem gradeProj_heisenbergMixedDeriv_one :
    gradeProj (heisenbergParityGrading ℚ) heisenbergMixedDeriv 1 = heisenbergShiftDeriv ℚ := by
  rw [heisenbergMixedDeriv_def, gradeProj_add]
  have hid1 :
      gradeProj (heisenbergParityGrading ℚ) (LinearMap.id : TauCeti.heisenberg ℚ →ₗ[ℚ] _) 1 =
        0 :=
    gradeProj_eq_zero_of_mapsTo_ne (heisenbergParityGrading ℚ) (by decide : (0 : ZMod 2) ≠ 1)
      fun h x hx ↦ by simpa only [zero_add, LinearMap.id_apply] using hx
  have hs1 : gradeProj (heisenbergParityGrading ℚ) (heisenbergShiftDeriv ℚ) 1 =
      heisenbergShiftDeriv ℚ :=
    gradeProj_eq_self_of_mapsTo (heisenbergParityGrading ℚ)
      (isHomogeneousDeltaDerivation_heisenbergShiftDeriv ℚ (2⁻¹ : ℚ)).2
  rw [hid1, hs1, zero_add]

/-- Concrete homogeneous decomposition of `heisenbergMixedDeriv` into its nonzero degree-`0` and
degree-`1` projections. -/
theorem heisenbergMixedDeriv_eq_gradeProj_add :
    heisenbergMixedDeriv =
      gradeProj (heisenbergParityGrading ℚ) heisenbergMixedDeriv 0 +
        gradeProj (heisenbergParityGrading ℚ) heisenbergMixedDeriv 1 := by
  rw [gradeProj_heisenbergMixedDeriv_zero, gradeProj_heisenbergMixedDeriv_one]
  rfl

end HeisenbergWitness

end LieAlgebra
