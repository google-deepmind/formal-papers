module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Matrix.NegTranspose
public import TauCeti.Algebra.Lie.Subalgebra.Fixed.Basic
public import TauCeti.Geometry.Lie.Functor

import PaperLib.Algebra.CharP.Two

/-!
# Involutive Lie Automorphisms, Symmetric Pairs, and Reductive Decompositions

This module develops reductive and symmetric Lie decompositions (Cartan pairs), involutive Lie
algebra automorphisms, Lie triple systems, and Cartan transvection ideals:

1. **Reductive and symmetric decompositions**: `LieAlgebra.IsReductiveDecomposition K P` asserts
   `IsCompl K.toSubmodule P` and `⁅K, P⁆ ⊆ P`; `LieAlgebra.IsSymmetricDecomposition K P` adds
   `⁅P, P⁆ ⊆ K`.
2. **Involutive Lie automorphisms, projections, and Killing orthogonality**: For `σ : L ≃ₗ⁅R⁆ L`,
   `σ.toLieHom.fixedSubalgebra` (from `TauCeti.Algebra.Lie.Subalgebra.Fixed.Basic`) and
   `σ.antiFixedSubmodule` are the `+1`- and `-1`-eigenspaces. When `h2 : IsUnit (2 : R)`,
   `σ.fixedProj h2` and `σ.antiFixedProj h2` form complementary idempotents for involutive `σ`,
   yielding `IsSymmetricDecomposition σ.toLieHom.fixedSubalgebra σ.antiFixedSubmodule` and
   orthogonality under `σ`-invariant bilinear forms (in particular `killingForm R L`).
3. **Canonical involution and bijection**: Over any commutative ring `R`, a symmetric decomposition
   `h` induces `h.involution : L ≃ₗ⁅R⁆ L` (`+id` on `K`, `-id` on `P`). When `IsUnit (2 : R)`,
   `LieAlgebra.involutiveAutEquivSymmetricDecomposition` packages both directions into an `Equiv`.
4. **Lie triple systems and Cartan transvection ideals**: A symmetric decomposition equips `P` with
   `h.lieTriple` (`x, y, z ↦ ⁅⁅x, y⁆, z⁆`), realizes `span R ⁅P, P⁆` as `h.bracketSpanLieIdeal`,
   and constructs `h.transvectionLieIdeal : LieIdeal R L` with submodule `span R ⁅P, P⁆ ⊔ P`.
5. **Matrix Cartan decomposition, Heisenberg witnesses, and smooth Lie groups**: When
   `IsUnit (2 : R)`, `TauCeti.negTransposeLieEquiv` decomposes `Matrix n n R` into
   `LieAlgebra.Orthogonal.so n R` and `selfAdjointMatricesSubmodule 1`. On `TauCeti.heisenberg`,
   `(⊥, ⊤)` separates reductive from symmetric decompositions over `[Nontrivial R]`,
   `(R ∙ x, span {y, x + z})` witnesses a complementary non-reductive splitting, and
   `LieAlgebra.heisenbergScaleLieEquiv` provides involutive and non-involutive automorphisms over
   `ℝ`. Finally, an involutive smooth group endomorphism `φ : ContMDiffMonoidMorphism I I ∞ G G`
   differentiates via `lieMap` to `φ.toInvolutiveLieEquiv`, giving a symmetric decomposition of
   `LeftInvariantDerivation I G`.

## Main declarations

* `LieAlgebra.IsReductiveDecomposition`, `LieAlgebra.IsSymmetricDecomposition`
* `LieEquiv.IsInvolutive`, `LieEquiv.antiFixedSubmodule`, `LieEquiv.fixedProj`,
  `LieEquiv.antiFixedProj`, `LieEquiv.IsInvolutive.isSymmetricDecomposition`
* `LieEquiv.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule`,
  `LieEquiv.killingForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule`
* `LieAlgebra.IsSymmetricDecomposition.involution`,
  `LieAlgebra.involutiveAutEquivSymmetricDecomposition`
* `LieAlgebra.IsSymmetricDecomposition.lieTriple`,
  `LieAlgebra.IsSymmetricDecomposition.bracketSpanLieIdeal`,
  `LieAlgebra.IsSymmetricDecomposition.transvectionLieIdeal`
* `LieAlgebra.Orthogonal.isSymmetricDecomposition_so_selfAdjoint`,
  `LieAlgebra.not_isSymmetricDecomposition_bot_top_heisenberg`,
  `LieAlgebra.exists_isReductiveDecomposition_and_not_isSymmetricDecomposition`,
  `LieAlgebra.exists_isCompl_and_not_isReductiveDecomposition_heisenberg`,
  `LieAlgebra.heisenbergScaleLieEquiv`,
  `LieAlgebra.exists_ne_refl_and_isInvolutive_heisenberg_real`,
  `LieAlgebra.exists_not_isInvolutive_heisenberg_real`
* `ContMDiffMonoidMorphism.toInvolutiveLieEquiv`,
  `ContMDiffMonoidMorphism.isSymmetricDecomposition_leftInvariantDerivation`
-/

@[expose] public section

/-! ### 1. Reductive and symmetric decompositions of Lie algebras -/

namespace LieAlgebra
section Decompositions
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A pair `(K, P)` consisting of a Lie subalgebra `K` and an `R`-submodule `P` of `L` is a
*reductive decomposition* if `IsCompl K.toSubmodule P` and `⁅x, y⁆ ∈ P` for all `x ∈ K`, `y ∈ P`. -/
def IsReductiveDecomposition (K : LieSubalgebra R L) (P : Submodule R L) : Prop :=
  IsCompl K.toSubmodule P ∧ ∀ x ∈ K, ∀ y ∈ P, ⁅x, y⁆ ∈ P

/-- Membership-and-complement characterization of `LieAlgebra.IsReductiveDecomposition`. -/
@[simp, grind =] theorem isReductiveDecomposition_iff {K : LieSubalgebra R L} {P : Submodule R L} :
    IsReductiveDecomposition K P ↔ IsCompl K.toSubmodule P ∧ ∀ x ∈ K, ∀ y ∈ P, ⁅x, y⁆ ∈ P :=
  Iff.rfl

/-- In a reductive decomposition `(K, P)`, `K.toSubmodule` and `P` are complementary submodules. -/
theorem IsReductiveDecomposition.isCompl {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsReductiveDecomposition K P) : IsCompl K.toSubmodule P := h.1

/-- In a reductive decomposition `(K, P)`, `⁅x, y⁆ ∈ P` whenever `x ∈ K` and `y ∈ P`. -/
theorem IsReductiveDecomposition.lie_mem_right {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsReductiveDecomposition K P) {x y : L} (hx : x ∈ K) (hy : y ∈ P) : ⁅x, y⁆ ∈ P :=
  h.2 x hx y hy

/-- In a reductive decomposition `(K, P)`, `⁅y, x⁆ ∈ P` whenever `y ∈ P` and `x ∈ K`. -/
theorem IsReductiveDecomposition.lie_mem_right_of_mem_right {K : LieSubalgebra R L}
    {P : Submodule R L} (h : IsReductiveDecomposition K P) {y x : L} (hy : y ∈ P) (hx : x ∈ K) :
    ⁅y, x⁆ ∈ P := by rw [← lie_skew]; exact P.neg_mem (h.lie_mem_right hx hy)

/-- Reductive decompositions transport across Lie algebra equivalences. -/
theorem IsReductiveDecomposition.map {M : Type*} [LieRing M] [LieAlgebra R M]
    {K : LieSubalgebra R L} {P : Submodule R L} (h : IsReductiveDecomposition K P)
    (e : L ≃ₗ⁅R⁆ M) : IsReductiveDecomposition (K.map e.toLieHom) (P.map e.toLinearMap) := by
  refine ⟨(Submodule.orderIsoMapComap e.toLinearEquiv).isCompl_iff.mp h.isCompl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨⁅x, y⁆, h.lie_mem_right hx hy, e.map_lie x y⟩

/-- For every Lie algebra `L`, `(⊥, ⊤)` is a reductive decomposition. -/
theorem isReductiveDecomposition_bot_top : IsReductiveDecomposition (⊥ : LieSubalgebra R L) ⊤ :=
  ⟨isCompl_bot_top, fun _ _ _ _ ↦ Submodule.mem_top⟩

/-- A pair `(K, P)` is a *symmetric decomposition* (or *Cartan pair*) of `L` if `(K, P)` is a
reductive decomposition and `⁅y₁, y₂⁆ ∈ K` for all `y₁, y₂ ∈ P`. -/
def IsSymmetricDecomposition (K : LieSubalgebra R L) (P : Submodule R L) : Prop :=
  IsReductiveDecomposition K P ∧ ∀ y₁ ∈ P, ∀ y₂ ∈ P, ⁅y₁, y₂⁆ ∈ K

/-- Characterization of `LieAlgebra.IsSymmetricDecomposition` via `IsReductiveDecomposition`. -/
@[simp, grind =] theorem isSymmetricDecomposition_iff {K : LieSubalgebra R L} {P : Submodule R L} :
    IsSymmetricDecomposition K P ↔
      IsReductiveDecomposition K P ∧ ∀ y₁ ∈ P, ∀ y₂ ∈ P, ⁅y₁, y₂⁆ ∈ K := Iff.rfl

/-- Every symmetric decomposition is a reductive decomposition. -/
theorem IsSymmetricDecomposition.isReductiveDecomposition {K : LieSubalgebra R L}
    {P : Submodule R L} (h : IsSymmetricDecomposition K P) : IsReductiveDecomposition K P := h.1

/-- In a symmetric decomposition `(K, P)`, `K.toSubmodule` and `P` are complementary submodules. -/
theorem IsSymmetricDecomposition.isCompl {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) : IsCompl K.toSubmodule P := h.1.isCompl

/-- In a symmetric decomposition `(K, P)`, `⁅x, y⁆ ∈ P` whenever `x ∈ K` and `y ∈ P`. -/
theorem IsSymmetricDecomposition.lie_mem_right {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) {x y : L} (hx : x ∈ K) (hy : y ∈ P) : ⁅x, y⁆ ∈ P :=
  h.1.lie_mem_right hx hy

/-- In a symmetric decomposition `(K, P)`, `⁅y, x⁆ ∈ P` whenever `y ∈ P` and `x ∈ K`. -/
theorem IsSymmetricDecomposition.lie_mem_right_of_mem_right {K : LieSubalgebra R L}
    {P : Submodule R L} (h : IsSymmetricDecomposition K P) {y x : L} (hy : y ∈ P) (hx : x ∈ K) :
    ⁅y, x⁆ ∈ P := h.1.lie_mem_right_of_mem_right hy hx

/-- In a symmetric decomposition `(K, P)`, `⁅y₁, y₂⁆ ∈ K` whenever `y₁ ∈ P` and `y₂ ∈ P`. -/
theorem IsSymmetricDecomposition.lie_mem_left {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) {y₁ y₂ : L} (hy₁ : y₁ ∈ P) (hy₂ : y₂ ∈ P) :
    ⁅y₁, y₂⁆ ∈ K := h.2 y₁ hy₁ y₂ hy₂

/-- Symmetric decompositions transport across Lie algebra equivalences. -/
theorem IsSymmetricDecomposition.map {M : Type*} [LieRing M] [LieAlgebra R M]
    {K : LieSubalgebra R L} {P : Submodule R L} (h : IsSymmetricDecomposition K P)
    (e : L ≃ₗ⁅R⁆ M) : IsSymmetricDecomposition (K.map e.toLieHom) (P.map e.toLinearMap) := by
  refine ⟨h.isReductiveDecomposition.map e, ?_⟩
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
  rw [LieSubalgebra.mem_map]; exact ⟨⁅y₁, y₂⁆, h.lie_mem_left hy₁ hy₂, e.map_lie y₁ y₂⟩

/-- `(⊥, ⊤)` is a symmetric decomposition of `L` if and only if `L` is Lie-abelian. -/
theorem isSymmetricDecomposition_bot_top_iff :
    IsSymmetricDecomposition (⊥ : LieSubalgebra R L) ⊤ ↔ IsLieAbelian L := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨isReductiveDecomposition_bot_top, fun x _ y _ ↦ ?_⟩⟩
  · exact (LieSubalgebra.mem_bot _).mp (h.lie_mem_left Submodule.mem_top Submodule.mem_top)
  · rw [LieModule.IsTrivial.trivial, LieSubalgebra.mem_bot]

end Decompositions
end LieAlgebra

/-! ### 2. Involutive Lie automorphisms, eigenspace projections, and Killing orthogonality -/

namespace LieEquiv
section Automorphisms
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra automorphism `σ : L ≃ₗ⁅R⁆ L` is *involutive* if `σ (σ x) = x` for all `x : L`. -/
def IsInvolutive (σ : L ≃ₗ⁅R⁆ L) : Prop := ∀ x : L, σ (σ x) = x

/-- Pointwise characterization of `LieEquiv.IsInvolutive`. -/
@[simp, grind =] theorem isInvolutive_iff {σ : L ≃ₗ⁅R⁆ L} :
    σ.IsInvolutive ↔ ∀ x : L, σ (σ x) = x := Iff.rfl

/-- An involutive Lie automorphism equals its own inverse. -/
theorem IsInvolutive.symm_eq {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive) : σ.symm = σ := by
  ext x; exact σ.symm_apply_eq.mpr (hσ x).symm

/-- Composing an involutive Lie automorphism with itself yields `LieEquiv.refl`. -/
theorem IsInvolutive.trans_self {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive) :
    σ.trans σ = LieEquiv.refl := by ext x; exact hσ x

/-- The identity Lie automorphism `LieEquiv.refl` is involutive. -/
theorem isInvolutive_refl : (LieEquiv.refl : L ≃ₗ⁅R⁆ L).IsInvolutive := fun _ ↦ rfl

/-- The anti-fixed submodule `{ x ∈ L | σ x = -x }` of a Lie automorphism `σ`. -/
def antiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L) : Submodule R L where
  carrier := { x : L | σ x = -x }
  zero_mem' := by change σ 0 = -0; rw [map_zero, neg_zero]
  add_mem' {x y} hx hy := by
    change σ x = -x at hx; change σ y = -y at hy; change σ (x + y) = -(x + y)
    rw [map_add, hx, hy, neg_add]
  smul_mem' c {x} hx := by
    change σ x = -x at hx; change σ (c • x) = -(c • x); rw [map_smul, hx, smul_neg]

/-- Definitional carrier of `LieEquiv.antiFixedSubmodule`. -/
theorem antiFixedSubmodule_def (σ : L ≃ₗ⁅R⁆ L) :
    (σ.antiFixedSubmodule : Set L) = { x : L | σ x = -x } := rfl

/-- Membership in `σ.antiFixedSubmodule` is equivalent to `σ x = -x`. -/
@[simp, grind =] theorem mem_antiFixedSubmodule_iff {σ : L ≃ₗ⁅R⁆ L} {x : L} :
    x ∈ σ.antiFixedSubmodule ↔ σ x = -x := Iff.rfl

/-- Evaluating `σ` on a coerced element of `σ.antiFixedSubmodule` negates it. -/
@[simp] theorem apply_coe_antiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L) (x : σ.antiFixedSubmodule) :
    σ x = -x := x.property

/-- Bracketing fixed and anti-fixed elements of `σ` lands in `σ.antiFixedSubmodule`. -/
theorem lie_mem_antiFixedSubmodule_of_mem_fixedSubalgebra {σ : L ≃ₗ⁅R⁆ L} {x y : L}
    (hx : x ∈ σ.toLieHom.fixedSubalgebra) (hy : y ∈ σ.antiFixedSubmodule) :
    ⁅x, y⁆ ∈ σ.antiFixedSubmodule := by
  have hx' : σ x = x := LieHom.mem_fixedSubalgebra.mp hx
  rw [mem_antiFixedSubmodule_iff, σ.map_lie, hx', mem_antiFixedSubmodule_iff.mp hy, lie_neg]

/-- Bracketing two anti-fixed elements of `σ` lands in `σ.toLieHom.fixedSubalgebra`. -/
theorem lie_mem_fixedSubalgebra_of_mem_antiFixedSubmodule {σ : L ≃ₗ⁅R⁆ L} {y₁ y₂ : L}
    (hy₁ : y₁ ∈ σ.antiFixedSubmodule) (hy₂ : y₂ ∈ σ.antiFixedSubmodule) :
    ⁅y₁, y₂⁆ ∈ σ.toLieHom.fixedSubalgebra := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom, σ.map_lie, mem_antiFixedSubmodule_iff.mp hy₁,
    mem_antiFixedSubmodule_iff.mp hy₂, neg_lie, lie_neg, neg_neg]

/-- When `2` is invertible in `R`, the `+1`-eigenspace projection `x ↦ (2⁻¹ : R) • (x + σ x)`. -/
noncomputable def fixedProj (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) : L →ₗ[R] L :=
  (↑h2.unit⁻¹ : R) • (LinearMap.id + σ.toLinearMap)

/-- Definitional expansion of `LieEquiv.fixedProj`. -/
theorem fixedProj_def (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) :
    σ.fixedProj h2 = (↑h2.unit⁻¹ : R) • (LinearMap.id + σ.toLinearMap) := rfl

/-- Pointwise evaluation of `LieEquiv.fixedProj`:
`σ.fixedProj h2 x = (↑h2.unit⁻¹ : R) • (x + σ x)`. -/
@[simp, grind =] theorem fixedProj_apply (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) (x : L) :
    σ.fixedProj h2 x = (↑h2.unit⁻¹ : R) • (x + σ x) := rfl

/-- When `2` is invertible in `R`, the `-1`-eigenspace projection `x ↦ (2⁻¹ : R) • (x - σ x)`. -/
noncomputable def antiFixedProj (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) : L →ₗ[R] L :=
  (↑h2.unit⁻¹ : R) • (LinearMap.id - σ.toLinearMap)

/-- Definitional expansion of `LieEquiv.antiFixedProj`. -/
theorem antiFixedProj_def (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) :
    σ.antiFixedProj h2 = (↑h2.unit⁻¹ : R) • (LinearMap.id - σ.toLinearMap) := rfl

/-- Pointwise evaluation of `LieEquiv.antiFixedProj`:
`σ.antiFixedProj h2 x = (↑h2.unit⁻¹ : R) • (x - σ x)`. -/
@[simp, grind =] theorem antiFixedProj_apply (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) (x : L) :
    σ.antiFixedProj h2 x = (↑h2.unit⁻¹ : R) • (x - σ x) := rfl

private lemma invOf_two_eq (h2 : IsUnit (2 : R)) :
    let _ := h2.invertible
    (⅟(2 : R)) = ↑h2.unit⁻¹ := by
  let _ := h2.invertible
  exact invOf_eq_right_inv
    (by change (↑h2.unit : R) * ↑h2.unit⁻¹ = 1; rw [← Units.val_mul, mul_inv_cancel, Units.val_one])

private lemma fixedProj_eq_evenProj (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) :
    let _ := h2.invertible
    σ.fixedProj h2 = Module.End.evenProj σ.toLinearMap := by
  let _ := h2.invertible
  ext x; rw [fixedProj_apply, Module.End.evenProj_apply, invOf_two_eq h2]; rfl

private lemma antiFixedProj_eq_oddProj (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) :
    let _ := h2.invertible
    σ.antiFixedProj h2 = Module.End.oddProj σ.toLinearMap := by
  let _ := h2.invertible
  ext x; rw [antiFixedProj_apply, Module.End.oddProj_apply, invOf_two_eq h2]; rfl

private lemma toLinearMap_sq_eq_one {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive) :
    σ.toLinearMap ^ 2 = 1 := by ext x; simpa [sq, mul_apply_eq_comp] using hσ x

private lemma fixedSubalgebra_toSubmodule_eq_ker (σ : L ≃ₗ⁅R⁆ L) :
    σ.toLieHom.fixedSubalgebra.toSubmodule = LinearMap.ker (σ.toLinearMap - 1) := by
  ext x; simp [sub_eq_zero]

private lemma antiFixedSubmodule_eq_ker (σ : L ≃ₗ⁅R⁆ L) :
    σ.antiFixedSubmodule = LinearMap.ker (σ.toLinearMap + 1) := by
  ext x; simp [add_eq_zero_iff_eq_neg]

private lemma ker_eq_range_of_add_eq_one {p q : Module.End R L} (hsum : p + q = 1)
    (hmul : p * q = 0) : LinearMap.ker p = LinearMap.range q := by
  ext x; rw [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hx ↦ ⟨x, by simpa [hx] using LinearMap.congr_fun hsum x⟩, ?_⟩
  rintro ⟨y, rfl⟩; simpa [mul_apply_eq_comp] using LinearMap.congr_fun hmul y

/-- For every `σ : L ≃ₗ⁅R⁆ L` and `h2 : IsUnit (2 : R)`, `fixedProj + antiFixedProj = id`. -/
@[simp] theorem fixedProj_add_antiFixedProj (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) :
    σ.fixedProj h2 + σ.antiFixedProj h2 = LinearMap.id := by
  let _ := h2.invertible; rw [fixedProj_eq_evenProj, antiFixedProj_eq_oddProj]
  exact Module.End.evenProj_add_oddProj σ.toLinearMap

/-- Pointwise decomposition `fixedProj h2 x + antiFixedProj h2 x = x`. -/
theorem fixedProj_apply_add_antiFixedProj_apply (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) (x : L) :
    σ.fixedProj h2 x + σ.antiFixedProj h2 x = x :=
  DFunLike.congr_fun (σ.fixedProj_add_antiFixedProj h2) x

/-- `fixedProj` vanishes on `σ.antiFixedSubmodule`. -/
theorem fixedProj_apply_of_mem_antiFixedSubmodule {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {x : L}
    (hx : x ∈ σ.antiFixedSubmodule) : σ.fixedProj h2 x = 0 := by
  rw [fixedProj_apply, mem_antiFixedSubmodule_iff.mp hx, add_neg_cancel, smul_zero]

/-- `antiFixedProj` vanishes on `σ.toLieHom.fixedSubalgebra`. -/
theorem antiFixedProj_apply_of_mem_fixedSubalgebra {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {x : L}
    (hx : x ∈ σ.toLieHom.fixedSubalgebra) : σ.antiFixedProj h2 x = 0 := by
  have hx' : σ x = x := LieHom.mem_fixedSubalgebra.mp hx
  rw [antiFixedProj_apply, hx', sub_self, smul_zero]

/-- `fixedProj` acts as the identity on `σ.toLieHom.fixedSubalgebra`. -/
theorem fixedProj_apply_of_mem_fixedSubalgebra {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {x : L}
    (hx : x ∈ σ.toLieHom.fixedSubalgebra) : σ.fixedProj h2 x = x := by
  have h := σ.fixedProj_apply_add_antiFixedProj_apply h2 x
  rwa [σ.antiFixedProj_apply_of_mem_fixedSubalgebra h2 hx, add_zero] at h

/-- `antiFixedProj` acts as the identity on `σ.antiFixedSubmodule`. -/
theorem antiFixedProj_apply_of_mem_antiFixedSubmodule {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {x : L}
    (hx : x ∈ σ.antiFixedSubmodule) : σ.antiFixedProj h2 x = x := by
  have h := σ.fixedProj_apply_add_antiFixedProj_apply h2 x
  rwa [σ.fixedProj_apply_of_mem_antiFixedSubmodule h2 hx, zero_add] at h

/-- When `2` is invertible, `σ.toLieHom.fixedSubalgebra` and `σ.antiFixedSubmodule` are disjoint. -/
theorem disjoint_fixedSubalgebra_antiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L) (h2 : IsUnit (2 : R)) :
    Disjoint σ.toLieHom.fixedSubalgebra.toSubmodule σ.antiFixedSubmodule := by
  let _ := h2.invertible; rw [Submodule.disjoint_def]; intro x hx hnx
  have hx' : σ x = x := LieHom.mem_fixedSubalgebra.mp hx
  exact TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R)
    (hx'.symm.trans (mem_antiFixedSubmodule_iff.mp hnx))

/-- For involutive `σ`, `fixedProj` lands in `σ.toLieHom.fixedSubalgebra`. -/
theorem IsInvolutive.fixedProj_mem {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive) (h2 : IsUnit (2 : R))
    (x : L) : σ.fixedProj h2 x ∈ σ.toLieHom.fixedSubalgebra := by
  let _ := h2.invertible
  rw [← LieSubalgebra.mem_toSubmodule, fixedSubalgebra_toSubmodule_eq_ker, fixedProj_eq_evenProj]
  exact Module.End.evenProj_mem_ker_sub_one (toLinearMap_sq_eq_one hσ) x

/-- For involutive `σ`, `antiFixedProj` lands in `σ.antiFixedSubmodule`. -/
theorem IsInvolutive.antiFixedProj_mem {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive) (h2 : IsUnit (2 : R))
    (x : L) : σ.antiFixedProj h2 x ∈ σ.antiFixedSubmodule := by
  let _ := h2.invertible; rw [antiFixedSubmodule_eq_ker, antiFixedProj_eq_oddProj]
  exact Module.End.oddProj_mem_ker_add_one (toLinearMap_sq_eq_one hσ) x

/-- For involutive `σ`, `fixedProj` is idempotent under composition. -/
theorem IsInvolutive.fixedProj_comp_self {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) : (σ.fixedProj h2).comp (σ.fixedProj h2) = σ.fixedProj h2 := by
  let _ := h2.invertible; rw [fixedProj_eq_evenProj]
  exact Module.End.isIdempotentElem_evenProj (toLinearMap_sq_eq_one hσ)

/-- For involutive `σ`, `antiFixedProj` is idempotent under composition. -/
theorem IsInvolutive.antiFixedProj_comp_self {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) :
    (σ.antiFixedProj h2).comp (σ.antiFixedProj h2) = σ.antiFixedProj h2 := by
  let _ := h2.invertible; rw [antiFixedProj_eq_oddProj]
  exact Module.End.isIdempotentElem_oddProj (toLinearMap_sq_eq_one hσ)

/-- For involutive `σ` with `IsUnit (2 : R)`, `range (σ.fixedProj h2)` is the fixed submodule. -/
theorem IsInvolutive.range_fixedProj {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive) (h2 : IsUnit (2 : R)) :
    LinearMap.range (σ.fixedProj h2) = σ.toLieHom.fixedSubalgebra.toSubmodule := by
  let _ := h2.invertible; rw [fixedProj_eq_evenProj, fixedSubalgebra_toSubmodule_eq_ker]
  exact Module.End.range_evenProj (toLinearMap_sq_eq_one hσ)

/-- For involutive `σ` with `IsUnit (2 : R)`, `ker (σ.fixedProj h2) = σ.antiFixedSubmodule`. -/
theorem IsInvolutive.ker_fixedProj {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive) (h2 : IsUnit (2 : R)) :
    LinearMap.ker (σ.fixedProj h2) = σ.antiFixedSubmodule := by
  let _ := h2.invertible
  rw [fixedProj_eq_evenProj, antiFixedSubmodule_eq_ker,
    ← Module.End.range_oddProj (toLinearMap_sq_eq_one hσ)]
  exact ker_eq_range_of_add_eq_one (Module.End.evenProj_add_oddProj σ.toLinearMap)
    (Module.End.evenProj_mul_oddProj (toLinearMap_sq_eq_one hσ))

/-- For involutive `σ` with `IsUnit (2 : R)`, `range (σ.antiFixedProj h2)` is anti-fixed. -/
theorem IsInvolutive.range_antiFixedProj {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) : LinearMap.range (σ.antiFixedProj h2) = σ.antiFixedSubmodule := by
  let _ := h2.invertible; rw [antiFixedProj_eq_oddProj, antiFixedSubmodule_eq_ker]
  exact Module.End.range_oddProj (toLinearMap_sq_eq_one hσ)

/-- For involutive `σ` with `IsUnit (2 : R)`, `ker (σ.antiFixedProj h2)` is the fixed submodule. -/
theorem IsInvolutive.ker_antiFixedProj {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) :
    LinearMap.ker (σ.antiFixedProj h2) = σ.toLieHom.fixedSubalgebra.toSubmodule := by
  let _ := h2.invertible
  rw [antiFixedProj_eq_oddProj, fixedSubalgebra_toSubmodule_eq_ker,
    ← Module.End.range_evenProj (toLinearMap_sq_eq_one hσ)]
  exact ker_eq_range_of_add_eq_one
    (by rw [add_comm]; exact Module.End.evenProj_add_oddProj σ.toLinearMap)
    (Module.End.oddProj_mul_evenProj (toLinearMap_sq_eq_one hσ))

/-- For involutive `σ` with `IsUnit (2 : R)`, fixed and anti-fixed submodules are complements. -/
theorem IsInvolutive.isCompl_fixedSubalgebra_antiFixedSubmodule {σ : L ≃ₗ⁅R⁆ L}
    (hσ : σ.IsInvolutive) (h2 : IsUnit (2 : R)) :
    IsCompl σ.toLieHom.fixedSubalgebra.toSubmodule σ.antiFixedSubmodule := by
  let _ := h2.invertible; rw [fixedSubalgebra_toSubmodule_eq_ker, antiFixedSubmodule_eq_ker]
  exact Module.End.isCompl_ker_sub_one_ker_add_one (toLinearMap_sq_eq_one hσ)

/-- When `2` is invertible, every involutive Lie automorphism `σ` induces a symmetric decomposition
`(σ.toLieHom.fixedSubalgebra, σ.antiFixedSubmodule)` of `L`. -/
theorem IsInvolutive.isSymmetricDecomposition {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) :
    LieAlgebra.IsSymmetricDecomposition σ.toLieHom.fixedSubalgebra σ.antiFixedSubmodule :=
  ⟨⟨hσ.isCompl_fixedSubalgebra_antiFixedSubmodule h2, fun _ hx _ hy ↦
      lie_mem_antiFixedSubmodule_of_mem_fixedSubalgebra hx hy⟩,
    fun _ hy₁ _ hy₂ ↦ lie_mem_fixedSubalgebra_of_mem_antiFixedSubmodule hy₁ hy₂⟩

/-- When `2` is invertible, any `σ`-invariant bilinear form vanishes on fixed × anti-fixed. -/
theorem bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule
    {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {B : LinearMap.BilinForm R L}
    (hB : ∀ x y : L, B (σ x) (σ y) = B x y) {x y : L}
    (hx : x ∈ σ.toLieHom.fixedSubalgebra) (hy : y ∈ σ.antiFixedSubmodule) : B x y = 0 := by
  let _ := h2.invertible; have hx' : σ x = x := LieHom.mem_fixedSubalgebra.mp hx
  apply TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R)
  calc B x y = B (σ x) (σ y) := (hB x y).symm
    _ = B x (-y) := by rw [hx', mem_antiFixedSubmodule_iff.mp hy]
    _ = -B x y := map_neg (B x) y

/-- When `2` is invertible, any `σ`-invariant bilinear form vanishes on anti-fixed × fixed. -/
theorem bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra
    {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {B : LinearMap.BilinForm R L}
    (hB : ∀ x y : L, B (σ x) (σ y) = B x y) {y x : L}
    (hy : y ∈ σ.antiFixedSubmodule) (hx : x ∈ σ.toLieHom.fixedSubalgebra) : B y x = 0 :=
  bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2
    (B := B.flip) (fun a b ↦ hB b a) hx hy

/-- When `2` is invertible, `killingForm R L` vanishes on fixed × anti-fixed for every `σ`. -/
theorem killingForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule
    {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {x y : L}
    (hx : x ∈ σ.toLieHom.fixedSubalgebra) (hy : y ∈ σ.antiFixedSubmodule) :
    killingForm R L x y = 0 :=
  bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2
    (LieAlgebra.killingForm_of_equiv_apply σ) hx hy

/-- When `2` is invertible, `killingForm R L` vanishes on anti-fixed × fixed for every `σ`. -/
theorem killingForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra
    {σ : L ≃ₗ⁅R⁆ L} (h2 : IsUnit (2 : R)) {y x : L}
    (hy : y ∈ σ.antiFixedSubmodule) (hx : x ∈ σ.toLieHom.fixedSubalgebra) :
    killingForm R L y x = 0 :=
  bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra h2
    (LieAlgebra.killingForm_of_equiv_apply σ) hy hx

end Automorphisms
end LieEquiv

/-! ### 3. Canonical involution of a symmetric decomposition and equivalence -/

namespace LieAlgebra
section Bijection
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
namespace IsSymmetricDecomposition

/-- Over an arbitrary commutative ring `R`, any symmetric decomposition `(K, P)` of `L` induces an
involutive Lie algebra automorphism `h.involution : L ≃ₗ⁅R⁆ L` acting as `+id` on `K` and `-id`
on `P`. -/
noncomputable def involution {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) : L ≃ₗ⁅R⁆ L :=
  { LinearEquiv.ofInvolutive
      (LinearMap.ofIsCompl h.isCompl K.toSubmodule.subtype (-P.subtype)) fun x ↦ by
        let f := LinearMap.ofIsCompl h.isCompl K.toSubmodule.subtype (-P.subtype)
        change f (f x) = x
        obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl x
        have hu : f u = u := LinearMap.ofIsCompl_apply_left h.isCompl u
        have hv : f v = -v := LinearMap.ofIsCompl_apply_right h.isCompl v
        rw [map_add, hu, hv, map_add, map_neg, hu, hv, neg_neg] with
    map_lie' {x y} := by
      let f := LinearMap.ofIsCompl h.isCompl K.toSubmodule.subtype (-P.subtype)
      have hfK : ∀ u : K.toSubmodule, f u = u := LinearMap.ofIsCompl_apply_left h.isCompl
      have hfP : ∀ v : P, f v = -v := LinearMap.ofIsCompl_apply_right h.isCompl
      change f ⁅x, y⁆ = ⁅f x, f y⁆
      obtain ⟨x₀, x₁, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl x
      obtain ⟨y₀, y₁, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl y
      have hK : ⁅(x₀ : L), (y₀ : L)⁆ + ⁅(x₁ : L), (y₁ : L)⁆ ∈ K.toSubmodule :=
        K.add_mem (K.lie_mem x₀.property y₀.property) (h.lie_mem_left x₁.property y₁.property)
      have hP : ⁅(x₀ : L), (y₁ : L)⁆ + ⁅(x₁ : L), (y₀ : L)⁆ ∈ P :=
        P.add_mem (h.lie_mem_right x₀.property y₁.property)
            (h.lie_mem_right_of_mem_right x₁.property y₀.property)
      have hsplit : ⁅(x₀ : L) + (x₁ : L), (y₀ : L) + (y₁ : L)⁆ =
          (⁅(x₀ : L), (y₀ : L)⁆ + ⁅(x₁ : L), (y₁ : L)⁆) +
            (⁅(x₀ : L), (y₁ : L)⁆ + ⁅(x₁ : L), (y₀ : L)⁆) := by simp only [add_lie, lie_add]; abel
      rw [hsplit, map_add, hfK ⟨_, hK⟩, hfP ⟨_, hP⟩, map_add, map_add, hfK x₀, hfP x₁, hfK y₀,
        hfP y₁]
      simp only [add_lie, lie_add, neg_lie, lie_neg]; abel }

/-- Underlying linear map of `IsSymmetricDecomposition.involution`. -/
theorem involution_toLinearMap {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) :
    h.involution.toLinearMap = LinearMap.ofIsCompl h.isCompl K.toSubmodule.subtype (-P.subtype) :=
  rfl

/-- Explicit difference-of-projections formula for `IsSymmetricDecomposition.involution`. -/
theorem involution_apply_eq_projection_sub {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) (x : L) :
    h.involution x =
      K.toSubmodule.projection P h.isCompl x - P.projection K.toSubmodule h.isCompl.symm x := by
  change LinearMap.ofIsCompl h.isCompl K.toSubmodule.subtype (-P.subtype) x = _
  rw [LinearMap.ofIsCompl_eq_add, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.neg_apply, Submodule.coe_subtype, Submodule.coe_subtype,
    Submodule.coe_projectionOnto_apply, Submodule.coe_projectionOnto_apply, sub_eq_add_neg]

/-- `h.involution` fixes every element of `K`. -/
theorem involution_apply_of_mem_left {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) {x : L} (hx : x ∈ K) : h.involution x = x :=
  LinearMap.ofIsCompl_apply_left h.isCompl (⟨x, hx⟩ : K.toSubmodule)

/-- `h.involution` negates every element of `P`. -/
theorem involution_apply_of_mem_right {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) {y : L} (hy : y ∈ P) : h.involution y = -y :=
  LinearMap.ofIsCompl_apply_right h.isCompl (⟨y, hy⟩ : P)

/-- `h.involution` fixes every coerced element of `K`. -/
@[simp, grind =] theorem involution_apply_coe_left {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) (x : K) : h.involution x = x :=
  h.involution_apply_of_mem_left x.property

/-- `h.involution` negates every coerced element of `P`. -/
@[simp, grind =] theorem involution_apply_coe_right {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) (y : P) : h.involution y = -y :=
  h.involution_apply_of_mem_right y.property

/-- The canonical involution `h.involution` is its own inverse. -/
@[simp] theorem involution_symm {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) : h.involution.symm = h.involution := rfl

/-- Applying `h.involution` twice returns the original element. -/
@[simp] theorem involution_apply_involution {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) (x : L) : h.involution (h.involution x) = x := by
  have hx := h.involution.symm_apply_apply x; rwa [involution_symm] at hx

/-- The canonical Lie automorphism `h.involution` of a symmetric decomposition is involutive. -/
theorem isInvolutive_involution {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) : h.involution.IsInvolutive := h.involution_apply_involution

/-- When `2` is invertible in `R`, the fixed Lie subalgebra of `h.involution` recovers `K`. -/
theorem fixedSubalgebra_involution {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) (h2 : IsUnit (2 : R)) :
    h.involution.toLieHom.fixedSubalgebra = K := by
  let _ := h2.invertible
  ext x; rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
  refine ⟨fun hx ↦ ?_, h.involution_apply_of_mem_left⟩
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl x
  rw [map_add, h.involution_apply_of_mem_left u.property, h.involution_apply_of_mem_right
      v.property] at hx
  have hv : (v : L) = 0 :=
    TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R) (add_left_cancel hx).symm
  rw [hv, add_zero]; exact u.property

/-- When `2` is invertible in `R`, the anti-fixed submodule of `h.involution` recovers `P`. -/
theorem antiFixedSubmodule_involution {K : LieSubalgebra R L} {P : Submodule R L}
    (h : IsSymmetricDecomposition K P) (h2 : IsUnit (2 : R)) :
    h.involution.antiFixedSubmodule = P := by
  let _ := h2.invertible
  ext x; rw [LieEquiv.mem_antiFixedSubmodule_iff]
  refine ⟨fun hx ↦ ?_, h.involution_apply_of_mem_right⟩
  obtain ⟨u, v, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl x
  rw [map_add, h.involution_apply_of_mem_left u.property, h.involution_apply_of_mem_right
      v.property,
    neg_add] at hx
  have hu : (u : L) = 0 :=
    TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R) (add_right_cancel hx)
  rw [hu, zero_add]; exact v.property

/-- When `2` is invertible, reconstructing the involution from `hσ.isSymmetricDecomposition h2`
recovers `σ`. -/
theorem involution_isSymmetricDecomposition {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) : (hσ.isSymmetricDecomposition h2).involution = σ := by
  ext x
  have hdecomp := (σ.fixedProj_apply_add_antiFixedProj_apply h2 x).symm
  have hfix : σ (σ.fixedProj h2 x) = σ.fixedProj h2 x :=
    LieHom.mem_fixedSubalgebra.mp (hσ.fixedProj_mem h2 x)
  nth_rw 1 [hdecomp]
  rw [map_add,
    (hσ.isSymmetricDecomposition h2).involution_apply_of_mem_left (hσ.fixedProj_mem h2 x),
    (hσ.isSymmetricDecomposition h2).involution_apply_of_mem_right (hσ.antiFixedProj_mem h2 x)]
  nth_rw 3 [hdecomp]
  rw [map_add, hfix, LieEquiv.mem_antiFixedSubmodule_iff.mp (hσ.antiFixedProj_mem h2 x)]

end IsSymmetricDecomposition

/-- When `2` is invertible in `R`, involutive Lie automorphisms of `L` correspond bijectively to
symmetric decompositions `(K, P)` of `L`. -/
noncomputable def involutiveAutEquivSymmetricDecomposition (h2 : IsUnit (2 : R)) :
    { σ : L ≃ₗ⁅R⁆ L // σ.IsInvolutive } ≃
      { p : LieSubalgebra R L × Submodule R L // IsSymmetricDecomposition p.1 p.2 } where
  toFun σ :=
    ⟨(σ.val.toLieHom.fixedSubalgebra, σ.val.antiFixedSubmodule),
        σ.property.isSymmetricDecomposition h2⟩
  invFun p := ⟨p.property.involution, p.property.isInvolutive_involution⟩
  left_inv σ := Subtype.ext
      (IsSymmetricDecomposition.involution_isSymmetricDecomposition σ.property h2)
  right_inv p := Subtype.ext <| Prod.ext
    (p.property.fixedSubalgebra_involution h2) (p.property.antiFixedSubmodule_involution h2)

/-- Definitional expansion of `involutiveAutEquivSymmetricDecomposition`. -/
theorem involutiveAutEquivSymmetricDecomposition_def (h2 : IsUnit (2 : R))
    (σ : { σ : L ≃ₗ⁅R⁆ L // σ.IsInvolutive }) :
    involutiveAutEquivSymmetricDecomposition h2 σ =
      ⟨(σ.val.toLieHom.fixedSubalgebra, σ.val.antiFixedSubmodule),
          σ.property.isSymmetricDecomposition h2⟩ :=
  rfl

/-- Underlying pair `(fixedSubalgebra, antiFixedSubmodule)` produced by
`involutiveAutEquivSymmetricDecomposition`. -/
@[simp, grind =] theorem involutiveAutEquivSymmetricDecomposition_apply (h2 : IsUnit (2 : R))
    (σ : { σ : L ≃ₗ⁅R⁆ L // σ.IsInvolutive }) :
    (involutiveAutEquivSymmetricDecomposition h2 σ : LieSubalgebra R L × Submodule R L) =
      (σ.val.toLieHom.fixedSubalgebra, σ.val.antiFixedSubmodule) := rfl

/-- Underlying Lie automorphism `p.2.involution` produced by the inverse of
`involutiveAutEquivSymmetricDecomposition`. -/
@[simp, grind =] theorem involutiveAutEquivSymmetricDecomposition_symm_apply (h2 : IsUnit (2 : R))
    (p : { p : LieSubalgebra R L × Submodule R L // IsSymmetricDecomposition p.1 p.2 }) :
    ((involutiveAutEquivSymmetricDecomposition h2).symm p : L ≃ₗ⁅R⁆ L) =
        p.property.involution := rfl

end Bijection

/-! ### 4. Lie triple systems and Cartan transvection ideals -/

namespace IsSymmetricDecomposition
section LieTripleAndIdeals
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {K : LieSubalgebra R L} {P : Submodule R L}

/-- Given a symmetric decomposition `(K, P)` of `L`, the `R`-trilinear *Lie triple bracket*
`h.lieTriple : P →ₗ[R] P →ₗ[R] P →ₗ[R] P` sends `(x, y, z)` to `⁅⁅x, y⁆, z⁆ ∈ P`. -/
def lieTriple (h : IsSymmetricDecomposition K P) : P →ₗ[R] P →ₗ[R] P →ₗ[R] P where
  toFun x :=
    { toFun y :=
        { toFun z := ⟨⁅⁅(x : L), (y : L)⁆, (z : L)⁆,
            h.lie_mem_right (h.lie_mem_left x.property y.property) z.property⟩
          map_add' z₁ z₂ := Subtype.ext <| by simp only [Submodule.coe_add, lie_add]
          map_smul' c z := Subtype.ext <| by
            simp only [SetLike.val_smul, lie_smul, RingHom.id_apply] }
      map_add' y₁ y₂ := LinearMap.ext fun z ↦ Subtype.ext <| by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
          lie_add, add_lie]
      map_smul' c y := LinearMap.ext fun z ↦ Subtype.ext <| by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
          lie_smul, smul_lie, RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ Subtype.ext <| by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, add_lie]
  map_smul' c x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ Subtype.ext <| by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, smul_lie,
      RingHom.id_apply]

/-- Definitional expansion of `IsSymmetricDecomposition.lieTriple`. -/
theorem lieTriple_def (h : IsSymmetricDecomposition K P) (x y z : P) :
    h.lieTriple x y z =
      ⟨⁅⁅(x : L), (y : L)⁆, (z : L)⁆, h.lie_mem_right
          (h.lie_mem_left x.property y.property) z.property⟩ := rfl

/-- Coercing `h.lieTriple x y z` into `L` yields `⁅⁅x, y⁆, z⁆`. -/
@[simp, grind =] theorem coe_lieTriple_apply (h : IsSymmetricDecomposition K P) (x y z : P) :
    (h.lieTriple x y z : L) = ⁅⁅(x : L), (y : L)⁆, (z : L)⁆ := rfl

/-- Alternation of the Lie triple bracket in its first two arguments: `[x, x, z] = 0`. -/
@[simp] theorem lieTriple_self (h : IsSymmetricDecomposition K P) (x z : P) :
    h.lieTriple x x z = 0 :=
  Subtype.ext <| by rw [coe_lieTriple_apply, lie_self, zero_lie, Submodule.coe_zero]

/-- Cyclic Jacobi identity for `P`: `[x, y, z] + [y, z, x] + [z, x, y] = 0`. -/
theorem lieTriple_jacobi (h : IsSymmetricDecomposition K P) (x y z : P) :
    h.lieTriple x y z + h.lieTriple y z x + h.lieTriple z x y = 0 := by
  apply Subtype.ext; simp only [Submodule.coe_add, coe_lieTriple_apply, Submodule.coe_zero]
  have h1 : ⁅⁅(x : L), (y : L)⁆, (z : L)⁆ =
      -⁅⁅(z : L), (x : L)⁆, (y : L)⁆ - ⁅⁅(y : L), (z : L)⁆, (x : L)⁆ := by
    rw [← lie_skew ⁅(x : L), (y : L)⁆ (z : L), leibniz_lie (z : L) (x : L) (y : L),
      ← lie_skew (z : L) (y : L), lie_neg, ← lie_skew (x : L) ⁅(y : L), (z : L)⁆]; abel
  rw [h1]; abel

/-- Derivation law for `P`:
`[u, v, [x, y, z]] = [[u, v, x], y, z] + [x, [u, v, y], z] + [x, y, [u, v, z]]`. -/
theorem lieTriple_lieTriple (h : IsSymmetricDecomposition K P) (u v x y z : P) :
    h.lieTriple u v (h.lieTriple x y z) =
      h.lieTriple (h.lieTriple u v x) y z +
        h.lieTriple x (h.lieTriple u v y) z +
        h.lieTriple x y (h.lieTriple u v z) := by
  apply Subtype.ext; simp only [Submodule.coe_add, coe_lieTriple_apply]
  rw [leibniz_lie ⁅(u : L), (v : L)⁆ ⁅(x : L), (y : L)⁆ (z : L),
    leibniz_lie ⁅(u : L), (v : L)⁆ (x : L) (y : L), add_lie, add_assoc]

private lemma lie_mem_bracketSpan {x y : L} (hx : x ∈ P) (hy : y ∈ P) :
    ⁅x, y⁆ ∈ Submodule.span R { z : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = z } :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- In a symmetric decomposition `(K, P)`, the linear span of `⁅P, P⁆` lies in `K.toSubmodule`. -/
theorem bracketSpan_le_left (h : IsSymmetricDecomposition K P) :
    Submodule.span R { z : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = z } ≤ K.toSubmodule := by
  rw [Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩; exact h.lie_mem_left hx hy

/-- In a symmetric decomposition `(K, P)`, `span R ⁅P, P⁆` is closed under `⁅k, ·⁆` for `k ∈ K`. -/
theorem lie_mem_bracketSpan_of_mem_left (h : IsSymmetricDecomposition K P) {k z : L}
    (hk : k ∈ K) (hz : z ∈ Submodule.span R { w : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = w }) :
    ⁅k, z⁆ ∈ Submodule.span R { w : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = w } := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨x, hx, y, hy, rfl⟩; rw [leibniz_lie k x y]
    exact Submodule.add_mem _ (lie_mem_bracketSpan (h.lie_mem_right hk hx) hy)
      (lie_mem_bracketSpan hx (h.lie_mem_right hk hy))
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [lie_add]; exact Submodule.add_mem _ iha ihb
  | smul c a _ iha => rw [lie_smul]; exact Submodule.smul_mem _ c iha

/-- The linear span of `⁅P, P⁆` viewed as a Lie ideal `[P, P] ◁ K` inside `K`. -/
def bracketSpanLieIdeal (h : IsSymmetricDecomposition K P) : LieIdeal R K where
  __ := (Submodule.span R { z : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = z }).comap K.incl.toLinearMap
  lie_mem := fun {k m} hm ↦ h.lie_mem_bracketSpan_of_mem_left (z := (m : L)) k.property hm

/-- Underlying submodule of `IsSymmetricDecomposition.bracketSpanLieIdeal`. -/
theorem bracketSpanLieIdeal_toSubmodule (h : IsSymmetricDecomposition K P) :
    h.bracketSpanLieIdeal.toSubmodule =
      (Submodule.span R { z : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = z }).comap K.incl.toLinearMap := rfl

/-- Membership characterization for `IsSymmetricDecomposition.bracketSpanLieIdeal`. -/
@[simp, grind =] theorem mem_bracketSpanLieIdeal_iff (h : IsSymmetricDecomposition K P) {x : K} :
    x ∈ h.bracketSpanLieIdeal ↔
      (x : L) ∈ Submodule.span R { z : L | ∃ u ∈ P, ∃ v ∈ P, ⁅u, v⁆ = z } := Iff.rfl

/-- Given a symmetric decomposition `(K, P)` of `L`, the *Cartan transvection ideal*
`h.transvectionLieIdeal : LieIdeal R L` has underlying submodule `span R ⁅P, P⁆ ⊔ P`. -/
def transvectionLieIdeal (h : IsSymmetricDecomposition K P) : LieIdeal R L where
  __ := Submodule.span R { z : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = z } ⊔ P
  lie_mem {g m} hm := by
    obtain ⟨k, p, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h.isCompl g
    rcases Submodule.mem_sup.mp hm with ⟨s, hs, q, hq, rfl⟩
    have hsplit : ⁅(k : L) + (p : L), s + q⁆ =
        (⁅(k : L), s⁆ + ⁅(p : L), q⁆) + (⁅(k : L), q⁆ + ⁅(p : L), s⁆) := by
      rw [add_lie, lie_add, lie_add]; abel
    rw [hsplit]
    exact Submodule.add_mem_sup
      (Submodule.add_mem _ (h.lie_mem_bracketSpan_of_mem_left k.property hs)
          (lie_mem_bracketSpan p.property hq))
      (P.add_mem (h.lie_mem_right k.property hq) (h.lie_mem_right_of_mem_right p.property
        (h.bracketSpan_le_left hs)))

/-- Underlying submodule of `IsSymmetricDecomposition.transvectionLieIdeal`. -/
@[simp, grind =] theorem toSubmodule_transvectionLieIdeal (h : IsSymmetricDecomposition K P) :
    h.transvectionLieIdeal.toSubmodule =
      Submodule.span R { z : L | ∃ x ∈ P, ∃ y ∈ P, ⁅x, y⁆ = z } ⊔ P := rfl

/-- Membership characterization for `IsSymmetricDecomposition.transvectionLieIdeal`. -/
@[simp, grind =] theorem mem_transvectionLieIdeal_iff (h : IsSymmetricDecomposition K P) {x : L} :
    x ∈ h.transvectionLieIdeal ↔
      x ∈ Submodule.span R { z : L | ∃ u ∈ P, ∃ v ∈ P, ⁅u, v⁆ = z } ⊔ P := Iff.rfl

end LieTripleAndIdeals
end IsSymmetricDecomposition

/-! ### 5. Classical matrix Cartan decomposition and Heisenberg witnesses -/

namespace Orthogonal
section MatrixCartan
open Matrix
variable (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Negative transpose `TauCeti.negTransposeLieEquiv n R R` (`A ↦ -Aᵀ`) is an involutive Lie
automorphism of `Matrix n n R`. -/
theorem isInvolutive_negTransposeLieEquiv :
    (TauCeti.negTransposeLieEquiv n R R).IsInvolutive :=
  TauCeti.negTransposeLieEquiv_involutive n R R

/-- The fixed Lie subalgebra of `TauCeti.negTransposeLieEquiv n R R` is
`LieAlgebra.Orthogonal.so`. -/
theorem fixedSubalgebra_negTransposeLieEquiv :
    (TauCeti.negTransposeLieEquiv n R R).toLieHom.fixedSubalgebra =
      LieAlgebra.Orthogonal.so n R := by
  ext A; rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, TauCeti.negTransposeLieEquiv_apply,
    LieAlgebra.Orthogonal.mem_so, neg_eq_iff_eq_neg]

/-- A matrix lies in `(TauCeti.negTransposeLieEquiv n R R).antiFixedSubmodule` iff it is
symmetric. -/
@[grind =] theorem mem_antiFixedSubmodule_negTransposeLieEquiv_iff {A : Matrix n n R} :
    A ∈ (TauCeti.negTransposeLieEquiv n R R).antiFixedSubmodule ↔ A.IsSymm := by
  rw [LieEquiv.mem_antiFixedSubmodule_iff, TauCeti.negTransposeLieEquiv_apply, neg_inj]; rfl

/-- The anti-fixed submodule of `TauCeti.negTransposeLieEquiv n R R` equals
`selfAdjointMatricesSubmodule (1 : Matrix n n R)`. -/
theorem antiFixedSubmodule_negTransposeLieEquiv :
    (TauCeti.negTransposeLieEquiv n R R).antiFixedSubmodule =
      selfAdjointMatricesSubmodule (1 : Matrix n n R) := by
  ext A; rw [mem_antiFixedSubmodule_negTransposeLieEquiv_iff, mem_selfAdjointMatricesSubmodule]
  simp only [Matrix.IsSelfAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul]; rfl

variable {n R} in
/-- Classical matrix Cartan decomposition: when `2` is invertible, `so n R` and
`selfAdjointMatricesSubmodule 1` form a symmetric decomposition of `Matrix n n R`. -/
theorem isSymmetricDecomposition_so_selfAdjoint (h2 : IsUnit (2 : R)) :
    LieAlgebra.IsSymmetricDecomposition (LieAlgebra.Orthogonal.so n R)
      (selfAdjointMatricesSubmodule (1 : Matrix n n R)) := by
  rw [← fixedSubalgebra_negTransposeLieEquiv n R, ← antiFixedSubmodule_negTransposeLieEquiv n R]
  exact (isInvolutive_negTransposeLieEquiv n R).isSymmetricDecomposition h2

end MatrixCartan
end Orthogonal

section HeisenbergWitnesses
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any nontrivial commutative ring `R`, `(⊥, ⊤)` is *not* a symmetric decomposition of
`TauCeti.heisenberg R` because `⁅x, y⁆ = z ≠ 0`. -/
theorem not_isSymmetricDecomposition_bot_top_heisenberg (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsSymmetricDecomposition (⊥ : LieSubalgebra R (TauCeti.heisenberg R)) ⊤ := by
  intro h
  have hz := h.lie_mem_left (y₁ := TauCeti.heisenbergX R) (y₂ := TauCeti.heisenbergY R)
    Submodule.mem_top Submodule.mem_top
  rw [TauCeti.lie_heisenbergX_heisenbergY, LieSubalgebra.mem_bot] at hz
  exact TauCeti.heisenbergZ_ne_zero hz

/-- Non-vacuity separation witness on `TauCeti.heisenberg R` over `[Nontrivial R]`: there exists a
reductive decomposition that is not a symmetric decomposition. -/
theorem exists_isReductiveDecomposition_and_not_isSymmetricDecomposition (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ (K : LieSubalgebra R (TauCeti.heisenberg R)) (P : Submodule R (TauCeti.heisenberg R)),
      IsReductiveDecomposition K P ∧ ¬ IsSymmetricDecomposition K P :=
  ⟨⊥, ⊤, isReductiveDecomposition_bot_top, not_isSymmetricDecomposition_bot_top_heisenberg R⟩

/-- Non-vacuity negative witness on `TauCeti.heisenberg R` over `[Nontrivial R]`: the complementary
splitting `(R ∙ x, span {y, x + z})` satisfies `IsCompl K.toSubmodule P` yet fails
`IsReductiveDecomposition K P` because `⁅x, y⁆ = z ∉ P`. -/
theorem exists_isCompl_and_not_isReductiveDecomposition_heisenberg
    {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (K : LieSubalgebra R (TauCeti.heisenberg R)) (P : Submodule R (TauCeti.heisenberg R)),
      IsCompl K.toSubmodule P ∧ ¬ IsReductiveDecomposition K P := by
  let X := TauCeti.heisenbergX R
  let Y := TauCeti.heisenbergY R
  let Z := TauCeti.heisenbergZ R
  let e := TauCeti.heisenbergEquivFun R
  let K : LieSubalgebra R (TauCeti.heisenberg R) :=
    { Submodule.span R {X} with
      lie_mem' := fun {a b} ha hb ↦ by
        rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
        rcases Submodule.mem_span_singleton.mp hb with ⟨s, rfl⟩
        rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        exact Submodule.zero_mem _ }
  let P : Submodule R (TauCeti.heisenberg R) := Submodule.span R {Y, X + Z}
  have hP : ∀ p ∈ P, e p 0 = e p 2 := fun p hp ↦ by
    rcases Submodule.mem_span_pair.mp hp with ⟨b, c, rfl⟩
    simp [e, X, Y, Z]
  refine ⟨K, P, ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hvK hvP
    rcases Submodule.mem_span_singleton.mp hvK with ⟨a, rfl⟩
    have ha : a = 0 := by simpa [e, X] using hP (a • X) hvP
    rw [ha, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine Submodule.mem_sup.mpr ⟨(e v 0 - e v 2) • X, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
      e v 1 • Y + e v 2 • (X + Z), Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, ?_⟩
    apply e.injective
    ext k
    match k with
    | 0 | 1 | 2 => simp [e, X, Y, Z]
  · have hZ : Z ∈ P := by
      have hxK : X ∈ K := Submodule.subset_span rfl
      have hyP : Y ∈ P := Submodule.subset_span (Set.mem_insert Y _)
      simpa [X, Y, Z] using h.lie_mem_right hxK hyP
    exact zero_ne_one (α := R) (by simpa [e, Z] using hP Z hZ)

/-- Graded scaling `R`-linear endomorphism of `TauCeti.heisenberg R` sending `(x, y, z)` to
`(s • x, s • y, s² • z)`, constructed via `TauCeti.heisenbergEquivFun`. -/
def heisenbergScaleMap {R : Type*} [CommRing R] (s : R) :
    TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R :=
  (TauCeti.heisenbergEquivFun R).symm.toLinearMap.comp
    ((LinearMap.mulLeft R ![s, s, s * s]).comp (TauCeti.heisenbergEquivFun R).toLinearMap)

/-- Definitional expansion of `LieAlgebra.heisenbergScaleMap`. -/
theorem heisenbergScaleMap_def {R : Type*} [CommRing R] (s : R) (A : TauCeti.heisenberg R) :
    heisenbergScaleMap s A =
      (TauCeti.heisenbergEquivFun R).symm (![s, s, s * s] * TauCeti.heisenbergEquivFun R A) := rfl

private lemma heisenbergEquivFun_heisenbergScaleMap {R : Type*} [CommRing R] (s : R)
    (A : TauCeti.heisenberg R) :
    TauCeti.heisenbergEquivFun R (heisenbergScaleMap s A) =
      ![s, s, s * s] * TauCeti.heisenbergEquivFun R A :=
  (TauCeti.heisenbergEquivFun R).apply_symm_apply _

/-- Multiplicativity of `heisenbergScaleMap` in the scalar parameter. -/
theorem heisenbergScaleMap_comp {R : Type*} [CommRing R] (s t : R) (A : TauCeti.heisenberg R) :
    heisenbergScaleMap s (heisenbergScaleMap t A) = heisenbergScaleMap (s * t) A := by
  apply (TauCeti.heisenbergEquivFun R).injective
  rw [heisenbergEquivFun_heisenbergScaleMap, heisenbergEquivFun_heisenbergScaleMap,
    heisenbergEquivFun_heisenbergScaleMap]
  ext k; match k with | 0 | 1 => simp [mul_assoc] | 2 => simp; ring

/-- Scaling by `1` acts as the identity on `TauCeti.heisenberg R`. -/
@[simp] theorem heisenbergScaleMap_one {R : Type*} [CommRing R] (A : TauCeti.heisenberg R) :
    heisenbergScaleMap (1 : R) A = A := by
  apply (TauCeti.heisenbergEquivFun R).injective; rw [heisenbergEquivFun_heisenbergScaleMap]
  ext k; match k with | 0 | 1 | 2 => simp

/-- Graded scaling Lie automorphism of `TauCeti.heisenberg R` attached to `u : Rˣ`, sending
`(x, y, z)` to `(u • x, u • y, u² • z)`. -/
def heisenbergScaleLieEquiv {R : Type*} [CommRing R] (u : Rˣ) :
    TauCeti.heisenberg R ≃ₗ⁅R⁆ TauCeti.heisenberg R where
  toFun := heisenbergScaleMap (u : R)
  invFun := heisenbergScaleMap (↑u⁻¹ : R)
  map_add' A B := map_add (heisenbergScaleMap (u : R)) A B
  map_smul' r A := map_smul (heisenbergScaleMap (u : R)) r A
  left_inv A := by
    rw [heisenbergScaleMap_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      heisenbergScaleMap_one]
  right_inv A := by
    rw [heisenbergScaleMap_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      heisenbergScaleMap_one]
  map_lie' {A B} := by
    have hcoord (X : TauCeti.heisenberg R) :
        ((heisenbergScaleMap (u : R) X : TauCeti.heisenberg R) : Matrix (Fin 3) (Fin 3) R) 0 1 =
          (u : R) * (X : Matrix (Fin 3) (Fin 3) R) 0 1 ∧
        ((heisenbergScaleMap (u : R) X : TauCeti.heisenberg R) : Matrix (Fin 3) (Fin 3) R) 1 2 =
          (u : R) * (X : Matrix (Fin 3) (Fin 3) R) 1 2 := by
      have h := heisenbergEquivFun_heisenbergScaleMap (u : R) X
      rw [TauCeti.heisenbergEquivFun_apply, TauCeti.heisenbergEquivFun_apply] at h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    rw [TauCeti.lie_eq_smul_heisenbergZ A B, TauCeti.lie_eq_smul_heisenbergZ,
      (hcoord A).1, (hcoord A).2, (hcoord B).1, (hcoord B).2]
    apply (TauCeti.heisenbergEquivFun R).injective; rw [heisenbergEquivFun_heisenbergScaleMap]
    ext k; match k with | 0 | 1 => simp | 2 => simp; ring

/-- Evaluating `heisenbergScaleLieEquiv u` applies `heisenbergScaleMap (u : R)`. -/
@[simp, grind =] theorem heisenbergScaleLieEquiv_apply {R : Type*} [CommRing R] (u : Rˣ)
    (A : TauCeti.heisenberg R) : heisenbergScaleLieEquiv u A = heisenbergScaleMap (u : R) A := rfl

/-- Action of `heisenbergScaleLieEquiv u` on the Heisenberg generator `TauCeti.heisenbergX R`. -/
@[grind =] theorem heisenbergScaleLieEquiv_heisenbergX {R : Type*} [CommRing R] (u : Rˣ) :
    heisenbergScaleLieEquiv u (TauCeti.heisenbergX R) = (u : R) • TauCeti.heisenbergX R := by
  apply (TauCeti.heisenbergEquivFun R).injective; rw [heisenbergScaleLieEquiv_apply,
    heisenbergEquivFun_heisenbergScaleMap]; ext k; match k with | 0 | 1 | 2 => simp

/-- Action of `heisenbergScaleLieEquiv u` on the Heisenberg generator `TauCeti.heisenbergY R`. -/
@[grind =] theorem heisenbergScaleLieEquiv_heisenbergY {R : Type*} [CommRing R] (u : Rˣ) :
    heisenbergScaleLieEquiv u (TauCeti.heisenbergY R) = (u : R) • TauCeti.heisenbergY R := by
  apply (TauCeti.heisenbergEquivFun R).injective; rw [heisenbergScaleLieEquiv_apply,
    heisenbergEquivFun_heisenbergScaleMap]; ext k; match k with | 0 | 1 | 2 => simp

/-- Action of `heisenbergScaleLieEquiv u` on the central generator `TauCeti.heisenbergZ R`. -/
@[grind =] theorem heisenbergScaleLieEquiv_heisenbergZ {R : Type*} [CommRing R] (u : Rˣ) :
    heisenbergScaleLieEquiv u (TauCeti.heisenbergZ R) =
      ((u : R) * (u : R)) • TauCeti.heisenbergZ R := by
  apply (TauCeti.heisenbergEquivFun R).injective; rw [heisenbergScaleLieEquiv_apply,
    heisenbergEquivFun_heisenbergScaleMap]; ext k; match k with | 0 | 1 | 2 => simp

/-- The inverse of `heisenbergScaleLieEquiv u` is `heisenbergScaleLieEquiv u⁻¹`. -/
@[simp] theorem heisenbergScaleLieEquiv_symm {R : Type*} [CommRing R] (u : Rˣ) :
    (heisenbergScaleLieEquiv u).symm = heisenbergScaleLieEquiv u⁻¹ := rfl

/-- Composing `heisenbergScaleLieEquiv u` followed by `heisenbergScaleLieEquiv v` equals
`heisenbergScaleLieEquiv (v * u)`. -/
@[simp] theorem heisenbergScaleLieEquiv_trans {R : Type*} [CommRing R] (u v : Rˣ) :
    (heisenbergScaleLieEquiv u).trans (heisenbergScaleLieEquiv v) =
      heisenbergScaleLieEquiv (v * u) := by
  ext A : 1; exact heisenbergScaleMap_comp (v : R) (u : R) A

/-- Over any commutative ring `R`, `heisenbergScaleLieEquiv u` is involutive when `u * u = 1`. -/
theorem isInvolutive_heisenbergScaleLieEquiv_of_mul_self_eq_one {R : Type*} [CommRing R] {u : Rˣ}
    (hu : u * u = 1) : (heisenbergScaleLieEquiv u).IsInvolutive := fun A ↦ by
  change (heisenbergScaleLieEquiv u).trans (heisenbergScaleLieEquiv u) A = A
  rw [heisenbergScaleLieEquiv_trans, hu, heisenbergScaleLieEquiv_apply, Units.val_one,
    heisenbergScaleMap_one]

/-- Non-vacuity positive witness on `TauCeti.heisenberg ℝ`: there exists a non-identity involutive
Lie automorphism (`(x, y, z) ↦ (-x, -y, z)`). -/
theorem exists_ne_refl_and_isInvolutive_heisenberg_real :
    ∃ σ : TauCeti.heisenberg ℝ ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ, σ ≠ .refl ∧ σ.IsInvolutive := by
  let u : ℝˣ := Units.mk0 (-1 : ℝ) (by norm_num)
  refine ⟨heisenbergScaleLieEquiv u, fun h ↦ ?_,
    isInvolutive_heisenbergScaleLieEquiv_of_mul_self_eq_one (by ext; norm_num [u])⟩
  have hx := congrArg (fun A : TauCeti.heisenberg ℝ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
    (DFunLike.congr_fun h (TauCeti.heisenbergX ℝ))
  rw [heisenbergScaleLieEquiv_heisenbergX] at hx
  simp [u, TauCeti.coe_heisenbergX] at hx; norm_num at hx

/-- Non-vacuity negative witness on `TauCeti.heisenberg ℝ`: the graded scaling automorphism
`(x, y, z) ↦ (2x, 2y, 4z)` is a Lie algebra automorphism that is not involutive. -/
theorem exists_not_isInvolutive_heisenberg_real :
    ∃ σ : TauCeti.heisenberg ℝ ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ, ¬ σ.IsInvolutive := by
  let u : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)
  refine ⟨heisenbergScaleLieEquiv u, fun hσ ↦ ?_⟩
  have hx := congrArg (fun A : TauCeti.heisenberg ℝ ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1)
    (hσ (TauCeti.heisenbergX ℝ))
  rw [heisenbergScaleLieEquiv_heisenbergX, map_smul, heisenbergScaleLieEquiv_heisenbergX] at hx
  simp [u, TauCeti.coe_heisenbergX] at hx; norm_num at hx

end HeisenbergWitnesses
end LieAlgebra

/-! ### 6. Smooth Lie group involutive automorphisms -/

namespace ContMDiffMonoidMorphism
section LieGroupInvolution
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- For an involutive smooth group endomorphism `φ`, `lieMap φ` is an involution on
`LeftInvariantDerivation I G`. -/
theorem lieMap_lieMap_of_involutive (φ : ContMDiffMonoidMorphism I I ∞ G G)
    (hφ : ∀ g : G, φ (φ g) = g) (D : LeftInvariantDerivation I G) :
    lieMap φ (lieMap φ D) = D := by
  have hcomp : φ.comp φ = ContMDiffMonoidMorphism.id (I := I) (G := G) := by
    apply DFunLike.coe_injective
    rw [ContMDiffMonoidMorphism.coe_comp, ContMDiffMonoidMorphism.coe_id]; exact funext hφ
  have hlie : (lieMap φ).comp (lieMap φ) = 1 := by rw [← lieMap_comp, hcomp, lieMap_id]
  exact DFunLike.congr_fun hlie D

/-- Given a finite-dimensional smooth real Lie group `G` and an involutive smooth group
endomorphism `φ`, its identity differential `lieMap φ` upgrades to an involutive Lie algebra
automorphism of `LeftInvariantDerivation I G`. -/
noncomputable def toInvolutiveLieEquiv (φ : ContMDiffMonoidMorphism I I ∞ G G)
    (hφ : ∀ g : G, φ (φ g) = g) :
    LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G where
  __ := lieMap φ
  invFun := lieMap φ
  left_inv := lieMap_lieMap_of_involutive φ hφ
  right_inv := lieMap_lieMap_of_involutive φ hφ

/-- The underlying Lie homomorphism of `φ.toInvolutiveLieEquiv hφ` is `lieMap φ`. -/
@[simp] theorem toInvolutiveLieEquiv_toLieHom (φ : ContMDiffMonoidMorphism I I ∞ G G)
    (hφ : ∀ g : G, φ (φ g) = g) : (φ.toInvolutiveLieEquiv hφ).toLieHom = lieMap φ := rfl

/-- Evaluating `φ.toInvolutiveLieEquiv hφ` applies `lieMap φ`. -/
@[simp, grind =] theorem toInvolutiveLieEquiv_apply (φ : ContMDiffMonoidMorphism I I ∞ G G)
    (hφ : ∀ g : G, φ (φ g) = g) (D : LeftInvariantDerivation I G) :
    φ.toInvolutiveLieEquiv hφ D = lieMap φ D := rfl

/-- The involutive Lie automorphism `φ.toInvolutiveLieEquiv hφ` is its own inverse. -/
@[simp] theorem toInvolutiveLieEquiv_symm (φ : ContMDiffMonoidMorphism I I ∞ G G)
    (hφ : ∀ g : G, φ (φ g) = g) :
    (φ.toInvolutiveLieEquiv hφ).symm = φ.toInvolutiveLieEquiv hφ := rfl

/-- `φ.toInvolutiveLieEquiv hφ` is an involutive Lie automorphism. -/
theorem isInvolutive_toInvolutiveLieEquiv (φ : ContMDiffMonoidMorphism I I ∞ G G)
    (hφ : ∀ g : G, φ (φ g) = g) : (φ.toInvolutiveLieEquiv hφ).IsInvolutive :=
  lieMap_lieMap_of_involutive φ hφ

/-- Every involutive smooth group endomorphism `φ` of a finite-dimensional smooth real Lie group `G`
induces a symmetric decomposition of `LeftInvariantDerivation I G`. -/
theorem isSymmetricDecomposition_leftInvariantDerivation (φ : ContMDiffMonoidMorphism I I ∞ G G)
    (hφ : ∀ g : G, φ (φ g) = g) :
    LieAlgebra.IsSymmetricDecomposition (φ.toInvolutiveLieEquiv hφ).toLieHom.fixedSubalgebra
      (φ.toInvolutiveLieEquiv hφ).antiFixedSubmodule :=
  (φ.isInvolutive_toInvolutiveLieEquiv hφ).isSymmetricDecomposition (IsUnit.mk0 (2 : ℝ) two_ne_zero)

end LieGroupInvolution
end ContMDiffMonoidMorphism
