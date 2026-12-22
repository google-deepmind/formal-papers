module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import PaperLib.Algebra.Lie.LieAffgebra.Model

import Mathlib.Tactic.Abel

/-!
# Quasi-Derivations, Generalized Derivations, and Centroids of Lie Algebras

This module develops the foundational hierarchy of generalized derivations, quasi-derivations,
$\delta$-derivation spans, centroids, quasicentroids, and center-valued endomorphisms of a Lie
algebra $L$ over an arbitrary commutative ring $R$ (Leger and Luks, *J. Algebra* 228 (2000),
165–203; Zusmanovich, *J. Algebra* 324 (2010), 3470–3486):

1. **Inner derivations and derivations (`LieAlgebra.innLieSubalgebra`,
   `LieAlgebra.derLieSubalgebra`, `LieAlgebra.derLieSubalgebraEquivLieDerivation`)**: the Lie
   subalgebras $\mathrm{Inn}(L) \subseteq \mathfrak{Der}(L) \subseteq \mathfrak{gl}(L)$, identifying
   $\mathfrak{Der}(L)$ with Mathlib's `LieDerivation R L L` and with `1`-derivations.
2. **Generalized derivations and quasi-derivations (`LieAlgebra.IsGeneralizedDerivationWith`,
   `LieAlgebra.IsQuasiDerivationWith`, `LieAlgebra.IsQuasiDerivation`,
   `LieAlgebra.gderLieSubalgebra`, `LieAlgebra.qderLieSubalgebra`)**: closure under addition,
   scalar multiplication, and endomorphism commutators, yielding the chain of Lie subalgebras
   $\mathrm{Inn}(L) \subseteq \mathfrak{Der}(L) \subseteq \mathfrak{QDer}(L) \subseteq
   \mathfrak{GDer}(L) \subseteq \mathfrak{gl}(L)$, as well as the specialization to
   $\delta$-derivations and the inclusion of the span of nonzero $\delta$-derivations into
   $\mathfrak{QDer}(L)$ over any field.
3. **Centroids, quasicentroids, and center-valued endomorphisms (`LieAlgebra.centroidSubmodule`,
   `LieAlgebra.quasiCentroidSubmodule`, `LieAlgebra.annQSubmodule`)**: the $R$-submodules
   $\Gamma(L) \subseteq \mathrm{QC}(L)$ and $\mathrm{Ann}^Q(L) \subseteq \mathrm{QC}(L) \cap
   \mathfrak{QDer}(L)$, together with $\Gamma(L) \subseteq \mathfrak{QDer}(L)$ and failure of the
   identity endomorphism to be a derivation whenever $[L, L] \neq 0$.

All declarations in this module rely only on standard Lean axioms.

## References

* Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina Shermatova, *Quasi-derivations of Block Lie
  algebras $\mathcal{B}(q)$*, arXiv:2610.12481 (2026) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra

section GeneralLie

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Inner derivations and derivations -/

variable (R L) in
/-- The Lie subalgebra $\mathrm{Inn}(L) \subseteq \mathfrak{gl}(L)$ of inner derivations of `L`,
defined as the range of `LieAlgebra.ad R L`. -/
def innLieSubalgebra : LieSubalgebra R (Module.End R L) :=
  (LieAlgebra.ad R L).range

/-- Membership in `innLieSubalgebra R L` means being of the form `LieAlgebra.ad R L x`. -/
@[simp]
theorem mem_innLieSubalgebra_iff {f : Module.End R L} :
    f ∈ innLieSubalgebra R L ↔ ∃ x : L, LieAlgebra.ad R L x = f :=
  (LieAlgebra.ad R L).mem_range f

/-- Every inner derivation `LieAlgebra.ad R L x` belongs to `innLieSubalgebra R L`. -/
theorem ad_mem_innLieSubalgebra (x : L) :
    LieAlgebra.ad R L x ∈ innLieSubalgebra R L :=
  mem_innLieSubalgebra_iff.mpr ⟨x, rfl⟩

variable (R L) in
/-- The Lie subalgebra $\mathfrak{Der}(L) \subseteq \mathfrak{gl}(L)$ of `R`-linear derivations
`D : L →ₗ[R] L` satisfying `D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆`. -/
def derLieSubalgebra : LieSubalgebra R (Module.End R L) where
  carrier := {D : Module.End R L | ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ x y := by
    simp only [LinearMap.add_apply, h₁ x y, h₂ x y, add_lie, lie_add]
    abel
  smul_mem' r _ h x y := by
    simp only [LinearMap.smul_apply, h x y, smul_add, smul_lie, lie_smul]
  lie_mem' h₁ h₂ x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, h₂ x y, h₁ x y,
      map_add, h₁ _ y, h₁ x _, h₂ _ y, h₂ x _, sub_lie, lie_sub]
    abel

/-- Membership characterization for `derLieSubalgebra R L`. -/
@[simp]
theorem mem_derLieSubalgebra_iff {D : Module.End R L} :
    D ∈ derLieSubalgebra R L ↔ ∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ :=
  Iff.rfl

/-- As `R`-submodules of `Module.End R L`, `derLieSubalgebra R L` coincides with
`LieAlgebra.deltaDerivationSubmodule R L 1`. -/
theorem derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one :
    (derLieSubalgebra R L).toSubmodule = LieAlgebra.deltaDerivationSubmodule R L (1 : R) := by
  ext D
  simp [LieAlgebra.mem_deltaDerivationSubmodule_iff, LieAlgebra.isDeltaDerivation_iff]

variable (R L) in
/-- Canonical Lie algebra equivalence between `derLieSubalgebra R L` and Mathlib's
`LieDerivation R L L`. -/
@[expose] def derLieSubalgebraEquivLieDerivation :
    derLieSubalgebra R L ≃ₗ⁅R⁆ LieDerivation R L L where
  toFun D :=
    { toLinearMap := D.val
      leibniz' := fun x y ↦ by
        rw [(mem_derLieSubalgebra_iff.mp D.property) x y, ← lie_skew (D.val x) y]
        abel }
  invFun D := ⟨(D : Module.End R L), mem_derLieSubalgebra_iff.mpr fun x y ↦ by
    change D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆
    rw [D.apply_lie_eq_add x y, add_comm]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by
    intro D₁ D₂
    ext x
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `derLieSubalgebraEquivLieDerivation`. -/
@[simp]
theorem derLieSubalgebraEquivLieDerivation_apply (D : derLieSubalgebra R L) (x : L) :
    derLieSubalgebraEquivLieDerivation R L D x = D.val x :=
  rfl

/-- Pointwise evaluation of the inverse of `derLieSubalgebraEquivLieDerivation`. -/
@[simp]
theorem derLieSubalgebraEquivLieDerivation_symm_apply (D : LieDerivation R L L) (x : L) :
    ((derLieSubalgebraEquivLieDerivation R L).symm D : Module.End R L) x = D x :=
  rfl

/-- Inner derivations form a Lie subalgebra inside `derLieSubalgebra R L`. -/
theorem innLieSubalgebra_le_derLieSubalgebra :
    innLieSubalgebra R L ≤ derLieSubalgebra R L := by
  intro f hf
  rcases mem_innLieSubalgebra_iff.mp hf with ⟨z, rfl⟩
  refine mem_derLieSubalgebra_iff.mpr fun x y ↦ ?_
  simp only [LieAlgebra.ad_apply]
  exact leibniz_lie z x y

/-! ### 2. Generalized derivations and quasi-derivations -/

/-- An `R`-linear map `f : L →ₗ[R] L` is a *generalized derivation* with companion maps
`f', f'' : L →ₗ[R] L` if `⁅f x, y⁆ + ⁅x, f' y⁆ = f'' ⁅x, y⁆` for all `x, y : L`. -/
@[expose] def IsGeneralizedDerivationWith (f f' f'' : Module.End R L) : Prop :=
  ∀ x y : L, ⁅f x, y⁆ + ⁅x, f' y⁆ = f'' ⁅x, y⁆

/-- Definitional unfolding of `IsGeneralizedDerivationWith`. -/
theorem isGeneralizedDerivationWith_def (f f' f'' : Module.End R L) :
    IsGeneralizedDerivationWith f f' f'' = ∀ x y : L, ⁅f x, y⁆ + ⁅x, f' y⁆ = f'' ⁅x, y⁆ :=
  rfl

/-- Characterization of `IsGeneralizedDerivationWith`. -/
@[simp]
theorem isGeneralizedDerivationWith_iff {f f' f'' : Module.End R L} :
    IsGeneralizedDerivationWith f f' f'' ↔ ∀ x y : L, ⁅f x, y⁆ + ⁅x, f' y⁆ = f'' ⁅x, y⁆ :=
  Iff.rfl

/-- Characterization of `LieAlgebra.IsGeneralizedDerivation R f` in terms of
`IsGeneralizedDerivationWith`. -/
theorem isGeneralizedDerivation_iff_exists_with {f : Module.End R L} :
    LieAlgebra.IsGeneralizedDerivation R f ↔
      ∃ f' f'' : Module.End R L, IsGeneralizedDerivationWith f f' f'' :=
  LieAlgebra.isGeneralizedDerivation_iff

/-- An `R`-linear map `f : L →ₗ[R] L` is a *quasi-derivation* with related map `f' : L →ₗ[R] L`
if `⁅f x, y⁆ + ⁅x, f y⁆ = f' ⁅x, y⁆` for all `x, y : L`. -/
@[expose] def IsQuasiDerivationWith (f f' : Module.End R L) : Prop :=
  ∀ x y : L, ⁅f x, y⁆ + ⁅x, f y⁆ = f' ⁅x, y⁆

/-- Definitional unfolding of `IsQuasiDerivationWith`. -/
theorem isQuasiDerivationWith_def (f f' : Module.End R L) :
    IsQuasiDerivationWith f f' = ∀ x y : L, ⁅f x, y⁆ + ⁅x, f y⁆ = f' ⁅x, y⁆ :=
  rfl

/-- Characterization of `IsQuasiDerivationWith`. -/
@[simp]
theorem isQuasiDerivationWith_iff {f f' : Module.End R L} :
    IsQuasiDerivationWith f f' ↔ ∀ x y : L, ⁅f x, y⁆ + ⁅x, f y⁆ = f' ⁅x, y⁆ :=
  Iff.rfl

/-- An `R`-linear map `f : L →ₗ[R] L` is a *quasi-derivation* of `L` if there exists a linear map
`f' : L →ₗ[R] L` such that `⁅f x, y⁆ + ⁅x, f y⁆ = f' ⁅x, y⁆` for all `x, y : L`. -/
@[expose] def IsQuasiDerivation (f : Module.End R L) : Prop :=
  ∃ f' : Module.End R L, IsQuasiDerivationWith f f'

/-- Definitional unfolding of `IsQuasiDerivation`. -/
theorem isQuasiDerivation_def (f : Module.End R L) :
    IsQuasiDerivation f = ∃ f' : Module.End R L, IsQuasiDerivationWith f f' :=
  rfl

/-- Characterization of `IsQuasiDerivation`. -/
@[simp]
theorem isQuasiDerivation_iff {f : Module.End R L} :
    IsQuasiDerivation f ↔ ∃ f' : Module.End R L, IsQuasiDerivationWith f f' :=
  Iff.rfl

/-- Specializing `(f, f', f'') = (δ • φ, δ • φ, φ)` in `IsGeneralizedDerivationWith` recovers
`LieAlgebra.IsDeltaDerivation δ φ`. -/
theorem isGeneralizedDerivationWith_smul_iff (δ : R) (φ : Module.End R L) :
    IsGeneralizedDerivationWith (δ • φ) (δ • φ) φ ↔ LieAlgebra.IsDeltaDerivation δ φ := by
  rw [isGeneralizedDerivationWith_iff, LieAlgebra.isDeltaDerivation_iff]
  constructor <;> intro h x y <;> specialize h x y
  · simpa [LinearMap.smul_apply, smul_lie, lie_smul, smul_add, eq_comm] using h
  · simpa [LinearMap.smul_apply, smul_lie, lie_smul, smul_add, eq_comm] using h

/-- Every `IsQuasiDerivationWith f f'` witnesses `IsGeneralizedDerivationWith f f f'`. -/
theorem IsQuasiDerivationWith.isGeneralizedDerivationWith {f f' : Module.End R L}
    (hf : IsQuasiDerivationWith f f') : IsGeneralizedDerivationWith f f f' :=
  hf

/-- Every quasi-derivation is a generalized derivation. -/
theorem IsQuasiDerivation.isGeneralizedDerivation {f : Module.End R L}
    (hf : IsQuasiDerivation f) : LieAlgebra.IsGeneralizedDerivation R f := by
  rcases hf with ⟨f', hf'⟩
  exact isGeneralizedDerivation_iff_exists_with.mpr ⟨f, f', hf'⟩

/-- The identity map is a quasi-derivation with related map `(2 : R) • LinearMap.id`. -/
theorem isQuasiDerivationWith_id :
    IsQuasiDerivationWith (LinearMap.id : Module.End R L) ((2 : R) • LinearMap.id) := fun x y ↦ by
  simp [two_smul]

/-- The identity map is a quasi-derivation of `L`. -/
theorem isQuasiDerivation_id : IsQuasiDerivation (LinearMap.id : Module.End R L) :=
  ⟨(2 : R) • LinearMap.id, isQuasiDerivationWith_id⟩

/-- Sum closure for `IsQuasiDerivationWith`. -/
theorem IsQuasiDerivationWith.add {f₁ f₁' f₂ f₂' : Module.End R L}
    (h₁ : IsQuasiDerivationWith f₁ f₁') (h₂ : IsQuasiDerivationWith f₂ f₂') :
    IsQuasiDerivationWith (f₁ + f₂) (f₁' + f₂') := fun x y ↦ by
  simp only [LinearMap.add_apply, add_lie, lie_add, ← h₁ x y, ← h₂ x y]
  abel

/-- Scalar-multiple closure for `IsQuasiDerivationWith`. -/
theorem IsQuasiDerivationWith.smul (r : R) {f f' : Module.End R L}
    (hf : IsQuasiDerivationWith f f') :
    IsQuasiDerivationWith (r • f) (r • f') := fun x y ↦ by
  simp only [LinearMap.smul_apply, smul_lie, lie_smul, ← smul_add, hf x y]

/-- Negation closure for `IsQuasiDerivationWith`. -/
theorem IsQuasiDerivationWith.neg {f f' : Module.End R L}
    (hf : IsQuasiDerivationWith f f') :
    IsQuasiDerivationWith (-f) (-f') := fun x y ↦ by
  simp only [LinearMap.neg_apply, neg_lie, lie_neg, ← neg_add, hf x y]

/-- Difference closure for `IsQuasiDerivationWith`. -/
theorem IsQuasiDerivationWith.sub {f₁ f₁' f₂ f₂' : Module.End R L}
    (h₁ : IsQuasiDerivationWith f₁ f₁') (h₂ : IsQuasiDerivationWith f₂ f₂') :
    IsQuasiDerivationWith (f₁ - f₂) (f₁' - f₂') := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Commutator closure for `IsGeneralizedDerivationWith`: the commutator `⁅f₁, f₂⁆` is a
generalized derivation with companion maps `⁅f₁', f₂'⁆` and `⁅f₁'', f₂''⁆`. -/
theorem IsGeneralizedDerivationWith.commutator
    {f₁ f₁' f₁'' f₂ f₂' f₂'' : Module.End R L}
    (h₁ : IsGeneralizedDerivationWith f₁ f₁' f₁'')
    (h₂ : IsGeneralizedDerivationWith f₂ f₂' f₂'') :
    IsGeneralizedDerivationWith ⁅f₁, f₂⁆ ⁅f₁', f₂'⁆ ⁅f₁'', f₂''⁆ := fun x y ↦ by
  have a₁ := h₁ (f₂ x) y
  have a₂ := h₁ x (f₂' y)
  have b₁ := h₂ (f₁ x) y
  have b₂ := h₂ x (f₁' y)
  have eq₁ : ⁅f₁ (f₂ x), y⁆ + ⁅x, f₁' (f₂' y)⁆ =
      f₁'' (f₂'' ⁅x, y⁆) - (⁅f₂ x, f₁' y⁆ + ⁅f₁ x, f₂' y⁆) := by
    have hsum : (⁅f₁ (f₂ x), y⁆ + ⁅f₂ x, f₁' y⁆) + (⁅f₁ x, f₂' y⁆ + ⁅x, f₁' (f₂' y)⁆) =
        f₁'' (f₂'' ⁅x, y⁆) := by
      rw [a₁, a₂, ← map_add, h₂ x y]
    exact eq_sub_of_add_eq' (by
      calc (⁅f₂ x, f₁' y⁆ + ⁅f₁ x, f₂' y⁆) + (⁅f₁ (f₂ x), y⁆ + ⁅x, f₁' (f₂' y)⁆)
          = (⁅f₁ (f₂ x), y⁆ + ⁅f₂ x, f₁' y⁆) + (⁅f₁ x, f₂' y⁆ + ⁅x, f₁' (f₂' y)⁆) := by abel
        _ = f₁'' (f₂'' ⁅x, y⁆) := hsum)
  have eq₂ : ⁅f₂ (f₁ x), y⁆ + ⁅x, f₂' (f₁' y)⁆ =
      f₂'' (f₁'' ⁅x, y⁆) - (⁅f₂ x, f₁' y⁆ + ⁅f₁ x, f₂' y⁆) := by
    have hsum : (⁅f₂ (f₁ x), y⁆ + ⁅f₁ x, f₂' y⁆) + (⁅f₂ x, f₁' y⁆ + ⁅x, f₂' (f₁' y)⁆) =
        f₂'' (f₁'' ⁅x, y⁆) := by
      rw [b₁, b₂, ← map_add, h₁ x y]
    exact eq_sub_of_add_eq' (by
      calc (⁅f₂ x, f₁' y⁆ + ⁅f₁ x, f₂' y⁆) + (⁅f₂ (f₁ x), y⁆ + ⁅x, f₂' (f₁' y)⁆)
          = (⁅f₂ (f₁ x), y⁆ + ⁅f₁ x, f₂' y⁆) + (⁅f₂ x, f₁' y⁆ + ⁅x, f₂' (f₁' y)⁆) := by abel
        _ = f₂'' (f₁'' ⁅x, y⁆) := hsum)
  change ⁅(f₁ ∘ₗ f₂ - f₂ ∘ₗ f₁) x, y⁆ + ⁅x, (f₁' ∘ₗ f₂' - f₂' ∘ₗ f₁') y⁆ =
    (f₁'' ∘ₗ f₂'' - f₂'' ∘ₗ f₁'') ⁅x, y⁆
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_lie, lie_sub]
  calc (⁅f₁ (f₂ x), y⁆ - ⁅f₂ (f₁ x), y⁆) + (⁅x, f₁' (f₂' y)⁆ - ⁅x, f₂' (f₁' y)⁆)
      = (⁅f₁ (f₂ x), y⁆ + ⁅x, f₁' (f₂' y)⁆) - (⁅f₂ (f₁ x), y⁆ + ⁅x, f₂' (f₁' y)⁆) := by abel
    _ = f₁'' (f₂'' ⁅x, y⁆) - f₂'' (f₁'' ⁅x, y⁆) := by
        rw [eq₁, eq₂]
        abel

/-- Commutator closure for `IsQuasiDerivationWith`: the commutator `⁅f₁, f₂⁆` is a
quasi-derivation with related map `⁅f₁', f₂'⁆`. -/
theorem IsQuasiDerivationWith.commutator {f₁ f₁' f₂ f₂' : Module.End R L}
    (h₁ : IsQuasiDerivationWith f₁ f₁') (h₂ : IsQuasiDerivationWith f₂ f₂') :
    IsQuasiDerivationWith ⁅f₁, f₂⁆ ⁅f₁', f₂'⁆ :=
  IsGeneralizedDerivationWith.commutator h₁ h₂

variable (R L) in
/-- The Lie subalgebra $\mathfrak{GDer}(L) \subseteq \mathfrak{gl}(L)$ of generalized derivations
of `L`. -/
def gderLieSubalgebra : LieSubalgebra R (Module.End R L) where
  carrier := {f : Module.End R L | LieAlgebra.IsGeneralizedDerivation R f}
  zero_mem' := isGeneralizedDerivation_iff_exists_with.mpr ⟨0, 0, fun _ _ ↦ by simp⟩
  add_mem' := by
    intro _ _ h₁ h₂
    rcases isGeneralizedDerivation_iff_exists_with.mp h₁ with ⟨f₁', f₁'', h₁⟩
    rcases isGeneralizedDerivation_iff_exists_with.mp h₂ with ⟨f₂', f₂'', h₂⟩
    refine isGeneralizedDerivation_iff_exists_with.mpr ⟨f₁' + f₂', f₁'' + f₂'', fun x y ↦ ?_⟩
    simp only [LinearMap.add_apply, add_lie, lie_add, ← h₁ x y, ← h₂ x y]
    abel
  smul_mem' := by
    intro r _ h
    rcases isGeneralizedDerivation_iff_exists_with.mp h with ⟨f', f'', h⟩
    refine isGeneralizedDerivation_iff_exists_with.mpr ⟨r • f', r • f'', fun x y ↦ ?_⟩
    simp only [LinearMap.smul_apply, smul_lie, lie_smul, ← smul_add, h x y]
  lie_mem' := by
    intro _ _ h₁ h₂
    rcases isGeneralizedDerivation_iff_exists_with.mp h₁ with ⟨f₁', f₁'', h₁⟩
    rcases isGeneralizedDerivation_iff_exists_with.mp h₂ with ⟨f₂', f₂'', h₂⟩
    exact isGeneralizedDerivation_iff_exists_with.mpr ⟨⁅f₁', f₂'⁆, ⁅f₁'', f₂''⁆, h₁.commutator h₂⟩

/-- Membership characterization for `gderLieSubalgebra R L`. -/
@[simp]
theorem mem_gderLieSubalgebra_iff {f : Module.End R L} :
    f ∈ gderLieSubalgebra R L ↔ LieAlgebra.IsGeneralizedDerivation R f :=
  Iff.rfl

variable (R L) in
/-- The Lie subalgebra $\mathfrak{QDer}(L) \subseteq \mathfrak{gl}(L)$ of quasi-derivations of
`L`. -/
def qderLieSubalgebra : LieSubalgebra R (Module.End R L) where
  carrier := {f : Module.End R L | IsQuasiDerivation f}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨f₁', h₁⟩ ⟨f₂', h₂⟩
    exact ⟨f₁' + f₂', h₁.add h₂⟩
  smul_mem' := by
    rintro r _ ⟨f', h⟩
    exact ⟨r • f', h.smul r⟩
  lie_mem' := by
    rintro _ _ ⟨f₁', h₁⟩ ⟨f₂', h₂⟩
    exact ⟨⁅f₁', f₂'⁆, h₁.commutator h₂⟩

/-- Membership characterization for `qderLieSubalgebra R L`. -/
@[simp]
theorem mem_qderLieSubalgebra_iff {f : Module.End R L} :
    f ∈ qderLieSubalgebra R L ↔ IsQuasiDerivation f :=
  Iff.rfl

/-- Quasi-derivations form a Lie subalgebra inside generalized derivations. -/
theorem qderLieSubalgebra_le_gderLieSubalgebra :
    qderLieSubalgebra R L ≤ gderLieSubalgebra R L :=
  fun _ hf ↦ mem_gderLieSubalgebra_iff.mpr (mem_qderLieSubalgebra_iff.mp hf).isGeneralizedDerivation

/-- Every derivation is a quasi-derivation with itself as related map. -/
theorem derLieSubalgebra_le_qderLieSubalgebra :
    derLieSubalgebra R L ≤ qderLieSubalgebra R L := fun D hD ↦ by
  rw [mem_derLieSubalgebra_iff] at hD
  exact mem_qderLieSubalgebra_iff.mpr ⟨D, fun x y ↦ (hD x y).symm⟩

/-! ### 3. Span of nonzero $\delta$-derivations -/

variable (R L) in
/-- The `R`-submodule $\mathfrak{Der}_{[\delta]}(L) \subseteq \mathfrak{gl}(L)$ spanned by all
`δ`-derivations of `L` with `δ ≠ 0`. -/
@[expose] def deltaDerivationSpanSubmodule : Submodule R (Module.End R L) :=
  ⨆ (δ : R) (_ : δ ≠ 0), LieAlgebra.deltaDerivationSubmodule R L δ

/-- Definitional unfolding of `deltaDerivationSpanSubmodule`. -/
theorem deltaDerivationSpanSubmodule_def :
    deltaDerivationSpanSubmodule R L =
      ⨆ (δ : R) (_ : δ ≠ 0), LieAlgebra.deltaDerivationSubmodule R L δ :=
  rfl

/-- `deltaDerivationSpanSubmodule R L` equals the `R`-linear span of all `δ`-derivations with
`δ ≠ 0`. -/
theorem deltaDerivationSpanSubmodule_eq_span :
    deltaDerivationSpanSubmodule R L =
      Submodule.span R
        {φ : Module.End R L | ∃ δ : R, δ ≠ 0 ∧ LieAlgebra.IsDeltaDerivation δ φ} := by
  rw [deltaDerivationSpanSubmodule_def]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun δ hδ φ hφ ↦ Submodule.subset_span ⟨δ, hδ, hφ⟩
  · refine Submodule.span_le.mpr ?_
    rintro φ ⟨δ, hδ, hφ⟩
    exact Submodule.mem_iSup_of_mem δ (Submodule.mem_iSup_of_mem hδ hφ)

/-- Any `δ`-derivation with `δ ≠ 0` belongs to `deltaDerivationSpanSubmodule R L`. -/
theorem mem_deltaDerivationSpanSubmodule_of_ne_zero {δ : R} (hδ : δ ≠ 0) {φ : Module.End R L}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    φ ∈ deltaDerivationSpanSubmodule R L := by
  rw [deltaDerivationSpanSubmodule_def]
  exact Submodule.mem_iSup_of_mem δ (Submodule.mem_iSup_of_mem hδ hφ)

/-- Over a nontrivial commutative ring `R`, `derLieSubalgebra R L` lies inside
`deltaDerivationSpanSubmodule R L` via `δ = 1 ≠ 0`. -/
theorem der_le_deltaDerivationSpan [Nontrivial R] :
    (derLieSubalgebra R L).toSubmodule ≤ deltaDerivationSpanSubmodule R L := by
  rw [derLieSubalgebra_toSubmodule_eq_deltaDerivationSubmodule_one,
    deltaDerivationSpanSubmodule_def]
  exact le_iSup₂_of_le (1 : R) one_ne_zero le_rfl

/-! ### 4. Centroids, quasicentroids, and center-valued endomorphisms -/

variable (R L) in
/-- The centroid submodule $\Gamma(L) \subseteq \mathfrak{gl}(L)$ consisting of `R`-linear maps
`f : L →ₗ[R] L` satisfying `f ⁅x, y⁆ = ⁅f x, y⁆` and `f ⁅x, y⁆ = ⁅x, f y⁆` for all `x, y : L`. -/
def centroidSubmodule : Submodule R (Module.End R L) where
  carrier := {f : Module.End R L | ∀ x y : L, f ⁅x, y⁆ = ⁅f x, y⁆ ∧ f ⁅x, y⁆ = ⁅x, f y⁆}
  zero_mem' _ _ := ⟨by simp, by simp⟩
  add_mem' hf hg x y :=
    ⟨by simp [LinearMap.add_apply, (hf x y).1, (hg x y).1, add_lie],
      by simp [LinearMap.add_apply, (hf x y).2, (hg x y).2, lie_add]⟩
  smul_mem' r _ hf x y :=
    ⟨by simp [LinearMap.smul_apply, (hf x y).1, smul_lie],
      by simp [LinearMap.smul_apply, (hf x y).2, lie_smul]⟩

/-- Membership characterization for `centroidSubmodule R L`. -/
@[simp]
theorem mem_centroidSubmodule_iff {f : Module.End R L} :
    f ∈ centroidSubmodule R L ↔ ∀ x y : L, f ⁅x, y⁆ = ⁅f x, y⁆ ∧ f ⁅x, y⁆ = ⁅x, f y⁆ :=
  Iff.rfl

variable (R L) in
/-- The quasicentroid submodule $\mathrm{QC}(L) \subseteq \mathfrak{gl}(L)$ consisting of
`R`-linear maps `f : L →ₗ[R] L` satisfying `⁅f x, y⁆ = ⁅x, f y⁆` for all `x, y : L`. -/
def quasiCentroidSubmodule : Submodule R (Module.End R L) where
  carrier := {f : Module.End R L | ∀ x y : L, ⁅f x, y⁆ = ⁅x, f y⁆}
  zero_mem' _ _ := by simp
  add_mem' hf hg x y := by simp [LinearMap.add_apply, add_lie, lie_add, hf x y, hg x y]
  smul_mem' r _ hf x y := by simp [LinearMap.smul_apply, smul_lie, lie_smul, hf x y]

/-- Membership characterization for `quasiCentroidSubmodule R L`. -/
@[simp]
theorem mem_quasiCentroidSubmodule_iff {f : Module.End R L} :
    f ∈ quasiCentroidSubmodule R L ↔ ∀ x y : L, ⁅f x, y⁆ = ⁅x, f y⁆ :=
  Iff.rfl

/-- Every centroid map belongs to the quasicentroid. -/
theorem centroidSubmodule_le_quasiCentroidSubmodule :
    centroidSubmodule R L ≤ quasiCentroidSubmodule R L := fun _ hf ↦ by
  rw [mem_centroidSubmodule_iff] at hf
  exact mem_quasiCentroidSubmodule_iff.mpr fun x y ↦ (hf x y).1.symm.trans (hf x y).2

/-- Every centroid map `f` is a quasi-derivation of `L` with related map `2 • f`. -/
theorem centroidSubmodule_le_qder :
    centroidSubmodule R L ≤ (qderLieSubalgebra R L).toSubmodule := fun f hf ↦ by
  rw [mem_centroidSubmodule_iff] at hf
  exact mem_qderLieSubalgebra_iff.mpr ⟨(2 : R) • f, fun x y ↦ by
    rw [LinearMap.smul_apply, two_smul, ← (hf x y).1, ← (hf x y).2]⟩

variable (R L) in
/-- The center-valued endomorphism submodule $\mathrm{Ann}^{Q}(L) = \{g \in \mathrm{End}_R(L) \mid
\forall x,\, g(x) \in \mathrm{Ann}(L)\}$, where $\mathrm{Ann}(L)$ is the center
`LieAlgebra.center R L`. -/
def annQSubmodule : Submodule R (Module.End R L) where
  carrier := {g : Module.End R L | ∀ x : L, g x ∈ LieAlgebra.center R L}
  zero_mem' _ := zero_mem _
  add_mem' h₁ h₂ x := add_mem (h₁ x) (h₂ x)
  smul_mem' r _ hg x := Submodule.smul_mem _ r (hg x)

/-- Membership characterization for `annQSubmodule R L`. -/
@[simp]
theorem mem_annQSubmodule_iff {g : Module.End R L} :
    g ∈ annQSubmodule R L ↔ ∀ x : L, g x ∈ LieAlgebra.center R L :=
  Iff.rfl

/-- Every `g ∈ annQSubmodule R L` is a quasi-derivation with zero related map. -/
theorem isQuasiDerivationWith_zero_of_mem_annQSubmodule {g : Module.End R L}
    (hg : g ∈ annQSubmodule R L) :
    IsQuasiDerivationWith g 0 := fun x y ↦ by
  rw [mem_annQSubmodule_iff] at hg
  have hx : ⁅g x, y⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L (g x)).mp (hg x) y, neg_zero]
  have hy : ⁅x, g y⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L L (g y)).mp (hg y) x
  simp [hx, hy]

/-- Every center-valued endomorphism belongs to `quasiCentroidSubmodule R L`. -/
theorem annQSubmodule_le_quasiCentroidSubmodule :
    annQSubmodule R L ≤ quasiCentroidSubmodule R L := fun g hg ↦ by
  rw [mem_annQSubmodule_iff] at hg
  refine mem_quasiCentroidSubmodule_iff.mpr fun x y ↦ ?_
  have hx : ⁅g x, y⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L (g x)).mp (hg x) y, neg_zero]
  have hy : ⁅x, g y⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L L (g y)).mp (hg y) x
  rw [hx, hy]

/-- Inclusion $\mathrm{Ann}^{Q}(L) \subseteq \mathfrak{QDer}(L)$. -/
theorem annQSubmodule_le_qder :
    annQSubmodule R L ≤ (qderLieSubalgebra R L).toSubmodule :=
  fun _ hg ↦ mem_qderLieSubalgebra_iff.mpr
    ⟨0, isQuasiDerivationWith_zero_of_mem_annQSubmodule hg⟩

/-- Whenever `L` has at least one nonzero Lie bracket `⁅x, y⁆ ≠ 0`, the identity map
`LinearMap.id` is not a derivation of `L`. -/
theorem id_not_mem_derLieSubalgebra_of_exists_lie_ne_zero (h : ∃ x y : L, ⁅x, y⁆ ≠ 0) :
    (LinearMap.id : Module.End R L) ∉ derLieSubalgebra R L := by
  intro hid
  rcases h with ⟨x, y, hxy⟩
  have h1 := mem_derLieSubalgebra_iff.mp hid x y
  simp only [LinearMap.id_apply] at h1
  exact hxy (left_eq_add.mp h1)

end GeneralLie

/-! ### 5. Span of nonzero $\delta$-derivations over fields -/

section FieldChain

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every `δ`-derivation `φ` over a field `K` with `δ ≠ 0` is a quasi-derivation with related map
`δ⁻¹ • φ`. -/
theorem isQuasiDerivationWith_inv_smul_of_isDeltaDerivation {δ : K} (hδ : δ ≠ 0)
    {φ : Module.End K L} (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    IsQuasiDerivationWith φ (δ⁻¹ • φ) := fun x y ↦ by
  rw [LinearMap.smul_apply, hφ x y, inv_smul_smul₀ hδ]

/-- Over any field `K`, $\mathfrak{Der}_{[\delta]}(L) \subseteq \mathfrak{QDer}(L)$. -/
theorem deltaDerivationSpan_le_qder :
    deltaDerivationSpanSubmodule K L ≤ (qderLieSubalgebra K L).toSubmodule := by
  rw [deltaDerivationSpanSubmodule_def]
  refine iSup₂_le fun δ hδ φ hφ ↦ ?_
  exact mem_qderLieSubalgebra_iff.mpr
    ⟨δ⁻¹ • φ, isQuasiDerivationWith_inv_smul_of_isDeltaDerivation hδ hφ⟩

end FieldChain

end LieAlgebra
