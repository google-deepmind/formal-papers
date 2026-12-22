module

public import PaperLib.Algebra.Lie.Frobenius.Basic
public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.AdjointAction.JordanChevalley
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Canonical
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Adjoin

/-!
# Principal Eigenspaces, Semisimplicity, Rationality, and Spectral Invariance

Spectral theory of the principal element `principalElement hF` of a Frobenius Lie algebra:
eigenspace grading and triangular subalgebras, orthogonality and canonical duality, semisimplicity
in `End K V`, `sl n K`, and Killing/semisimple/simple Lie algebras, general rationality in `sl n K`,
the 6-dimensional non-integral counterexample `f₆ ⊂ sl₄(K)`, and spectral invariance over `ℂ`.

## Main declarations

* `LieAlgebra.principalEigenspace`, `LieAlgebra.principalZeroSubalgebra`,
  `LieAlgebra.principalPosSubalgebra`, `LieAlgebra.principalNegSubalgebra`,
  `LieAlgebra.principalEigenspaceDualEquiv`, `LieAlgebra.principalZeroSubalgebraDualEquiv`.
* `LieAlgebra.nilpotent_part_eq_zero_of_isSaturated`,
  `LieAlgebra.isSemisimple_ad_principalElement_of_isSaturated_sl`,
  `LieAlgebra.isSemisimple_ad_principalElement_of_isSimple`.
* `LieAlgebra.hasEigenvalue_ad_principalElement_mem_range_ratCast`,
  `LieAlgebra.SpecialLinear.f6Subalgebra`,
  `LieAlgebra.SpecialLinear.hasEigenvalue_one_third_f6Subalgebra`,
  `LieAlgebra.charpoly_ad_principalElement_eq_of_isSaturated_sl_complex`.
-/

public section

open Module (Dual Basis finrank)
open Polynomial

/-! ### Part 1: Principal Eigenspaces, Grading, and Triangular Subalgebras -/

namespace LieAlgebra

section PrincipalEigenspaceCommRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `μ`-eigenspace of `ad R L (principalElement hF)` on `L`. -/
noncomputable def principalEigenspace {F : Dual R L} (hF : IsFrobeniusFunctional F) (μ : R) :
    Submodule R L := Module.End.eigenspace (ad R L (principalElement hF)) μ

/-- Definitional unfolding of `LieAlgebra.principalEigenspace`. -/
theorem principalEigenspace_def {F : Dual R L} (hF : IsFrobeniusFunctional F) (μ : R) :
    principalEigenspace hF μ = Module.End.eigenspace (ad R L (principalElement hF)) μ := (rfl)

/-- Membership characterization for `principalEigenspace`. -/
@[simp, grind =] theorem mem_principalEigenspace_iff {F : Dual R L} (hF : IsFrobeniusFunctional F)
    {μ : R} {x : L} : x ∈ principalEigenspace hF μ ↔ ⁅principalElement hF, x⁆ = μ • x :=
  Module.End.mem_eigenspace_iff

/-- The principal element lies in the `0`-eigenspace of its adjoint action. -/
theorem principalElement_mem_principalEigenspace_zero {F : Dual R L}
    (hF : IsFrobeniusFunctional F) : principalElement hF ∈ principalEigenspace hF 0 := by
  rw [mem_principalEigenspace_iff, lie_self, zero_smul]

/-- **Derivation grading**: `[f_λ, f_μ] ⊆ f_{λ + μ}` for all `lam μ : R`. -/
theorem lie_mem_principalEigenspace {F : Dual R L} (hF : IsFrobeniusFunctional F)
    {lam μ : R} {x y : L} (hx : x ∈ principalEigenspace hF lam)
    (hy : y ∈ principalEigenspace hF μ) : ⁅x, y⁆ ∈ principalEigenspace hF (lam + μ) := by
  rw [mem_principalEigenspace_iff] at hx hy ⊢
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]

/-- The `0`-eigenspace `f₀ = ker (ad (principalElement hF))` as a Lie subalgebra of `L`. -/
noncomputable def principalZeroSubalgebra {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    LieSubalgebra R L where
  carrier := principalEigenspace hF 0
  add_mem' hx hy := (principalEigenspace hF 0).add_mem hx hy
  zero_mem' := (principalEigenspace hF 0).zero_mem
  smul_mem' c _ hx := (principalEigenspace hF 0).smul_mem c hx
  lie_mem' {x y} hx hy := by
    change ⁅x, y⁆ ∈ principalEigenspace hF 0
    simpa only [add_zero] using lie_mem_principalEigenspace hF hx hy

/-- Definitional unfolding of `(principalZeroSubalgebra hF).toSubmodule`. -/
theorem principalZeroSubalgebra_def {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    (principalZeroSubalgebra hF).toSubmodule = principalEigenspace hF 0 := (rfl)

/-- Membership in `principalZeroSubalgebra hF` is centralizing `principalElement hF`. -/
@[simp, grind =] theorem mem_principalZeroSubalgebra_iff {F : Dual R L}
    (hF : IsFrobeniusFunctional F) {x : L} :
    x ∈ principalZeroSubalgebra hF ↔ ⁅principalElement hF, x⁆ = 0 := by
  change x ∈ principalEigenspace hF 0 ↔ _; rw [mem_principalEigenspace_iff, zero_smul]

/-- The principal element belongs to `principalZeroSubalgebra hF`. -/
theorem principalElement_mem_principalZeroSubalgebra {F : Dual R L}
    (hF : IsFrobeniusFunctional F) : principalElement hF ∈ principalZeroSubalgebra hF :=
  principalElement_mem_principalEigenspace_zero hF

end PrincipalEigenspaceCommRing

section TriangularSubalgebras
variable (K₀ : Type*) [CommRing K₀]
variable {R L : Type*} [CommRing R] [Algebra K₀ R] [LieRing L] [LieAlgebra R L]

private theorem lie_mem_biSup_principalEigenspace {F : Dual R L} (hF : IsFrobeniusFunctional F)
    {P Q S : K₀ → Prop} (hadd : ∀ a b, P a → Q b → S (a + b)) {x y : L}
    (hx : x ∈ ⨆ (a : K₀) (_ : P a), principalEigenspace hF (algebraMap K₀ R a))
    (hy : y ∈ ⨆ (b : K₀) (_ : Q b), principalEigenspace hF (algebraMap K₀ R b)) :
    ⁅x, y⁆ ∈ ⨆ (c : K₀) (_ : S c), principalEigenspace hF (algebraMap K₀ R c) := by
  let T := ⨆ (c : K₀) (_ : S c), principalEigenspace hF (algebraMap K₀ R c)
  let fy : L →ₗ[R] L := ⟨⟨(⁅·, y⁆), fun _ _ ↦ add_lie _ _ _⟩, fun _ _ ↦ smul_lie _ _ _⟩
  have h1 : (⨆ (a : K₀) (_ : P a), principalEigenspace hF (algebraMap K₀ R a)) ≤ T.comap fy :=
    iSup₂_le fun a ha u hu ↦
      (iSup₂_le fun b hb v hv ↦ Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem
        (hadd a b ha hb) (by rw [map_add]; exact lie_mem_principalEigenspace hF hu hv)) :
          _ ≤ T.comap (ad R L u)) hy
  exact h1 hx

variable [LinearOrder K₀] [IsStrictOrderedRing K₀]

/-- The positive-eigenvalue Lie subalgebra `f₊ = ⨆_{μ > 0} f_μ` over an ordered base `K₀`. -/
noncomputable def principalPosSubalgebra {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    LieSubalgebra R L where
  carrier := (⨆ (μ : K₀) (_ : 0 < μ), principalEigenspace hF (algebraMap K₀ R μ) : Submodule R L)
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  smul_mem' c _ hx := Submodule.smul_mem _ c hx
  lie_mem' hx hy := lie_mem_biSup_principalEigenspace K₀ hF (fun _ _ ↦ add_pos) hx hy

/-- The negative-eigenvalue Lie subalgebra `f₋ = ⨆_{μ < 0} f_μ` over an ordered base `K₀`. -/
noncomputable def principalNegSubalgebra {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    LieSubalgebra R L where
  carrier := (⨆ (μ : K₀) (_ : μ < 0), principalEigenspace hF (algebraMap K₀ R μ) : Submodule R L)
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  smul_mem' c _ hx := Submodule.smul_mem _ c hx
  lie_mem' hx hy := lie_mem_biSup_principalEigenspace K₀ hF (fun _ _ ↦ add_neg) hx hy

/-- Definitional unfolding of `(principalPosSubalgebra K₀ hF).toSubmodule`. -/
theorem principalPosSubalgebra_def {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    (principalPosSubalgebra K₀ hF).toSubmodule =
      ⨆ (μ : K₀) (_ : 0 < μ), principalEigenspace hF (algebraMap K₀ R μ) := (rfl)

/-- Definitional unfolding of `(principalNegSubalgebra K₀ hF).toSubmodule`. -/
theorem principalNegSubalgebra_def {F : Dual R L} (hF : IsFrobeniusFunctional F) :
    (principalNegSubalgebra K₀ hF).toSubmodule =
      ⨆ (μ : K₀) (_ : μ < 0), principalEigenspace hF (algebraMap K₀ R μ) := (rfl)

/-- Every positive `K₀`-eigenspace is contained in `principalPosSubalgebra K₀ hF`. -/
theorem principalEigenspace_le_principalPosSubalgebra {F : Dual R L}
    (hF : IsFrobeniusFunctional F) {μ : K₀} (hμ : 0 < μ) :
    principalEigenspace hF (algebraMap K₀ R μ) ≤ (principalPosSubalgebra K₀ hF).toSubmodule :=
  le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)

/-- Every negative `K₀`-eigenspace is contained in `principalNegSubalgebra K₀ hF`. -/
theorem principalEigenspace_le_principalNegSubalgebra {F : Dual R L}
    (hF : IsFrobeniusFunctional F) {μ : K₀} (hμ : μ < 0) :
    principalEigenspace hF (algebraMap K₀ R μ) ≤ (principalNegSubalgebra K₀ hF).toSubmodule :=
  le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)

/-- `principalPosSubalgebra K₀ hF` is stable under bracketing with `principalZeroSubalgebra hF`. -/
theorem lie_mem_principalPosSubalgebra_of_mem_zero {F : Dual R L} (hF : IsFrobeniusFunctional F)
    {x y : L} (hx : x ∈ principalZeroSubalgebra hF) (hy : y ∈ principalPosSubalgebra K₀ hF) :
    ⁅x, y⁆ ∈ principalPosSubalgebra K₀ hF :=
  lie_mem_biSup_principalEigenspace K₀ hF (P := (· = 0)) (Q := (0 < ·)) (S := (0 < ·))
    (fun _ _ ha hb ↦ by rwa [ha, zero_add])
    (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem rfl (by rwa [map_zero]))) hy

/-- `principalNegSubalgebra K₀ hF` is stable under bracketing with `principalZeroSubalgebra hF`. -/
theorem lie_mem_principalNegSubalgebra_of_mem_zero {F : Dual R L} (hF : IsFrobeniusFunctional F)
    {x y : L} (hx : x ∈ principalZeroSubalgebra hF) (hy : y ∈ principalNegSubalgebra K₀ hF) :
    ⁅x, y⁆ ∈ principalNegSubalgebra K₀ hF :=
  lie_mem_biSup_principalEigenspace K₀ hF (P := (· = 0)) (Q := (· < 0)) (S := (· < 0))
    (fun _ _ ha hb ↦ by rwa [ha, zero_add])
    (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem rfl (by rwa [map_zero]))) hy

/-- Triangular spanning: when the `K₀`-eigenspaces span `L`, `f₋ ⊔ f₀ ⊔ f₊ = ⊤`. -/
theorem sup_principalNeg_zero_pos_eq_top {F : Dual R L} (hF : IsFrobeniusFunctional F)
    (hsplit : (⨆ μ : K₀, principalEigenspace hF (algebraMap K₀ R μ)) = ⊤) :
    (principalNegSubalgebra K₀ hF).toSubmodule ⊔ (principalZeroSubalgebra hF).toSubmodule ⊔
      (principalPosSubalgebra K₀ hF).toSubmodule = ⊤ := by
  refine eq_top_iff.mpr (hsplit ▸ iSup_le fun μ ↦ ?_)
  rcases lt_trichotomy μ 0 with hlt | rfl | hgt
  · exact (principalEigenspace_le_principalNegSubalgebra K₀ hF hlt).trans
      (le_sup_left.trans le_sup_left)
  · rw [map_zero, ← principalZeroSubalgebra_def]; exact le_sup_right.trans le_sup_left
  · exact (principalEigenspace_le_principalPosSubalgebra K₀ hF hgt).trans le_sup_right

end TriangularSubalgebras

section TriangularDisjointness
variable (K₀ : Type*) [CommRing K₀]
variable {K L : Type*} [Field K] [Algebra K₀ K] [LieRing L] [LieAlgebra K L]

/-- Lattice independence of `principalEigenspace hF` over a field `K`. -/
theorem iSupIndep_principalEigenspace {F : Dual K L} (hF : IsFrobeniusFunctional F) :
    iSupIndep (principalEigenspace hF) :=
  Module.End.eigenspaces_iSupIndep (ad K L (principalElement hF))

private theorem biSup_principalEigenspace_eq {F : Dual K L} (hF : IsFrobeniusFunctional F)
    (P : K₀ → Prop) :
    (⨆ (μ : K₀) (_ : P μ), principalEigenspace hF (algebraMap K₀ K μ)) =
      ⨆ a ∈ {a : K | ∃ μ : K₀, P μ ∧ algebraMap K₀ K μ = a}, principalEigenspace hF a :=
  le_antisymm (iSup₂_le fun μ hμ ↦ le_iSup₂_of_le (algebraMap K₀ K μ) ⟨μ, hμ, rfl⟩ le_rfl)
    (iSup₂_le fun _ ⟨μ, hμ, ha⟩ ↦ ha ▸ le_iSup₂_of_le μ hμ le_rfl)

private theorem disjoint_biSup_principalEigenspace
    (hinj : Function.Injective (algebraMap K₀ K)) {F : Dual K L} (hF : IsFrobeniusFunctional F)
    {P Q : K₀ → Prop} (hPQ : ∀ a b, P a → Q b → a ≠ b) :
    Disjoint (⨆ (μ : K₀) (_ : P μ), principalEigenspace hF (algebraMap K₀ K μ))
      (⨆ (μ : K₀) (_ : Q μ), principalEigenspace hF (algebraMap K₀ K μ)) := by
  rw [biSup_principalEigenspace_eq, biSup_principalEigenspace_eq]
  refine (iSupIndep_principalEigenspace hF).disjoint_biSup_biSup ?_
  rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact hPQ a b ha hb (hinj hab.symm)

variable [LinearOrder K₀] [IsStrictOrderedRing K₀]

/-- `f₋` and `f₀` are disjoint when `algebraMap K₀ K` is injective. -/
theorem disjoint_principalNegSubalgebra_principalZeroSubalgebra
    (hinj : Function.Injective (algebraMap K₀ K)) {F : Dual K L}
    (hF : IsFrobeniusFunctional F) :
    Disjoint (principalNegSubalgebra K₀ hF).toSubmodule
      (principalZeroSubalgebra hF).toSubmodule := by
  refine (disjoint_biSup_principalEigenspace K₀ hinj hF (P := (· < 0)) (Q := (· = 0))
    fun _ _ h1 h2 ↦ h2 ▸ h1.ne).mono_right ?_
  rw [principalZeroSubalgebra_def]
  exact le_iSup₂_of_le (0 : K₀) rfl (by rw [map_zero])

/-- `f₀` and `f₊` are disjoint when `algebraMap K₀ K` is injective. -/
theorem disjoint_principalZeroSubalgebra_principalPosSubalgebra
    (hinj : Function.Injective (algebraMap K₀ K)) {F : Dual K L}
    (hF : IsFrobeniusFunctional F) :
    Disjoint (principalZeroSubalgebra hF).toSubmodule
      (principalPosSubalgebra K₀ hF).toSubmodule := by
  refine (disjoint_biSup_principalEigenspace K₀ hinj hF (P := (· = 0)) (Q := (0 < ·))
    fun _ _ h1 h2 ↦ h1 ▸ h2.ne).mono_left ?_
  rw [principalZeroSubalgebra_def]
  exact le_iSup₂_of_le (0 : K₀) rfl (by rw [map_zero])

/-- `f₋` and `f₊` are disjoint when `algebraMap K₀ K` is injective. -/
theorem disjoint_principalNegSubalgebra_principalPosSubalgebra
    (hinj : Function.Injective (algebraMap K₀ K)) {F : Dual K L}
    (hF : IsFrobeniusFunctional F) :
    Disjoint (principalNegSubalgebra K₀ hF).toSubmodule
      (principalPosSubalgebra K₀ hF).toSubmodule :=
  disjoint_biSup_principalEigenspace K₀ hinj hF fun _ _ h1 h2 ↦ (h1.trans h2).ne

/-- Full 3-way direct-sum independence: `f₋ ⊔ f₀` is disjoint from `f₊`. -/
theorem disjoint_principalNeg_sup_zero_principalPos
    (hinj : Function.Injective (algebraMap K₀ K)) {F : Dual K L} (hF : IsFrobeniusFunctional F) :
    Disjoint ((principalNegSubalgebra K₀ hF).toSubmodule ⊔ (principalZeroSubalgebra hF).toSubmodule)
      (principalPosSubalgebra K₀ hF).toSubmodule := by
  refine (disjoint_biSup_principalEigenspace K₀ hinj hF (P := (· ≤ 0)) (Q := (0 < ·))
    fun _ _ h1 h2 ↦ (lt_of_le_of_lt h1 h2).ne).mono_left (sup_le ?_ ?_)
  · exact iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ hμ.le le_rfl
  · rw [principalZeroSubalgebra_def]; exact le_iSup₂_of_le (0 : K₀) le_rfl (by rw [map_zero])

end TriangularDisjointness

/-! ### Part 2: Orthogonality, Polynomial Identity, and Canonical Eigenspace Duality -/

section OrthogonalityAndPolynomial
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Over any commutative ring `R`, `(1 - μ) • F x = 0` for `x ∈ principalEigenspace hF μ`. -/
theorem one_sub_smul_apply_eq_zero_of_mem_principalEigenspace {F : Dual R L}
    (hF : IsFrobeniusFunctional F) {μ : R} {x : L} (hx : x ∈ principalEigenspace hF μ) :
    (1 - μ) • F x = 0 := by
  rw [sub_smul, one_smul, sub_eq_zero]
  calc F x = F ⁅principalElement hF, x⁆ := (apply_lie_principalElement hF x).symm
    _ = F (μ • x) := congrArg F ((mem_principalEigenspace_iff hF).mp hx)
    _ = μ • F x := map_smul F μ x

/-- Over any commutative ring `R`, `(1 - λ - μ) • F.kirillovForm x y = 0` on `f_λ × f_μ`. -/
theorem one_sub_sub_smul_kirillovForm_eq_zero {F : Dual R L} (hF : IsFrobeniusFunctional F)
    {lam μ : R} {x y : L} (hx : x ∈ principalEigenspace hF lam)
    (hy : y ∈ principalEigenspace hF μ) : (1 - lam - μ) • F.kirillovForm x y = 0 := by
  rw [Dual.kirillovForm_apply, sub_sub]
  exact one_sub_smul_apply_eq_zero_of_mem_principalEigenspace hF
    (lie_mem_principalEigenspace hF hx hy)

/-- Iterated adjoint composition identity: `F ∘ (ad (principalElement hF)) ^ k = F`. -/
theorem comp_ad_principalElement_pow {F : Dual R L} (hF : IsFrobeniusFunctional F) (k : ℕ) :
    F.comp (ad R L (principalElement hF) ^ k) = F := by
  induction k with
  | zero => exact LinearMap.comp_id F
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, comp_ad_principalElement hF, ih]

/-- **Polynomial eigenvector identity**: `F ∘ p(ad (principalElement hF)) = p(1) • F`. -/
theorem comp_aeval_ad_principalElement {F : Dual R L} (hF : IsFrobeniusFunctional F)
    (p : Polynomial R) : F.comp (Polynomial.aeval (ad R L (principalElement hF)) p) =
      p.eval 1 • F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.comp_add, Polynomial.eval_add, add_smul, hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.comp_smul, comp_ad_principalElement_pow hF k, Polynomial.eval_monomial, one_pow,
      mul_one]

end OrthogonalityAndPolynomial

section EigenspaceDuality
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Over a field `K`, `F` vanishes on `principalEigenspace hF μ` whenever `μ ≠ 1`. -/
theorem apply_eq_zero_of_mem_principalEigenspace {F : Dual K L} (hF : IsFrobeniusFunctional F)
    {μ : K} (hμ : μ ≠ 1) {x : L} (hx : x ∈ principalEigenspace hF μ) : F x = 0 :=
  (mul_eq_zero.mp (by simpa [smul_eq_mul] using
    one_sub_smul_apply_eq_zero_of_mem_principalEigenspace hF hx)).resolve_left
      (sub_ne_zero.mpr hμ.symm)

/-- Over a field `K`, `F.kirillovForm` vanishes on `f_λ × f_μ` whenever `λ + μ ≠ 1`. -/
theorem kirillovForm_eq_zero_of_mem_principalEigenspace {F : Dual K L}
    (hF : IsFrobeniusFunctional F) {lam μ : K} (h : lam + μ ≠ 1) {x y : L}
    (hx : x ∈ principalEigenspace hF lam) (hy : y ∈ principalEigenspace hF μ) :
    F.kirillovForm x y = 0 := by
  rw [Dual.kirillovForm_apply]
  exact apply_eq_zero_of_mem_principalEigenspace hF h (lie_mem_principalEigenspace hF hx hy)

/-- On any nontrivial Frobenius Lie algebra over `K`, `0` is an eigenvalue of `ad (F̂)`. -/
theorem hasEigenvalue_zero_ad_principalElement [Nontrivial L] {F : Dual K L}
    (hF : IsFrobeniusFunctional F) : Module.End.HasEigenvalue (ad K L (principalElement hF)) 0 :=
  Module.End.hasEigenvalue_iff.mpr fun hbot ↦ principalElement_ne_zero hF <|
    (Submodule.mem_bot K).mp <| hbot ▸ principalElement_mem_principalEigenspace_zero hF

private noncomputable def principalEigenspacePairing {F : Dual K L}
    (hF : IsFrobeniusFunctional F) (μ : K) :
    principalEigenspace hF μ →ₗ[K] Dual K (principalEigenspace hF (1 - μ)) where
  toFun x := (F.kirillovForm x.val).comp (principalEigenspace hF (1 - μ)).subtype
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp

private theorem injective_principalEigenspacePairing {F : Dual K L}
    (hF : IsFrobeniusFunctional F) (hsplit : (⨆ ν : K, principalEigenspace hF ν) = ⊤) (μ : K) :
    Function.Injective (principalEigenspacePairing hF μ) := by
  rw [injective_iff_map_eq_zero]; intro x hx; apply Subtype.ext
  have hker : x.val ∈ LinearMap.ker F.kirillovForm := by
    rw [LinearMap.mem_ker]; ext y
    refine (iSup_le fun ν z hz ↦ ?_ : _ ≤ LinearMap.ker (F.kirillovForm x.val))
      (hsplit ▸ Submodule.mem_top : y ∈ _)
    by_cases hν : μ + ν = 1
    · rcases eq_sub_of_add_eq' hν with rfl
      simpa [principalEigenspacePairing] using LinearMap.congr_fun hx ⟨z, hz⟩
    · exact kirillovForm_eq_zero_of_mem_principalEigenspace hF hν x.property hz
  rw [hF.ker_eq_bot] at hker; exact (Submodule.mem_bot K).mp hker

variable [FiniteDimensional K L]

/-- **Dimension symmetry**: `finrank K (f_μ) = finrank K (f_{1 - μ})` when eigenspaces span `L`. -/
theorem finrank_principalEigenspace_eq_sub {F : Dual K L} (hF : IsFrobeniusFunctional F)
    (hsplit : (⨆ ν : K, principalEigenspace hF ν) = ⊤) (μ : K) :
    finrank K (principalEigenspace hF μ) = finrank K (principalEigenspace hF (1 - μ)) := by
  have hle (a : K) : finrank K (principalEigenspace hF a) ≤
      finrank K (principalEigenspace hF (1 - a)) := by
    rw [← Subspace.dual_finrank_eq (K := K) (V := principalEigenspace hF (1 - a))]
    exact LinearMap.finrank_le_finrank_of_injective
      (injective_principalEigenspacePairing hF hsplit a)
  refine le_antisymm (hle μ) ?_; have h2 := hle (1 - μ); rwa [sub_sub_cancel] at h2

/-- **Canonical eigenspace duality**: `f_μ ≃ₗ[K] Dual K (f_{1 - μ})` via `x ↦ (y ↦ B_F(x, y))`. -/
noncomputable def principalEigenspaceDualEquiv {F : Dual K L} (hF : IsFrobeniusFunctional F)
    (hsplit : (⨆ ν : K, principalEigenspace hF ν) = ⊤) (μ : K) :
    principalEigenspace hF μ ≃ₗ[K] Dual K (principalEigenspace hF (1 - μ)) :=
  LinearEquiv.ofBijective (principalEigenspacePairing hF μ)
    ⟨injective_principalEigenspacePairing hF hsplit μ,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <|
        (finrank_principalEigenspace_eq_sub hF hsplit μ).trans
          (Subspace.dual_finrank_eq (K := K) (V := principalEigenspace hF (1 - μ))).symm).mp
        (injective_principalEigenspacePairing hF hsplit μ)⟩

/-- Evaluation formula for `principalEigenspaceDualEquiv`. -/
@[simp, grind =] theorem principalEigenspaceDualEquiv_apply {F : Dual K L}
    (hF : IsFrobeniusFunctional F) (hsplit : (⨆ ν : K, principalEigenspace hF ν) = ⊤) (μ : K)
    (x : principalEigenspace hF μ) (y : principalEigenspace hF (1 - μ)) :
    principalEigenspaceDualEquiv hF hsplit μ x y = F.kirillovForm x.val y.val := (rfl)

private noncomputable def principalZeroPairing {F : Dual K L} (hF : IsFrobeniusFunctional F) :
    principalZeroSubalgebra hF →ₗ[K] Dual K (principalEigenspace hF 1) where
  toFun x := (F.kirillovForm x.val).comp (principalEigenspace hF 1).subtype
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp

/-- Canonical duality `f₀ ≃ₗ[K] Dual K (f₁)` between the zero and one principal eigenspaces. -/
noncomputable def principalZeroSubalgebraDualEquiv {F : Dual K L} (hF : IsFrobeniusFunctional F)
    (hsplit : (⨆ ν : K, principalEigenspace hF ν) = ⊤) :
    principalZeroSubalgebra hF ≃ₗ[K] Dual K (principalEigenspace hF 1) :=
  LinearEquiv.ofBijective (principalZeroPairing hF) <| by
    have hinj : Function.Injective (principalZeroPairing hF) := by
      rw [injective_iff_map_eq_zero]; intro x hx; apply Subtype.ext
      exact congrArg Subtype.val
        ((injective_principalEigenspacePairing hF hsplit 0).eq_iff' (map_zero _) |>.mp <|
          LinearMap.ext fun y ↦ by
            have hy : y.val ∈ principalEigenspace hF 1 := by simpa [sub_zero] using y.property
            exact LinearMap.congr_fun hx ⟨y.val, hy⟩)
    have hfr : finrank K (principalZeroSubalgebra hF) =
        finrank K (Dual K (principalEigenspace hF 1)) := by
      have hsym := finrank_principalEigenspace_eq_sub hF hsplit 0
      rw [sub_zero] at hsym
      rw [Subspace.dual_finrank_eq (K := K) (V := principalEigenspace hF 1), ← hsym]; rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- Evaluation formula for `principalZeroSubalgebraDualEquiv`. -/
@[simp, grind =] theorem principalZeroSubalgebraDualEquiv_apply {F : Dual K L}
    (hF : IsFrobeniusFunctional F) (hsplit : (⨆ ν : K, principalEigenspace hF ν) = ⊤)
    (x : principalZeroSubalgebra hF) (y : principalEigenspace hF 1) :
    principalZeroSubalgebraDualEquiv hF hsplit x y = F.kirillovForm x.val y.val := (rfl)

/-- On any nontrivial finite-dimensional Frobenius Lie algebra whose principal eigenspaces span,
`1` is an eigenvalue of `ad K L (principalElement hF)`. -/
theorem hasEigenvalue_one_ad_principalElement [Nontrivial L] {F : Dual K L}
    (hF : IsFrobeniusFunctional F) (hsplit : (⨆ ν : K, principalEigenspace hF ν) = ⊤) :
    Module.End.HasEigenvalue (ad K L (principalElement hF)) 1 := by
  rw [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := K)]
  have hsym := finrank_principalEigenspace_eq_sub hF hsplit 0; rw [sub_zero] at hsym
  rw [← principalEigenspace_def hF 1, ← hsym, Module.finrank_pos_iff (R := K),
    Submodule.nontrivial_iff_ne_bot]
  exact Module.End.hasEigenvalue_iff.mp (hasEigenvalue_zero_ad_principalElement hF)

/-- Over `[IsAlgClosed K]`, semisimplicity of `ad (F̂)` implies the eigenspaces span `L`. -/
theorem iSup_principalEigenspace_eq_top_of_isSemisimple [IsAlgClosed K] {F : Dual K L}
    (hF : IsFrobeniusFunctional F) (hss : (ad K L (principalElement hF)).IsSemisimple) :
    (⨆ μ : K, principalEigenspace hF μ) = ⊤ := hss.iSup_eigenspace_eq_top

/-- Over `[IsAlgClosed K]`, semisimplicity of `ad (F̂)` yields `finrank f_μ = finrank f_{1 - μ}`. -/
theorem finrank_principalEigenspace_eq_sub_of_isSemisimple [IsAlgClosed K] {F : Dual K L}
    (hF : IsFrobeniusFunctional F) (hss : (ad K L (principalElement hF)).IsSemisimple) (μ : K) :
    finrank K (principalEigenspace hF μ) = finrank K (principalEigenspace hF (1 - μ)) :=
  finrank_principalEigenspace_eq_sub hF (iSup_principalEigenspace_eq_top_of_isSemisimple hF hss) μ

/-- Over `[IsAlgClosed K]`, semisimplicity on nontrivial `L` implies `1` is an eigenvalue. -/
theorem hasEigenvalue_one_ad_principalElement_of_isSemisimple [IsAlgClosed K] [Nontrivial L]
    {F : Dual K L} (hF : IsFrobeniusFunctional F)
    (hss : (ad K L (principalElement hF)).IsSemisimple) :
    Module.End.HasEigenvalue (ad K L (principalElement hF)) 1 :=
  hasEigenvalue_one_ad_principalElement hF (iSup_principalEigenspace_eq_top_of_isSemisimple hF hss)

end EigenspaceDuality

/-! ### Part 3: Semisimplicity of the Principal Element -/

section SemisimplicityCore
variable {R L g : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing g] [LieAlgebra R g]

private theorem lieHom_ad_pow {g₁ g₂ : Type*} [LieRing g₁] [LieAlgebra R g₁] [LieRing g₂]
    [LieAlgebra R g₂] (φ : g₁ →ₗ⁅R⁆ g₂) (x : g₁) (k : ℕ) (y : g₁) :
    φ ((ad R g₁ x ^ k) y) = (ad R g₂ (φ x) ^ k) (φ y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact (φ.map_lie x _).trans (by rw [ih]; rfl)

private theorem lieHom_aeval_ad {g₁ g₂ : Type*} [LieRing g₁] [LieAlgebra R g₁] [LieRing g₂]
    [LieAlgebra R g₂] (φ : g₁ →ₗ⁅R⁆ g₂) (x : g₁) (p : Polynomial R) (y : g₁) :
    φ (Polynomial.aeval (ad R g₁ x) p y) = Polynomial.aeval (ad R g₂ (φ x)) p (φ y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, LinearMap.smul_apply, map_smul, lieHom_ad_pow]

variable [IsDomain R]

/-- If `aeval (ad (F̂)) p` is nilpotent on a nontrivial Frobenius Lie algebra over an integral
domain `R`, then `p.eval 1 = 0`. -/
theorem eval_one_eq_zero_of_isNilpotent_aeval_ad_principalElement [Nontrivial L] {F : Dual R L}
    (hF : IsFrobeniusFunctional F) {p : Polynomial R}
    (hp : IsNilpotent (Polynomial.aeval (ad R L (principalElement hF)) p)) : p.eval 1 = 0 := by
  obtain ⟨m, hm⟩ := hp
  have hcomp : F.comp (Polynomial.aeval (ad R L (principalElement hF)) (p ^ m)) = 0 := by
    rw [map_pow, hm, LinearMap.comp_zero]
  rw [comp_aeval_ad_principalElement hF (p ^ m), Polynomial.eval_pow] at hcomp
  obtain ⟨x, hx⟩ : ∃ x : L, F x ≠ 0 := by
    by_contra h; push Not at h; exact hF.ne_zero (LinearMap.ext h)
  have h0 : p.eval 1 ^ m * F x = 0 := by
    simpa only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using
      LinearMap.congr_fun hcomp x
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_right hx)

/-- If `p_s + p_n = X` and `aeval (ad (F̂)) p_n` is nilpotent on a nontrivial Frobenius Lie algebra
over an integral domain `R`, then `p_s.eval 1 = 1`. -/
theorem eval_one_eq_one_of_add_eq_X_of_isNilpotent_aeval_ad_principalElement [Nontrivial L]
    {F : Dual R L} (hF : IsFrobeniusFunctional F) {p_s p_n : Polynomial R}
    (hsum : p_s + p_n = Polynomial.X)
    (hn : IsNilpotent (Polynomial.aeval (ad R L (principalElement hF)) p_n)) : p_s.eval 1 = 1 := by
  have h1 : p_s.eval 1 + p_n.eval 1 = 1 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_X] using
      congrArg (Polynomial.eval (1 : R)) hsum
  rwa [eval_one_eq_zero_of_isNilpotent_aeval_ad_principalElement hF hn, add_zero] at h1

/-- **Core Jordan–Chevalley vanishing lemma**: for a saturated Frobenius subalgebra `f ≤ g` over
an integral domain `R`, any ad-nilpotent `n : g` with `ad g n ∈ R[ad g (F̂)]` vanishes (`n = 0`). -/
theorem nilpotent_part_eq_zero_of_isSaturated {f : LieSubalgebra R g} (hf : f.IsSaturated)
    {F : Dual R f} (hF : IsFrobeniusFunctional F) {n : g}
    (hn_adj : ad R g n ∈ Algebra.adjoin R {ad R g (principalElement hF).val})
    (hn_nil : IsNilpotent (ad R g n)) : n = 0 := by
  have hinv_gen : ∀ T ∈ ({ad R g (principalElement hF).val} : Set (Module.End R g)),
      f.toSubmodule ∈ T.invtSubmodule := by
    rintro _ rfl
    exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr
      fun y hy ↦ f.lie_mem (principalElement hF).property hy
  have hn_mem : n ∈ f := by
    rw [← (LieSubalgebra.isSaturated_def f).mp hf, f.mem_normalizer_iff]
    exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      (TauCeti.mem_invtSubmodule_of_mem_adjoin hinv_gen hn_adj)
  let n' : f := ⟨n, hn_mem⟩
  rcases subsingleton_or_nontrivial f with _ | _
  · exact congrArg Subtype.val (Subsingleton.elim n' 0)
  · obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval R (ad R g (principalElement hF).val) hn_adj
    have had_eq : ad R f n' = Polynomial.aeval (ad R f (principalElement hF)) p := by
      ext y; refine ((lieHom_aeval_ad f.incl (principalElement hF) p y).trans ?_).symm
      change Polynomial.aeval (ad R g (principalElement hF).val) p y.val = _; rw [hp]; rfl
    have hn'_nil : IsNilpotent (Polynomial.aeval (ad R f (principalElement hF)) p) := by
      rw [← had_eq]; obtain ⟨m, hm⟩ := hn_nil
      refine ⟨m, ?_⟩; ext y
      exact (lieHom_ad_pow f.incl n' m y).trans
        (by change (ad R g n ^ m) y.val = _; rw [hm]; rfl)
    have hp1 : p.eval 1 = 0 :=
      eval_one_eq_zero_of_isNilpotent_aeval_ad_principalElement hF hn'_nil
    have hker : n' ∈ LinearMap.ker F.kirillovForm := by
      rw [LinearMap.mem_ker]; ext y; rw [Dual.kirillovForm_apply, LinearMap.zero_apply]
      have hc := LinearMap.congr_fun (comp_aeval_ad_principalElement hF p) y
      rwa [LinearMap.comp_apply, ← had_eq, hp1, zero_smul, LinearMap.zero_apply] at hc
    rw [hF.ker_eq_bot] at hker; exact congrArg Subtype.val ((Submodule.mem_bot R).mp hker)

/-- Under the hypotheses of `nilpotent_part_eq_zero_of_isSaturated`, if `(principalElement hF).1
= s + n`, then `(principalElement hF).1 = s`. -/
theorem principalElement_eq_semisimple_part_of_isSaturated {f : LieSubalgebra R g}
    (hf : f.IsSaturated) {F : Dual R f} (hF : IsFrobeniusFunctional F) {s n : g}
    (hadd : (principalElement hF).val = s + n)
    (hn_adj : ad R g n ∈ Algebra.adjoin R {ad R g (principalElement hF).val})
    (hn_nil : IsNilpotent (ad R g n)) : (principalElement hF).val = s := by
  rw [hadd, nilpotent_part_eq_zero_of_isSaturated hf hF hn_adj hn_nil, add_zero]

end SemisimplicityCore

section SemisimplicityInstances
attribute [local instance 100] LieRing.ofAssociativeRing

section EndAndSL
variable {K V n : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype n] [DecidableEq n]

/-- **Semisimplicity in `End K V`**: the principal element of any saturated Frobenius subalgebra
`f ≤ End K V` over a perfect field `K` is a semisimple endomorphism of `V`. -/
theorem isSemisimple_coe_principalElement_of_isSaturated_end
    {f : LieSubalgebra K (Module.End K V)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) : (principalElement hF).val.IsSemisimple := by
  obtain ⟨n₀, hn₀, s₀, hs₀, hn_nil, hs_ss, hEq⟩ :=
    (principalElement hF).val.exists_isNilpotent_isSemisimple
  have hc : Commute n₀ s₀ := Algebra.commute_of_mem_adjoin_singleton_of_commute hs₀
    (Algebra.commute_of_mem_adjoin_self hn₀).symm
  have hn_adj : ad K (Module.End K V) n₀ ∈
      Algebra.adjoin K {ad K (Module.End K V) (principalElement hF).val} := by
    rw [hEq]; exact LieAlgebra.ad_mem_adjoin_of_isNilpotent hc hn_nil hs_ss
  have hpe := principalElement_eq_semisimple_part_of_isSaturated hf hF
    (hEq.trans (add_comm n₀ s₀)) hn_adj (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hn_nil)
  rwa [hpe]

/-- The principal element of a saturated Frobenius `f ≤ End K V` is ad-semisimple on `End K V`. -/
theorem isSemisimple_ad_end_principalElement_of_isSaturated_end
    {f : LieSubalgebra K (Module.End K V)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) :
    (ad K (Module.End K V) (principalElement hF).val).IsSemisimple :=
  LieAlgebra.ad_isSemisimple_of_isSemisimple
    (isSemisimple_coe_principalElement_of_isSaturated_end hf hF)

/-- The principal element of a saturated Frobenius `f ≤ End K V` is ad-semisimple on `f`. -/
theorem isSemisimple_ad_principalElement_of_isSaturated_end
    {f : LieSubalgebra K (Module.End K V)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) : (ad K f (principalElement hF)).IsSemisimple :=
  f.isSemisimple_ad_of_isSemisimple_ad
    (isSemisimple_ad_end_principalElement_of_isSaturated_end hf hF)

/-- **Semisimplicity in `sl n K`**: the principal element of any saturated Frobenius subalgebra
`f ≤ sl n K` over a perfect field `K` is semisimple as an endomorphism `Matrix.toLin'`. -/
theorem isSemisimple_toLin_principalElement_of_isSaturated_sl
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) :
    Module.End.IsSemisimple (Matrix.toLin' (principalElement hF).val.val) := by
  let X : SpecialLinear.sl n K := (principalElement hF).val
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  obtain ⟨Tn, hTn, Ts, hTs, hTn_nil, hTs_ss, hEq⟩ := (e X.val).exists_isNilpotent_isSemisimple
  have hc : Commute Tn Ts := Algebra.commute_of_mem_adjoin_singleton_of_commute hTs
    (Algebra.commute_of_mem_adjoin_self hTn).symm
  let Nmat : Matrix n n K := e.symm Tn; let Smat : Matrix n n K := e.symm Ts
  have hN_nil : IsNilpotent Nmat := hTn_nil.map e.symm
  have hN_sl : Nmat ∈ SpecialLinear.sl n K :=
    SpecialLinear.mem_sl_iff.mpr (Matrix.isNilpotent_trace_of_isNilpotent hN_nil).eq_zero
  have hX_eq : X.val = Nmat + Smat := by
    apply e.injective; rw [map_add, e.apply_symm_apply, e.apply_symm_apply]; exact hEq
  have hS_sl : Smat ∈ SpecialLinear.sl n K := by
    rw [SpecialLinear.mem_sl_iff]
    have ht : X.val.trace = Nmat.trace + Smat.trace := by rw [hX_eq, Matrix.trace_add]
    rw [SpecialLinear.mem_sl_iff.mp X.property, SpecialLinear.mem_sl_iff.mp hN_sl, zero_add] at ht
    exact ht.symm
  let Nsl : SpecialLinear.sl n K := ⟨Nmat, hN_sl⟩; let Ssl : SpecialLinear.sl n K := ⟨Smat, hS_sl⟩
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval K _
    (hEq ▸ LieAlgebra.ad_mem_adjoin_of_isNilpotent hc hTn_nil hTs_ss)
  let φ : SpecialLinear.sl n K →ₗ⁅K⁆ Module.End K (n → K) :=
    { toFun := fun Y ↦ e Y.val
      map_add' := fun _ _ ↦ map_add e _ _
      map_smul' := fun _ _ ↦ map_smul e _ _
      map_lie' := fun {A B} ↦ by
        change e (A.val * B.val - B.val * A.val) = e A.val * e B.val - e B.val * e A.val
        rw [map_sub, map_mul, map_mul] }
  have had_Nsl : ad K (SpecialLinear.sl n K) Nsl =
      Polynomial.aeval (ad K (SpecialLinear.sl n K) X) p := by
    apply LinearMap.ext; intro Y; apply Subtype.ext; apply e.injective
    change φ (ad K _ Nsl Y) = φ (Polynomial.aeval (ad K _ X) p Y)
    rw [lieHom_aeval_ad φ X p Y]
    change e (Nmat * Y.val - Y.val * Nmat) = Polynomial.aeval (ad K _ (e X.val)) p (e Y.val)
    rw [hp, map_sub, map_mul, map_mul, e.apply_symm_apply]; rfl
  have hNsl_nil : IsNilpotent (ad K (SpecialLinear.sl n K) Nsl) := by
    obtain ⟨m, hm⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hN_nil
    refine ⟨m, LinearMap.ext fun Y ↦ Subtype.ext ?_⟩
    exact (lieHom_ad_pow (SpecialLinear.sl n K).incl Nsl m Y).trans
      (by change (ad K (Matrix n n K) Nmat ^ m) Y.val = _; rw [hm]; rfl)
  have hpe := principalElement_eq_semisimple_part_of_isSaturated hf hF
    (Subtype.ext (hX_eq.trans (add_comm Nmat Smat)) : (principalElement hF).val = Ssl + Nsl)
    (had_Nsl ▸ Polynomial.aeval_mem_adjoin_singleton K _) hNsl_nil
  change (e (principalElement hF).val.val).IsSemisimple
  rw [congrArg Subtype.val hpe, e.apply_symm_apply]; exact hTs_ss

/-- The principal element of a saturated Frobenius `f ≤ sl n K` is ad-semisimple on `sl n K`. -/
theorem isSemisimple_ad_sl_principalElement_of_isSaturated_sl
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) :
    (ad K (SpecialLinear.sl n K) (principalElement hF).val).IsSemisimple := by
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  have hss_end : (ad K (Module.End K (n → K)) (e (principalElement hF).val.val)).IsSemisimple :=
    LieAlgebra.ad_isSemisimple_of_isSemisimple
      (isSemisimple_toLin_principalElement_of_isSaturated_sl hf hF)
  have hss_mat : (ad K (Matrix n n K) (principalElement hF).val.val).IsSemisimple :=
    (LinearEquiv.isSemisimple_iff _ _ e.toLinearEquiv (LinearMap.ext fun Y ↦ by
      change e ((principalElement hF).val.val * Y - Y * (principalElement hF).val.val) =
        e (principalElement hF).val.val * e Y - e Y * e (principalElement hF).val.val
      rw [map_sub, map_mul, map_mul])).mpr hss_end
  exact (SpecialLinear.sl n K).isSemisimple_ad_of_isSemisimple_ad hss_mat

/-- The principal element of a saturated Frobenius `f ≤ sl n K` is ad-semisimple on `f`. -/
theorem isSemisimple_ad_principalElement_of_isSaturated_sl
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) : (ad K f (principalElement hF)).IsSemisimple :=
  f.isSemisimple_ad_of_isSemisimple_ad (isSemisimple_ad_sl_principalElement_of_isSaturated_sl hf hF)

end EndAndSL

section KillingSemisimple
variable {K g : Type*} [Field K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g]

/-- **Semisimplicity in Killing Lie algebras**: for saturated Frobenius `f ≤ g` with `IsKilling K g`
over `[IsAlgClosed K]`, `ad g (principalElement hF)` is semisimple. -/
theorem isSemisimple_ad_ambient_principalElement_of_isKilling [IsKilling K g]
    {f : LieSubalgebra K g} (hf : f.IsSaturated) {F : Dual K f} (hF : IsFrobeniusFunctional F) :
    (ad K g (principalElement hF).val).IsSemisimple := by
  obtain ⟨hn_adj, _, hn_nil, hs_ss, _, hEq⟩ :=
    TauCeti.LieAlgebra.jordanDecomposition_spec K (principalElement hF).val
  have hpe := principalElement_eq_semisimple_part_of_isSaturated hf hF
    (hEq.trans (add_comm _ _)) hn_adj hn_nil
  rwa [hpe]

/-- For saturated Frobenius `f ≤ g` with `IsKilling K g` over `[IsAlgClosed K]`, `ad f (F̂)` is
semisimple. -/
theorem isSemisimple_ad_principalElement_of_isKilling [IsKilling K g]
    {f : LieSubalgebra K g} (hf : f.IsSaturated) {F : Dual K f} (hF : IsFrobeniusFunctional F) :
    (ad K f (principalElement hF)).IsSemisimple :=
  f.isSemisimple_ad_of_isSemisimple_ad (isSemisimple_ad_ambient_principalElement_of_isKilling hf hF)

/-- In char 0, for saturated Frobenius `f ≤ g` with `HasTrivialRadical K g`, `ad g (F̂)` is
semisimple. -/
theorem isSemisimple_ad_ambient_principalElement_of_hasTrivialRadical [CharZero K]
    [HasTrivialRadical K g] {f : LieSubalgebra K g} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) : (ad K g (principalElement hF).val).IsSemisimple :=
  isSemisimple_ad_ambient_principalElement_of_isKilling hf hF

/-- In char 0, for saturated Frobenius `f ≤ g` with `HasTrivialRadical K g`, `ad f (F̂)` is
semisimple. -/
theorem isSemisimple_ad_principalElement_of_hasTrivialRadical [CharZero K]
    [HasTrivialRadical K g] {f : LieSubalgebra K g} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) : (ad K f (principalElement hF)).IsSemisimple :=
  isSemisimple_ad_principalElement_of_isKilling hf hF

/-- In char 0, for saturated Frobenius `f ≤ g` with `IsSimple K g`, `ad g (F̂)` is semisimple. -/
theorem isSemisimple_ad_ambient_principalElement_of_isSimple [CharZero K] [IsSimple K g]
    {f : LieSubalgebra K g} (hf : f.IsSaturated) {F : Dual K f} (hF : IsFrobeniusFunctional F) :
    (ad K g (principalElement hF).val).IsSemisimple :=
  isSemisimple_ad_ambient_principalElement_of_isKilling hf hF

/-- In char 0, for saturated Frobenius `f ≤ g` with `IsSimple K g`, `ad f (F̂)` is semisimple. -/
theorem isSemisimple_ad_principalElement_of_isSimple [CharZero K] [IsSimple K g]
    {f : LieSubalgebra K g} (hf : f.IsSaturated) {F : Dual K f} (hF : IsFrobeniusFunctional F) :
    (ad K f (principalElement hF)).IsSemisimple :=
  isSemisimple_ad_principalElement_of_isKilling hf hF

end KillingSemisimple
end SemisimplicityInstances

/-! ### Part 4: General Rationality of Principal Eigenvalues -/

section Rationality
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K n : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Fintype n] [DecidableEq n]

private def conjSL (g : (Matrix n n K)ˣ) : SpecialLinear.sl n K ≃ₗ⁅K⁆ SpecialLinear.sl n K where
  toFun X := ⟨g.val * X.val * g.inv, by
    rw [SpecialLinear.mem_sl_iff, Matrix.trace_mul_cycle, g.inv_val, Matrix.one_mul]
    exact SpecialLinear.mem_sl_iff.mp X.property⟩
  invFun X := ⟨g.inv * X.val * g.val, by
    rw [SpecialLinear.mem_sl_iff, Matrix.trace_mul_cycle, g.val_inv, Matrix.one_mul]
    exact SpecialLinear.mem_sl_iff.mp X.property⟩
  map_add' _ _ := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' _ _ := Subtype.ext (by simp)
  map_lie' {X Y} := Subtype.ext <| by
    change g.val * (X.val * Y.val - Y.val * X.val) * g.inv =
      (g.val * X.val * g.inv) * (g.val * Y.val * g.inv) -
      (g.val * Y.val * g.inv) * (g.val * X.val * g.inv)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    congr 1 <;> rw [← Matrix.mul_assoc g.inv g.val, g.inv_val, Matrix.one_mul]
  left_inv X := Subtype.ext <| by
    simp only [← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]
    rw [Matrix.mul_assoc, g.inv_val, Matrix.mul_one]
  right_inv X := Subtype.ext <| by
    simp only [← Matrix.mul_assoc, g.val_inv, Matrix.one_mul]
    rw [Matrix.mul_assoc, g.val_inv, Matrix.mul_one]

omit [IsAlgClosed K] [CharZero K] in
private theorem exists_conj_diagonal_of_eigenbasis {A : Matrix n n K} (b : Basis n K (n → K))
    (lam : n → K) (hb : ∀ i : n, Matrix.toLin' A (b i) = lam i • b i) :
    ∃ g : (Matrix n n K)ˣ, g.val * A * g.inv = Matrix.diagonal lam := by
  let P := (Pi.basisFun K n).toMatrix b; let Q := b.toMatrix (Pi.basisFun K n)
  have hQP : Q * P = 1 := Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun K n)
  refine ⟨⟨Q, P, hQP, Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K n) b⟩, ?_⟩
  have hAP : A * P = P * Matrix.diagonal lam := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hP (k : n) : P k j = b j k := by simp [P, Basis.toMatrix_apply]
    simp_rw [hP]
    have hbj : A.mulVecLin (b j) = lam j • b j := hb j
    simpa [Matrix.mulVec, dotProduct, mul_comm, Matrix.mulVecLin_apply, smul_eq_mul] using
      congrFun hbj i
  rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

omit [CharZero K] in
private theorem exists_conj_diagonal_of_isSemisimple {A : Matrix n n K}
    (hss : Module.End.IsSemisimple (Matrix.toLin' A)) :
    ∃ (g : (Matrix n n K)ˣ) (lam : n → K), g.val * A * g.inv = Matrix.diagonal lam := by
  classical
  let T : Module.End K (n → K) := Matrix.toLin' A
  let decomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.eigenspaces_iSupIndep T) hss.iSup_eigenspace_eq_top
  let v := decomp.collectedBasis fun μ ↦ Module.finBasis K (T.eigenspace μ)
  have : Fintype ((ν : K) × Fin (finrank K (T.eigenspace ν))) :=
    FiniteDimensional.fintypeBasisIndex v
  let e : n ≃ (ν : K) × Fin (finrank K (T.eigenspace ν)) := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun K n), Module.finrank_eq_card_basis v]
  obtain ⟨g, hg⟩ := exists_conj_diagonal_of_eigenbasis (v.reindex e.symm) (fun i ↦ (e i).1)
    fun i ↦ by
      rw [Basis.reindex_apply, Equiv.symm_symm]
      exact Module.End.mem_eigenspace_iff.mp (decomp.collectedBasis_mem _ (e i))
  exact ⟨g, fun i ↦ (e i).1, hg⟩

private theorem diag_mem_range_ratCast_of_principalElement_eq_diagonal
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) {lam : n → K}
    (hdiag : (principalElement hF).val.val = Matrix.diagonal lam) :
    ∀ i : n, lam i ∈ Set.range (Rat.cast : ℚ → K) := by
  have htrace : ∑ i : n, lam i = 0 := by
    have htr := SpecialLinear.mem_sl_iff.mp (principalElement hF).val.property
    rwa [hdiag, Matrix.trace_diagonal] at htr
  have hsplit : (⨆ μ : K, principalEigenspace hF μ) = ⊤ :=
    iSup_principalEigenspace_eq_top_of_isSemisimple hF
      (isSemisimple_ad_principalElement_of_isSaturated_sl hf hF)
  have hpsi_zero (ψ : Dual ℚ K) (hψ1 : ψ 1 = 0) : ∀ i : n, ψ (lam i) = 0 := by
    let hmat : Matrix n n K := Matrix.diagonal fun i ↦ ((ψ (lam i) : ℚ) : K)
    let hψ : SpecialLinear.sl n K := ⟨hmat, by
      rw [SpecialLinear.mem_sl_iff, Matrix.trace_diagonal, ← Rat.cast_sum, ← map_sum, htrace,
        map_zero, Rat.cast_zero]⟩
    have hact {μ : K} {x : f} (hx : x ∈ principalEigenspace hF μ) :
        ⁅hψ, x.val⁆ = ((ψ μ : ℚ) : K) • x.val := by
      have hx' : ⁅(principalElement hF).val, x.val⁆ = μ • x.val :=
        congrArg Subtype.val ((mem_principalEigenspace_iff hF).mp hx)
      apply Subtype.ext; ext i j
      have hbr_pe := SpecialLinear.lie_apply_of_mem_diagonalCartan
        (SpecialLinear.mem_diagonalCartan_iff.mpr (hdiag ▸ Matrix.isDiag_diagonal lam)) x.val i j
      rw [hdiag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hbr_pe
      have hij : (lam i - lam j) * x.val.val i j = μ * x.val.val i j := by rw [← hbr_pe, hx']; rfl
      have hbr_h := SpecialLinear.lie_apply_of_mem_diagonalCartan
        (SpecialLinear.mem_diagonalCartan_iff.mpr (show hψ.val.IsDiag from
          Matrix.isDiag_diagonal _)) x.val i j
      change ⁅hψ, x.val⁆.val i j = ((ψ μ : ℚ) : K) * x.val.val i j
      rw [hbr_h]; simp only [hψ, hmat, Matrix.diagonal_apply_eq]
      by_cases hxij : x.val.val i j = 0
      · simp [hxij]
      · rw [← Rat.cast_sub, ← map_sub, mul_right_cancel₀ hxij hij]
    have hmem_f : hψ ∈ f := by
      rw [← (LieSubalgebra.isSaturated_def f).mp hf, f.mem_normalizer_iff]
      intro y hy
      have hle : (⨆ μ : K, principalEigenspace hF μ) ≤
          f.toSubmodule.comap ((ad K (SpecialLinear.sl n K) hψ).comp f.toSubmodule.subtype) :=
        iSup_le fun μ w hμ ↦ by
          change ⁅hψ, w.val⁆ ∈ f; rw [hact hμ]; exact f.smul_mem _ w.property
      exact hle (hsplit ▸ Submodule.mem_top : (⟨y, hy⟩ : f) ∈ _)
    let hψ' : f := ⟨hψ, hmem_f⟩
    have hker : hψ' ∈ LinearMap.ker F.kirillovForm := by
      rw [LinearMap.mem_ker]; ext x
      have hle : (⨆ μ : K, principalEigenspace hF μ) ≤ LinearMap.ker (F.kirillovForm hψ') :=
        iSup_le fun μ z hμ ↦ by
          rw [LinearMap.mem_ker, Dual.kirillovForm_apply, show ⁅hψ', z⁆ = ((ψ μ : ℚ) : K) • z from
            Subtype.ext (hact hμ), map_smul, smul_eq_mul]
          by_cases h1 : μ = 1
          · subst h1; simp [hψ1]
          · rw [apply_eq_zero_of_mem_principalEigenspace hF h1 hμ, mul_zero]
      exact hle (hsplit ▸ Submodule.mem_top)
    rw [hF.ker_eq_bot] at hker
    have hh0 : hψ = 0 := congrArg Subtype.val ((Submodule.mem_bot K).mp hker)
    intro i
    have hi : ((ψ (lam i) : ℚ) : K) = 0 := by
      simpa [hψ, hmat] using congrArg (fun X : SpecialLinear.sl n K ↦ X.val i i) hh0
    exact Rat.cast_injective (α := K) (hi.trans Rat.cast_zero.symm)
  intro i; by_contra hnot
  let S : Submodule ℚ K := Submodule.span ℚ {(1 : K)}
  have hq_ne : S.mkQ (lam i) ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero S).mp h0)
    exact hnot ⟨q, by simpa [Rat.smul_def] using hq⟩
  let b := Basis.ofVectorSpace ℚ (K ⧸ S)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp fun h0 ↦ hq_ne (b.repr.injective (h0.trans (map_zero _).symm))
  exact hj (hpsi_zero ((FunLike.evalLinearMap ℚ _ j).comp (b.repr.toLinearMap.comp S.mkQ)) (by
    change b.repr (S.mkQ 1) j = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl),
      map_zero, zero_apply]) i)

private theorem exists_conj_diagonal_principalElement
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) :
    ∃ (g : (Matrix n n K)ˣ) (lam : n → K),
      g.val * (principalElement hF).val.val * g.inv = Matrix.diagonal lam ∧
      ∀ i : n, lam i ∈ Set.range (Rat.cast : ℚ → K) := by
  obtain ⟨g, lam, hdiag⟩ := exists_conj_diagonal_of_isSemisimple
    (isSemisimple_toLin_principalElement_of_isSaturated_sl hf hF)
  let e := conjSL g; let f' : LieSubalgebra K (SpecialLinear.sl n K) := f.map (e : _ →ₗ⁅K⁆ _)
  let ef : f ≃ₗ⁅K⁆ f' :=
    { toFun := fun x ↦ ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        rcases y.property with ⟨x, hx, hxy⟩; rw [← hxy]; simpa using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext (e.map_lie _ _) }
  exact ⟨g, lam, hdiag, diag_mem_range_ratCast_of_principalElement_eq_diagonal
    ((LieSubalgebra.isSaturated_map_lieEquiv_iff e f).mpr hf) (hF.comp_lieEquiv_symm ef)
    (by rw [← principalElement_comp_lieEquiv ef hF]; exact hdiag)⟩

/-- **General rationality (matrix eigenvalues)**: for any saturated Frobenius subalgebra
`f ≤ sl n K` over `[IsAlgClosed K] [CharZero K]`, every eigenvalue of `Matrix.toLin' (F̂)` is in
`ℚ`. -/
theorem hasEigenvalue_toLin_principalElement_mem_range_ratCast
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) {μ : K}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (principalElement hF).val.val) μ) :
    μ ∈ Set.range (Rat.cast : ℚ → K) := by
  obtain ⟨g, lam, hdiag, hrat⟩ := exists_conj_diagonal_principalElement hf hF
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hμ)
  rw [Module.End.mem_eigenspace_iff] at hv
  let w : n → K := g.val.mulVec v
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (show w ≠ 0 from fun h0 ↦ hv0 <| by
    simpa [w, Matrix.mulVec_mulVec, g.inv_val] using congrArg g.inv.mulVec h0)
  have hw_eq : (Matrix.diagonal lam).mulVec w = μ • w := by
    dsimp only [w]; rw [← hdiag, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      g.inv_val, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    change g.val.mulVec (Matrix.toLin' _ v) = _; rw [hv, Matrix.mulVec_smul]
  exact (mul_right_cancel₀ hi (by simpa [Matrix.mulVec_diagonal] using congrFun hw_eq i)) ▸ hrat i

/-- **General rationality (ambient adjoint eigenvalues)**: every eigenvalue of
`ad K (sl n K) (principalElement hF)` is rational. -/
theorem hasEigenvalue_ad_sl_principalElement_mem_range_ratCast
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) {μ : K}
    (hμ : Module.End.HasEigenvalue (ad K (SpecialLinear.sl n K) (principalElement hF).val) μ) :
    μ ∈ Set.range (Rat.cast : ℚ → K) := by
  obtain ⟨g, lam, hdiag, hrat⟩ := exists_conj_diagonal_principalElement hf hF
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hμ)
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hY
  let Z : SpecialLinear.sl n K := conjSL g Y
  obtain ⟨i, j, hij⟩ : ∃ i j : n, Z.val i j ≠ 0 := by
    by_contra h; push Not at h
    exact hY0 ((conjSL g).injective ((Subtype.ext (Matrix.ext h)).trans (map_zero _).symm))
  have hbr : ⁅conjSL g (principalElement hF).val, Z⁆ = μ • Z := by
    rw [← (conjSL g).map_lie, hY, map_smul]
  have hpe_diag : (conjSL g (principalElement hF).val).val = Matrix.diagonal lam := hdiag
  have hact := SpecialLinear.lie_apply_of_mem_diagonalCartan
    (SpecialLinear.mem_diagonalCartan_iff.mpr (hpe_diag ▸ Matrix.isDiag_diagonal lam)) Z i j
  rw [hpe_diag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hbr] at hact
  obtain ⟨qi, hqi⟩ := hrat i; obtain ⟨qj, hqj⟩ := hrat j
  exact ⟨qi - qj, by rw [Rat.cast_sub, hqi, hqj, mul_right_cancel₀ hij hact.symm]⟩

/-- **General rationality (intrinsic adjoint eigenvalues)**: every eigenvalue of
`ad K f (principalElement hF)` is rational. -/
theorem hasEigenvalue_ad_principalElement_mem_range_ratCast
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) {μ : K}
    (hμ : Module.End.HasEigenvalue (ad K f (principalElement hF)) μ) :
    μ ∈ Set.range (Rat.cast : ℚ → K) := by
  apply hasEigenvalue_ad_sl_principalElement_mem_range_ratCast hf hF
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hμ)
  refine Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hy0 <| Subtype.ext <|
    (Submodule.mem_bot K).mp <| hbot ▸ Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy))

omit [IsAlgClosed K] in
private theorem exists_rat_poly_of_forall_mem_range_ratCast (s : Multiset K)
    (hs : ∀ a ∈ s, a ∈ Set.range (Rat.cast : ℚ → K)) :
    ∃ q : Polynomial ℚ,
      q.map (Rat.castHom K) = (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨qa, hqa⟩ := hs a (Multiset.mem_cons_self a s)
    obtain ⟨q, hq⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    exact ⟨(Polynomial.X - Polynomial.C qa) * q,
      by simp [Polynomial.map_mul, Polynomial.map_sub, hqa, hq]⟩

/-- **Rationality of characteristic polynomial**: every coefficient of
`(ad K f (principalElement hF)).charpoly` is rational. -/
theorem charpoly_ad_principalElement_coeff_mem_range_ratCast
    {f : LieSubalgebra K (SpecialLinear.sl n K)} (hf : f.IsSaturated) {F : Dual K f}
    (hF : IsFrobeniusFunctional F) (k : ℕ) :
    (ad K f (principalElement hF)).charpoly.coeff k ∈ Set.range (Rat.cast : ℚ → K) := by
  set T := ad K f (principalElement hF)
  have hss : T.IsSemisimple := isSemisimple_ad_principalElement_of_isSaturated_sl hf hF
  have hprod : (T.charpoly.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = T.charpoly :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq T.charpoly_monic
      IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨q, hq⟩ := exists_rat_poly_of_forall_mem_range_ratCast T.charpoly.roots fun a ha ↦ by
    have hpos : 0 < T.charpoly.rootMultiplicity a := Polynomial.rootMultiplicity_pos'.mpr
      ⟨T.charpoly_monic.ne_zero, Polynomial.isRoot_of_mem_roots ha⟩
    rw [hss.isFinitelySemisimple.rootMultiplicity_charpoly a, Module.finrank_pos_iff (R := K),
      Submodule.nontrivial_iff_ne_bot] at hpos
    exact hasEigenvalue_ad_principalElement_mem_range_ratCast hf hF
      (Module.End.hasEigenvalue_iff.mpr hpos)
  rw [hprod] at hq; exact ⟨q.coeff k, by rw [← hq, Polynomial.coeff_map]; rfl⟩

end Rationality
end LieAlgebra

/-! ### Part 5: The 6-Dimensional Non-Integral Counterexample `f₆ ⊂ sl₄(K)` -/

namespace LieAlgebra.SpecialLinear
section F6Counterexample
attribute [local instance 100] LieRing.ofAssociativeRing

section F6Defs
variable (K : Type*) [Field K]

/-- The 6-dimensional Lie subalgebra `f₆ ⊂ sl₄(K)` spanned by
`H = diag(1/2, 1/6, -1/6, -1/2)`, `v₁ = E₀₁ + E₁₂`, `v₂ = E₁₂ + E₂₃`, `w₁ = E₀₂`, `w₂ = E₁₃`,
and `z = E₀₃`. -/
def f6Subalgebra : LieSubalgebra K (sl (Fin 4) K) where
  carrier := {X | (∀ i j : Fin 4, j < i → X.val i j = 0) ∧
    X.val 0 0 = 3 * X.val 1 1 ∧ X.val 2 2 = -X.val 1 1 ∧ X.val 3 3 = -3 * X.val 1 1 ∧
    X.val 0 1 - X.val 1 2 + X.val 2 3 = 0}
  add_mem' {X Y} hX hY := by
    rcases hX with ⟨hXlo, hX0, hX2, hX3, hXs⟩; rcases hY with ⟨hYlo, hY0, hY2, hY3, hYs⟩
    refine ⟨fun i j hij ↦ by simp [hXlo i j hij, hYlo i j hij],
      by change X.val 0 0 + Y.val 0 0 = 3 * (X.val 1 1 + Y.val 1 1); linear_combination hX0 + hY0,
      by change X.val 2 2 + Y.val 2 2 = -(X.val 1 1 + Y.val 1 1); linear_combination hX2 + hY2,
      by change X.val 3 3 + Y.val 3 3 = -3 * (X.val 1 1 + Y.val 1 1); linear_combination hX3 + hY3,
      by change (X.val 0 1 + Y.val 0 1) - (X.val 1 2 + Y.val 1 2) + (X.val 2 3 + Y.val 2 3) = 0
         linear_combination hXs + hYs⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp, by simp, by simp, by simp⟩
  smul_mem' c {X} hX := by
    rcases hX with ⟨hXlo, hX0, hX2, hX3, hXs⟩
    refine ⟨fun i j hij ↦ by simp [hXlo i j hij],
      by change c * X.val 0 0 = 3 * (c * X.val 1 1); linear_combination c * hX0,
      by change c * X.val 2 2 = -(c * X.val 1 1); linear_combination c * hX2,
      by change c * X.val 3 3 = -3 * (c * X.val 1 1); linear_combination c * hX3,
      by change c * X.val 0 1 - c * X.val 1 2 + c * X.val 2 3 = 0; linear_combination c * hXs⟩
  lie_mem' {X Y} hX hY := by
    rcases hX with ⟨hXlo, hX0, hX2, hX3, hXs⟩; rcases hY with ⟨hYlo, hY0, hY2, hY3, hYs⟩
    have hmul_lo (A B : sl (Fin 4) K) (hA : ∀ i j : Fin 4, j < i → A.val i j = 0)
        (hB : ∀ i j : Fin 4, j < i → B.val i j = 0) (i j : Fin 4) (hij : j < i) :
        (A.val * B.val) i j = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k < i
      · rw [hA i k hki, zero_mul]
      · rw [hB k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]
    have hbr_diag (i : Fin 4) : ⁅X, Y⁆.val i i = 0 := by
      change (X.val * Y.val - Y.val * X.val) i i = 0
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_four, hXlo, hYlo] <;> ring
    refine ⟨fun i j hij ↦ by
      change (X.val * Y.val - Y.val * X.val) i j = 0
      rw [Matrix.sub_apply, hmul_lo X Y hXlo hYlo i j hij, hmul_lo Y X hYlo hXlo i j hij, sub_self],
      by simp [hbr_diag], by simp [hbr_diag], by simp [hbr_diag], ?_⟩
    change (X.val * Y.val - Y.val * X.val) 0 1 - (X.val * Y.val - Y.val * X.val) 1 2 +
      (X.val * Y.val - Y.val * X.val) 2 3 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_four, hXlo, hYlo, hX0, hX2, hX3, hY0, hY2, hY3]
    linear_combination 2 * X.val 1 1 * hYs - 2 * Y.val 1 1 * hXs

/-- Membership characterization for `f6Subalgebra K`. -/
@[simp] theorem mem_f6Subalgebra_iff {X : sl (Fin 4) K} :
    X ∈ f6Subalgebra K ↔ (∀ i j : Fin 4, j < i → X.val i j = 0) ∧
      X.val 0 0 = 3 * X.val 1 1 ∧ X.val 2 2 = -X.val 1 1 ∧ X.val 3 3 = -3 * X.val 1 1 ∧
      X.val 0 1 - X.val 1 2 + X.val 2 3 = 0 := Iff.rfl

private theorem single_lo_zero {a b : Fin 4} (hab : a < b) (i j : Fin 4) (hij : j < i) :
    (single a b hab.ne (1 : K)).val i j = 0 := by
  rw [val_single, Matrix.single_apply]; split_ifs with h
  · exact (lt_asymm hab (h.1 ▸ h.2 ▸ hij)).elim
  · rfl

private def f6H0 : f6Subalgebra K :=
  ⟨⟨Matrix.diagonal ![3, 1, -1, -3], by
      rw [mem_sl_iff, Matrix.trace_diagonal, Fin.sum_univ_four]; simp⟩,
    ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ hij.ne', by simp, by simp, by simp, by simp⟩⟩

private def f6V1 : f6Subalgebra K :=
  ⟨single (0 : Fin 4) 1 (by decide) 1 + single (1 : Fin 4) 2 (by decide) 1,
    ⟨fun i j hij ↦ by
      change (single (0 : Fin 4) 1 _ (1 : K)).val i j + (single (1 : Fin 4) 2 _ (1 : K)).val i j = 0
      rw [single_lo_zero K (by decide) i j hij, single_lo_zero K (by decide) i j hij, add_zero],
      by simp [val_single], by simp [val_single], by simp [val_single], by simp [val_single]⟩⟩

private def f6V2 : f6Subalgebra K :=
  ⟨single (1 : Fin 4) 2 (by decide) 1 + single (2 : Fin 4) 3 (by decide) 1,
    ⟨fun i j hij ↦ by
      change (single (1 : Fin 4) 2 _ (1 : K)).val i j + (single (2 : Fin 4) 3 _ (1 : K)).val i j = 0
      rw [single_lo_zero K (by decide) i j hij, single_lo_zero K (by decide) i j hij, add_zero],
      by simp [val_single], by simp [val_single], by simp [val_single], by simp [val_single]⟩⟩

private def f6W1 : f6Subalgebra K := ⟨single (0 : Fin 4) 2 (by decide) 1,
  ⟨single_lo_zero K (by decide), by simp [val_single], by simp [val_single],
    by simp [val_single], by simp [val_single]⟩⟩

private def f6W2 : f6Subalgebra K := ⟨single (1 : Fin 4) 3 (by decide) 1,
  ⟨single_lo_zero K (by decide), by simp [val_single], by simp [val_single],
    by simp [val_single], by simp [val_single]⟩⟩

private def f6Z : f6Subalgebra K := ⟨single (0 : Fin 4) 3 (by decide) 1,
  ⟨single_lo_zero K (by decide), by simp [val_single], by simp [val_single],
    by simp [val_single], by simp [val_single]⟩⟩

private theorem f6H0_diag_eq (i : Fin 4) : (f6H0 K).val.val i i = 3 - 2 * (i.val : K) := by
  fin_cases i <;> simp [f6H0] <;> ring

/-- Explicit 6-coordinate linear equivalence `f6Subalgebra K ≃ₗ[K] (Fin 6 → K)`. -/
def f6SubalgebraEquiv : f6Subalgebra K ≃ₗ[K] (Fin 6 → K) where
  toFun X := ![X.val.val 1 1, X.val.val 0 1, X.val.val 2 3, X.val.val 0 2, X.val.val 1 3,
      X.val.val 0 3]
  invFun c := c 0 • f6H0 K + c 1 • f6V1 K + c 2 • f6V2 K + c 3 • f6W1 K + c 4 • f6W2 K + c 5 • f6Z K
  left_inv X := by
    rcases X.property with ⟨hlo, h0, h2, h3, hs⟩
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f6H0, f6V1, f6V2, f6W1, f6W2, f6Z, val_single, hlo, h0, h2, h3, mul_comm]
    linear_combination hs
  right_inv c := by ext k; fin_cases k <;> simp [f6H0, f6V1, f6V2, f6W1, f6W2, f6Z, val_single]
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl

/-- The subalgebra `f₆ ⊂ sl₄(K)` has dimension `6`. -/
theorem finrank_f6Subalgebra : finrank K (f6Subalgebra K) = 6 := by
  rw [(f6SubalgebraEquiv K).finrank_eq, Module.finrank_fin_fun]

/-- The coordinate functional `e₀₃^*` restricted to `f6Subalgebra K`. -/
def f6Functional : Dual K (f6Subalgebra K) :=
  (entryDual (0 : Fin 4) 3).comp (f6Subalgebra K).toSubmodule.subtype

/-- Evaluation of `f6Functional K`. -/
@[simp, grind =] theorem f6Functional_apply (X : f6Subalgebra K) :
    f6Functional K X = X.val.val 0 3 := (rfl)

end F6Defs

section F6Theorems
variable {K : Type*} [Field K]

/-- When `(2 : K) ≠ 0`, `f6Subalgebra K` does not contain `diagonalCartan (Fin 4) K`. -/
theorem not_diagonalCartan_le_f6Subalgebra (h2 : (2 : K) ≠ 0) :
    ¬ (diagonalCartan (Fin 4) K ≤ f6Subalgebra K) := by
  intro hle
  have h0 :=
    ((mem_f6Subalgebra_iff K).mp (hle (singleSubSingle_mem_diagonalCartan 0 1 (1 : K)))).2.1
  simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Fin.reduceEq, and_self,
    ↓reduceIte, sub_zero, zero_sub, mul_neg, mul_one] at h0
  exact h2 (mul_self_eq_zero.mp (by linear_combination h0 : (2 : K) * 2 = 0))

/-- When `2 ≠ 0` and `3 ≠ 0` in `K`, `f6Subalgebra K` is saturated in `sl (Fin 4) K`. -/
theorem isSaturated_f6Subalgebra (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (f6Subalgebra K).IsSaturated := by
  rw [LieSubalgebra.isSaturated_iff_normalizer_le]; intro X hX
  have hXH0 : ⁅(f6H0 K).val, X⁆ ∈ f6Subalgebra K := by
    rw [← lie_skew]
    exact (f6Subalgebra K).neg_mem (((f6Subalgebra K).mem_normalizer_iff X).mp hX _
        (f6H0 K).property)
  have hactH0 (i j : Fin 4) : ⁅(f6H0 K).val, X⁆.val i j =
      (2 * ((j.val : K) - (i.val : K))) * X.val i j := by
    rw [lie_apply_of_mem_diagonalCartan (mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _)),
      f6H0_diag_eq K i, f6H0_diag_eq K j]; ring
  have hlo : ∀ i j : Fin 4, j < i → X.val i j = 0 := fun i j hij ↦ by
    have h0 := ((mem_f6Subalgebra_iff K).mp hXH0).1 i j hij; rw [hactH0 i j] at h0
    have hdiff : (j.val : K) - (i.val : K) ≠ 0 := by
      have hcast : (i.val : K) - (j.val : K) = ((i.val - j.val : ℕ) : K) :=
        (Nat.cast_sub (Fin.lt_def.mp hij).le).symm
      have hcases : i.val - j.val = 1 ∨ i.val - j.val = 2 ∨ i.val - j.val = 3 := by omega
      intro h0'; have hneg : ((i.val - j.val : ℕ) : K) = 0 := by linear_combination -hcast - h0'
      rcases hcases with h | h | h <;> rw [h] at hneg
      · simp at hneg
      · exact h2 (by simpa using hneg)
      · exact h3 (by simpa using hneg)
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 hdiff)
  have hsup : X.val 0 1 - X.val 1 2 + X.val 2 3 = 0 := by
    have hs := ((mem_f6Subalgebra_iff K).mp hXH0).2.2.2.2
    rw [hactH0 0 1, hactH0 1 2, hactH0 2 3] at hs
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hs
    exact (mul_eq_zero.mp (show (2 : K) * (X.val 0 1 - X.val 1 2 + X.val 2 3) = 0 by
      linear_combination hs)).resolve_left h2
  let U : f6Subalgebra K := X.val 0 1 • f6V1 K + X.val 2 3 • f6V2 K + X.val 0 2 • f6W1 K +
    X.val 1 3 • f6W2 K + X.val 0 3 • f6Z K
  let D : sl (Fin 4) K := X - U.val
  have hD_norm : D ∈ (f6Subalgebra K).normalizer :=
    (f6Subalgebra K).normalizer.sub_mem hX ((f6Subalgebra K).le_normalizer U.property)
  have hD_diag : D.val.IsDiag := fun {i j} hij ↦ by
    change X.val i j - U.val.val i j = 0
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      simp [U, f6V1, f6V2, f6W1, f6W2, f6Z, val_single, hlo]
    linear_combination -hsup
  have hD_v1 := ((mem_f6Subalgebra_iff K).mp
    (((f6Subalgebra K).mem_normalizer_iff D).mp hD_norm _ (f6V1 K).property)).2.2.2.2
  have hD_v2 := ((mem_f6Subalgebra_iff K).mp
    (((f6Subalgebra K).mem_normalizer_iff D).mp hD_norm _ (f6V2 K).property)).2.2.2.2
  have hactD (Y : sl (Fin 4) K) (i j : Fin 4) :
      ⁅D, Y⁆.val i j = (D.val i i - D.val j j) * Y.val i j :=
    lie_apply_of_mem_diagonalCartan (mem_diagonalCartan_iff.mpr hD_diag) Y i j
  rw [hactD _ 0 1, hactD _ 1 2, hactD _ 2 3] at hD_v1 hD_v2
  have hV1 : (f6V1 K).val.val 0 1 = 1 ∧ (f6V1 K).val.val 1 2 = 1 ∧ (f6V1 K).val.val 2 3 = 0 := by
    simp [f6V1, val_single]
  have hV2 : (f6V2 K).val.val 0 1 = 0 ∧ (f6V2 K).val.val 1 2 = 1 ∧ (f6V2 K).val.val 2 3 = 1 := by
    simp [f6V2, val_single]
  rw [hV1.1, hV1.2.1, hV1.2.2] at hD_v1; rw [hV2.1, hV2.2.1, hV2.2.2] at hD_v2
  have htr : D.val 0 0 + D.val 1 1 + D.val 2 2 + D.val 3 3 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_four] using mem_sl_iff.mp D.property
  have hD_eq (i : Fin 4) : D.val i i = X.val i i := by
    change X.val i i - U.val.val i i = X.val i i
    fin_cases i <;> simp [U, f6V1, f6V2, f6W1, f6W2, f6Z, val_single]
  simp only [hD_eq] at hD_v1 hD_v2 htr
  have h2' : X.val 2 2 = -X.val 1 1 := eq_neg_of_add_eq_zero_left <|
    (mul_eq_zero.mp (show (2 : K) * (X.val 2 2 + X.val 1 1) = 0 by
      linear_combination htr - hD_v1 + hD_v2)).resolve_left h2
  have h0 : X.val 0 0 = 3 * X.val 1 1 := by linear_combination hD_v1 - h2'
  exact ⟨hlo, h0, h2', by linear_combination htr - h0 - h2', hsup⟩

/-- When `2 ≠ 0` and `3 ≠ 0`, `f6Functional K` is a Frobenius functional on `f6Subalgebra K`. -/
theorem isFrobeniusFunctional_f6Functional (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    IsFrobeniusFunctional (f6Functional K) := by
  rw [isFrobeniusFunctional_iff_ker_eq_bot, Submodule.eq_bot_iff]; intro X hX
  have hbr (Y : f6Subalgebra K) : ⁅X.val, Y.val⁆.val 0 3 = 0 := by
    simpa [Dual.kirillovForm_apply] using LinearMap.congr_fun (LinearMap.mem_ker.mp hX) Y
  rcases X.property with ⟨_, h0, _, h3', _⟩
  have h6 : (6 : K) ≠ 0 := by rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hadd03 (A B : sl (Fin 4) K) : (A + B).val 0 3 = A.val 0 3 + B.val 0 3 := rfl
  have hz : X.val.val 0 0 - X.val.val 3 3 = 0 := by
    have h := hbr (f6Z K); rw [f6Z, lie_single_right_apply] at h; simpa using h
  have hw2 : X.val.val 0 1 = 0 := by
    have h := hbr (f6W2 K); rw [f6W2, lie_single_right_apply] at h; simpa using h
  have hw1 : X.val.val 2 3 = 0 := by
    have h := hbr (f6W1 K); rw [f6W1, lie_single_right_apply] at h; simpa using h
  have hv2 : X.val.val 0 2 = 0 := by
    have h := hbr (f6V2 K)
    rw [show (f6V2 K).val = single (1 : Fin 4) 2 (by decide) (1 : K) +
        single (2 : Fin 4) 3 (by decide) (1 : K) from rfl, lie_add, hadd03,
      lie_single_right_apply, lie_single_right_apply] at h; simpa using h
  have hv1 : X.val.val 1 3 = 0 := by
    have h := hbr (f6V1 K)
    rw [show (f6V1 K).val = single (0 : Fin 4) 1 (by decide) (1 : K) +
        single (1 : Fin 4) 2 (by decide) (1 : K) from rfl, lie_add, hadd03,
      lie_single_right_apply, lie_single_right_apply] at h; simpa using h
  have hh0 := hbr (f6H0 K)
  rw [show ⁅X.val, (f6H0 K).val⁆.val 0 3 = -⁅(f6H0 K).val, X.val⁆.val 0 3 by rw [← lie_skew]; rfl,
    lie_apply_of_mem_diagonalCartan (mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _))] at hh0
  simp only [f6H0, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val] at hh0
  have hx11 : X.val.val 1 1 = 0 :=
    (mul_eq_zero.mp (show (6 : K) * X.val.val 1 1 = 0 by
      linear_combination hz - h0 + h3')).resolve_left h6
  have hx03 : X.val.val 0 3 = 0 :=
    (mul_eq_zero.mp (show (-6 : K) * X.val.val 0 3 = 0 by linear_combination hh0)).resolve_left
      (neg_ne_zero.mpr h6)
  apply (f6SubalgebraEquiv K).injective; ext k; fin_cases k <;>
    simp [f6SubalgebraEquiv, hx11, hw2, hw1, hv2, hv1, hx03]

/-- The principal element of `f6Functional K` has matrix `diag(1/2, 1/6, -1/6, -1/2)`. -/
theorem principalElement_f6Functional_val (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (principalElement (isFrobeniusFunctional_f6Functional h2 h3)).val.val =
      Matrix.diagonal ![1 / 2, 1 / 6, -1 / 6, -1 / 2] := by
  have h6 : (6 : K) ≠ 0 := by rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  let H : f6Subalgebra K := (6 : K)⁻¹ • f6H0 K
  have hpe : principalElement (isFrobeniusFunctional_f6Functional h2 h3) = H := by
    symm; rw [eq_principalElement_iff]; intro Y
    change ⁅((6 : K)⁻¹ • (f6H0 K).val), Y.val⁆.val 0 3 = Y.val.val 0 3
    rw [smul_lie, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
      lie_apply_of_mem_diagonalCartan (mem_diagonalCartan_iff.mpr (Matrix.isDiag_diagonal _))]
    simp only [f6H0, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val]
    field_simp [h6]; ring
  rw [hpe]; ext i j
  fin_cases i <;> fin_cases j <;> simp [H, f6H0] <;> field_simp [h2, h3, h6] <;> ring

/-- `1 / 3` is an eigenvalue of `ad K (f6Subalgebra K) (principalElement ...)`. -/
theorem hasEigenvalue_one_third_f6Subalgebra (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Module.End.HasEigenvalue
      (ad K (f6Subalgebra K) (principalElement (isFrobeniusFunctional_f6Functional h2 h3)))
      (1 / 3 : K) := by
  have h6 : (6 : K) ≠ 0 := by rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  let pe := principalElement (isFrobeniusFunctional_f6Functional h2 h3)
  have hv1_ne : f6V1 K ≠ 0 := fun h0 ↦ one_ne_zero (α := K) <| by
    have := congrArg (fun X : f6Subalgebra K ↦ X.val.val 0 1) h0; simp [f6V1, val_single] at this
  have hmem : f6V1 K ∈ Module.End.eigenspace (ad K (f6Subalgebra K) pe) (1 / 3 : K) := by
    rw [Module.End.mem_eigenspace_iff]
    apply Subtype.ext; apply Subtype.ext; have hpe := principalElement_f6Functional_val h2 h3
    ext i j
    have hact := lie_apply_of_mem_diagonalCartan
      (mem_diagonalCartan_iff.mpr (hpe ▸ Matrix.isDiag_diagonal _)) (f6V1 K).val i j
    change ⁅pe.val, (f6V1 K).val⁆.val i j = (1 / 3 : K) * (f6V1 K).val.val i j
    rw [hact, hpe]
    fin_cases i <;> fin_cases j <;> simp [f6V1, val_single] <;> field_simp [h2, h3, h6] <;> ring
  exact Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hv1_ne <| (Submodule.mem_bot K).mp (hbot ▸ hmem)

/-- In characteristic zero, `1 / 3` is not an integer cast. -/
theorem one_third_not_mem_range_intCast [CharZero K] :
    (1 / 3 : K) ∉ Set.range (Int.cast : ℤ → K) := by
  rintro ⟨m, hm⟩
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h1 : ((3 * m : ℤ) : K) = ((1 : ℤ) : K) := by push_cast; rw [hm]; field_simp [h3]
  have hz : (3 : ℤ) * m = 1 := Int.cast_injective h1
  omega

end F6Theorems
end F6Counterexample
end LieAlgebra.SpecialLinear

/-! ### Part 6: Unconditional Spectral Invariance over `ℂ` -/

namespace LieAlgebra
section SpectralInvarianceComplex
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem continuousOn_coeff_prod_poly {ι : Type*} {s : Set ℝ} (S : Finset ι)
    (P : ι → ℝ → Polynomial ℂ) (hP : ∀ i ∈ S, ∀ k : ℕ, ContinuousOn (fun t ↦ (P i t).coeff k) s) :
    ∀ k : ℕ, ContinuousOn (fun t ↦ (∏ i ∈ S, P i t).coeff k) s := by
  classical
  induction S using Finset.induction_on with
  | empty => intro k; simp only [Finset.prod_empty]; exact continuousOn_const
  | insert a S ha ih =>
    intro k; simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    exact continuousOn_finsetSum _ fun p _ ↦ (hP a (Finset.mem_insert_self a S) p.1).mul
      (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) p.2)

private theorem continuousOn_charpoly_coeff {m : Type*} [Fintype m] [DecidableEq m] {s : Set ℝ}
    (A : ℝ → Matrix m m ℂ) (hA : ∀ i j : m, ContinuousOn (fun t ↦ A t i j) s) (k : ℕ) :
    ContinuousOn (fun t ↦ (A t).charpoly.coeff k) s := by
  have heq : (fun t ↦ (A t).charpoly.coeff k) = fun t ↦ ∑ σ : Equiv.Perm m,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : m, Matrix.charmatrix (A t) (σ i) i).coeff k := by
    ext t; rw [Matrix.charpoly, Matrix.det_apply]
    change Polynomial.lcoeff ℂ k _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (Equiv.Perm.sign σ • ∏ i : m, Matrix.charmatrix (A t) (σ i) i).coeff k = _
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul]
  have hC (a b : m) (r : ℕ) : ContinuousOn (fun t ↦ (Polynomial.C (A t a b)).coeff r) s := by
    cases r with
    | zero => simpa using hA a b
    | succ r => simp only [Polynomial.coeff_C_succ]; exact continuousOn_const
  rw [heq]; refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul <|
    continuousOn_coeff_prod_poly Finset.univ _ (fun i _ r ↦ ?_) k
  by_cases hσ : σ i = i
  · convert (continuousOn_const (c := (Polynomial.X : Polynomial ℂ).coeff r)).sub
      (hC (σ i) i r) using 1
    ext t; simp [Matrix.charmatrix_apply_eq, hσ]
  · convert (hC (σ i) i r).neg using 1
    ext t; simp [Matrix.charmatrix_apply_ne _ _ _ hσ]

private theorem continuousOn_matrix_det {m : Type*} [Fintype m] [DecidableEq m] {s : Set ℝ}
    (M : ℝ → Matrix m m ℂ) (hM : ∀ i j : m, ContinuousOn (fun t ↦ M t i j) s) :
    ContinuousOn (fun t ↦ (M t).det) s := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuousOn_finsetSum _ fun σ _ ↦
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ ↦ hM (σ i) i)

private theorem continuousOn_matrix_inv_entry {m : Type*} [Fintype m] [DecidableEq m] {s : Set ℝ}
    (M : ℝ → Matrix m m ℂ) (hM : ∀ i j : m, ContinuousOn (fun t ↦ M t i j) s)
    (hdet : ∀ t ∈ s, (M t).det ≠ 0) (i j : m) : ContinuousOn (fun t ↦ (M t)⁻¹ i j) s := by
  have hadj : ContinuousOn (fun t ↦ (M t).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]; refine continuousOn_matrix_det _ fun a b ↦ ?_
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne haj]; exact hM a b
  refine (((continuousOn_matrix_det M hM).inv₀ hdet).mul hadj).congr fun t ht ↦ ?_
  rw [Matrix.nonsing_inv_apply (M t) (isUnit_iff_ne_zero.mpr (hdet t ht))]; simp [smul_eq_mul]

private theorem eq_of_continuousOn_Icc_rat {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hrat : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ∈ Set.range (Rat.cast : ℚ → ℝ)) : g 0 = g 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, hr, h0, h1⟩ := exists_irrational_btwn h
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg ⟨h0.le, h1.le⟩
    obtain ⟨q, hq⟩ := hrat s hs; exact hr ⟨q, hq.trans hgs⟩
  · obtain ⟨r, hr, h1, h0⟩ := exists_irrational_btwn h
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg ⟨h1.le, h0.le⟩
    obtain ⟨q, hq⟩ := hrat s hs; exact hr ⟨q, hq.trans hgs⟩

/-- **Unconditional spectral invariance over `ℂ`**: for any saturated Frobenius subalgebra
`f ≤ sl n ℂ`, the characteristic polynomial of `ad ℂ f (principalElement hF)` is independent
of the choice of Frobenius functional `F`. -/
theorem charpoly_ad_principalElement_eq_of_isSaturated_sl_complex {n : Type*} [Fintype n]
    [DecidableEq n] {f : LieSubalgebra ℂ (SpecialLinear.sl n ℂ)} (hf : f.IsSaturated)
    {F₁ F₂ : Dual ℂ f} (hF₁ : IsFrobeniusFunctional F₁) (hF₂ : IsFrobeniusFunctional F₂) :
    (ad ℂ f (principalElement hF₁)).charpoly = (ad ℂ f (principalElement hF₂)).charpoly := by
  let d := finrank ℂ f; let b : Basis (Fin d) ℂ f := Module.finBasis ℂ f
  let M₁ := LinearMap.BilinForm.toMatrix b F₁.kirillovForm
  let M₂ := LinearMap.BilinForm.toMatrix b F₂.kirillovForm
  let Mpoly : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
    (Polynomial.C (1 : ℂ) - Polynomial.X) • M₁.map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) • M₂.map Polynomial.C
  let p : Polynomial ℂ := Mpoly.det; let Ft (z : ℂ) : Dual ℂ f := (1 - z) • F₁ + z • F₂
  have hM_eval (z : ℂ) : LinearMap.BilinForm.toMatrix b (Ft z).kirillovForm =
      Mpoly.map (Polynomial.evalRingHom z) := by
    ext i j
    simp [Ft, Mpoly, M₁, M₂, LinearMap.BilinForm.toMatrix_apply, Dual.kirillovForm_apply]; ring
  have hp_eval (z : ℂ) : p.eval z = (LinearMap.BilinForm.toMatrix b (Ft z).kirillovForm).det := by
    rw [hM_eval z]; change (Polynomial.evalRingHom z) Mpoly.det = _; rw [RingHom.map_det]; rfl
  have hp0 : p.eval 0 ≠ 0 := by
    rw [hp_eval 0]; simp [Ft, (isFrobeniusFunctional_iff_det_ne_zero b F₁).mp hF₁]
  have hp1 : p.eval 1 ≠ 0 := by
    rw [hp_eval 1]; simp [Ft, (isFrobeniusFunctional_iff_det_ne_zero b F₂).mp hF₂]
  have hp_ne : p ≠ 0 := fun h0 ↦ hp0 (by rw [h0, Polynomial.eval_zero])
  have hZ_fin : {z : ℂ | p.eval z = 0}.Finite :=
    (Finset.finite_toSet p.roots.toFinset).subset fun z hz ↦ by
      simpa [Polynomial.mem_roots hp_ne] using hz
  obtain ⟨c, hc⟩ :=
    (Set.infinite_univ.sdiff (hZ_fin.image fun z : ℂ ↦ z.im / (z.re * (1 - z.re)))).nonempty
  let γ (s : ℝ) : ℂ := (s : ℂ) + Complex.I * ((c * s * (1 - s) : ℝ) : ℂ)
  have hγ_avoid (s : ℝ) : p.eval (γ s) ≠ 0 := by
    intro h0
    by_cases hs0 : s = 0
    · subst hs0; exact hp0 (by simpa [γ] using h0)
    by_cases hs1 : s = 1
    · subst hs1; exact hp1 (by simpa [γ] using h0)
    have hden : s * (1 - s) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr (Ne.symm hs1))
    refine hc.2 ⟨γ s, h0, ?_⟩
    simp only [γ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]; field_simp [hden]
  have hF_path (s : ℝ) : IsFrobeniusFunctional (Ft (γ s)) :=
    (isFrobeniusFunctional_iff_det_ne_zero b (Ft (γ s))).mpr (hp_eval (γ s) ▸ hγ_avoid s)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.add (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id))))).continuousOn
  have haff (a₁ a₂ : ℂ) : ContinuousOn (fun s ↦ (1 - γ s) * a₁ + γ s * a₂) (Set.Icc 0 1) :=
    ((continuousOn_const.sub hγ_cont).mul continuousOn_const).add (hγ_cont.mul continuousOn_const)
  let M (s : ℝ) := LinearMap.BilinForm.toMatrix b (Ft (γ s)).kirillovForm
  have hM_cont (i j : Fin d) : ContinuousOn (fun s ↦ M s i j) (Set.Icc 0 1) := by
    convert haff (M₁ i j) (M₂ i j) using 1
    ext s; simp [M, Ft, M₁, M₂, LinearMap.BilinForm.toMatrix_apply, Dual.kirillovForm_apply]
  let pe_coords (s : ℝ) (i : Fin d) : ℂ := ∑ j : Fin d, Ft (γ s) (b j) * (M s)⁻¹ j i
  have hpe_eq (s : ℝ) : principalElement (hF_path s) = ∑ i : Fin d, pe_coords s i • b i := by
    have hF_exp : Ft (γ s) = ∑ j : Fin d, Ft (γ s) (b j) • b.dualBasis j := b.ext fun _ ↦ by simp
    calc principalElement (hF_path s) = kirillovRSharp (hF_path s) (Ft (γ s)) := rfl
      _ = ∑ j : Fin d, Ft (γ s) (b j) • ∑ i : Fin d, (M s)⁻¹ j i • b i := by
            rw [congrArg (kirillovRSharp (hF_path s)) hF_exp, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [map_smul, kirillovRSharp_dualBasis b (hF_path s) j]
      _ = ∑ i : Fin d, pe_coords s i • b i := by
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul ..).symm
  let A (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
    ∑ i : Fin d, pe_coords s i • LinearMap.toMatrix b b (ad ℂ f (b i))
  have hchar_eq (s : ℝ) : (A s).charpoly = (ad ℂ f (principalElement (hF_path s))).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (b := b), hpe_eq s, map_sum, map_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul]
  have hpe_cont (i : Fin d) : ContinuousOn (fun s ↦ pe_coords s i) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun j _ ↦ (haff (F₁ (b j)) (F₂ (b j))).mul
      (continuousOn_matrix_inv_entry M hM_cont (fun s _ ↦ hp_eval (γ s) ▸ hγ_avoid s) j i)
  have hA_cont (r t : Fin d) : ContinuousOn (fun s ↦ A s r t) (Set.Icc 0 1) := by
    convert continuousOn_finsetSum Finset.univ fun i _ ↦ (hpe_cont i).mul
      (continuousOn_const (c := LinearMap.toMatrix b b (ad ℂ f (b i)) r t)) using 1
    ext s; simp [A, Matrix.sum_apply, smul_eq_mul]
  have hA_end (s : ℝ) {F : Dual ℂ f} (hF : IsFrobeniusFunctional F) (hFeq : Ft (γ s) = F) :
      (A s).charpoly = (ad ℂ f (principalElement hF)).charpoly := by
    rw [hchar_eq s]; congr 2
    exact (eq_principalElement_iff hF _).mpr fun y ↦ hFeq ▸ apply_lie_principalElement (hF_path s) y
  rw [← hA_end 0 hF₁ (by simp [Ft, γ]), ← hA_end 1 hF₂ (by simp [Ft, γ])]; ext k
  have hrat_s (s : ℝ) : (A s).charpoly.coeff k ∈ Set.range (Rat.cast : ℚ → ℂ) :=
    hchar_eq s ▸ charpoly_ad_principalElement_coeff_mem_range_ratCast hf (hF_path s) k
  have hre_eq : ((A 0).charpoly.coeff k).re = ((A 1).charpoly.coeff k).re := by
    refine eq_of_continuousOn_Icc_rat (Complex.continuous_re.continuousOn.comp
      (continuousOn_charpoly_coeff A hA_cont k) (Set.mapsTo_univ _ _)) fun s _ ↦ ?_
    obtain ⟨q, hq⟩ := hrat_s s; exact ⟨q, by simp [← hq]⟩
  obtain ⟨q0, hq0⟩ := hrat_s 0; obtain ⟨q1, hq1⟩ := hrat_s 1
  rw [← hq0, ← hq1, Complex.ratCast_re, Complex.ratCast_re] at hre_eq
  rw [← hq0, ← hq1, Rat.cast_injective (α := ℝ) hre_eq]

/-- **Unconditional eigenspace multiplicity invariance over `ℂ`**: for any saturated Frobenius
subalgebra `f ≤ sl n ℂ`, the dimensions of the principal eigenspaces are independent of `F`. -/
theorem finrank_principalEigenspace_eq_of_isSaturated_sl_complex {n : Type*} [Fintype n]
    [DecidableEq n] {f : LieSubalgebra ℂ (SpecialLinear.sl n ℂ)} (hf : f.IsSaturated)
    {F₁ F₂ : Dual ℂ f} (hF₁ : IsFrobeniusFunctional F₁) (hF₂ : IsFrobeniusFunctional F₂)
    (μ : ℂ) : finrank ℂ (principalEigenspace hF₁ μ) = finrank ℂ (principalEigenspace hF₂ μ) := by
  have hss₁ := (isSemisimple_ad_principalElement_of_isSaturated_sl hf hF₁).isFinitelySemisimple
  have hss₂ := (isSemisimple_ad_principalElement_of_isSaturated_sl hf hF₂).isFinitelySemisimple
  rw [principalEigenspace_def, principalEigenspace_def,
    ← hss₁.rootMultiplicity_charpoly μ, ← hss₂.rootMultiplicity_charpoly μ,
    charpoly_ad_principalElement_eq_of_isSaturated_sl_complex hf hF₁ hF₂]

/-- **Unconditional eigenvalue invariance over `ℂ`**: for any saturated Frobenius subalgebra
`f ≤ sl n ℂ`, the set of eigenvalues of `ad ℂ f (principalElement hF)` is independent of `F`. -/
theorem hasEigenvalue_ad_principalElement_iff_of_isSaturated_sl_complex {n : Type*} [Fintype n]
    [DecidableEq n] {f : LieSubalgebra ℂ (SpecialLinear.sl n ℂ)} (hf : f.IsSaturated)
    {F₁ F₂ : Dual ℂ f} (hF₁ : IsFrobeniusFunctional F₁) (hF₂ : IsFrobeniusFunctional F₂)
    (μ : ℂ) :
    Module.End.HasEigenvalue (ad ℂ f (principalElement hF₁)) μ ↔
      Module.End.HasEigenvalue (ad ℂ f (principalElement hF₂)) μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℂ), ← Module.finrank_pos_iff (R := ℂ),
    ← principalEigenspace_def hF₁, ← principalEigenspace_def hF₂,
    finrank_principalEigenspace_eq_of_isSaturated_sl_complex hf hF₁ hF₂ μ]

end SpectralInvarianceComplex

/-! ### Part 7: `[Nontrivial]` Non-Vacuity Witness on `AffineLine ℚ` -/

section AffineLineWitness
open TauCeti.LieAlgebra (AffineLine)

/-- On `AffineLine ℚ`, the positive principal subalgebra is nontrivial (contains `translation ℚ`)
while the negative principal subalgebra is trivial, witnessing `f₊ ≠ f₋`. -/
theorem principalPosSubalgebra_ne_bot_and_neg_eq_bot_affineLine :
    let hF := isFrobeniusFunctional_affineLineFrobeniusFunctional ℚ
    (principalPosSubalgebra ℚ hF).toSubmodule ≠ ⊥ ∧
      (principalNegSubalgebra ℚ hF).toSubmodule = ⊥ := by
  intro hF
  have hpe := principalElement_affineLineFrobeniusFunctional ℚ
  refine ⟨fun hbot ↦ ?_, by
    rw [principalNegSubalgebra_def, eq_bot_iff]; refine iSup₂_le fun μ hμ x hx ↦ ?_
    rw [mem_principalEigenspace_iff, hpe] at hx
    have h1 : (0 : ℚ) = μ * x.1 := by simpa using congrArg Prod.fst hx
    have h2 : x.2 = μ * x.2 := by simpa using congrArg Prod.snd hx
    rw [Submodule.mem_bot]; ext
    · exact (mul_eq_zero.mp h1.symm).resolve_left hμ.ne
    · exact (mul_eq_zero.mp (show (1 - μ) * x.2 = 0 by linear_combination h2)).resolve_left
        (sub_ne_zero.mpr (by linarith))⟩
  have htr : AffineLine.translation ℚ ∈ principalEigenspace hF 1 := by
    rw [mem_principalEigenspace_iff, hpe]; ext <;> simp
  have hmem := principalEigenspace_le_principalPosSubalgebra ℚ hF (zero_lt_one (α := ℚ)) htr
  rw [hbot, Submodule.mem_bot] at hmem; simpa using congrArg Prod.snd hmem

end AffineLineWitness
end LieAlgebra
