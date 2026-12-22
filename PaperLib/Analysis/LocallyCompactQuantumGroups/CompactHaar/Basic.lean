module

public import TauCeti.Algebra.Coalgebra.Star
public import TauCeti.Algebra.HopfAlgebra.Integral
public import TauCeti.Analysis.StarAlgebra.GNS.Basic

import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.InverseAntipode
import TauCeti.Algebra.HopfAlgebra.Star

/-!
# Two-Sided Invariant Integrals, Woronowicz Haar States, and Uniqueness

Following Dijkhuizen--Koornwinder, Van Daele, and Woronowicz, this module introduces the core
algebraic definitions and uniqueness theory for Haar states on complex Hopf $*$-algebras:

* Two-sided invariant integrals (`LinearMap.IsTwoSidedInvariantIntegral`), Woronowicz Haar states
  (`TauCeti.StarPositiveFunctional.IsHaarState`), algebraic compact quantum groups
  (`HopfAlgebra.HasHaarState`), and Kac-type antipodes (`HopfAlgebra.IsKacAntipode`).
* Hermitian adjoint functionals (`LinearMap.starDual`), antipode pullbacks of invariant integrals,
  convolution rigidity $(h_R \star h_L)(a) = h_L(a) h_R(1) = h_R(a) h_L(1)$, and automatic
  antipode invariance, two-sided invariance, and uniqueness of normalized one-sided invariant
  functionals and Haar states on Hopf $*$-algebras.

## Main declarations

* `LinearMap.IsTwoSidedInvariantIntegral`, `TauCeti.StarPositiveFunctional.IsHaarState`,
  `HopfAlgebra.HasHaarState`, `HopfAlgebra.IsKacAntipode`, `LinearMap.starDual`.
* `LinearMap.IsRightInvariantIntegral.comp_antipode_eq_self`,
  `LinearMap.IsRightInvariantIntegral.isTwoSidedInvariantIntegral_of_map_one`,
  `LinearMap.IsLeftInvariantIntegral.comp_antipode_eq_self`,
  `LinearMap.IsLeftInvariantIntegral.isTwoSidedInvariantIntegral_of_map_one`.
* `TauCeti.StarPositiveFunctional.IsHaarState.eq`,
  `TauCeti.StarPositiveFunctional.isHaarState_of_isRightInvariantIntegral`,
  `TauCeti.StarPositiveFunctional.isHaarState_of_isLeftInvariantIntegral`,
  `TauCeti.StarPositiveFunctional.IsHaarState.map_antipode`.
-/

@[expose] public section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv

/-! ### 1. Two-Sided Invariant Integrals, Haar States, and Kac Antipodes -/

namespace LinearMap

section Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- Two-sided invariance of an algebraic integral `h : A →ₗ[R] R` on a bialgebra: both
`(id ⊗ h) Δ(a) = h(a) 1` and `(h ⊗ id) Δ(a) = h(a) 1` hold for all `a : A`. -/
def IsTwoSidedInvariantIntegral (h : A →ₗ[R] R) : Prop :=
  h.IsLeftInvariantIntegral ∧ h.IsRightInvariantIntegral

/-- Definitional unfolding of `LinearMap.IsTwoSidedInvariantIntegral`. -/
theorem isTwoSidedInvariantIntegral_def (h : A →ₗ[R] R) :
    h.IsTwoSidedInvariantIntegral = (h.IsLeftInvariantIntegral ∧ h.IsRightInvariantIntegral) := rfl

/-- Equivalence characterization of `LinearMap.IsTwoSidedInvariantIntegral`. -/
@[simp, grind =]
theorem isTwoSidedInvariantIntegral_iff {h : A →ₗ[R] R} :
    h.IsTwoSidedInvariantIntegral ↔ h.IsLeftInvariantIntegral ∧ h.IsRightInvariantIntegral :=
  Iff.rfl

/-- Left-invariance projection from `LinearMap.IsTwoSidedInvariantIntegral`. -/
theorem IsTwoSidedInvariantIntegral.isLeftInvariantIntegral {h : A →ₗ[R] R}
    (hh : h.IsTwoSidedInvariantIntegral) : h.IsLeftInvariantIntegral := hh.1

/-- Right-invariance projection from `LinearMap.IsTwoSidedInvariantIntegral`. -/
theorem IsTwoSidedInvariantIntegral.isRightInvariantIntegral {h : A →ₗ[R] R}
    (hh : h.IsTwoSidedInvariantIntegral) : h.IsRightInvariantIntegral := hh.2

/-- The zero linear functional is a two-sided invariant integral. -/
theorem isTwoSidedInvariantIntegral_zero : (0 : A →ₗ[R] R).IsTwoSidedInvariantIntegral :=
  ⟨isLeftInvariantIntegral_iff.mpr fun _ ↦ by simp,
   isRightInvariantIntegral_iff.mpr fun _ ↦ by simp⟩

end Bialgebra

end LinearMap

namespace TauCeti.StarPositiveFunctional

section Bialgebra

variable {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A]

/-- A *Haar state* on a complex bialgebra with involution is an algebraically positive functional
`φ` satisfying `φ 1 = 1` whose underlying linear map is a two-sided invariant integral. -/
def IsHaarState (φ : StarPositiveFunctional A) : Prop :=
  φ 1 = 1 ∧ φ.toLinearMap.IsTwoSidedInvariantIntegral

/-- Definitional unfolding of `TauCeti.StarPositiveFunctional.IsHaarState`. -/
theorem isHaarState_def (φ : StarPositiveFunctional A) :
    φ.IsHaarState = (φ 1 = 1 ∧ φ.toLinearMap.IsTwoSidedInvariantIntegral) := rfl

/-- Equivalence characterization of `TauCeti.StarPositiveFunctional.IsHaarState`. -/
@[simp, grind =]
theorem isHaarState_iff {φ : StarPositiveFunctional A} :
    φ.IsHaarState ↔ φ 1 = 1 ∧ φ.toLinearMap.IsTwoSidedInvariantIntegral := Iff.rfl

namespace IsHaarState

variable {φ : StarPositiveFunctional A}

/-- Normalization `φ 1 = 1` of a Haar state. -/
theorem map_one (hφ : φ.IsHaarState) : φ 1 = 1 := hφ.1

/-- Two-sided invariance of the linear map underlying a Haar state. -/
theorem isTwoSidedInvariantIntegral (hφ : φ.IsHaarState) :
    φ.toLinearMap.IsTwoSidedInvariantIntegral := hφ.2

/-- Left-invariance of the linear map underlying a Haar state. -/
theorem isLeftInvariantIntegral (hφ : φ.IsHaarState) :
    φ.toLinearMap.IsLeftInvariantIntegral := hφ.2.1

/-- Right-invariance of the linear map underlying a Haar state. -/
theorem isRightInvariantIntegral (hφ : φ.IsHaarState) :
    φ.toLinearMap.IsRightInvariantIntegral := hφ.2.2

/-- The underlying linear map of any Haar state is nonzero. -/
theorem toLinearMap_ne_zero (hφ : φ.IsHaarState) : φ.toLinearMap ≠ 0 :=
  fun h0 ↦ one_ne_zero (hφ.map_one.symm.trans (LinearMap.congr_fun h0 1))

/-- Any Haar state is nonzero (`(φ : A → ℂ) ≠ 0`, and `A` is automatically nontrivial since
`φ 1 = 1 ≠ 0 = φ 0`). -/
theorem ne_zero (hφ : φ.IsHaarState) : (φ : A → ℂ) ≠ 0 :=
  fun h0 ↦ one_ne_zero (hφ.map_one.symm.trans (congrFun h0 1))

end IsHaarState

end Bialgebra

end TauCeti.StarPositiveFunctional

namespace HopfAlgebra

section HasHaarState

/-- Existence of a Haar state on a complex bialgebra with involution (`HopfAlgebra.HasHaarState A`).
On a complex Hopf `⋆`-algebra, this defines an *algebraic compact quantum group*. -/
def HasHaarState (A : Type*) [Ring A] [StarRing A] [Bialgebra ℂ A] : Prop :=
  ∃ φ : TauCeti.StarPositiveFunctional A, φ.IsHaarState

/-- Definitional unfolding of `HopfAlgebra.HasHaarState`. -/
theorem hasHaarState_def (A : Type*) [Ring A] [StarRing A] [Bialgebra ℂ A] :
    HasHaarState A = ∃ φ : TauCeti.StarPositiveFunctional A, φ.IsHaarState := rfl

/-- Equivalence characterization of `HopfAlgebra.HasHaarState`. -/
@[simp, grind =]
theorem hasHaarState_iff {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A] :
    HasHaarState A ↔ ∃ φ : TauCeti.StarPositiveFunctional A, φ.IsHaarState := Iff.rfl

end HasHaarState

section IsKacAntipode

/-- A Hopf algebra `A` over `R` has a *Kac-type* (involutive) antipode if `S(S(a)) = a` for all
`a : A`. -/
def IsKacAntipode (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A] : Prop :=
  ∀ a : A, antipode R (antipode R a) = a

/-- Definitional unfolding of `HopfAlgebra.IsKacAntipode`. -/
theorem isKacAntipode_def (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A] :
    IsKacAntipode R A = ∀ a : A, antipode R (antipode R a) = a := rfl

/-- Equivalence characterization of `HopfAlgebra.IsKacAntipode`. -/
@[simp, grind =]
theorem isKacAntipode_iff {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] :
    IsKacAntipode R A ↔ ∀ a : A, antipode R (antipode R a) = a := Iff.rfl

/-- Pointwise involutivity `S(S(a)) = a` under `HopfAlgebra.IsKacAntipode`. -/
theorem IsKacAntipode.antipode_antipode {R A : Type*} [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (hK : IsKacAntipode R A) (a : A) : antipode R (antipode R a) = a := hK a

/-- Every commutative Hopf algebra has an involutive antipode. -/
theorem IsKacAntipode.of_commSemiring (R A : Type*) [CommSemiring R] [CommSemiring A]
    [HopfAlgebra R A] : IsKacAntipode R A :=
  TauCeti.HopfAlgebra.antipode_antipode

end IsKacAntipode

end HopfAlgebra

/-! ### 2. Adjoint and Antipode Symmetries, Convolution Rigidity, and Haar Uniqueness -/

namespace LinearMap

section StarDual

variable {R A : Type*} [CommSemiring R] [StarRing R] [AddCommMonoid A] [StarAddMonoid A]
  [Module R A] [StarModule R A]

/-- The hermitian adjoint (conjugate-transpose) functional `h^*(a) = star (h (star a))` of an
`R`-linear functional `h : A →ₗ[R] R` on a `⋆`-module over a commutative `⋆`-semiring `R`. -/
def starDual (h : A →ₗ[R] R) : A →ₗ[R] R where
  toFun a := star (h (star a))
  map_add' a b := by simp
  map_smul' c a := by simp

/-- Pointwise evaluation of `LinearMap.starDual`. -/
@[simp, grind =]
theorem starDual_apply (h : A →ₗ[R] R) (a : A) : h.starDual a = star (h (star a)) := rfl

/-- Involutivity `h.starDual.starDual = h` of `LinearMap.starDual`. -/
@[simp, grind =]
theorem starDual_starDual (h : A →ₗ[R] R) : h.starDual.starDual = h := by ext a; simp

/-- The hermitian adjoint of the zero functional is zero. -/
@[simp, grind =]
theorem starDual_zero : (0 : A →ₗ[R] R).starDual = 0 := by ext a; simp

end StarDual

end LinearMap

namespace TauCeti.StarPositiveFunctional

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Every algebraically positive linear functional on a unital complex `⋆`-algebra is equal to its
hermitian adjoint functional `starDual`. -/
@[simp, grind =]
theorem starDual_toLinearMap (φ : StarPositiveFunctional A) :
    φ.toLinearMap.starDual = φ.toLinearMap := by ext a; simp

end TauCeti.StarPositiveFunctional

namespace LinearMap

section StarBialgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
  [Bialgebra R A] [StarModule R A] [TauCeti.StarCoalgebra R A]

/-- Right invariance of an algebraic integral is preserved under `LinearMap.starDual`. -/
theorem IsRightInvariantIntegral.starDual {h : A →ₗ[R] R}
    (hh : h.IsRightInvariantIntegral) : h.starDual.IsRightInvariantIntegral := by
  rw [isRightInvariantIntegral_iff]; intro a
  let r := ℛ R a
  have h1 := congrArg star (hh.sum_smul r.star)
  simp only [star_sum, star_smul, star_one, Coalgebra.Repr.star_index,
    Coalgebra.Repr.star_left, Coalgebra.Repr.star_right, star_star] at h1
  simpa [← r.eq, map_sum] using h1

/-- `h.starDual` is right-invariant if and only if `h` is right-invariant. -/
@[simp, grind =]
theorem isRightInvariantIntegral_starDual_iff {h : A →ₗ[R] R} :
    h.starDual.IsRightInvariantIntegral ↔ h.IsRightInvariantIntegral :=
  ⟨fun hh ↦ h.starDual_starDual ▸ hh.starDual, IsRightInvariantIntegral.starDual⟩

/-- Left invariance of an algebraic integral is preserved under `LinearMap.starDual`. -/
theorem IsLeftInvariantIntegral.starDual {h : A →ₗ[R] R}
    (hh : h.IsLeftInvariantIntegral) : h.starDual.IsLeftInvariantIntegral := by
  rw [isLeftInvariantIntegral_iff]; intro a
  let r := ℛ R a
  have h1 := congrArg star (hh.sum_smul r.star)
  simp only [star_sum, star_smul, star_one, Coalgebra.Repr.star_index,
    Coalgebra.Repr.star_left, Coalgebra.Repr.star_right, star_star] at h1
  simpa [← r.eq, map_sum] using h1

/-- `h.starDual` is left-invariant if and only if `h` is left-invariant. -/
@[simp, grind =]
theorem isLeftInvariantIntegral_starDual_iff {h : A →ₗ[R] R} :
    h.starDual.IsLeftInvariantIntegral ↔ h.IsLeftInvariantIntegral :=
  ⟨fun hh ↦ h.starDual_starDual ▸ hh.starDual, IsLeftInvariantIntegral.starDual⟩

/-- Two-sided invariance is preserved under `LinearMap.starDual`. -/
theorem IsTwoSidedInvariantIntegral.starDual {h : A →ₗ[R] R}
    (hh : h.IsTwoSidedInvariantIntegral) : h.starDual.IsTwoSidedInvariantIntegral :=
  ⟨hh.1.starDual, hh.2.starDual⟩

/-- `h.starDual` is two-sided invariant if and only if `h` is two-sided invariant. -/
theorem isTwoSidedInvariantIntegral_starDual_iff {h : A →ₗ[R] R} :
    h.starDual.IsTwoSidedInvariantIntegral ↔ h.IsTwoSidedInvariantIntegral := by simp

end StarBialgebra

private lemma comul_antipode_sum {R A ι : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
    {a : A} (r : Coalgebra.Repr R a ι) :
    Coalgebra.comul (R := R) (antipode R a) =
      ∑ i ∈ r.index, antipode R (r.right i) ⊗ₜ[R] antipode R (r.left i) := by
  rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← r.eq, map_sum]; simp

section AntipodeSymmetry

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
  [HopfAlgebra R A] [StarModule R A] [TauCeti.StarCoalgebra R A]

/-- On a Hopf `⋆`-algebra, `h ∘ S` is left-invariant if and only if `h` is right-invariant. -/
@[simp, grind =]
theorem isLeftInvariantIntegral_comp_antipode_iff {h : A →ₗ[R] R} :
    (h.comp (HopfAlgebra.antipode R)).IsLeftInvariantIntegral ↔ h.IsRightInvariantIntegral := by
  refine ⟨fun hh ↦ isRightInvariantIntegral_iff.mpr fun a ↦ ?_,
    IsRightInvariantIntegral.comp_antipode⟩
  let b := TauCeti.HopfAlgebra.inverseAntipode (R := R) TauCeti.HopfAlgebra.antipode_bijective a
  have hb : antipode R b = a :=
    TauCeti.HopfAlgebra.antipode_inverseAntipode TauCeti.HopfAlgebra.antipode_bijective a
  let r := ℛ R b
  have h1 := congrArg (HopfAlgebra.antipode R) (hh.sum_smul r)
  simp only [LinearMap.comp_apply, map_sum, map_smul, antipode_one, hb] at h1
  simpa [← hb, comul_antipode_sum r, map_sum] using h1

/-- On a Hopf algebra, `h ∘ S` is right-invariant if and only if `h` is left-invariant. -/
@[simp, grind =]
theorem isRightInvariantIntegral_comp_antipode_iff {h : A →ₗ[R] R} :
    (h.comp (HopfAlgebra.antipode R)).IsRightInvariantIntegral ↔ h.IsLeftInvariantIntegral := by
  refine ⟨fun hh ↦ isLeftInvariantIntegral_iff.mpr fun a ↦ ?_,
    IsLeftInvariantIntegral.comp_antipode⟩
  let b := TauCeti.HopfAlgebra.inverseAntipode (R := R) TauCeti.HopfAlgebra.antipode_bijective a
  have hb : antipode R b = a :=
    TauCeti.HopfAlgebra.antipode_inverseAntipode TauCeti.HopfAlgebra.antipode_bijective a
  let r := ℛ R b
  have h1 := congrArg (HopfAlgebra.antipode R) (hh.sum_smul r)
  simp only [LinearMap.comp_apply, map_sum, map_smul, antipode_one, hb] at h1
  simpa [← hb, comul_antipode_sum r, map_sum] using h1

end AntipodeSymmetry

section ConvolutionRigidity

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- Convolution of an arbitrary functional `hR` on the left with a left-invariant integral `hL` on
the right evaluates at `a` to `hL a * hR 1`. -/
theorem IsLeftInvariantIntegral.convMul_apply {hL : A →ₗ[R] R}
    (hhL : hL.IsLeftInvariantIntegral) (hR : A →ₗ[R] R) (a : A) :
    (toConv hR * toConv hL).ofConv a = hL a * hR 1 := by
  let r := ℛ R a
  have h1 := congrArg hR (hhL.sum_smul r)
  rw [map_sum, map_smul, smul_eq_mul] at h1
  simpa [r.convMul_apply, mul_comm] using h1

/-- Convolution of a right-invariant integral `hR` on the left with an arbitrary functional `hL` on
the right evaluates at `a` to `hR a * hL 1`. -/
theorem IsRightInvariantIntegral.convMul_apply {hR : A →ₗ[R] R}
    (hhR : hR.IsRightInvariantIntegral) (hL : A →ₗ[R] R) (a : A) :
    (toConv hR * toConv hL).ofConv a = hR a * hL 1 := by
  let r := ℛ R a
  have h1 := congrArg hL (hhR.sum_smul r)
  rw [map_sum, map_smul, smul_eq_mul] at h1
  simpa [r.convMul_apply] using h1

end ConvolutionRigidity

section NormalizedUniqueness

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- Every normalized (`h 1 = 1`) right-invariant integral on a Hopf algebra is antipode
invariant (`h ∘ S = h`). -/
theorem IsRightInvariantIntegral.comp_antipode_eq_self {h : A →ₗ[R] R}
    (hh : h.IsRightInvariantIntegral) (h1 : h 1 = 1) :
    h.comp (HopfAlgebra.antipode R) = h := by
  ext a; exact hh.map_antipode h1 a

/-- Every normalized (`h 1 = 1`) right-invariant integral on a Hopf algebra is automatically
two-sided invariant. -/
theorem IsRightInvariantIntegral.isTwoSidedInvariantIntegral_of_map_one {h : A →ₗ[R] R}
    (hh : h.IsRightInvariantIntegral) (h1 : h 1 = 1) : h.IsTwoSidedInvariantIntegral :=
  ⟨hh.isLeftInvariantIntegral h1, hh⟩

/-- Every normalized (`h 1 = 1`) left-invariant integral on a Hopf algebra is antipode
invariant (`h ∘ S = h`). -/
theorem IsLeftInvariantIntegral.comp_antipode_eq_self {h : A →ₗ[R] R}
    (hh : h.IsLeftInvariantIntegral) (h1 : h 1 = 1) :
    h.comp (HopfAlgebra.antipode R) = h := by
  ext a; exact hh.map_antipode h1 a

/-- Every normalized (`h 1 = 1`) left-invariant integral on a Hopf algebra is automatically
two-sided invariant. -/
theorem IsLeftInvariantIntegral.isTwoSidedInvariantIntegral_of_map_one {h : A →ₗ[R] R}
    (hh : h.IsLeftInvariantIntegral) (h1 : h 1 = 1) : h.IsTwoSidedInvariantIntegral :=
  ⟨hh, hh.isRightInvariantIntegral h1⟩

/-- Uniqueness of normalized right-invariant integrals on a Hopf algebra. -/
theorem IsRightInvariantIntegral.eq_of_map_one {h₁ h₂ : A →ₗ[R] R}
    (hh₁ : h₁.IsRightInvariantIntegral) (hh₂ : h₂.IsRightInvariantIntegral)
    (h1₁ : h₁ 1 = 1) (h1₂ : h₂ 1 = 1) : h₁ = h₂ :=
  ((hh₂.isLeftInvariantIntegral h1₂).eq_of_isRightInvariantIntegral hh₁ h1₂ h1₁).symm

/-- Uniqueness of normalized left-invariant integrals on a Hopf algebra. -/
theorem IsLeftInvariantIntegral.eq_of_map_one {h₁ h₂ : A →ₗ[R] R}
    (hh₁ : h₁.IsLeftInvariantIntegral) (hh₂ : h₂.IsLeftInvariantIntegral)
    (h1₁ : h₁ 1 = 1) (h1₂ : h₂ 1 = 1) : h₁ = h₂ :=
  hh₁.eq_of_isRightInvariantIntegral (hh₂.isRightInvariantIntegral h1₂) h1₁ h1₂

end NormalizedUniqueness

end LinearMap

namespace TauCeti.StarPositiveFunctional

section HaarBialgebraUniqueness

variable {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A]

/-- **Uniqueness of the Woronowicz Haar state**: any two Haar states on a complex bialgebra with
involution are equal. -/
theorem IsHaarState.eq {φ ψ : StarPositiveFunctional A}
    (hφ : φ.IsHaarState) (hψ : ψ.IsHaarState) : φ = ψ := by
  have hlin : φ.toLinearMap = ψ.toLinearMap :=
    (hψ.isLeftInvariantIntegral.eq_of_isRightInvariantIntegral
      hφ.isRightInvariantIntegral hψ.map_one hφ.map_one).symm
  exact ext fun a ↦ LinearMap.congr_fun hlin a

end HaarBialgebraUniqueness

section HaarUpgrade

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]

/-- Any algebraically positive normalized right-invariant integral on a complex Hopf `⋆`-algebra is
automatically a two-sided Haar state. -/
theorem isHaarState_of_isRightInvariantIntegral {φ : StarPositiveFunctional A}
    (h1 : φ 1 = 1) (hR : φ.toLinearMap.IsRightInvariantIntegral) : φ.IsHaarState :=
  ⟨h1, hR.isTwoSidedInvariantIntegral_of_map_one h1⟩

/-- Any algebraically positive normalized left-invariant integral on a complex Hopf `⋆`-algebra is
automatically a two-sided Haar state. -/
theorem isHaarState_of_isLeftInvariantIntegral {φ : StarPositiveFunctional A}
    (h1 : φ 1 = 1) (hL : φ.toLinearMap.IsLeftInvariantIntegral) : φ.IsHaarState :=
  ⟨h1, hL.isTwoSidedInvariantIntegral_of_map_one h1⟩

/-- Every Haar state on a complex Hopf `⋆`-algebra is invariant under the antipode:
`φ (S a) = φ a`. -/
theorem IsHaarState.map_antipode {φ : StarPositiveFunctional A}
    (hφ : φ.IsHaarState) (a : A) : φ (antipode ℂ a) = φ a :=
  hφ.isRightInvariantIntegral.map_antipode hφ.map_one a

end HaarUpgrade

end TauCeti.StarPositiveFunctional

end
