module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.KrullDimension.PowerSeries
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.NonLocalRing
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Krull Dimension and Maximal Spectra of Formal Power Series Rings

Let `R` be a commutative ring, let `R⟦X⟧` (`PowerSeries R`) be the formal power series ring in one
indeterminate with constant-coefficient homomorphism `PowerSeries.constantCoeff : R⟦X⟧ →+* R`, and
for any index type `σ` let `MvPowerSeries σ R` be the multivariate formal power series ring with
constant-coefficient homomorphism `MvPowerSeries.constantCoeff : MvPowerSeries σ R →+* R`.

This module develops the Jacobson radical, maximal spectrum, unconditional Krull dimension lower
bounds and infinite-variable dimension, and exact Krull dimension and maximal-ideal height formulas
for univariate and multivariate formal power series rings over general (not necessarily local)
Noetherian commutative rings:

* **Local constant-coefficient maps and Jacobson radicals**: over any ring `R`, the constant-term
  homomorphism `MvPowerSeries.constantCoeff : MvPowerSeries σ R →+* R` is surjective and reflects
  units (`MvPowerSeries.isLocalHom_constantCoeff`), so its kernel lies in the Jacobson radical
  `Ring.jacobson (MvPowerSeries σ R)` (`MvPowerSeries.ker_constantCoeff_le_jacobson`). In
  particular, every coordinate indeterminate `MvPowerSeries.X s` lies in
  `Ring.jacobson (MvPowerSeries σ R)` (`MvPowerSeries.X_mem_jacobson`) and `PowerSeries.X` lies in
  `Ring.jacobson R⟦X⟧` (`PowerSeries.X_mem_jacobson`).
* **Maximal ideals and maximal spectrum bijections**: every maximal ideal of `MvPowerSeries σ R`
  contains `RingHom.ker MvPowerSeries.constantCoeff`, and contraction and extension along
  `MvPowerSeries.constantCoeff` establish an explicit bijection
  `MvPowerSeries.maximalSpectrumEquiv σ R : MaximalSpectrum R ≃ MaximalSpectrum (MvPowerSeries σ R)`
  (and `PowerSeries.maximalSpectrumEquiv R : MaximalSpectrum R ≃ MaximalSpectrum R⟦X⟧` in one
  variable). Moreover, for every ideal `I : Ideal R`,
  `I.comap PowerSeries.constantCoeff = I.map PowerSeries.C ⊔ Ideal.span {PowerSeries.X}`
  (`PowerSeries.comap_constantCoeff_eq_map_C_sup_span_X`), identifying the maximal ideals of `R⟦X⟧`
  explicitly as `m.map PowerSeries.C ⊔ Ideal.span {PowerSeries.X}` for maximal ideals `m` of `R`.
* **Unconditional lower bounds and infinite-variable dimension**: over an arbitrary commutative ring
  `R` (not assumed Noetherian), `ringKrullDim R + Nat.card σ ≤ ringKrullDim (MvPowerSeries σ R)` for
  finite `σ` (`MvPowerSeries.ringKrullDim_add_natCard_le`),
  `ringKrullDim R + ENat.card σ ≤ ringKrullDim (MvPowerSeries σ R)` for arbitrary `σ`
  (`MvPowerSeries.ringKrullDim_add_enatCard_le`), and `ringKrullDim (MvPowerSeries σ R) = ⊤`
  whenever `R` is nontrivial and `σ` is infinite (`MvPowerSeries.ringKrullDim_eq_top_of_infinite`).
* **Exact Krull dimension and maximal heights over general Noetherian rings**: over any Noetherian
  commutative ring `R` (without assuming `IsLocalRing R`), `ringKrullDim R⟦X⟧ = ringKrullDim R + 1`
  (`PowerSeries.ringKrullDim_of_isNoetherianRing`),
  `ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Nat.card σ` for finite `σ`
  (`MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite`), and
  `ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + ENat.card σ` unconditionally
  (`MvPowerSeries.ringKrullDim_of_isNoetherianRing`), preserving `FiniteRingKrullDim` for finite
  `σ`. Every ideal `I` of `R` (and in particular every maximal ideal `m` of `R`) satisfies
  `(I.comap MvPowerSeries.constantCoeff).height = I.height + Nat.card σ`
  (`MvPowerSeries.height_comap_constantCoeff`, `MvPowerSeries.height_maximalSpectrumEquiv_asIdeal`),
  and every maximal ideal `M` of `MvPowerSeries σ R` satisfies
  `M.height = (M.map MvPowerSeries.constantCoeff).height + Nat.card σ`
  (`MvPowerSeries.height_eq_height_map_constantCoeff_add_natCard`).
* **Regular local rings, field and discrete valuation ring specializations, and concrete
  witnesses**: `MvPowerSeries σ R` is a regular local ring whenever `R` is a regular local ring and
  `σ` is finite (`MvPowerSeries.instIsRegularLocalRing`), has Krull dimension `Nat.card σ` over any
  field `k` (`MvPowerSeries.ringKrullDim_of_field`) and `Nat.card σ + 1` over any discrete valuation
  ring (`MvPowerSeries.ringKrullDim_of_isDiscreteValuationRing`), and concrete witnesses verify
  `¬ IsLocalRing ℤ`, `ringKrullDim ℤ⟦X⟧ = 2`, and `ringKrullDim (MvPowerSeries (Fin 2) ℚ) = 2`.

## Main declarations

* `MvPowerSeries.constantCoeff_surjective`, `MvPowerSeries.isLocalHom_constantCoeff`,
  `MvPowerSeries.ker_constantCoeff_le_jacobson`, `MvPowerSeries.X_mem_jacobson`,
  `PowerSeries.ker_constantCoeff_le_jacobson`, `PowerSeries.X_mem_jacobson`: local homomorphism
  property of `constantCoeff` and Jacobson radical membership of power series indeterminates.
* `MvPowerSeries.ker_constantCoeff_le_of_isMaximal`,
  `MvPowerSeries.comap_map_constantCoeff_of_isMaximal`,
  `MvPowerSeries.isMaximal_comap_constantCoeff_iff`, `MvPowerSeries.maximalSpectrumEquiv`,
  `PowerSeries.comap_constantCoeff_eq_map_C_sup_span_X`,
  `PowerSeries.eq_map_C_sup_span_X_of_isMaximal`, `PowerSeries.isMaximal_iff_exists_isMaximal`,
  `PowerSeries.maximalSpectrumEquiv`: maximal ideal characterizations and maximal spectrum
  equivalences for multivariate and univariate power series rings.
* `MvPowerSeries.ringKrullDim_of_isEmpty`, `MvPowerSeries.ringKrullDim_add_natCard_le`,
  `MvPowerSeries.ringKrullDim_eq_top_of_infinite`, `MvPowerSeries.ringKrullDim_add_enatCard_le`:
  unconditional Krull dimension lower bounds and infinite-variable dimension.
* `PowerSeries.ringKrullDim_of_isNoetherianRing`, `PowerSeries.finiteRingKrullDim`,
  `MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite`,
  `MvPowerSeries.ringKrullDim_of_isNoetherianRing`, `MvPowerSeries.finiteRingKrullDim`: exact Krull
  dimension formulas over general Noetherian commutative rings and `FiniteRingKrullDim` instances.
* `PowerSeries.height_comap_constantCoeff`, `PowerSeries.height_maximalSpectrumEquiv_asIdeal`,
  `PowerSeries.height_eq_height_map_constantCoeff_add_one`,
  `MvPowerSeries.height_comap_constantCoeff`, `MvPowerSeries.height_maximalSpectrumEquiv_asIdeal`,
  `MvPowerSeries.height_eq_height_map_constantCoeff_add_natCard`: ideal and maximal-ideal height
  formulas in univariate and multivariate Noetherian power series rings.
* `MvPowerSeries.instIsRegularLocalRing`, `MvPowerSeries.ringKrullDim_of_field`,
  `MvPowerSeries.ringKrullDim_of_isDiscreteValuationRing`, `PowerSeries.not_isLocalRing_int`,
  `PowerSeries.not_isLocalRing_int_powerSeries`, `PowerSeries.ringKrullDim_int`,
  `MvPowerSeries.ringKrullDim_fin_two_rat`, `MvPowerSeries.ringKrullDim_nat_rat`: multivariate
  regular local ring preservation, field and
  discrete valuation ring dimension formulas, and concrete non-vacuity witnesses.
-/

public section

/-! ### Local constant-coefficient homomorphism and Jacobson radical -/

namespace MvPowerSeries

section Semiring

variable {σ R : Type*} [Semiring R]

/-- Over a subsingleton semiring `R`, `MvPowerSeries σ R` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (MvPowerSeries σ R) :=
  ⟨fun f g ↦ ext fun n ↦ Subsingleton.elim (coeff n f) (coeff n g)⟩

/-- Over any semiring `R` and variable index type `σ`, the constant-coefficient homomorphism
`MvPowerSeries.constantCoeff : MvPowerSeries σ R →+* R` is surjective. -/
theorem constantCoeff_surjective :
    Function.Surjective (constantCoeff (σ := σ) (R := R)) :=
  fun r ↦ ⟨C r, constantCoeff_C r⟩

end Semiring

section Ring

variable {σ R : Type*} [Ring R]

/-- Over any ring `R` and variable index type `σ`, the constant-coefficient homomorphism
`MvPowerSeries.constantCoeff : MvPowerSeries σ R →+* R` is a local homomorphism: a formal power
series is a unit if and only if its constant term is a unit in `R`. -/
instance isLocalHom_constantCoeff :
    IsLocalHom (constantCoeff (σ := σ) (R := R)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.mpr⟩

/-- Over any ring `R` and variable index type `σ`, the kernel of `MvPowerSeries.constantCoeff` is
contained in the Jacobson radical `Ring.jacobson (MvPowerSeries σ R)`. -/
theorem ker_constantCoeff_le_jacobson :
    RingHom.ker (constantCoeff (σ := σ) (R := R)) ≤ Ring.jacobson (MvPowerSeries σ R) :=
  fun f hf ↦ TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun g ↦ by
    rw [RingHom.mem_ker] at hf
    exact isUnit_iff_constantCoeff.mpr (by simp [hf])

/-- Any multivariate formal power series with vanishing constant term belongs to the Jacobson
radical `Ring.jacobson (MvPowerSeries σ R)`. -/
theorem mem_jacobson_of_constantCoeff_eq_zero {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) :
    f ∈ Ring.jacobson (MvPowerSeries σ R) :=
  ker_constantCoeff_le_jacobson (RingHom.mem_ker.mpr hf)

/-- Every coordinate indeterminate `MvPowerSeries.X s` lies in the Jacobson radical
`Ring.jacobson (MvPowerSeries σ R)`. -/
theorem X_mem_jacobson (s : σ) :
    (X s : MvPowerSeries σ R) ∈ Ring.jacobson (MvPowerSeries σ R) :=
  mem_jacobson_of_constantCoeff_eq_zero (constantCoeff_X s)

end Ring

end MvPowerSeries

namespace PowerSeries

section Ring

variable {R : Type*} [Ring R]

/-- Over any ring `R`, the kernel of `PowerSeries.constantCoeff : R⟦X⟧ →+* R` is contained in the
Jacobson radical `Ring.jacobson R⟦X⟧`. -/
theorem ker_constantCoeff_le_jacobson :
    RingHom.ker (constantCoeff (R := R)) ≤ Ring.jacobson R⟦X⟧ :=
  MvPowerSeries.ker_constantCoeff_le_jacobson

/-- Over any ring `R`, the univariate formal power series indeterminate `PowerSeries.X` lies in the
Jacobson radical `Ring.jacobson R⟦X⟧`. -/
theorem X_mem_jacobson : (X : R⟦X⟧) ∈ Ring.jacobson R⟦X⟧ :=
  MvPowerSeries.X_mem_jacobson ()

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, the principal ideal `Ideal.span {PowerSeries.X}` of `R⟦X⟧` is
contained in `Ring.jacobson R⟦X⟧`. -/
theorem span_X_le_jacobson :
    Ideal.span {(X : R⟦X⟧)} ≤ Ring.jacobson R⟦X⟧ :=
  PowerSeries.ker_constantCoeff (R := R) ▸ ker_constantCoeff_le_jacobson

end CommRing

end PowerSeries

/-! ### Maximal ideals and maximal spectrum equivalences -/

namespace MvPowerSeries

section MaximalSpectrum

variable {σ R : Type*} [CommRing R]

/-- Every maximal ideal `M` of `MvPowerSeries σ R` contains the kernel of
`MvPowerSeries.constantCoeff`. -/
theorem ker_constantCoeff_le_of_isMaximal (M : Ideal (MvPowerSeries σ R)) [hM : M.IsMaximal] :
    RingHom.ker (constantCoeff (σ := σ) (R := R)) ≤ M :=
  ker_constantCoeff_le_jacobson.trans <| by
    rw [← Ideal.jacobson_bot]
    exact sInf_le ⟨bot_le, hM⟩

/-- Every maximal ideal `M` of `MvPowerSeries σ R` is the preimage under `constantCoeff` of its
image `M.map constantCoeff` in `R`. -/
@[simp]
theorem comap_map_constantCoeff_of_isMaximal (M : Ideal (MvPowerSeries σ R)) [M.IsMaximal] :
    (M.map (constantCoeff (σ := σ) (R := R))).comap (constantCoeff (σ := σ) (R := R)) = M := by
  rw [Ideal.comap_map_of_surjective (constantCoeff (σ := σ) (R := R)) constantCoeff_surjective,
    ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (ker_constantCoeff_le_of_isMaximal M)]

/-- For any maximal ideal `M` of `MvPowerSeries σ R`, its image `M.map constantCoeff` is a maximal
ideal of `R`. -/
theorem isMaximal_map_constantCoeff (M : Ideal (MvPowerSeries σ R)) [M.IsMaximal] :
    (M.map (constantCoeff (σ := σ) (R := R))).IsMaximal :=
  Ideal.IsMaximal.map_of_surjective_of_ker_le constantCoeff_surjective
    (ker_constantCoeff_le_of_isMaximal M)

/-- An ideal `I` of `R` is maximal if and only if its preimage `I.comap constantCoeff` is a maximal
ideal of `MvPowerSeries σ R`. -/
@[simp]
theorem isMaximal_comap_constantCoeff_iff {I : Ideal R} :
    (I.comap (constantCoeff (σ := σ) (R := R))).IsMaximal ↔ I.IsMaximal := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ Ideal.comap_isMaximal_of_surjective _ constantCoeff_surjective⟩
  have hmap := isMaximal_map_constantCoeff (I.comap (constantCoeff (σ := σ) (R := R)))
  rwa [Ideal.map_comap_of_surjective constantCoeff constantCoeff_surjective] at hmap

variable (σ R) in
/-- Contraction `m ↦ m.comap constantCoeff` and extension `M ↦ M.map constantCoeff` along the
constant-coefficient homomorphism define a bijection between the maximal spectrum of `R` and the
maximal spectrum of `MvPowerSeries σ R`. -/
noncomputable def maximalSpectrumEquiv :
    MaximalSpectrum R ≃ MaximalSpectrum (MvPowerSeries σ R) where
  toFun m := ⟨m.asIdeal.comap constantCoeff,
    Ideal.comap_isMaximal_of_surjective _ constantCoeff_surjective⟩
  invFun M := ⟨M.asIdeal.map constantCoeff, isMaximal_map_constantCoeff M.asIdeal⟩
  left_inv m := MaximalSpectrum.ext <|
    Ideal.map_comap_of_surjective constantCoeff constantCoeff_surjective m.asIdeal
  right_inv M := MaximalSpectrum.ext <| comap_map_constantCoeff_of_isMaximal M.asIdeal

/-- Definitional formula for `MvPowerSeries.maximalSpectrumEquiv σ R` on `m : MaximalSpectrum R`. -/
theorem maximalSpectrumEquiv_def (m : MaximalSpectrum R) :
    maximalSpectrumEquiv σ R m =
      ⟨m.asIdeal.comap constantCoeff,
        Ideal.comap_isMaximal_of_surjective _ constantCoeff_surjective⟩ := by
  rfl

/-- The underlying maximal ideal of `MvPowerSeries.maximalSpectrumEquiv σ R m` is the preimage
`m.asIdeal.comap MvPowerSeries.constantCoeff`. -/
@[simp, grind =]
theorem maximalSpectrumEquiv_apply_asIdeal (m : MaximalSpectrum R) :
    (maximalSpectrumEquiv σ R m).asIdeal = m.asIdeal.comap constantCoeff := by
  rfl

/-- The underlying maximal ideal of `(MvPowerSeries.maximalSpectrumEquiv σ R).symm M` is the image
`M.asIdeal.map MvPowerSeries.constantCoeff`. -/
@[simp, grind =]
theorem maximalSpectrumEquiv_symm_apply_asIdeal (M : MaximalSpectrum (MvPowerSeries σ R)) :
    ((maximalSpectrumEquiv σ R).symm M).asIdeal = M.asIdeal.map constantCoeff := by
  rfl

/-- Contraction along `MvPowerSeries.constantCoeff` preserves and reflects ideal inclusion on
`MaximalSpectrum R` (where maximal ideals are incomparable, so `≤` coincides with equality). -/
theorem maximalSpectrumEquiv_asIdeal_le_iff {m₁ m₂ : MaximalSpectrum R} :
    (maximalSpectrumEquiv σ R m₁).asIdeal ≤ (maximalSpectrumEquiv σ R m₂).asIdeal ↔
      m₁.asIdeal ≤ m₂.asIdeal := by
  refine ⟨fun h ↦ ?_, Ideal.comap_mono⟩
  rw [← Ideal.map_comap_of_surjective (constantCoeff (σ := σ) (R := R)) constantCoeff_surjective
      m₁.asIdeal,
    ← Ideal.map_comap_of_surjective (constantCoeff (σ := σ) (R := R)) constantCoeff_surjective
      m₂.asIdeal]
  exact Ideal.map_mono h

end MaximalSpectrum

end MvPowerSeries

namespace PowerSeries

section MaximalSpectrum

/-- For every ideal `I` of a semiring `R`, the preimage of `I` under
`PowerSeries.constantCoeff : R⟦X⟧ →+* R` is `I.map PowerSeries.C ⊔ Ideal.span {PowerSeries.X}`. -/
theorem comap_constantCoeff_eq_map_C_sup_span_X {R : Type*} [Semiring R] (I : Ideal R) :
    I.comap (constantCoeff (R := R)) = I.map C ⊔ Ideal.span {(X : R⟦X⟧)} := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le ?_ ?_)
  · rw [Ideal.mem_comap] at hf
    rw [f.eq_shift_mul_X_add_const, add_comm]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem C hf)
      (Submodule.mem_span_singleton.mpr ⟨mk fun p ↦ coeff (p + 1) f, rfl⟩)
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simpa using hr
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, constantCoeff_X]
    exact I.zero_mem

variable {R : Type*} [CommRing R]

/-- Every maximal ideal `M` of `R⟦X⟧` decomposes as `(M.map constantCoeff).map C ⊔ Ideal.span {X}`,
where `M.map constantCoeff` is a maximal ideal of `R`. -/
theorem eq_map_C_sup_span_X_of_isMaximal (M : Ideal R⟦X⟧) [M.IsMaximal] :
    M = (M.map constantCoeff).map C ⊔ Ideal.span {(X : R⟦X⟧)} := by
  conv_lhs => rw [← MvPowerSeries.comap_map_constantCoeff_of_isMaximal M]
  exact comap_constantCoeff_eq_map_C_sup_span_X (M.map constantCoeff)

/-- An ideal `M` of `R⟦X⟧` is maximal if and only if `M = m.map C ⊔ Ideal.span {X}` for some
maximal ideal `m` of `R`. -/
theorem isMaximal_iff_exists_isMaximal {M : Ideal R⟦X⟧} :
    M.IsMaximal ↔ ∃ m : Ideal R, m.IsMaximal ∧ M = m.map C ⊔ Ideal.span {(X : R⟦X⟧)} := by
  refine ⟨fun hM ↦ ⟨M.map constantCoeff, MvPowerSeries.isMaximal_map_constantCoeff M,
    eq_map_C_sup_span_X_of_isMaximal M⟩, ?_⟩
  rintro ⟨m, hm, rfl⟩
  rw [← comap_constantCoeff_eq_map_C_sup_span_X]
  exact Ideal.comap_isMaximal_of_surjective _ constantCoeff_surj

variable (R) in
/-- Contraction `m ↦ m.comap PowerSeries.constantCoeff` and extension
`M ↦ M.map PowerSeries.constantCoeff` establish a bijection between `MaximalSpectrum R` and
`MaximalSpectrum R⟦X⟧`. -/
noncomputable def maximalSpectrumEquiv : MaximalSpectrum R ≃ MaximalSpectrum R⟦X⟧ :=
  MvPowerSeries.maximalSpectrumEquiv Unit R

/-- Definitional formula for `PowerSeries.maximalSpectrumEquiv R` on `m : MaximalSpectrum R`. -/
theorem maximalSpectrumEquiv_def (m : MaximalSpectrum R) :
    maximalSpectrumEquiv R m =
      ⟨m.asIdeal.comap constantCoeff,
        Ideal.comap_isMaximal_of_surjective _ constantCoeff_surj⟩ := by
  rfl

/-- The underlying maximal ideal of `PowerSeries.maximalSpectrumEquiv R m` is the preimage
`m.asIdeal.comap PowerSeries.constantCoeff`. -/
@[simp, grind =]
theorem maximalSpectrumEquiv_apply_asIdeal (m : MaximalSpectrum R) :
    (maximalSpectrumEquiv R m).asIdeal = m.asIdeal.comap constantCoeff := by
  rfl

/-- The underlying maximal ideal of `(PowerSeries.maximalSpectrumEquiv R).symm M` is the image
`M.asIdeal.map PowerSeries.constantCoeff`. -/
@[simp, grind =]
theorem maximalSpectrumEquiv_symm_apply_asIdeal (M : MaximalSpectrum R⟦X⟧) :
    ((maximalSpectrumEquiv R).symm M).asIdeal = M.asIdeal.map constantCoeff := by
  rfl

/-- Contraction along `PowerSeries.constantCoeff` preserves and reflects ideal inclusion on
`MaximalSpectrum R`. -/
theorem maximalSpectrumEquiv_asIdeal_le_iff {m₁ m₂ : MaximalSpectrum R} :
    (maximalSpectrumEquiv R m₁).asIdeal ≤ (maximalSpectrumEquiv R m₂).asIdeal ↔
      m₁.asIdeal ≤ m₂.asIdeal :=
  MvPowerSeries.maximalSpectrumEquiv_asIdeal_le_iff

end MaximalSpectrum

end PowerSeries

/-! ### Unconditional Krull dimension lower bounds and infinite-variable dimension -/

namespace MvPowerSeries

section LowerBounds

variable {σ R : Type*} [CommRing R]

/-- Over any commutative ring `R`, a multivariate formal power series ring in an empty index type
has the same Krull dimension as `R`. -/
@[simp]
theorem ringKrullDim_of_isEmpty [IsEmpty σ] :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R :=
  ringKrullDim_eq_of_ringEquiv (isEmptyEquiv σ R).toRingEquiv

/-- Over an arbitrary commutative ring `R` (not assumed Noetherian) and finite index type `σ`,
`ringKrullDim R + Nat.card σ ≤ ringKrullDim (MvPowerSeries σ R)`. -/
theorem ringKrullDim_add_natCard_le [Finite σ] :
    ringKrullDim R + Nat.card σ ≤ ringKrullDim (MvPowerSeries σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    convert ← ih using 1
    · rw [Nat.card_congr e]
    · exact ringKrullDim_eq_of_ringEquiv (renameEquiv R e).toRingEquiv
  | h_empty => simp
  | h_option ih =>
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
      ← add_assoc] at ih ⊢
    grw [ih, ringKrullDim_succ_le_ringKrullDim_powerseries]
    exact (ringKrullDim_eq_of_ringEquiv (optionEquivLeft _ R).toRingEquiv).ge

/-- Over a nontrivial commutative ring `R`, the formal power series ring `MvPowerSeries σ R` in an
infinite index type `σ` has infinite Krull dimension (`⊤`). -/
@[simp]
theorem ringKrullDim_eq_top_of_infinite [Nontrivial R] [Infinite σ] :
    ringKrullDim (MvPowerSeries σ R) = ⊤ := by
  rw [ENat.WithBot.eq_top_iff_forall_ge]
  intro n
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq σ n
  let e : (s : Type _) ↪ σ := Function.Embedding.subtype (· ∈ s)
  have hsurj : Function.Surjective (killCompl (R := R) e).toRingHom :=
    fun p ↦ ⟨rename e p, killCompl_rename_app p⟩
  refine le_trans ?_ (ringKrullDim_le_of_surjective _ hsurj)
  refine le_trans ?_ (ringKrullDim_add_natCard_le (σ := s) (R := R))
  have hc : Nat.card (s : Type _) = n := by simpa using hs
  rw [hc]
  exact WithBot.le_add_self Order.bot_lt_krullDim.ne' _

/-- Over an arbitrary commutative ring `R` and arbitrary index type `σ`,
`ringKrullDim R + ENat.card σ ≤ ringKrullDim (MvPowerSeries σ R)`. -/
theorem ringKrullDim_add_enatCard_le :
    ringKrullDim R + ENat.card σ ≤ ringKrullDim (MvPowerSeries σ R) := by
  nontriviality R
  cases finite_or_infinite σ
  · rw [ENat.card_eq_coe_natCard]
    push_cast
    exact ringKrullDim_add_natCard_le
  · simp [ringKrullDim_eq_top_of_infinite]

end LowerBounds

end MvPowerSeries

/-! ### Exact Krull dimension and maximal ideal heights over general Noetherian rings -/

namespace PowerSeries

section Noetherian

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- If `R` is a Noetherian commutative ring of finite Krull dimension, then `R⟦X⟧` also has finite
Krull dimension. -/
instance finiteRingKrullDim [FiniteRingKrullDim R] : FiniteRingKrullDim R⟦X⟧ := by
  have hdim := ringKrullDim_of_isNoetherianRing (R := R)
  have htop := ringKrullDim_ne_top (R := R)
  lift ringKrullDim R to ℕ∞ using ringKrullDim_ne_bot with d hd
  lift d to ℕ using by simpa [← hd] using htop with k hk
  exact .of_ringKrullDim_eq_natCast (n := k + 1) (by rw [hdim]; norm_cast)

/-- Over any Noetherian commutative ring `R`, for every ideal `I` of `R` (and in particular every
maximal ideal), the preimage `I.comap PowerSeries.constantCoeff` in `R⟦X⟧` has height
`I.height + 1`. -/
theorem height_comap_constantCoeff (I : Ideal R) :
    (I.comap (constantCoeff : R⟦X⟧ →+* R)).height = I.height + 1 := by
  set P : Ideal R⟦X⟧ := I.comap constantCoeff
  have hX : (X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ := MvPowerSeries.X_mem_nonZeroDivisors
  have hXP : (X : R⟦X⟧) ∈ P := by simp [P]
  rw [← Ideal.height_map_quotientMk_span_singleton_add_one hX P hXP]
  let e : R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)} ≃+* R :=
    (Ideal.quotEquivOfEq PowerSeries.ker_constantCoeff.symm).trans
      (RingHom.quotientKerEquivOfSurjective constantCoeff_surj)
  have hmap : (P.map (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧)}))).map e.toRingHom = I := by
    rw [Ideal.map_map]
    have hcomp : e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧)})) =
        constantCoeff := by
      ext f
      rfl
    rw [hcomp, Ideal.map_comap_of_surjective _ constantCoeff_surj]
  have hht := e.height_map (P.map (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧)})))
  change (Ideal.map e.toRingHom _).height = _ at hht
  rw [← hmap, hht]

/-- Over any Noetherian commutative ring `R`, for every point `m : MaximalSpectrum R`, the
corresponding maximal ideal `(PowerSeries.maximalSpectrumEquiv R m).asIdeal` of `R⟦X⟧` has height
`m.asIdeal.height + 1`. -/
theorem height_maximalSpectrumEquiv_asIdeal (m : MaximalSpectrum R) :
    (maximalSpectrumEquiv R m).asIdeal.height = m.asIdeal.height + 1 :=
  height_comap_constantCoeff m.asIdeal

/-- Over any Noetherian commutative ring `R`, every maximal ideal `M` of `R⟦X⟧` has height equal to
`(M.map PowerSeries.constantCoeff).height + 1`. -/
theorem height_eq_height_map_constantCoeff_add_one (M : Ideal R⟦X⟧) [M.IsMaximal] :
    M.height = (M.map constantCoeff).height + 1 := by
  conv_lhs => rw [← MvPowerSeries.comap_map_constantCoeff_of_isMaximal M]
  exact height_comap_constantCoeff (M.map constantCoeff)

end Noetherian

end PowerSeries

namespace MvPowerSeries

section OptionConstantCoeff

variable {σ τ R : Type*} [CommRing R]

private theorem constantCoeff_comp_constantCoeff_optionEquivLeft :
    (constantCoeff (σ := σ) (R := R)).comp
        (PowerSeries.constantCoeff.comp (optionEquivLeft σ R).toRingHom) =
      constantCoeff (σ := Option σ) (R := R) := by
  ext f
  change constantCoeff (PowerSeries.constantCoeff (optionEquivLeft σ R f)) = constantCoeff f
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_optionEquivLeft]
  have h0 : (0 : σ →₀ ℕ).optionElim 0 = (0 : Option σ →₀ ℕ) := by
    ext x
    cases x <;> simp
  rw [h0, coeff_zero_eq_constantCoeff_apply]

private theorem constantCoeff_comp_renameEquiv (e : σ ≃ τ) :
    (constantCoeff (σ := τ) (R := R)).comp (renameEquiv R e).toRingHom =
      constantCoeff (σ := σ) (R := R) := by
  ext f
  exact constantCoeff_rename e f

end OptionConstantCoeff

section Noetherian

variable {σ R : Type*} [CommRing R] [IsNoetherianRing R]

/-- Over any Noetherian commutative ring `R` and finite variable index type `σ`,
`ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Nat.card σ`. -/
@[simp]
theorem ringKrullDim_of_isNoetherianRing_of_finite [Finite σ] :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + Nat.card σ :=
  TauCeti.MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite

/-- Over any Noetherian commutative ring `R` and arbitrary index type `σ`,
`ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + ENat.card σ` (including `[Subsingleton R]`,
where both sides equal `⊥`). -/
theorem ringKrullDim_of_isNoetherianRing :
    ringKrullDim (MvPowerSeries σ R) = ringKrullDim R + ENat.card σ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  by_cases hσ : Finite σ
  · rw [ringKrullDim_of_isNoetherianRing_of_finite, ENat.card_eq_coe_natCard]
    rfl
  · have : Infinite σ := not_finite_iff_infinite.mp hσ
    simp [ringKrullDim_eq_top_of_infinite,
      WithBot.coe_bot_le.mp ringKrullDim_nonneg_of_nontrivial]

/-- If `R` is a Noetherian commutative ring of finite Krull dimension and `σ` is finite, then
`MvPowerSeries σ R` has finite Krull dimension. -/
instance finiteRingKrullDim [FiniteRingKrullDim R] [Finite σ] :
    FiniteRingKrullDim (MvPowerSeries σ R) := by
  have hdim := ringKrullDim_of_isNoetherianRing_of_finite (σ := σ) (R := R)
  have htop := ringKrullDim_ne_top (R := R)
  lift ringKrullDim R to ℕ∞ using ringKrullDim_ne_bot with d hd
  lift d to ℕ using by simpa [← hd] using htop with k hk
  exact .of_ringKrullDim_eq_natCast (n := k + Nat.card σ) (by rw [hdim]; norm_cast)

/-- Over any Noetherian commutative ring `R` and finite variable index type `σ`, for every ideal `I`
of `R` (and in particular every maximal ideal), the preimage `I.comap MvPowerSeries.constantCoeff`
in `MvPowerSeries σ R` has height `I.height + Nat.card σ`. -/
@[simp]
theorem height_comap_constantCoeff [Finite σ] (I : Ideal R) :
    (I.comap (constantCoeff : MvPowerSeries σ R →+* R)).height = I.height + Nat.card σ := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [← Nat.card_congr e, ← ih, ← constantCoeff_comp_renameEquiv e, ← Ideal.comap_comap]
    have h1 := (renameEquiv R e).toRingEquiv.height_comap (I.comap constantCoeff)
    change (Ideal.comap (renameEquiv R e).toRingHom _).height = _ at h1
    exact h1.symm
  | h_empty =>
    simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero, add_zero]
    exact (isEmptyEquiv _ R).toRingEquiv.height_comap I
  | @h_option τ _ ih =>
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
      ← add_assoc] at ih ⊢
    rw [← constantCoeff_comp_constantCoeff_optionEquivLeft, ← Ideal.comap_comap,
      ← Ideal.comap_comap]
    have h1 := (optionEquivLeft τ R).toRingEquiv.height_comap
      ((I.comap (constantCoeff (σ := τ) (R := R))).comap PowerSeries.constantCoeff)
    change (Ideal.comap (optionEquivLeft τ R).toRingHom _).height = _ at h1
    rw [h1, PowerSeries.height_comap_constantCoeff, ih]

/-- Over any Noetherian commutative ring `R` and finite variable index type `σ`, for every point
`m : MaximalSpectrum R`, the corresponding maximal ideal
`(MvPowerSeries.maximalSpectrumEquiv σ R m).asIdeal` of `MvPowerSeries σ R` has height
`m.asIdeal.height + Nat.card σ`. -/
theorem height_maximalSpectrumEquiv_asIdeal [Finite σ] (m : MaximalSpectrum R) :
    (maximalSpectrumEquiv σ R m).asIdeal.height = m.asIdeal.height + Nat.card σ :=
  height_comap_constantCoeff m.asIdeal

/-- Over any Noetherian commutative ring `R` and finite variable index type `σ`, every maximal
ideal `M` of `MvPowerSeries σ R` satisfies
`M.height = (M.map MvPowerSeries.constantCoeff).height + Nat.card σ`. -/
theorem height_eq_height_map_constantCoeff_add_natCard [Finite σ]
    (M : Ideal (MvPowerSeries σ R)) [M.IsMaximal] :
    M.height = (M.map constantCoeff).height + Nat.card σ := by
  conv_lhs => rw [← comap_map_constantCoeff_of_isMaximal M]
  exact height_comap_constantCoeff (M.map constantCoeff)

end Noetherian

/-! ### Multivariate regular local rings, fields, discrete valuation rings, and witnesses -/

section RegularAndCorollaries

/-- Multivariate formal power series in finitely many variables over a regular local ring form a
regular local ring. -/
instance instIsRegularLocalRing {σ R : Type*} [CommRing R] [IsRegularLocalRing R] [Finite σ] :
    IsRegularLocalRing (MvPowerSeries σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e _ =>
    exact IsRegularLocalRing.of_ringEquiv (renameEquiv R e).toRingEquiv
  | h_empty =>
    exact IsRegularLocalRing.of_ringEquiv (isEmptyEquiv _ R).toRingEquiv.symm
  | h_option _ =>
    exact IsRegularLocalRing.of_ringEquiv (optionEquivLeft _ R).toRingEquiv.symm

/-- Over any field `k` and finite variable index type `σ`, the formal power series ring
`MvPowerSeries σ k` has Krull dimension `Nat.card σ`. -/
theorem ringKrullDim_of_field {σ : Type*} (k : Type*) [Field k] [Finite σ] :
    ringKrullDim (MvPowerSeries σ k) = Nat.card σ := by
  rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add]

/-- Over any discrete valuation ring `R` and finite variable index type `σ`, the formal power
series ring `MvPowerSeries σ R` has Krull dimension `Nat.card σ + 1`. -/
theorem ringKrullDim_of_isDiscreteValuationRing {σ R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite σ] :
    ringKrullDim (MvPowerSeries σ R) = Nat.card σ + 1 := by
  rw [ringKrullDim_of_isNoetherianRing_of_finite, IsDiscreteValuationRing.ringKrullDim_eq_one,
    add_comm]

end RegularAndCorollaries

end MvPowerSeries

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

open scoped PowerSeries

/-- The ring of integers `ℤ` is not a local ring (`-2` and `3` are nonunits summing to `1`),
witnessing that the Noetherian Krull dimension formulas in this module apply genuinely beyond local
base rings. -/
theorem PowerSeries.not_isLocalRing_int : ¬ IsLocalRing ℤ :=
  IsLocalRing.not_isLocalRing_def (a := (-2 : ℤ)) (b := (3 : ℤ))
    (fun h ↦ by
      have h1 := Int.isUnit_iff.mp h
      omega)
    (fun h ↦ by
      have h1 := Int.isUnit_iff.mp h
      omega)
    (by norm_num)

/-- The formal power series ring `ℤ⟦X⟧` over the non-local Noetherian ring `ℤ` is also not a local
ring (`-2` and `3` remain nonunits summing to `1` in `ℤ⟦X⟧`). -/
theorem PowerSeries.not_isLocalRing_int_powerSeries : ¬ IsLocalRing ℤ⟦X⟧ :=
  IsLocalRing.not_isLocalRing_def (a := (PowerSeries.C (-2) : ℤ⟦X⟧))
    (b := (PowerSeries.C 3 : ℤ⟦X⟧))
    (fun h ↦ by
      have hu : IsUnit (-2 : ℤ) := PowerSeries.constantCoeff_C (-2 : ℤ) ▸
        h.map (PowerSeries.constantCoeff (R := ℤ))
      have h1 := Int.isUnit_iff.mp hu
      omega)
    (fun h ↦ by
      have hu : IsUnit (3 : ℤ) := PowerSeries.constantCoeff_C (3 : ℤ) ▸
        h.map (PowerSeries.constantCoeff (R := ℤ))
      have h1 := Int.isUnit_iff.mp hu
      omega)
    (by rw [← map_add]; norm_num)

/-- Over the non-local Noetherian domain `ℤ`, the formal power series ring `ℤ⟦X⟧` has Krull
dimension `2` and finite Krull dimension. -/
theorem PowerSeries.ringKrullDim_int : ringKrullDim ℤ⟦X⟧ = 2 := by
  have hZ : ringKrullDim ℤ = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ fun h ↦ by
      obtain ⟨u, hu⟩ := h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
      omega
  rw [PowerSeries.ringKrullDim_of_isNoetherianRing, hZ, one_add_one_eq_two]

/-- Over `ℚ`, the two-variable formal power series ring `MvPowerSeries (Fin 2) ℚ` is a regular local
domain of Krull dimension `2`. -/
theorem MvPowerSeries.ringKrullDim_fin_two_rat :
    IsRegularLocalRing (MvPowerSeries (Fin 2) ℚ) ∧
      IsDomain (MvPowerSeries (Fin 2) ℚ) ∧
      ringKrullDim (MvPowerSeries (Fin 2) ℚ) = 2 := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [MvPowerSeries.ringKrullDim_of_field ℚ]
  simp

/-- Over `ℚ`, the formal power series ring `MvPowerSeries ℕ ℚ` in countably infinitely many
variables is a Noetherian-base non-Noetherian domain of infinite Krull dimension (`⊤`), contrasting
with the finite-variable case `MvPowerSeries (Fin 2) ℚ`. -/
theorem MvPowerSeries.ringKrullDim_nat_rat :
    ringKrullDim (MvPowerSeries ℕ ℚ) = ⊤ :=
  MvPowerSeries.ringKrullDim_eq_top_of_infinite

end Witnesses
