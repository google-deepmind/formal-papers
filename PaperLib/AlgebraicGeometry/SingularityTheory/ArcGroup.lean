/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov
public import PaperLib.AlgebraicGeometry.SingularityTheory.JetScheme
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Finiteness
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Free
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading.Connected
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Integral
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.IntegrallyClosed
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Localization
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.MvPolynomial
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Polynomial
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Reynolds
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SmashProduct
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Arc Quotients, Canonical Higher Derivations, and Formal Arc Group Actions

Over any commutative ring $k$, this module constructs the canonical normalized and iterative
Hasse–Schmidt higher derivation $\bar\partial^\bullet$ on universal formal arc algebras
$\mathrm{HS}^\infty_{A/k}$ and infinite-jet polynomial algebras $k[y_{j, n}]$, proves universal
and polynomial quotient presentations of $\mathrm{HS}^\infty_{(B/I)/k}$, establishes strong
symmetric monoidal compatibility of $\mathrm{HS}^\infty_{\bullet/k}$ with tensor products, upgrades
commutative bialgebras, Hopf algebras, and right comodule algebras to formal arc bialgebras,
Hopf algebras, and comodule algebras with convolution-point and coinvariant compatibilities, and
identifies $\mathcal{L}_\infty(\mathrm{Spec}(A)) \cong \mathrm{Spec}(\mathrm{HS}^\infty_{A/k})$.

## Main declarations

* `MvPolynomial.arcShiftPowerSeriesHom`, `MvPolynomial.arcHigherDerivation`,
  `MvPolynomial.isNormalized_arcHigherDerivation`, `MvPolynomial.isIterative_arcHigherDerivation`
* `Algebra.ArcAlgebra.powerSeriesTaylorShift`, `Algebra.ArcAlgebra.shiftPowerSeriesHom`,
  `Algebra.ArcAlgebra.canonicalHigherDerivation`,
  `Algebra.ArcAlgebra.isNormalized_canonicalHigherDerivation`,
  `Algebra.ArcAlgebra.isIterative_canonicalHigherDerivation`,
  `Algebra.ArcAlgebra.map_canonicalHigherDerivation`,
  `Algebra.ArcAlgebra.mvPolynomialEquiv_canonicalHigherDerivation`
* `Algebra.ArcAlgebra.quotientSpanRangeEquiv`, `Algebra.ArcAlgebra.map_surjective`,
  `Algebra.ArcAlgebra.mvPolynomialQuotientEquiv`
* `Algebra.ArcAlgebra.baseEquiv`, `Algebra.ArcAlgebra.tensorProductEquiv`,
  `Algebra.ArcAlgebra.instCoalgebra`, `Algebra.ArcAlgebra.instBialgebra`,
  `Algebra.ArcAlgebra.instIsCocomm`, `Algebra.ArcAlgebra.instHopfAlgebra`,
  `Algebra.ArcAlgebra.pointsMulEquiv`
* `Algebra.ArcAlgebra.instComodule`, `Algebra.ArcAlgebra.instComoduleAlgebra`,
  `Algebra.ArcAlgebra.coinvariantsComparison`, `Algebra.ArcAlgebra.coactPoint`,
  `Algebra.ArcAlgebra.algHomEquivPowerSeries_coactPoint`
* `AlgebraicGeometry.Scheme.gammaSpecAlgEquiv`, `AlgebraicGeometry.Scheme.arcSchemeSpecIso`,
  `AlgebraicGeometry.Scheme.arcSchemeSpecMap`,
  `AlgebraicGeometry.Scheme.isClosedImmersion_arcSchemeSpecMap`
* `Algebra.ArcAlgebra.fatPoint_arcAlgebra_witness`,
  `Algebra.ArcAlgebra.not_isLocallyFinite_canonicalHigherDerivation_mvPolynomial`,
  `Algebra.ArcAlgebra.hyperbolicScaling_coinvariants_witness`

## References

* Andrew R. Linshaw, Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, arXiv:2108.06864 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial WithConv

universe u

/-! ### 1. Polynomial and universal arc higher derivations -/

section TaylorShiftHelpers
private lemma choose_mul_choose_eq (n i j : ℕ) :
    (n + j).choose j * (n + j + i).choose i = (j + i).choose i * (n + (j + i)).choose (j + i) := by
  have h := Nat.choose_mul (n := n + (j + i)) (k := j + i) (s := i) (Nat.le_add_left i j)
  rw [Nat.add_sub_cancel, ← Nat.add_assoc, Nat.add_sub_cancel] at h
  rw [← Nat.add_assoc, mul_comm ((j + i).choose i), h, mul_comm]

private lemma vandermonde_antidiagonal_sum {R : Type*} [CommRing R] (n l : ℕ) (F : ℕ → ℕ → R) :
    ∑ pq ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal l,
        ((pq.1 + ij.1).choose ij.1 * (pq.2 + ij.2).choose ij.2) • F (pq.1 + ij.1) (pq.2 + ij.2) =
      (n + l).choose l • ∑ rs ∈ Finset.antidiagonal (n + l), F rs.1 rs.2 := by
  classical
  have hR : (n + l).choose l • ∑ rs ∈ Finset.antidiagonal (n + l), F rs.1 rs.2 =
      ∑ rs ∈ Finset.antidiagonal (n + l),
        ∑ ij ∈ (Finset.antidiagonal l).filter (fun ij : ℕ × ℕ ↦ ij.1 ≤ rs.1 ∧ ij.2 ≤ rs.2),
          (rs.1.choose ij.1 * rs.2.choose ij.2) • F rs.1 rs.2 := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun rs hrs ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hrs, Nat.add_choose_eq, nsmul_eq_mul, Nat.cast_sum,
      Finset.sum_mul, ← Finset.sum_filter_of_ne (p := fun ij : ℕ × ℕ ↦ ij.1 ≤ rs.1 ∧ ij.2 ≤ rs.2)]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [nsmul_eq_mul, Nat.cast_mul]
    · intro ij _ hne; by_contra hle; rw [not_and_or, not_le, not_le] at hle
      rcases hle with h1 | h2 <;> exact hne (by simp [Nat.choose_eq_zero_of_lt ‹_›])
  rw [hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ ↦ ⟨(s.1.1 + s.2.1, s.1.2 + s.2.2), s.2⟩)
    (fun t _ ↦ ⟨(t.1.1 - t.2.1, t.1.2 - t.2.2), t.2⟩) ?_ ?_ ?_ ?_ (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ rfl)
  · rintro ⟨⟨p, q⟩, ⟨i, j⟩⟩ hs; simp only [Finset.mem_sigma, Finset.mem_antidiagonal,
      Finset.mem_filter] at hs ⊢; exact ⟨by omega, hs.2, Nat.le_add_left i p, Nat.le_add_left j q⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ht; simp only [Finset.mem_sigma, Finset.mem_antidiagonal,
      Finset.mem_filter] at ht ⊢; exact ⟨by omega, ht.2.1⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _
    exact Sigma.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) (heq_of_eq rfl)
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ht; simp only [Finset.mem_sigma, Finset.mem_filter] at ht
    exact Sigma.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) (heq_of_eq rfl)

private def higherDerivationToPowerSeriesHom {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Algebra.HigherDerivation k R) : R →ₐ[k] PowerSeries R where
  toFun r := PowerSeries.mk fun l ↦ D l r
  map_one' := PowerSeries.ext fun l ↦ by
    rw [PowerSeries.coeff_mk, D.apply_one, PowerSeries.coeff_one]
  map_mul' a b := PowerSeries.ext fun l ↦ by simp [PowerSeries.coeff_mul, D.apply_mul]
  map_zero' := PowerSeries.ext fun _ ↦ by simp
  map_add' a b := PowerSeries.ext fun _ ↦ by simp
  commutes' c := PowerSeries.ext fun l ↦ by
    rw [PowerSeries.coeff_mk, D.apply_algebraMap, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]

private lemma higherDerivation_ext_of_toPowerSeriesHom {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] {D₁ D₂ : Algebra.HigherDerivation k R}
    (h : higherDerivationToPowerSeriesHom D₁ = higherDerivationToPowerSeriesHom D₂) : D₁ = D₂ :=
  Algebra.HigherDerivation.ext_apply fun l r ↦ by
    simpa [higherDerivationToPowerSeriesHom] using
      congrArg (PowerSeries.coeff l) (DFunLike.congr_fun h r)

private def zeroComponentAlgHom {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Algebra.HigherDerivation k R) : R →ₐ[k] R :=
  AlgHom.ofLinearMap (D 0) D.apply_zero_one D.apply_zero_mul

private lemma taylorShift_coeff_const {R : Type*} [CommRing R] (r : R) (n l : ℕ) :
    (n + l).choose l • PowerSeries.coeff (n + l) (PowerSeries.C r) =
      PowerSeries.coeff l (PowerSeries.coeff n (PowerSeries.C (PowerSeries.C r))) := by
  by_cases h : n = 0 ∧ l = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [PowerSeries.coeff_C, ite_eq_right (by omega : n + l ≠ 0), smul_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [PowerSeries.coeff_C, show l ≠ 0 from fun hl0 ↦ h ⟨rfl, hl0⟩]
    · simp [PowerSeries.coeff_C, hn]
end TaylorShiftHelpers

namespace Algebra.ArcAlgebra
/-- Formal Taylor-shift `k`-algebra homomorphism `R⟦t⟧ →ₐ[k] (R⟦v⟧)⟦u⟧`. -/
def powerSeriesTaylorShift (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    PowerSeries R →ₐ[k] PowerSeries (PowerSeries R) where
  toFun g := PowerSeries.mk fun n ↦ PowerSeries.mk fun l ↦
    (n + l).choose l • PowerSeries.coeff (n + l) g
  map_one' := PowerSeries.ext fun n ↦ PowerSeries.ext fun l ↦ by
    simpa only [PowerSeries.coeff_mk, map_one] using taylorShift_coeff_const (1 : R) n l
  map_mul' g h := PowerSeries.ext fun n ↦ PowerSeries.ext fun l ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]; simp_rw [smul_mul_smul_comm]
    exact (vandermonde_antidiagonal_sum n l
      (fun r s ↦ PowerSeries.coeff r g * PowerSeries.coeff s h)).symm
  map_zero' := PowerSeries.ext fun _ ↦ PowerSeries.ext fun _ ↦ by simp
  map_add' g h := PowerSeries.ext fun _ ↦ PowerSeries.ext fun _ ↦ by simp [smul_add]
  commutes' c := PowerSeries.ext fun n ↦ PowerSeries.ext fun l ↦ by
    simpa only [PowerSeries.coeff_mk, PowerSeries.algebraMap_apply] using
      taylorShift_coeff_const (algebraMap k R c) n l

@[simp, grind =] theorem coeff_coeff_powerSeriesTaylorShift {k R : Type*} [CommRing k]
    [CommRing R] [Algebra k R] (n l : ℕ) (g : PowerSeries R) :
    PowerSeries.coeff l (PowerSeries.coeff n (powerSeriesTaylorShift k R g)) =
      (n + l).choose l • PowerSeries.coeff (n + l) g := by simp [powerSeriesTaylorShift]
end Algebra.ArcAlgebra

namespace MvPolynomial
section ArcHigherDerivation
variable (k : Type*) [CommRing k] (σ : Type*)
/-- Power series Taylor-shift homomorphism `k[y_{j, n}] →ₐ[k] k[y_{j, n}]⟦t⟧`. -/
def arcShiftPowerSeriesHom : MvPolynomial (σ × ℕ) k →ₐ[k] PowerSeries (MvPolynomial (σ × ℕ) k) :=
  MvPolynomial.aeval fun jn : σ × ℕ ↦
    PowerSeries.mk fun l : ℕ ↦ (jn.2 + l).choose l • MvPolynomial.X (jn.1, jn.2 + l)

/-- Definitional unfolding of `MvPolynomial.arcShiftPowerSeriesHom`. -/
theorem arcShiftPowerSeriesHom_def :
    arcShiftPowerSeriesHom k σ = MvPolynomial.aeval fun jn : σ × ℕ ↦
      PowerSeries.mk fun l : ℕ ↦ (jn.2 + l).choose l • MvPolynomial.X (jn.1, jn.2 + l) := rfl

/-- Canonical higher `k`-derivation on `k[y_{j, n}]`. -/
def arcHigherDerivation : Algebra.HigherDerivation k (MvPolynomial (σ × ℕ) k) where
  toFun l := ((PowerSeries.coeff (R := MvPolynomial (σ × ℕ) k) l).restrictScalars k).comp
    (arcShiftPowerSeriesHom k σ).toLinearMap
  map_one' l := by simp [PowerSeries.coeff_one]
  leibniz' l p q := by simp [PowerSeries.coeff_mul]

/-- Pointwise definition of `MvPolynomial.arcHigherDerivation` via `arcShiftPowerSeriesHom`. -/
theorem arcHigherDerivation_def (l : ℕ) (p : MvPolynomial (σ × ℕ) k) :
    arcHigherDerivation k σ l p = PowerSeries.coeff l (arcShiftPowerSeriesHom k σ p) := rfl

@[simp, grind =] theorem coeff_arcShiftPowerSeriesHom (l : ℕ) (p : MvPolynomial (σ × ℕ) k) :
    PowerSeries.coeff l (arcShiftPowerSeriesHom k σ p) = arcHigherDerivation k σ l p := rfl

@[simp, grind =] theorem arcHigherDerivation_X (l : ℕ) (jn : σ × ℕ) :
    arcHigherDerivation k σ l (MvPolynomial.X jn) =
      (jn.2 + l).choose l • MvPolynomial.X (jn.1, jn.2 + l) := by
  change PowerSeries.coeff l (arcShiftPowerSeriesHom k σ (MvPolynomial.X jn)) = _
  simp [arcShiftPowerSeriesHom]

/-- `arcHigherDerivation` at step `l` maps `X (j, 0)` to `X (j, l)`. -/
@[grind =] theorem arcHigherDerivation_X_zero (l : ℕ) (j : σ) :
    arcHigherDerivation k σ l (MvPolynomial.X (j, 0)) = MvPolynomial.X (j, l) := by simp

/-- Uniqueness of `MvPolynomial.arcHigherDerivation` from its action on `X (j, n)`. -/
theorem arcHigherDerivation_unique {D : Algebra.HigherDerivation k (MvPolynomial (σ × ℕ) k)}
    (hX : ∀ (l : ℕ) (jn : σ × ℕ),
      D l (MvPolynomial.X jn) = (jn.2 + l).choose l • MvPolynomial.X (jn.1, jn.2 + l)) :
    D = arcHigherDerivation k σ :=
  higherDerivation_ext_of_toPowerSeriesHom <| MvPolynomial.algHom_ext fun jn ↦
    PowerSeries.ext fun l ↦ by simp [higherDerivationToPowerSeriesHom, hX]

/-- `MvPolynomial.arcHigherDerivation` is normalized (`D 0 = id`). -/
theorem isNormalized_arcHigherDerivation : (arcHigherDerivation k σ).IsNormalized := by
  rw [Algebra.HigherDerivation.isNormalized_iff]
  have h0 : zeroComponentAlgHom (arcHigherDerivation k σ) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun jn ↦ by simp [zeroComponentAlgHom]
  exact LinearMap.ext fun p ↦ DFunLike.congr_fun h0 p

@[simp] theorem arcHigherDerivation_zero (p : MvPolynomial (σ × ℕ) k) :
    arcHigherDerivation k σ 0 p = p := (isNormalized_arcHigherDerivation k σ).apply_zero p
end ArcHigherDerivation
end MvPolynomial

namespace Algebra.ArcAlgebra
section CanonicalHigherDerivation
variable {k : Type*} [CommRing k] {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B]
variable (k A) in
/-- Universal Taylor-shift `k`-algebra homomorphism `HS^∞_{A/k} →ₐ[k] HS^∞_{A/k}⟦t⟧`. -/
def shiftPowerSeriesHom : ArcAlgebra k A →ₐ[k] PowerSeries (ArcAlgebra k A) :=
  (algHomEquivPowerSeries k A (PowerSeries (ArcAlgebra k A))).symm <|
    (powerSeriesTaylorShift k (ArcAlgebra k A)).comp
      (algHomEquivPowerSeries k A (ArcAlgebra k A) (AlgHom.id k (ArcAlgebra k A)))

/-- Definitional characterization of `shiftPowerSeriesHom` via `algHomEquivPowerSeries`. -/
theorem shiftPowerSeriesHom_def :
    shiftPowerSeriesHom k A = (algHomEquivPowerSeries k A (PowerSeries (ArcAlgebra k A))).symm
      ((powerSeriesTaylorShift k (ArcAlgebra k A)).comp
        (algHomEquivPowerSeries k A (ArcAlgebra k A) (AlgHom.id k (ArcAlgebra k A)))) := rfl

variable (k A) in
/-- Canonical higher `k`-derivation `∂̄^•` on `HS^∞_{A/k}`. -/
def canonicalHigherDerivation : HigherDerivation k (ArcAlgebra k A) where
  toFun l := ((PowerSeries.coeff (R := ArcAlgebra k A) l).restrictScalars k).comp
    (shiftPowerSeriesHom k A).toLinearMap
  map_one' l := by simp [PowerSeries.coeff_one]
  leibniz' l x y := by simp [PowerSeries.coeff_mul]

/-- Pointwise definition of `canonicalHigherDerivation` via `shiftPowerSeriesHom`. -/
theorem canonicalHigherDerivation_def (l : ℕ) (x : ArcAlgebra k A) :
    canonicalHigherDerivation k A l x = PowerSeries.coeff l (shiftPowerSeriesHom k A x) := rfl

@[simp, grind =] theorem coeff_shiftPowerSeriesHom (l : ℕ) (x : ArcAlgebra k A) :
    PowerSeries.coeff l (shiftPowerSeriesHom k A x) = canonicalHigherDerivation k A l x := rfl

@[simp, grind =] theorem canonicalHigherDerivation_arcGen (l n : ℕ) (a : A) :
    canonicalHigherDerivation k A l (arcGen k A n a) =
      (n + l).choose l • arcGen k A (n + l) a := by
  change PowerSeries.coeff l (shiftPowerSeriesHom k A (arcGen k A n a)) = _
  simp [shiftPowerSeriesHom]

/-- Applying `canonicalHigherDerivation` at step `l` to `ofBaseAlgHom k A a` yields `a^{(l)}`. -/
theorem canonicalHigherDerivation_ofBaseAlgHom (l : ℕ) (a : A) :
    canonicalHigherDerivation k A l (ofBaseAlgHom k A a) = arcGen k A l a := by simp

/-- Uniqueness of `canonicalHigherDerivation` from its action on `arcGen`. -/
theorem canonicalHigherDerivation_unique {D : HigherDerivation k (ArcAlgebra k A)}
    (hgen : ∀ (l n : ℕ) (a : A),
      D l (arcGen k A n a) = (n + l).choose l • arcGen k A (n + l) a) :
    D = canonicalHigherDerivation k A :=
  higherDerivation_ext_of_toPowerSeriesHom <| algHom_ext fun n a ↦
    PowerSeries.ext fun l ↦ by simp [higherDerivationToPowerSeriesHom, hgen]

variable (k A) in
/-- `canonicalHigherDerivation` on `HS^∞_{A/k}` is normalized (`∂̄^0 = id`). -/
theorem isNormalized_canonicalHigherDerivation :
    (canonicalHigherDerivation k A).IsNormalized := by
  rw [HigherDerivation.isNormalized_iff]
  have h0 : zeroComponentAlgHom (canonicalHigherDerivation k A) = AlgHom.id k _ :=
    algHom_ext fun n a ↦ by simp [zeroComponentAlgHom]
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x

@[simp] theorem canonicalHigherDerivation_zero (x : ArcAlgebra k A) :
    canonicalHigherDerivation k A 0 x = x :=
  (isNormalized_canonicalHigherDerivation k A).apply_zero x

variable (k A) in
/-- `canonicalHigherDerivation` on `HS^∞_{A/k}` is iterative. -/
theorem isIterative_canonicalHigherDerivation :
    (canonicalHigherDerivation k A).IsIterative := by
  rw [HigherDerivation.isIterative_iff]
  have hco : (PowerSeries.mapAlgHom (shiftPowerSeriesHom k A)).comp (shiftPowerSeriesHom k A) =
      (powerSeriesTaylorShift k (ArcAlgebra k A)).comp (shiftPowerSeriesHom k A) :=
    algHom_ext fun n a ↦ PowerSeries.ext fun j ↦ PowerSeries.ext fun i ↦ by
      rw [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
        AlgHom.coe_toRingHom, coeff_shiftPowerSeriesHom, coeff_shiftPowerSeriesHom,
        canonicalHigherDerivation_arcGen, map_nsmul, canonicalHigherDerivation_arcGen, smul_smul,
        AlgHom.comp_apply, coeff_coeff_powerSeriesTaylorShift, coeff_shiftPowerSeriesHom,
        canonicalHigherDerivation_arcGen, smul_smul, choose_mul_choose_eq n i j, Nat.add_assoc]
  intro i j x
  simpa only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    AlgHom.coe_toRingHom, coeff_shiftPowerSeriesHom, coeff_coeff_powerSeriesTaylorShift,
    Nat.add_comm j i, Nat.choose_symm_add] using
    congrArg (fun f ↦ PowerSeries.coeff i (PowerSeries.coeff j (f x))) hco

/-- `ArcAlgebra.map f` commutes with `canonicalHigherDerivation` in every degree `l`. -/
@[simp, grind =] theorem map_canonicalHigherDerivation (f : A →ₐ[k] B) (l : ℕ)
    (x : ArcAlgebra k A) :
    map f (canonicalHigherDerivation k A l x) = canonicalHigherDerivation k B l (map f x) := by
  have hcomm : (PowerSeries.mapAlgHom (map f)).comp (shiftPowerSeriesHom k A) =
      (shiftPowerSeriesHom k B).comp (map f) :=
    algHom_ext fun n a ↦ PowerSeries.ext fun m ↦ by simp [PowerSeries.mapAlgHom_apply]
  simpa [PowerSeries.mapAlgHom_apply] using
    congrArg (PowerSeries.coeff l) (DFunLike.congr_fun hcomm x)

/-- Conjugating `canonicalHigherDerivation` across `mvPolynomialEquiv` gives
`MvPolynomial.arcHigherDerivation`. -/
theorem conjAlgEquiv_mvPolynomialEquiv_canonicalHigherDerivation (σ : Type*) :
    (canonicalHigherDerivation k (MvPolynomial σ k)).conjAlgEquiv (mvPolynomialEquiv k σ) =
      MvPolynomial.arcHigherDerivation k σ :=
  MvPolynomial.arcHigherDerivation_unique k σ fun _ ⟨_, _⟩ ↦ by simp

/-- `mvPolynomialEquiv k σ` intertwines `canonicalHigherDerivation` with
`MvPolynomial.arcHigherDerivation`. -/
@[simp, grind =] theorem mvPolynomialEquiv_canonicalHigherDerivation (σ : Type*) (l : ℕ)
    (x : ArcAlgebra k (MvPolynomial σ k)) :
    mvPolynomialEquiv k σ (canonicalHigherDerivation k (MvPolynomial σ k) l x) =
      MvPolynomial.arcHigherDerivation k σ l (mvPolynomialEquiv k σ x) := by
  simpa using congrArg (fun D ↦ D l (mvPolynomialEquiv k σ x))
    (conjAlgEquiv_mvPolynomialEquiv_canonicalHigherDerivation (k := k) σ)

/-- `mvPolynomialEquiv k σ` maps `ofBaseAlgHom k _ p` to `rename (·, 0) p`. -/
@[grind =] theorem mvPolynomialEquiv_ofBaseAlgHom (σ : Type*) (p : MvPolynomial σ k) :
    mvPolynomialEquiv k σ (ofBaseAlgHom k (MvPolynomial σ k) p) =
      MvPolynomial.rename (fun j : σ ↦ (j, 0)) p := by
  have heq : (mvPolynomialEquiv k σ).toAlgHom.comp (ofBaseAlgHom k (MvPolynomial σ k)) =
      MvPolynomial.rename (fun j : σ ↦ (j, 0)) := MvPolynomial.algHom_ext fun j ↦ by simp
  exact DFunLike.congr_fun heq p

/-- `mvPolynomialEquiv k σ` maps `arcGen n p` to `arcHigherDerivation k σ n (rename (·, 0) p)`. -/
@[grind =] theorem mvPolynomialEquiv_arcGen (σ : Type*) (n : ℕ) (p : MvPolynomial σ k) :
    mvPolynomialEquiv k σ (arcGen k (MvPolynomial σ k) n p) =
      MvPolynomial.arcHigherDerivation k σ n (MvPolynomial.rename (fun j : σ ↦ (j, 0)) p) := by
  rw [← canonicalHigherDerivation_ofBaseAlgHom, mvPolynomialEquiv_canonicalHigherDerivation,
    mvPolynomialEquiv_ofBaseAlgHom]
end CanonicalHigherDerivation
end Algebra.ArcAlgebra

namespace MvPolynomial
/-- `MvPolynomial.arcHigherDerivation` is iterative. -/
theorem isIterative_arcHigherDerivation (k : Type*) [CommRing k] (σ : Type*) :
    (arcHigherDerivation k σ).IsIterative :=
  Algebra.ArcAlgebra.conjAlgEquiv_mvPolynomialEquiv_canonicalHigherDerivation (k := k) σ ▸
    (Algebra.ArcAlgebra.isIterative_canonicalHigherDerivation k (MvPolynomial σ k)).conjAlgEquiv
      (Algebra.ArcAlgebra.mvPolynomialEquiv k σ)
end MvPolynomial

namespace Algebra.ArcAlgebra
/-! ### 2. Universal and polynomial arc quotients -/

section Quotients
variable {k : Type*} [CommRing k] {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B]
/-- Universal quotient presentation `HS^∞_{B/k} ⧸ (f_λ^{(n)}) ≃ₐ[k] HS^∞_{(B ⧸ (f_λ))/k}`. -/
def quotientSpanRangeEquiv {Λ : Type*} (f : Λ → B) :
    (ArcAlgebra k B ⧸ Ideal.span (Set.range fun li : Λ × ℕ ↦ arcGen k B li.2 (f li.1))) ≃ₐ[k]
      ArcAlgebra k (B ⧸ Ideal.span (Set.range f)) := by
  set I : Ideal B := Ideal.span (Set.range f)
  set J : Ideal (ArcAlgebra k B) := Ideal.span (Set.range fun li : Λ × ℕ ↦ arcGen k B li.2 (f li.1))
  let q : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
  let Φ : ArcAlgebra k B ⧸ J →ₐ[k] ArcAlgebra k (B ⧸ I) := Ideal.Quotient.liftₐ J (map q) <| by
    change J ≤ RingHom.ker (map q).toRingHom; rw [Ideal.span_le]; rintro _ ⟨⟨l, n⟩, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_arcGen]
    rw [show q (f l) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨l, rfl⟩),
      arcGen_zero]
  let mkJ : ArcAlgebra k B →ₐ[k] ArcAlgebra k B ⧸ J := Ideal.Quotient.mkₐ k J
  let ψB : B →ₐ[k] PowerSeries (ArcAlgebra k B ⧸ J) := algHomEquivPowerSeries k B _ mkJ
  let ψBI : B ⧸ I →ₐ[k] PowerSeries (ArcAlgebra k B ⧸ J) := Ideal.Quotient.liftₐ I ψB <| by
    change I ≤ RingHom.ker ψB.toRingHom; rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    refine PowerSeries.ext fun n ↦ ?_; rw [map_zero]
    change PowerSeries.coeff n (algHomEquivPowerSeries k B _ mkJ (f l)) = 0
    rw [coeff_algHomEquivPowerSeries]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(l, n), rfl⟩)
  let Ψ : ArcAlgebra k (B ⧸ I) →ₐ[k] ArcAlgebra k B ⧸ J :=
    (algHomEquivPowerSeries k (B ⧸ I) _).symm ψBI
  have hΨq : (algHomEquivPowerSeries k (B ⧸ I) _ Ψ).comp q = ψB := by
    rw [show algHomEquivPowerSeries k (B ⧸ I) _ Ψ = ψBI from
      (algHomEquivPowerSeries k (B ⧸ I) _).apply_symm_apply ψBI]; rfl
  refine AlgEquiv.ofAlgHom Φ Ψ ?_ ?_
  · apply (algHomEquivPowerSeries k (B ⧸ I) _).injective
    refine Ideal.Quotient.algHom_ext k ?_; ext b n
    rw [AlgHom.comp_apply, AlgHom.comp_apply, algHomEquivPowerSeries_postcomp, AlgHom.comp_apply,
      PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, AlgHom.coe_toRingHom]
    have hb : algHomEquivPowerSeries k (B ⧸ I) _ Ψ (Ideal.Quotient.mkₐ k I b) = ψB b :=
      DFunLike.congr_fun hΨq b
    rw [hb]; change Φ (PowerSeries.coeff n (ψB b)) =
      PowerSeries.coeff n (algHomEquivPowerSeries k (B ⧸ I) _ (AlgHom.id k _) (q b))
    rw [coeff_algHomEquivPowerSeries, coeff_algHomEquivPowerSeries]; exact map_arcGen q n b
  · refine Ideal.Quotient.algHom_ext k ?_; apply (algHomEquivPowerSeries k B _).injective
    have hΦ : Φ.comp mkJ = map q := rfl
    rw [AlgHom.comp_assoc, hΦ, algHomEquivPowerSeries_comp_map, hΨq, AlgHom.id_comp]

@[simp, grind =] theorem quotientSpanRangeEquiv_mk {Λ : Type*} (f : Λ → B) (x : ArcAlgebra k B) :
    quotientSpanRangeEquiv f
      (Ideal.Quotient.mk (Ideal.span (Set.range fun li : Λ × ℕ ↦ arcGen k B li.2 (f li.1))) x) =
      map (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f))) x := rfl

@[simp, grind =] theorem quotientSpanRangeEquiv_symm_arcGen {Λ : Type*} (f : Λ → B) (n : ℕ)
    (b : B) :
    (quotientSpanRangeEquiv (k := k) f).symm
        (arcGen k (B ⧸ Ideal.span (Set.range f)) n (Ideal.Quotient.mk _ b)) =
      Ideal.Quotient.mk
        (Ideal.span (Set.range fun li : Λ × ℕ ↦ arcGen k B li.2 (f li.1))) (arcGen k B n b) := by
  apply (quotientSpanRangeEquiv (k := k) f).injective
  rw [AlgEquiv.apply_symm_apply, quotientSpanRangeEquiv_mk, map_arcGen]; rfl

/-- Functoriality `ArcAlgebra.map f` preserves surjectivity of `k`-algebra homomorphisms. -/
theorem map_surjective {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  let K : Ideal A := RingHom.ker f.toRingHom
  have hK : Ideal.span (Set.range (Subtype.val : K → A)) = K := by
    rw [Subtype.range_coe, Ideal.span_eq]
  let e := (Ideal.quotientEquivAlgOfEq k hK).trans (Ideal.quotientKerAlgEquivOfSurjective hf)
  have hf_fac : f = e.toAlgHom.comp
      (Ideal.Quotient.mkₐ k (Ideal.span (Set.range (Subtype.val : K → A)))) :=
    AlgHom.ext fun a ↦ (Ideal.quotientKerAlgEquivOfSurjective_mk hf a).symm
  have he_surj : Function.Surjective (map e.toAlgHom) := Function.LeftInverse.surjective fun y ↦ by
    simpa using DFunLike.congr_fun (map_comp e.toAlgHom e.symm.toAlgHom).symm y
  have hq_surj : Function.Surjective
      (map (Ideal.Quotient.mkₐ k (Ideal.span (Set.range (Subtype.val : K → A))))) := fun z ↦ by
    obtain ⟨w, rfl⟩ := (quotientSpanRangeEquiv (k := k) (Subtype.val : K → A)).surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w; exact ⟨x, rfl⟩
  rw [hf_fac, map_comp]; exact he_surj.comp hq_surj

/-- Polynomial quotient presentation of `HS^∞_{(k[x_j] ⧸ (f_λ))/k}` via `arcHigherDerivation`. -/
def mvPolynomialQuotientEquiv {σ Λ : Type*} (f : Λ → MvPolynomial σ k) :
    ArcAlgebra k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≃ₐ[k]
      MvPolynomial (σ × ℕ) k ⧸ Ideal.span (Set.range fun li : Λ × ℕ ↦
        MvPolynomial.arcHigherDerivation k σ li.2
          (MvPolynomial.rename (fun j : σ ↦ (j, 0)) (f li.1))) :=
  (quotientSpanRangeEquiv (k := k) f).symm.trans <|
    Ideal.quotientEquivAlg _ _ (mvPolynomialEquiv k σ) <| by
      rw [Ideal.map_span]; congr 1; ext q; simp only [Set.mem_range, Set.mem_image, Prod.exists]
      exact ⟨fun ⟨l, n, h⟩ ↦ ⟨arcGen k _ n (f l), ⟨l, n, rfl⟩,
          (mvPolynomialEquiv_arcGen σ n (f l)).trans h⟩,
        fun ⟨_, ⟨l, n, rfl⟩, h⟩ ↦ ⟨l, n, (mvPolynomialEquiv_arcGen σ n (f l)).symm.trans h⟩⟩

@[simp, grind =] theorem mvPolynomialQuotientEquiv_arcGen {σ Λ : Type*}
    (f : Λ → MvPolynomial σ k) (n : ℕ) (p : MvPolynomial σ k) :
    mvPolynomialQuotientEquiv f
        (arcGen k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) n (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (MvPolynomial.arcHigherDerivation k σ n
        (MvPolynomial.rename (fun j : σ ↦ (j, 0)) p)) := by
  simp [mvPolynomialQuotientEquiv, mvPolynomialEquiv_arcGen]

@[simp, grind =] theorem mvPolynomialQuotientEquiv_symm_mk_X {σ Λ : Type*}
    (f : Λ → MvPolynomial σ k) (jn : σ × ℕ) :
    (mvPolynomialQuotientEquiv (k := k) f).symm (Ideal.Quotient.mk _ (MvPolynomial.X jn)) =
      arcGen k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) jn.2
        (Ideal.Quotient.mk _ (MvPolynomial.X jn.1)) := by
  apply (mvPolynomialQuotientEquiv (k := k) f).injective
  rw [AlgEquiv.apply_symm_apply, mvPolynomialQuotientEquiv_arcGen]; simp
end Quotients

/-! ### 3. Symmetric monoidal tensor compatibility, Hopf algebras, and comodule algebras -/

section Monoidal
variable {k : Type*} [CommRing k] {A A' B B' C R : Type*}
  [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [CommRing C] [Algebra k C] [CommRing R] [Algebra k R]

/-- Extensionality of `k`-algebra maps out of `HS^∞_{(A ⊗_k B)/k}` on `arcGen n (a ⊗ₜ b)`. -/
theorem tensor_algHom_ext {S : Type*} [CommRing S] [Algebra k S]
    {F G : ArcAlgebra k (A ⊗[k] B) →ₐ[k] S}
    (h : ∀ (n : ℕ) (a : A) (b : B),
      F (arcGen k (A ⊗[k] B) n (a ⊗ₜ[k] b)) = G (arcGen k (A ⊗[k] B) n (a ⊗ₜ[k] b))) :
    F = G := by
  ext n z; induction z using TensorProduct.inductionOn with
  | tmul a b => exact h n a b | add x y hx hy => rw [arcGen_add, map_add, map_add, hx, hy]

variable (k) in
/-- Canonical `k`-algebra isomorphism `HS^∞_{k/k} ≃ₐ[k] k`. -/
def baseEquiv : ArcAlgebra k k ≃ₐ[k] k := by
  let fwd : ArcAlgebra k k →ₐ[k] k :=
    (algHomEquivPowerSeries k k k).symm (Algebra.ofId k (PowerSeries k))
  let inv : k →ₐ[k] ArcAlgebra k k := Algebra.ofId k (ArcAlgebra k k)
  refine AlgEquiv.ofAlgHom fwd inv (AlgHom.ext fun c ↦ fwd.commutes c) (algHom_ext fun n c ↦ ?_)
  have hc : c = c • (1 : k) := by simp
  rcases n with _ | n
  · rw [AlgHom.comp_apply, AlgHom.id_apply, hc, arcGen_smul, arcGen_one_zero]
    change Algebra.ofId k (ArcAlgebra k k) (fwd (c • 1)) = c • 1
    rw [map_smul, map_one, map_smul, map_one]
  · rw [hc, arcGen_smul, arcGen_one_succ, smul_zero, map_zero, map_zero]

@[simp, grind =] theorem baseEquiv_arcGen_zero (c : k) : baseEquiv k (arcGen k k 0 c) = c := by
  simp [baseEquiv]

@[simp, grind =] theorem baseEquiv_arcGen_succ (n : ℕ) (c : k) :
    baseEquiv k (arcGen k k (n + 1) c) = 0 := by simp [baseEquiv]

@[simp, grind =] theorem baseEquiv_symm_apply (c : k) :
    (baseEquiv k).symm c = algebraMap k (ArcAlgebra k k) c := rfl

/-- Composition of `baseEquiv` with `Algebra.ofId` recovers `ArcAlgebra.map (Algebra.ofId k A)`. -/
theorem ofId_comp_baseEquiv :
    (Algebra.ofId k (ArcAlgebra k A)).comp (baseEquiv k).toAlgHom = map (Algebra.ofId k A) := by
  ext n c; rcases n with _ | n
  · simp [Algebra.algebraMap_eq_smul_one]
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, baseEquiv_arcGen_succ, map_zero, map_arcGen,
      Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, arcGen_smul, arcGen_one_succ, smul_zero]

variable (k A B) in
/-- Canonical `k`-algebra isomorphism `HS^∞_{(A ⊗_k B)/k} ≃ₐ[k] HS^∞_{A/k} ⊗_k HS^∞_{B/k}`. -/
def tensorProductEquiv : ArcAlgebra k (A ⊗[k] B) ≃ₐ[k] ArcAlgebra k A ⊗[k] ArcAlgebra k B := by
  let ιA : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let ιB : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let ι₁ : ArcAlgebra k A →ₐ[k] ArcAlgebra k A ⊗[k] ArcAlgebra k B :=
    Algebra.TensorProduct.includeLeft
  let ι₂ : ArcAlgebra k B →ₐ[k] ArcAlgebra k A ⊗[k] ArcAlgebra k B :=
    Algebra.TensorProduct.includeRight
  let ψ₁ := algHomEquivPowerSeries k A _ ι₁; let ψ₂ := algHomEquivPowerSeries k B _ ι₂
  let ψAB := Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _)
  let fwd := (algHomEquivPowerSeries k (A ⊗[k] B) _).symm ψAB
  let inv : ArcAlgebra k A ⊗[k] ArcAlgebra k B →ₐ[k] ArcAlgebra k (A ⊗[k] B) :=
    Algebra.TensorProduct.lift (map ιA) (map ιB) (fun _ _ ↦ Commute.all _ _)
  have hψAB : algHomEquivPowerSeries k (A ⊗[k] B) _ fwd = ψAB :=
    (algHomEquivPowerSeries k (A ⊗[k] B) _).apply_symm_apply ψAB
  have hL := Algebra.TensorProduct.lift_comp_includeLeft ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _)
  have hR := Algebra.TensorProduct.lift_comp_includeRight ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _)
  have hfwdL : fwd.comp (map ιA) = ι₁ := (algHomEquivPowerSeries k A _).injective <| by
    rw [algHomEquivPowerSeries_comp_map, hψAB]; exact hL
  have hfwdR : fwd.comp (map ιB) = ι₂ := (algHomEquivPowerSeries k B _).injective <| by
    rw [algHomEquivPowerSeries_comp_map, hψAB]; exact hR
  have hinvL : inv.comp ι₁ = map ιA :=
    Algebra.TensorProduct.lift_comp_includeLeft _ _ (fun _ _ ↦ Commute.all _ _)
  have hinvR : inv.comp ι₂ = map ιB :=
    Algebra.TensorProduct.lift_comp_includeRight _ _ (fun _ _ ↦ Commute.all _ _)
  have hinv_fwdL : (fwd.comp inv).comp ι₁ = (AlgHom.id k _).comp ι₁ := by
    rw [AlgHom.comp_assoc, hinvL, hfwdL, AlgHom.id_comp]
  have hinv_fwdR : (fwd.comp inv).comp ι₂ = (AlgHom.id k _).comp ι₂ := by
    rw [AlgHom.comp_assoc, hinvR, hfwdR, AlgHom.id_comp]
  refine AlgEquiv.ofAlgHom fwd inv (Algebra.TensorProduct.ext hinv_fwdL hinv_fwdR) ?_
  apply (algHomEquivPowerSeries k (A ⊗[k] B) _).injective
  refine Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun b ↦ ?_)
  · have ha : ψAB (ιA a) = ψ₁ a := DFunLike.congr_fun hL a
    change PowerSeries.mapAlgHom inv (algHomEquivPowerSeries k (A ⊗[k] B) _ fwd (ιA a)) =
      algHomEquivPowerSeries k (A ⊗[k] B) _ (AlgHom.id k _) (ιA a)
    rw [hψAB, ha, ← AlgHom.comp_apply (PowerSeries.mapAlgHom inv),
      ← algHomEquivPowerSeries_postcomp, hinvL]; ext n; simp
  · have hb : ψAB (ιB b) = ψ₂ b := DFunLike.congr_fun hR b
    change PowerSeries.mapAlgHom inv (algHomEquivPowerSeries k (A ⊗[k] B) _ fwd (ιB b)) =
      algHomEquivPowerSeries k (A ⊗[k] B) _ (AlgHom.id k _) (ιB b)
    rw [hψAB, hb, ← AlgHom.comp_apply (PowerSeries.mapAlgHom inv),
      ← algHomEquivPowerSeries_postcomp, hinvR]; ext n; simp

@[simp, grind =] theorem tensorProductEquiv_symm_tmul (x : ArcAlgebra k A) (y : ArcAlgebra k B) :
    (tensorProductEquiv k A B).symm (x ⊗ₜ[k] y) =
      map Algebra.TensorProduct.includeLeft x * map Algebra.TensorProduct.includeRight y := rfl

@[simp] theorem tensorProductEquiv_comp_map_includeLeft :
    (tensorProductEquiv k A B).toAlgHom.comp
      (map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)) =
      Algebra.TensorProduct.includeLeft := by
  ext n a; apply (tensorProductEquiv k A B).symm.injective; simp

@[simp] theorem tensorProductEquiv_comp_map_includeRight :
    (tensorProductEquiv k A B).toAlgHom.comp
      (map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)) =
      Algebra.TensorProduct.includeRight := by
  ext n b; apply (tensorProductEquiv k A B).symm.injective; simp

@[simp, grind =] theorem tensorProductEquiv_map_includeLeft (x : ArcAlgebra k A) :
    tensorProductEquiv k A B (map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) x) =
      x ⊗ₜ[k] 1 := DFunLike.congr_fun tensorProductEquiv_comp_map_includeLeft x

@[simp, grind =] theorem tensorProductEquiv_map_includeRight (y : ArcAlgebra k B) :
    tensorProductEquiv k A B (map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) y) =
      1 ⊗ₜ[k] y := DFunLike.congr_fun tensorProductEquiv_comp_map_includeRight y

@[simp, grind =] theorem tensorProductEquiv_arcGen_tmul (n : ℕ) (a : A) (b : B) :
    tensorProductEquiv k A B (arcGen k (A ⊗[k] B) n (a ⊗ₜ[k] b)) =
      ∑ pq ∈ Finset.antidiagonal n, arcGen k A pq.1 a ⊗ₜ[k] arcGen k B pq.2 b := by
  have hab : (a ⊗ₜ[k] b : A ⊗[k] B) = (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) a *
      (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) b := by simp
  rw [hab, arcGen_mul, map_sum]; refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [map_mul, ← map_arcGen, ← map_arcGen, tensorProductEquiv_map_includeLeft,
    tensorProductEquiv_map_includeRight, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Naturality of `tensorProductEquiv` with respect to `Algebra.TensorProduct.map`. -/
theorem map_tensorProduct_comp_tensorProductEquiv (f : A →ₐ[k] A') (g : B →ₐ[k] B') :
    (Algebra.TensorProduct.map (map f) (map g)).comp (tensorProductEquiv k A B).toAlgHom =
      (tensorProductEquiv k A' B').toAlgHom.comp (map (Algebra.TensorProduct.map f g)) :=
  tensor_algHom_ext fun _ _ _ ↦ by simp

/-- Compatibility of `tensorProductEquiv` with `Algebra.TensorProduct.lift`. -/
theorem lift_map_comp_tensorProductEquiv (f : A →ₐ[k] C) (g : B →ₐ[k] C) :
    (Algebra.TensorProduct.lift (map f) (map g) (fun _ _ ↦ Commute.all _ _)).comp
        (tensorProductEquiv k A B).toAlgHom =
      map (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)) :=
  tensor_algHom_ext fun _ _ _ ↦ by simp [arcGen_mul]

/-- Associator coherence of `tensorProductEquiv`. -/
theorem assoc_comp_tensorProductEquiv :
    (Algebra.TensorProduct.assoc k k k
        (ArcAlgebra k A) (ArcAlgebra k B) (ArcAlgebra k C)).toAlgHom.comp
        ((Algebra.TensorProduct.map (tensorProductEquiv k A B).toAlgHom (.id k _)).comp
          (tensorProductEquiv k (A ⊗[k] B) C).toAlgHom) =
      (Algebra.TensorProduct.map (.id k _) (tensorProductEquiv k B C).toAlgHom).comp
        ((tensorProductEquiv k A (B ⊗[k] C)).toAlgHom.comp
          (map (Algebra.TensorProduct.assoc k k k A B C).toAlgHom)) := by
  refine tensor_algHom_ext fun n ab c ↦ ?_
  induction ab using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, arcGen_add, map_add] at hx hy ⊢; rw [hx, hy]
  | tmul a b =>
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tensorProductEquiv_arcGen_tmul, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul, map_arcGen]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun s _ ↦ ⟨(s.2.1, s.2.2 + s.1.2), (s.2.2, s.1.2)⟩)
      (fun t _ ↦ ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hs; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ht; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht ⊢
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hs; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
      exact Sigma.ext (Prod.ext (by dsimp; omega) rfl) (heq_of_eq rfl)
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ht; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at ht
      exact Sigma.ext (Prod.ext rfl (by dsimp; omega)) (heq_of_eq rfl)

/-- Left unitor coherence of `tensorProductEquiv` and `baseEquiv`. -/
theorem lid_comp_tensorProductEquiv :
    (Algebra.TensorProduct.map (baseEquiv k).toAlgHom (.id k (ArcAlgebra k A))).comp
        (tensorProductEquiv k k A).toAlgHom =
      (Algebra.TensorProduct.lid k (ArcAlgebra k A)).symm.toAlgHom.comp
        (map (Algebra.TensorProduct.lid k A).toAlgHom) := by
  refine tensor_algHom_ext fun n c a ↦ ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tensorProductEquiv_arcGen_tmul, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_arcGen, Algebra.TensorProduct.lid_tmul,
    arcGen_smul, Algebra.TensorProduct.lid_symm_apply]
  rw [Finset.sum_eq_single (0, n)]
  · dsimp only; rw [baseEquiv_arcGen_zero, show c = c • (1 : k) by simp, TensorProduct.smul_tmul]
    simp
  · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ hne (Prod.ext h0 (by omega)))
    simp [hm]
  · exact fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem

/-- Right unitor coherence of `tensorProductEquiv` and `baseEquiv`. -/
theorem rid_comp_tensorProductEquiv :
    (Algebra.TensorProduct.map (.id k (ArcAlgebra k A)) (baseEquiv k).toAlgHom).comp
        (tensorProductEquiv k A k).toAlgHom =
      (Algebra.TensorProduct.rid k k (ArcAlgebra k A)).symm.toAlgHom.comp
        (map (Algebra.TensorProduct.rid k k A).toAlgHom) := by
  refine tensor_algHom_ext fun n a c ↦ ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tensorProductEquiv_arcGen_tmul, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_arcGen, Algebra.TensorProduct.rid_tmul,
    arcGen_smul, Algebra.TensorProduct.rid_symm_apply]
  rw [Finset.sum_eq_single (n, 0)]
  · dsimp only; rw [baseEquiv_arcGen_zero, show c = c • (1 : k) by simp, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']; simp
  · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ hne (Prod.ext (by omega) h0))
    simp [hm]
  · exact fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem

/-- Symmetry coherence of `tensorProductEquiv` with `Algebra.TensorProduct.comm`. -/
theorem comm_comp_tensorProductEquiv :
    (Algebra.TensorProduct.comm k (ArcAlgebra k A) (ArcAlgebra k B)).toAlgHom.comp
        (tensorProductEquiv k A B).toAlgHom =
      (tensorProductEquiv k B A).toAlgHom.comp
        (map (Algebra.TensorProduct.comm k A B).toAlgHom) := by
  refine tensor_algHom_ext fun n a b ↦ ?_
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tensorProductEquiv_arcGen_tmul, map_sum,
    Algebra.TensorProduct.comm_tmul, map_arcGen]
  exact Finset.Nat.sum_antidiagonal_swap
    (f := fun p : ℕ × ℕ ↦ arcGen k B p.1 b ⊗ₜ[k] arcGen k A p.2 a)

@[simp] theorem algHomEquivPowerSeries_lift_comp_tensorProductEquiv
    (φ₁ : ArcAlgebra k A →ₐ[k] R) (φ₂ : ArcAlgebra k B →ₐ[k] R) :
    algHomEquivPowerSeries k (A ⊗[k] B) R
        ((Algebra.TensorProduct.lift φ₁ φ₂ (fun _ _ ↦ Commute.all _ _)).comp
          (tensorProductEquiv k A B).toAlgHom) =
      Algebra.TensorProduct.lift (algHomEquivPowerSeries k A R φ₁)
        (algHomEquivPowerSeries k B R φ₂) (fun _ _ ↦ Commute.all _ _) :=
  Algebra.TensorProduct.ext' fun a b ↦ PowerSeries.ext fun n ↦ by
    simp [tensorProductEquiv_arcGen_tmul, PowerSeries.coeff_mul]

private lemma map_id_right_comp_tensor {M N H : Type*} [CommRing M] [Algebra k M] [CommRing N]
    [Algebra k N] [CommRing H] [Algebra k H] {F : ArcAlgebra k N →ₐ[k] R} (f : M →ₐ[k] N) :
    (Algebra.TensorProduct.map (F.comp (map f)) (.id k (ArcAlgebra k H))).comp
        (tensorProductEquiv k M H).toAlgHom =
      (Algebra.TensorProduct.map F (.id k _)).comp
        ((tensorProductEquiv k N H).toAlgHom.comp
          (map (Algebra.TensorProduct.map f (.id k H)))) := by
  rw [← AlgHom.id_comp (.id k (ArcAlgebra k H)), ← map_id (k := k) (A := H),
    Algebra.TensorProduct.map_comp, AlgHom.comp_assoc, map_tensorProduct_comp_tensorProductEquiv,
    map_id, AlgHom.id_comp]

private lemma map_id_left_comp_tensor {M H N : Type*} [CommRing M] [Algebra k M] [CommRing H]
    [Algebra k H] [CommRing N] [Algebra k N] {G : ArcAlgebra k N →ₐ[k] R} (g : H →ₐ[k] N) :
    (Algebra.TensorProduct.map (.id k (ArcAlgebra k M)) (G.comp (map g))).comp
        (tensorProductEquiv k M H).toAlgHom =
      (Algebra.TensorProduct.map (.id k _) G).comp
        ((tensorProductEquiv k M N).toAlgHom.comp
          (map (Algebra.TensorProduct.map (.id k M) g))) := by
  rw [← AlgHom.id_comp (.id k (ArcAlgebra k M)), ← map_id (k := k) (A := M),
    Algebra.TensorProduct.map_comp, AlgHom.comp_assoc, map_tensorProduct_comp_tensorProductEquiv,
    map_id, AlgHom.id_comp]

/-- Monoidal transport of coassociativity along `ArcAlgebra`. -/
theorem lift_coassoc_algHom {M H : Type*} [CommRing M] [Algebra k M] [CommRing H] [Algebra k H]
    (ρ : M →ₐ[k] M ⊗[k] H) (Δ : H →ₐ[k] H ⊗[k] H)
    (hbase : (Algebra.TensorProduct.assoc k k k M H H).toAlgHom.comp
      ((Algebra.TensorProduct.map ρ (.id k H)).comp ρ) =
      (Algebra.TensorProduct.map (.id k M) Δ).comp ρ) :
    let ρ' := (tensorProductEquiv k M H).toAlgHom.comp (map ρ)
    let Δ' := (tensorProductEquiv k H H).toAlgHom.comp (map Δ)
    (Algebra.TensorProduct.assoc k k k (ArcAlgebra k M) (ArcAlgebra k H)
        (ArcAlgebra k H)).toAlgHom.comp ((Algebra.TensorProduct.map ρ' (.id k _)).comp ρ') =
      (Algebra.TensorProduct.map (.id k _) Δ').comp ρ' := by
  intro ρ' Δ'
  calc (Algebra.TensorProduct.assoc k k k _ _ _).toAlgHom.comp
          ((Algebra.TensorProduct.map ρ' (.id k _)).comp ρ')
      = ((Algebra.TensorProduct.assoc k k k _ _ _).toAlgHom.comp
          ((Algebra.TensorProduct.map (tensorProductEquiv k M H).toAlgHom (.id k _)).comp
            (tensorProductEquiv k (M ⊗[k] H) H).toAlgHom)).comp
          (map ((Algebra.TensorProduct.map ρ (.id k H)).comp ρ)) := by
        dsimp only [ρ']
        rw [← AlgHom.comp_assoc (Algebra.TensorProduct.map _ _), map_id_right_comp_tensor]
        simp only [AlgHom.comp_assoc, ← map_comp]
    _ = (Algebra.TensorProduct.map (.id k _) (tensorProductEquiv k H H).toAlgHom).comp
          ((tensorProductEquiv k M (H ⊗[k] H)).toAlgHom.comp
            (map ((Algebra.TensorProduct.assoc k k k M H H).toAlgHom.comp
              ((Algebra.TensorProduct.map ρ (.id k H)).comp ρ)))) := by
        rw [assoc_comp_tensorProductEquiv]; simp only [AlgHom.comp_assoc, ← map_comp]
    _ = (Algebra.TensorProduct.map (.id k _) Δ').comp ρ' := by
        rw [hbase]; symm
        change ((Algebra.TensorProduct.map (.id k _) _).comp
          (tensorProductEquiv k M H).toAlgHom).comp (map ρ) = _
        rw [map_id_left_comp_tensor]; simp only [AlgHom.comp_assoc, ← map_comp]

/-- Monoidal transport of right counitality along `ArcAlgebra`. -/
theorem lift_lTensor_counit_algHom {M H : Type*} [CommRing M] [Algebra k M] [CommRing H]
    [Algebra k H] (ρ : M →ₐ[k] M ⊗[k] H) (ε : H →ₐ[k] k)
    (hbase : (Algebra.TensorProduct.map (.id k M) ε).comp ρ =
      (Algebra.TensorProduct.rid k k M).symm.toAlgHom) :
    (Algebra.TensorProduct.map (.id k (ArcAlgebra k M))
        ((baseEquiv k).toAlgHom.comp (map ε))).comp
        ((tensorProductEquiv k M H).toAlgHom.comp (map ρ)) =
      (Algebra.TensorProduct.rid k k (ArcAlgebra k M)).symm.toAlgHom := by
  have hrid : (Algebra.TensorProduct.rid k k M).toAlgHom.comp
      (Algebra.TensorProduct.rid k k M).symm.toAlgHom = .id k M := by ext m; simp
  rw [← AlgHom.comp_assoc (Algebra.TensorProduct.map _ _), map_id_left_comp_tensor]
  simp only [AlgHom.comp_assoc, ← map_comp, hbase]
  rw [← AlgHom.comp_assoc, rid_comp_tensorProductEquiv, AlgHom.comp_assoc, ← map_comp, hrid,
    map_id, AlgHom.comp_id]
end Monoidal

section HopfAndComodule
variable {k : Type*} [CommRing k]

private lemma tensorMap_id_right_apply {M N C : Type*} [CommRing M] [Algebra k M] [CommRing N]
    [Algebra k N] [CommRing C] [Algebra k C] (f : M →ₐ[k] N) (z : M ⊗[k] C) :
    Algebra.TensorProduct.map f (.id k C) z = f.toLinearMap.rTensor C z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp | add x y hx hy => simp [map_add, hx, hy]

private lemma tensorMap_id_left_apply {M C D : Type*} [CommRing M] [Algebra k M] [CommRing C]
    [Algebra k C] [CommRing D] [Algebra k D] (g : C →ₐ[k] D) (z : M ⊗[k] C) :
    Algebra.TensorProduct.map (.id k M) g z = g.toLinearMap.lTensor M z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp | add x y hx hy => simp [map_add, hx, hy]

private lemma tensorLift_id_right_apply {H : Type*} [CommRing H] [Algebra k H] (f : H →ₐ[k] H)
    (z : H ⊗[k] H) : Algebra.TensorProduct.lift f (.id k H) (fun _ _ ↦ Commute.all _ _) z =
      LinearMap.mul' k H (f.toLinearMap.rTensor H z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp | add x y hx hy => simp [map_add, hx, hy]

private lemma tensorLift_id_left_apply {H : Type*} [CommRing H] [Algebra k H] (f : H →ₐ[k] H)
    (z : H ⊗[k] H) : Algebra.TensorProduct.lift (.id k H) f (fun _ _ ↦ Commute.all _ _) z =
      LinearMap.mul' k H (f.toLinearMap.lTensor H z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp | add x y hx hy => simp [map_add, hx, hy]

section Bialgebra
variable (k) (H : Type*) [CommRing H] [Bialgebra k H]
/-- Induced comultiplication `k`-algebra homomorphism on `HS^∞_{H/k}`. -/
def comulAlgHom : ArcAlgebra k H →ₐ[k] ArcAlgebra k H ⊗[k] ArcAlgebra k H :=
  (tensorProductEquiv k H H).toAlgHom.comp (map (Bialgebra.comulAlgHom k H))

/-- Definitional unfolding of `ArcAlgebra.comulAlgHom`. -/
theorem comulAlgHom_def :
    comulAlgHom k H = (tensorProductEquiv k H H).toAlgHom.comp (map (Bialgebra.comulAlgHom k H)) :=
  rfl

/-- Induced counit `k`-algebra homomorphism on `HS^∞_{H/k}`. -/
def counitAlgHom : ArcAlgebra k H →ₐ[k] k :=
  (baseEquiv k).toAlgHom.comp (map (Bialgebra.counitAlgHom k H))

/-- Definitional unfolding of `ArcAlgebra.counitAlgHom`. -/
theorem counitAlgHom_def :
    counitAlgHom k H = (baseEquiv k).toAlgHom.comp (map (Bialgebra.counitAlgHom k H)) := rfl

/-- Left counitality of `ArcAlgebra.counitAlgHom` and `ArcAlgebra.comulAlgHom`. -/
theorem rTensor_counitAlgHom_comp_comulAlgHom :
    (Algebra.TensorProduct.map (counitAlgHom k H) (.id k (ArcAlgebra k H))).comp
        (comulAlgHom k H) = (Algebra.TensorProduct.lid k (ArcAlgebra k H)).symm.toAlgHom := by
  have hbase : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (.id k H)).comp
        (Bialgebra.comulAlgHom k H) = (Algebra.TensorProduct.lid k H).symm.toAlgHom :=
    AlgHom.toLinearMap_injective (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H))
  have hlid : (Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.lid k H).symm.toAlgHom = .id k H := by ext h; simp
  rw [counitAlgHom_def, comulAlgHom_def, ← AlgHom.comp_assoc (Algebra.TensorProduct.map _ _),
    map_id_right_comp_tensor]
  simp only [AlgHom.comp_assoc, ← map_comp, hbase]
  rw [← AlgHom.comp_assoc, lid_comp_tensorProductEquiv, AlgHom.comp_assoc, ← map_comp, hlid,
    map_id, AlgHom.comp_id]

/-- Induced `k`-coalgebra structure on `HS^∞_{H/k}` for any commutative `k`-bialgebra `H`. -/
instance instCoalgebra : Coalgebra k (ArcAlgebra k H) where
  comul := (comulAlgHom k H).toLinearMap
  counit := (counitAlgHom k H).toLinearMap
  coassoc := congr($(lift_coassoc_algHom (Bialgebra.comulAlgHom k H) (Bialgebra.comulAlgHom k H)
    (AlgHom.toLinearMap_injective (Coalgebra.coassoc (R := k) (A := H)))).toLinearMap)
  rTensor_counit_comp_comul := congr($(rTensor_counitAlgHom_comp_comulAlgHom k H).toLinearMap)
  lTensor_counit_comp_comul := congr($(lift_lTensor_counit_algHom (Bialgebra.comulAlgHom k H)
    (Bialgebra.counitAlgHom k H)
    (AlgHom.toLinearMap_injective
      (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H)))).toLinearMap)

/-- Induced commutative `k`-bialgebra structure on `HS^∞_{H/k}`. -/
instance instBialgebra : Bialgebra k (ArcAlgebra k H) :=
  Bialgebra.mk' k (ArcAlgebra k H) (map_one (counitAlgHom k H))
    (fun {a b} ↦ map_mul (counitAlgHom k H) a b) (map_one (comulAlgHom k H))
    (fun {a b} ↦ map_mul (comulAlgHom k H) a b)

@[simp] theorem bialgebraComulAlgHom_eq :
    Bialgebra.comulAlgHom k (ArcAlgebra k H) = comulAlgHom k H := AlgHom.toLinearMap_injective rfl

@[simp] theorem bialgebraCounitAlgHom_eq :
    Bialgebra.counitAlgHom k (ArcAlgebra k H) = counitAlgHom k H := AlgHom.toLinearMap_injective rfl

@[simp, grind =] theorem counit_arcGen_zero (h : H) :
    Coalgebra.counit (R := k) (arcGen k H 0 h) = Coalgebra.counit (R := k) h := by
  change counitAlgHom k H (arcGen k H 0 h) = _; simp [counitAlgHom_def]

@[simp, grind =] theorem counit_arcGen_succ (n : ℕ) (h : H) :
    Coalgebra.counit (R := k) (arcGen k H (n + 1) h) = 0 := by
  change counitAlgHom k H (arcGen k H (n + 1) h) = 0; simp [counitAlgHom_def]

/-- Cocommutativity of `HS^∞_{H/k}` inherited from a cocommutative commutative `k`-bialgebra. -/
instance instIsCocomm [Coalgebra.IsCocomm k H] : Coalgebra.IsCocomm k (ArcAlgebra k H) where
  comm_comp_comul := by
    have hbase : (Algebra.TensorProduct.comm k H H).toAlgHom.comp (Bialgebra.comulAlgHom k H) =
        Bialgebra.comulAlgHom k H :=
      AlgHom.toLinearMap_injective (Coalgebra.comm_comp_comul k H)
    have hAlg : (Algebra.TensorProduct.comm k (ArcAlgebra k H) (ArcAlgebra k H)).toAlgHom.comp
        (comulAlgHom k H) = comulAlgHom k H := by
      rw [comulAlgHom_def, ← AlgHom.comp_assoc, comm_comp_tensorProductEquiv, AlgHom.comp_assoc,
        ← map_comp, hbase]
    exact congr($(hAlg).toLinearMap)

/-- Canonical convolution isomorphism `WithConv (HS^∞_{H/k} →ₐ[k] R) ≃* WithConv (H →ₐ[k] R⟦t⟧)`. -/
def pointsMulEquiv (R : Type*) [CommRing R] [Algebra k R] :
    WithConv (ArcAlgebra k H →ₐ[k] R) ≃* WithConv (H →ₐ[k] PowerSeries R) where
  toFun f := toConv (algHomEquivPowerSeries k H R f.ofConv)
  invFun g := toConv ((algHomEquivPowerSeries k H R).symm g.ofConv)
  left_inv f := WithConv.ext ((algHomEquivPowerSeries k H R).symm_apply_apply f.ofConv)
  right_inv g := WithConv.ext ((algHomEquivPowerSeries k H R).apply_symm_apply g.ofConv)
  map_mul' f₁ f₂ := by
    apply WithConv.ofConv_injective
    have hm : (f₁ * f₂).ofConv =
        (Algebra.TensorProduct.lift f₁.ofConv f₂.ofConv (fun _ _ ↦ Commute.all _ _)).comp
          (comulAlgHom k H) := AlgHom.ext fun x ↦ AlgHom.convMul_apply f₁ f₂ x
    have hm' : (toConv (algHomEquivPowerSeries k H R f₁.ofConv) *
          toConv (algHomEquivPowerSeries k H R f₂.ofConv)).ofConv =
        (Algebra.TensorProduct.lift (algHomEquivPowerSeries k H R f₁.ofConv)
          (algHomEquivPowerSeries k H R f₂.ofConv) (fun _ _ ↦ Commute.all _ _)).comp
          (Bialgebra.comulAlgHom k H) := AlgHom.ext fun h ↦ AlgHom.convMul_apply _ _ h
    rw [ofConv_toConv, hm, comulAlgHom_def, ← AlgHom.comp_assoc,
      algHomEquivPowerSeries_comp_map, algHomEquivPowerSeries_lift_comp_tensorProductEquiv, hm']

@[simp, grind =] theorem pointsMulEquiv_ofConv {R : Type*} [CommRing R] [Algebra k R]
    (f : WithConv (ArcAlgebra k H →ₐ[k] R)) :
    (pointsMulEquiv k H R f).ofConv = algHomEquivPowerSeries k H R f.ofConv := rfl

@[simp, grind =] theorem pointsMulEquiv_symm_ofConv {R : Type*} [CommRing R] [Algebra k R]
    (g : WithConv (H →ₐ[k] PowerSeries R)) :
    ((pointsMulEquiv k H R).symm g).ofConv = (algHomEquivPowerSeries k H R).symm g.ofConv := rfl

/-- Naturality of `pointsMulEquiv` under `k`-algebra homomorphisms of the value algebra. -/
theorem pointsMulEquiv_mapValue {R S : Type*} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (f : WithConv (ArcAlgebra k H →ₐ[k] R)) :
    pointsMulEquiv k H S (AlgHom.mapValue (H := ArcAlgebra k H) φ f) =
      AlgHom.mapValue (H := H) (PowerSeries.mapAlgHom φ) (pointsMulEquiv k H R f) := by
  apply WithConv.ofConv_injective; simp [algHomEquivPowerSeries_postcomp]
end Bialgebra

section Hopf
variable (k) (H : Type*) [CommRing H] [HopfAlgebra k H]
/-- Right antipode identity on `H` in `AlgHom` form. -/
theorem hopf_mul_antipode_rTensor :
    (Algebra.TensorProduct.lift (HopfAlgebra.antipodeAlgHom k H) (.id k H)
      (fun _ _ ↦ Commute.all _ _)).comp (Bialgebra.comulAlgHom k H) =
    (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H) :=
  AlgHom.ext fun _ ↦ by simp [tensorLift_id_right_apply]

/-- Left antipode identity on `H` in `AlgHom` form. -/
theorem hopf_mul_antipode_lTensor :
    (Algebra.TensorProduct.lift (.id k H) (HopfAlgebra.antipodeAlgHom k H)
      (fun _ _ ↦ Commute.all _ _)).comp (Bialgebra.comulAlgHom k H) =
    (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H) :=
  AlgHom.ext fun _ ↦ by simp [tensorLift_id_left_apply]

/-- Induced commutative `k`-Hopf algebra structure on `HS^∞_{H/k}` with antipode
`ArcAlgebra.map (HopfAlgebra.antipodeAlgHom k H)`. -/
instance instHopfAlgebra : HopfAlgebra k (ArcAlgebra k H) :=
  HopfAlgebra.ofAlgHom (map (HopfAlgebra.antipodeAlgHom k H))
    (by
      have hlift : Algebra.TensorProduct.lift (map (HopfAlgebra.antipodeAlgHom k H)) (.id k _)
            (fun _ _ ↦ Commute.all _ _) =
          Algebra.TensorProduct.lift (map (HopfAlgebra.antipodeAlgHom k H)) (map (.id k H))
            (fun _ _ ↦ Commute.all _ _) :=
        Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ by simp) (AlgHom.ext fun _ ↦ by simp)
      rw [bialgebraComulAlgHom_eq, bialgebraCounitAlgHom_eq, comulAlgHom_def, counitAlgHom_def,
        hlift, ← AlgHom.comp_assoc, lift_map_comp_tensorProductEquiv, ← map_comp,
        hopf_mul_antipode_rTensor k H, map_comp, ← AlgHom.comp_assoc, ofId_comp_baseEquiv])
    (by
      have hlift : Algebra.TensorProduct.lift (.id k _) (map (HopfAlgebra.antipodeAlgHom k H))
            (fun _ _ ↦ Commute.all _ _) =
          Algebra.TensorProduct.lift (map (.id k H)) (map (HopfAlgebra.antipodeAlgHom k H))
            (fun _ _ ↦ Commute.all _ _) :=
        Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ by simp) (AlgHom.ext fun _ ↦ by simp)
      rw [bialgebraComulAlgHom_eq, bialgebraCounitAlgHom_eq, comulAlgHom_def, counitAlgHom_def,
        hlift, ← AlgHom.comp_assoc, lift_map_comp_tensorProductEquiv, ← map_comp,
        hopf_mul_antipode_lTensor k H, map_comp, ← AlgHom.comp_assoc, ofId_comp_baseEquiv])

@[simp] theorem antipodeAlgHom_eq :
    HopfAlgebra.antipodeAlgHom k (ArcAlgebra k H) = map (HopfAlgebra.antipodeAlgHom k H) :=
  AlgHom.toLinearMap_injective rfl

@[simp, grind =] theorem antipode_arcGen (n : ℕ) (h : H) :
    HopfAlgebra.antipode k (arcGen k H n h) = arcGen k H n (HopfAlgebra.antipode k h) := by
  change HopfAlgebra.antipodeAlgHom k (ArcAlgebra k H) (arcGen k H n h) = _
  rw [antipodeAlgHom_eq, map_arcGen]; rfl
end Hopf

section ComoduleAlgebra
variable (k) (H A : Type*) [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]
  [TauCeti.ComoduleAlgebra k H A]
/-- Induced coaction `k`-algebra homomorphism `HS^∞_{A/k} →ₐ[k] HS^∞_{A/k} ⊗_k HS^∞_{H/k}`. -/
def coactAlgHom : ArcAlgebra k A →ₐ[k] ArcAlgebra k A ⊗[k] ArcAlgebra k H :=
  (tensorProductEquiv k A H).toAlgHom.comp (map (TauCeti.ComoduleAlgebra.coactAlgHom k H A))

/-- Definitional unfolding of `ArcAlgebra.coactAlgHom`. -/
theorem coactAlgHom_def :
    coactAlgHom k H A =
      (tensorProductEquiv k A H).toAlgHom.comp (map (TauCeti.ComoduleAlgebra.coactAlgHom k H A)) :=
  rfl

/-- Coassociativity of `TauCeti.ComoduleAlgebra.coactAlgHom` as `AlgHom`s. -/
theorem comoduleAlgebra_coactAlgHom_coassoc :
    (Algebra.TensorProduct.assoc k k k A H H).toAlgHom.comp
        ((Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom k H A) (.id k H)).comp
          (TauCeti.ComoduleAlgebra.coactAlgHom k H A)) =
      (Algebra.TensorProduct.map (.id k A) (Bialgebra.comulAlgHom k H)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom k H A) := AlgHom.ext fun a ↦ by
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tensorMap_id_right_apply,
    tensorMap_id_left_apply, TauCeti.ComoduleAlgebra.toLinearMap_coactAlgHom,
    Bialgebra.toLinearMap_comulAlgHom, TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  exact TauCeti.Comodule.coassoc_apply (R := k) (C := H) (M := A) a

/-- Right counitality of `TauCeti.ComoduleAlgebra.coactAlgHom` as `AlgHom`s. -/
theorem comoduleAlgebra_lTensor_counit_coactAlgHom :
    (Algebra.TensorProduct.map (.id k A) (Bialgebra.counitAlgHom k H)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom k H A) =
      (Algebra.TensorProduct.rid k k A).symm.toAlgHom :=
  AlgHom.ext fun _ ↦ by simp [tensorMap_id_left_apply]

/-- Induced right `HS^∞_{H/k}`-comodule structure on `HS^∞_{A/k}`. -/
instance instComodule : TauCeti.Comodule k (ArcAlgebra k H) (ArcAlgebra k A) where
  coact := (coactAlgHom k H A).toLinearMap
  coassoc := congr($(lift_coassoc_algHom (TauCeti.ComoduleAlgebra.coactAlgHom k H A)
    (Bialgebra.comulAlgHom k H) (comoduleAlgebra_coactAlgHom_coassoc k H A)).toLinearMap)
  lTensor_counit_comp_coact := congr($(lift_lTensor_counit_algHom
    (TauCeti.ComoduleAlgebra.coactAlgHom k H A) (Bialgebra.counitAlgHom k H)
    (comoduleAlgebra_lTensor_counit_coactAlgHom k H A)).toLinearMap)

/-- Induced commutative right `HS^∞_{H/k}`-comodule algebra structure on `HS^∞_{A/k}`. -/
instance instComoduleAlgebra : TauCeti.ComoduleAlgebra k (ArcAlgebra k H) (ArcAlgebra k A) where
  coact_one := map_one (coactAlgHom k H A)
  coact_mul := map_mul (coactAlgHom k H A)

@[simp] theorem comoduleAlgebra_coactAlgHom_eq :
    TauCeti.ComoduleAlgebra.coactAlgHom k (ArcAlgebra k H) (ArcAlgebra k A) =
      coactAlgHom k H A := by ext x; simp; rfl

/-- The functorial map out of `HS^∞_{(A^{co H})/k}` lands in `(HS^∞_{A/k})^{co HS^∞_{H/k}}`. -/
theorem map_coinvariants_val_range_le :
    (map (TauCeti.ComoduleAlgebra.coinvariants k H A).val).range ≤
      TauCeti.ComoduleAlgebra.coinvariants k (ArcAlgebra k H) (ArcAlgebra k A) := by
  let j := (TauCeti.ComoduleAlgebra.coinvariants k H A).val
  have hj : (TauCeti.ComoduleAlgebra.coactAlgHom k H A).comp j =
      Algebra.TensorProduct.includeLeft.comp j :=
    (TauCeti.ComoduleAlgebra.range_le_coinvariants_iff j).mp fun _ ⟨c, hc⟩ ↦ hc ▸ c.property
  rw [TauCeti.ComoduleAlgebra.range_le_coinvariants_iff, comoduleAlgebra_coactAlgHom_eq,
    coactAlgHom_def, AlgHom.comp_assoc, ← map_comp, hj, map_comp, ← AlgHom.comp_assoc,
    tensorProductEquiv_comp_map_includeLeft]

/-- Canonical comparison `HS^∞_{(A^{co H})/k} →ₐ[k] (HS^∞_{A/k})^{co HS^∞_{H/k}}`. -/
def coinvariantsComparison :
    ArcAlgebra k (TauCeti.ComoduleAlgebra.coinvariants k H A) →ₐ[k]
      TauCeti.ComoduleAlgebra.coinvariants k (ArcAlgebra k H) (ArcAlgebra k A) :=
  (map (TauCeti.ComoduleAlgebra.coinvariants k H A).val).codRestrict _ fun x ↦
    map_coinvariants_val_range_le k H A ⟨x, rfl⟩

@[simp, grind =] theorem coe_coinvariantsComparison_apply
    (x : ArcAlgebra k (TauCeti.ComoduleAlgebra.coinvariants k H A)) :
    (coinvariantsComparison k H A x : ArcAlgebra k A) =
      map (TauCeti.ComoduleAlgebra.coinvariants k H A).val x := rfl

variable {k H A} in
/-- Every arc coordinate `a^{(n)}` of `a ∈ A^{co H}` is coinvariant under `HS^∞_{H/k}`. -/
theorem arcGen_mem_coinvariants_of_mem {a : A}
    (ha : a ∈ TauCeti.ComoduleAlgebra.coinvariants k H A) (n : ℕ) :
    arcGen k A n a ∈ TauCeti.ComoduleAlgebra.coinvariants k (ArcAlgebra k H) (ArcAlgebra k A) := by
  simpa using (coinvariantsComparison k H A (arcGen k _ n ⟨a, ha⟩)).property

variable {k H A} in
/-- Right coaction of `g ∈ Hom_{Alg_k}(H, R)` on `x ∈ Hom_{Alg_k}(A, R)`. -/
def coactPoint {R : Type*} [CommRing R] [Algebra k R] (x : A →ₐ[k] R)
    (g : WithConv (H →ₐ[k] R)) : A →ₐ[k] R :=
  (Algebra.TensorProduct.lift x g.ofConv (fun _ _ ↦ Commute.all _ _)).comp
    (TauCeti.ComoduleAlgebra.coactAlgHom k H A)

variable {k H A} in
/-- Definitional unfolding of `coactPoint`. -/
theorem coactPoint_def {R : Type*} [CommRing R] [Algebra k R] (x : A →ₐ[k] R)
    (g : WithConv (H →ₐ[k] R)) :
    coactPoint x g = (Algebra.TensorProduct.lift x g.ofConv (fun _ _ ↦ Commute.all _ _)).comp
      (TauCeti.ComoduleAlgebra.coactAlgHom k H A) := rfl

variable {k H A} in
/-- Every coinvariant `a ∈ A^{co H}` is fixed by `coactPoint` for all `x` and `g`. -/
theorem coactPoint_apply_of_mem_coinvariants {R : Type*} [CommRing R] [Algebra k R]
    (x : A →ₐ[k] R) (g : WithConv (H →ₐ[k] R)) {a : A}
    (ha : a ∈ TauCeti.ComoduleAlgebra.coinvariants k H A) : coactPoint x g a = x a := by
  rw [coactPoint_def, AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
    TauCeti.ComoduleAlgebra.mem_coinvariants.mp ha]; simp

variable {k H A} in
/-- Under `algHomEquivPowerSeries` and `pointsMulEquiv`, the right coaction on `R`-points of
`HS^∞_{A/k}` by `HS^∞_{H/k}` coincides with `coactPoint` on `R⟦t⟧`-valued points. -/
theorem algHomEquivPowerSeries_coactPoint {R : Type*} [CommRing R] [Algebra k R]
    (x : ArcAlgebra k A →ₐ[k] R) (g : WithConv (ArcAlgebra k H →ₐ[k] R)) :
    algHomEquivPowerSeries k A R (coactPoint x g) =
      coactPoint (algHomEquivPowerSeries k A R x) (pointsMulEquiv k H R g) := by
  rw [coactPoint_def, comoduleAlgebra_coactAlgHom_eq, coactAlgHom_def, ← AlgHom.comp_assoc,
    algHomEquivPowerSeries_comp_map, algHomEquivPowerSeries_lift_comp_tensorProductEquiv,
    coactPoint_def, pointsMulEquiv_ofConv]
end ComoduleAlgebra
end HopfAndComodule
end Algebra.ArcAlgebra

/-! ### 4. Global `arcScheme` identification and functoriality on affine schemes -/

namespace AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry.Scheme.JetScheme
section AffineArcScheme
variable (k : Type u) [CommRing k]
/-- Canonical `k`-algebra isomorphism `Γ(Spec A, ⊤) ≃ₐ[k] A` for a commutative `k`-algebra `A`. -/
def gammaSpecAlgEquiv (A : Type u) [CommRing A] [Algebra k A] : Γ(Spec (.of A), ⊤) ≃ₐ[k] A :=
  AlgEquiv.ofCommutes (e := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv) fun r ↦ by
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))) r
    have halg : algebraMap k Γ(Spec (.of A), ⊤) r =
        (Scheme.ΓSpecIso (.of A)).inv.hom (algebraMap k A r) := by
      change ((Spec (.of A)).baseRingToStructurePresheaf k).app (op ⊤) r = _
      rw [baseRingToStructurePresheaf_app_top, CommRingCat.ofHom_apply,
        Modules.baseRingToGlobalSections_apply, specOverSpec_over]; exact hnat.symm
    change (Scheme.ΓSpecIso (.of A)).hom.hom (algebraMap k Γ(Spec (.of A), ⊤) r) = algebraMap k A r
    rw [halg]; exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).inv_hom_id _

@[simp] theorem gammaSpecAlgEquiv_toRingHom (A : Type u) [CommRing A] [Algebra k A] :
    (gammaSpecAlgEquiv k A : Γ(Spec (.of A), ⊤) →+* A) = (Scheme.ΓSpecIso (.of A)).hom.hom := rfl

@[simp] theorem gammaSpecAlgEquiv_symm_toRingHom (A : Type u) [CommRing A] [Algebra k A] :
    ((gammaSpecAlgEquiv k A).symm : A →+* Γ(Spec (.of A), ⊤)) =
      (Scheme.ΓSpecIso (.of A)).inv.hom := rfl

/-- On an affine `k`-scheme `Spec A`, `(Spec (.of A)).arcScheme k ≅ Spec (.of (ArcAlgebra k A))`. -/
def arcSchemeSpecIso (A : Type u) [CommRing A] [Algebra k A] :
    (Spec (.of A)).arcScheme k ≅ Spec (.of (Algebra.ArcAlgebra k A)) := by
  let X : Scheme.{u} := Spec (.of A)
  let Utop : X.AffineZariskiSite := ⟨⊤, isAffineOpen_top X⟩
  let ιTop : (X.arcSchemeCover k).X Utop ⟶ X.arcScheme k := (X.arcSchemeCover k).f Utop
  have hsurj : Function.Surjective ιTop.base := by
    rw [← Set.range_eq_univ]
    exact congrArg SetLike.coe (by rw [← X.arcSchemeToBase_preimage k Utop]; rfl :
      ιTop.opensRange = ⊤)
  have : Epi ιTop.base := (TopCat.epi_iff_surjective ιTop.base).mpr hsurj
  have : IsIso ιTop := IsOpenImmersion.isIso ιTop
  let eRing : Algebra.ArcAlgebra k Γ(X, ⊤) ≃ₐ[k] Algebra.ArcAlgebra k A :=
    AlgEquiv.ofAlgHom (Algebra.ArcAlgebra.map (gammaSpecAlgEquiv k A).toAlgHom)
      (Algebra.ArcAlgebra.map (gammaSpecAlgEquiv k A).symm.toAlgHom)
      (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
        (gammaSpecAlgEquiv k A).toAlgHom.comp (gammaSpecAlgEquiv k A).symm.toAlgHom = .id k _),
        Algebra.ArcAlgebra.map_id])
      (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
        (gammaSpecAlgEquiv k A).symm.toAlgHom.comp (gammaSpecAlgEquiv k A).toAlgHom = .id k _),
        Algebra.ArcAlgebra.map_id])
  exact (asIso ιTop).symm ≪≫ (Scheme.Spec.mapIso eRing.toRingEquiv.toCommRingCatIso.op).symm

/-- Compatibility of `(arcSchemeSpecIso k A).inv` with `arcSchemeToBase` and `ofBaseAlgHom`. -/
@[reassoc (attr := simp)]
theorem arcSchemeSpecIso_inv_toBase (A : Type u) [CommRing A] [Algebra k A] :
    (arcSchemeSpecIso k A).inv ≫ (Spec (.of A)).arcSchemeToBase k =
      Spec.map (CommRingCat.ofHom
        (Algebra.ArcAlgebra.ofBaseAlgHom k A : A →+* Algebra.ArcAlgebra k A)) := by
  let X : Scheme.{u} := Spec (.of A)
  let Utop : X.AffineZariskiSite := ⟨⊤, isAffineOpen_top X⟩
  let ιTop : Spec (.of (Algebra.ArcAlgebra k Γ(X, ⊤))) ⟶ X.arcScheme k :=
    (X.arcSchemeCover k).f Utop
  let eTop : CommRingCat.of Γ(X, ⊤) ⟶ CommRingCat.of (Algebra.ArcAlgebra k Γ(X, ⊤)) :=
    (X.toArcPresheaf k).app (op ⊤)
  let gTop : CommRingCat.of (Algebra.ArcAlgebra k Γ(X, ⊤)) ⟶
      CommRingCat.of (Algebra.ArcAlgebra k A) :=
    CommRingCat.ofHom (Algebra.ArcAlgebra.map (gammaSpecAlgEquiv k A).toAlgHom).toRingHom
  have hinv : (arcSchemeSpecIso k A).inv = Spec.map gTop ≫ ιTop := rfl
  have hcov : ιTop ≫ X.arcSchemeToBase k = Spec.map eTop ≫ Utop.property.fromSpec :=
    X.arcSchemeCover_f_toBase k Utop
  have hfrom : Utop.property.fromSpec = Spec.map (Scheme.ΓSpecIso (.of A)).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  change (arcSchemeSpecIso k A).inv ≫ X.arcSchemeToBase k = _
  rw [hinv, Category.assoc, hcov, hfrom, ← Spec.map_comp_assoc, ← Spec.map_comp]; congr 1; ext a
  change Algebra.ArcAlgebra.map (gammaSpecAlgEquiv k A).toAlgHom
    (Algebra.ArcAlgebra.arcGen k Γ(X, ⊤) 0 ((Scheme.ΓSpecIso (.of A)).inv a)) =
    Algebra.ArcAlgebra.arcGen k A 0 a
  rw [Algebra.ArcAlgebra.map_arcGen]; congr 1
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).inv_hom_id a

@[reassoc (attr := simp)]
theorem arcSchemeSpecIso_hom_specMap_ofBase (A : Type u) [CommRing A] [Algebra k A] :
    (arcSchemeSpecIso k A).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.ArcAlgebra.ofBaseAlgHom k A : A →+* Algebra.ArcAlgebra k A)) =
      (Spec (.of A)).arcSchemeToBase k := by
  rw [← arcSchemeSpecIso_inv_toBase, Iso.hom_inv_id_assoc]

/-- `(arcSchemeSpecIso k A).hom` is a morphism of `Spec k`-schemes. -/
instance instIsOverArcSchemeSpecIsoHom (A : Type u) [CommRing A] [Algebra k A] :
    (arcSchemeSpecIso k A).hom.IsOver (Spec (.of k)) :=
  ⟨by
    have halg : Spec.map (CommRingCat.ofHom
          (Algebra.ArcAlgebra.ofBaseAlgHom k A : A →+* Algebra.ArcAlgebra k A)) ≫
        (Spec (.of A) ↘ Spec (.of k)) = (Spec (.of (Algebra.ArcAlgebra k A)) ↘ Spec (.of k)) := by
      simp only [specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext c; exact (Algebra.ArcAlgebra.ofBaseAlgHom k A).commutes c
    rw [← halg, ← Category.assoc, arcSchemeSpecIso_hom_specMap_ofBase]; rfl⟩

/-- `(arcSchemeSpecIso k A).inv` is a morphism of `Spec k`-schemes. -/
instance instIsOverArcSchemeSpecIsoInv (A : Type u) [CommRing A] [Algebra k A] :
    (arcSchemeSpecIso k A).inv.IsOver (Spec (.of k)) :=
  ⟨by
    rw [← cancel_epi (arcSchemeSpecIso k A).hom, Iso.hom_inv_id_assoc]
    exact (HomIsOver.comp_over (f := (arcSchemeSpecIso k A).hom) (S := Spec (.of k))).symm⟩

section Morphisms
variable {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing C] [Algebra k C]
/-- Functorial morphism `(Spec (.of B)).arcScheme k ⟶ (Spec (.of A)).arcScheme k`. -/
def arcSchemeSpecMap (f : A →ₐ[k] B) : (Spec (.of B)).arcScheme k ⟶ (Spec (.of A)).arcScheme k :=
  (arcSchemeSpecIso k B).hom ≫
    Spec.map (CommRingCat.ofHom (Algebra.ArcAlgebra.map f).toRingHom) ≫ (arcSchemeSpecIso k A).inv

/-- Definitional unfolding of `arcSchemeSpecMap`. -/
theorem arcSchemeSpecMap_def (f : A →ₐ[k] B) :
    arcSchemeSpecMap k f = (arcSchemeSpecIso k B).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.ArcAlgebra.map f).toRingHom) ≫
        (arcSchemeSpecIso k A).inv := rfl

@[reassoc (attr := simp)] theorem arcSchemeSpecMap_arcSchemeSpecIso_hom (f : A →ₐ[k] B) :
    arcSchemeSpecMap k f ≫ (arcSchemeSpecIso k A).hom =
      (arcSchemeSpecIso k B).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.ArcAlgebra.map f).toRingHom) := by
  simp [arcSchemeSpecMap_def]

@[reassoc (attr := simp)] theorem arcSchemeSpecIso_inv_arcSchemeSpecMap (f : A →ₐ[k] B) :
    (arcSchemeSpecIso k B).inv ≫ arcSchemeSpecMap k f =
      Spec.map (CommRingCat.ofHom (Algebra.ArcAlgebra.map f).toRingHom) ≫
        (arcSchemeSpecIso k A).inv := by simp [arcSchemeSpecMap_def]

/-- `arcSchemeSpecMap k f` commutes with `arcSchemeToBase` and `Spec.map f`. -/
@[reassoc (attr := simp)] theorem arcSchemeSpecMap_toBase (f : A →ₐ[k] B) :
    arcSchemeSpecMap k f ≫ (Spec (.of A)).arcSchemeToBase k =
      (Spec (.of B)).arcSchemeToBase k ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [arcSchemeSpecMap_def, Category.assoc, Category.assoc, arcSchemeSpecIso_inv_toBase]
  have hcomm : Spec.map (CommRingCat.ofHom (Algebra.ArcAlgebra.map f).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.ArcAlgebra.ofBaseAlgHom k A : A →+* Algebra.ArcAlgebra k A)) =
      Spec.map (CommRingCat.ofHom
        (Algebra.ArcAlgebra.ofBaseAlgHom k B : B →+* Algebra.ArcAlgebra k B)) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext a; exact Algebra.ArcAlgebra.map_arcGen f 0 a
  rw [hcomm, ← Category.assoc, arcSchemeSpecIso_hom_specMap_ofBase]

variable (A) in
@[simp] theorem arcSchemeSpecMap_id :
    arcSchemeSpecMap k (AlgHom.id k A) = 𝟙 ((Spec (.of A)).arcScheme k) := by
  rw [arcSchemeSpecMap_def, Algebra.ArcAlgebra.map_id]
  change (arcSchemeSpecIso k A).hom ≫ Spec.map (𝟙 _) ≫ (arcSchemeSpecIso k A).inv = _
  rw [Spec.map_id, Category.id_comp, Iso.hom_inv_id]

@[reassoc, simp] theorem arcSchemeSpecMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) :
    arcSchemeSpecMap k (g.comp f) = arcSchemeSpecMap k g ≫ arcSchemeSpecMap k f := by
  rw [arcSchemeSpecMap_def, arcSchemeSpecMap_def, arcSchemeSpecMap_def,
    Algebra.ArcAlgebra.map_comp]
  have hcomp : CommRingCat.ofHom
      ((Algebra.ArcAlgebra.map g).comp (Algebra.ArcAlgebra.map f)).toRingHom =
      CommRingCat.ofHom (Algebra.ArcAlgebra.map f).toRingHom ≫
        CommRingCat.ofHom (Algebra.ArcAlgebra.map g).toRingHom := rfl
  rw [hcomp, Spec.map_comp]; simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- `arcSchemeSpecMap k f` is a morphism of `Spec k`-schemes. -/
instance instIsOverArcSchemeSpecMap (f : A →ₐ[k] B) :
    (arcSchemeSpecMap k f).IsOver (Spec (.of k)) := by rw [arcSchemeSpecMap_def]; infer_instance

/-- When `f : A →ₐ[k] B` is surjective, `arcSchemeSpecMap k f` is a closed immersion. -/
theorem isClosedImmersion_arcSchemeSpecMap {f : A →ₐ[k] B} (hf : Function.Surjective f) :
    IsClosedImmersion (arcSchemeSpecMap k f) := by
  rw [arcSchemeSpecMap_def]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Algebra.ArcAlgebra.map f).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (Algebra.ArcAlgebra.map_surjective hf)
  infer_instance
end Morphisms
end AffineArcScheme
end AlgebraicGeometry.Scheme

/-! ### 5. Concrete non-vacuity and separation witnesses -/

namespace Algebra.ArcAlgebra
section Witnesses
/-- Non-reduced fat-point witness `A = ℚ[x] ⧸ (x^2)`: `HS^∞_{A/ℚ}` is nontrivial and non-reduced,
with `(x̄^{(0)})^2 = 0`, `x̄^{(0)} ≠ 0`, and `x̄^{(1)} = ∂̄^1(x̄^{(0)}) ≠ 0`. -/
theorem fatPoint_arcAlgebra_witness :
    let I : Ideal (MvPolynomial Unit ℚ) :=
      Ideal.span (Set.range fun _ : Unit ↦ MvPolynomial.X () ^ 2)
    let A := MvPolynomial Unit ℚ ⧸ I
    let xbar : A := Ideal.Quotient.mk I (MvPolynomial.X ())
    Nontrivial (ArcAlgebra ℚ A) ∧
      arcGen ℚ A 0 xbar ^ 2 = 0 ∧ arcGen ℚ A 0 xbar ≠ 0 ∧ arcGen ℚ A 1 xbar ≠ 0 := by
  dsimp only
  set I : Ideal (MvPolynomial Unit ℚ) := Ideal.span (Set.range fun _ : Unit ↦ MvPolynomial.X () ^ 2)
  set A := MvPolynomial Unit ℚ ⧸ I; set xbar : A := Ideal.Quotient.mk I (MvPolynomial.X ())
  let R := AdjoinRoot ((Polynomial.X : ℚ[X]) ^ 2); let ε : R := AdjoinRoot.root _
  have hε_sq : ε ^ 2 = 0 := AdjoinRoot.root_pow_eq_zero_of_le (le_refl 2)
  have hε_ne : ε ≠ 0 := fun h0 ↦ by
    have hc := AdjoinRoot.truncCoeff_algebraMap_mul_root_pow (R := ℚ) (n := 2) (d := 1)
      (by omega) (1 : ℚ)
    simp only [map_one, one_mul, pow_one] at hc
    change AdjoinRoot.truncCoeff 2 1 ε = 1 at hc; rw [h0, map_zero] at hc; exact zero_ne_one hc
  have hxbar_sq : xbar ^ 2 = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(), rfl⟩)
  let mkArc (s : PowerSeries R) (hs : s ^ 2 = 0) : A →ₐ[ℚ] PowerSeries R :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval fun _ : Unit ↦ s) <| by
      change I ≤ RingHom.ker (MvPolynomial.aeval fun _ : Unit ↦ s).toRingHom
      rw [Ideal.span_le]; rintro _ ⟨⟨⟩, rfl⟩; simp [hs]
  have hmk (s : PowerSeries R) (hs : s ^ 2 = 0) : mkArc s hs xbar = s := by
    change (MvPolynomial.aeval fun _ : Unit ↦ s) (MvPolynomial.X ()) = s; simp
  have hs₀ : (PowerSeries.C ε : PowerSeries R) ^ 2 = 0 := by rw [← map_pow, hε_sq, map_zero]
  have hs₁ : (PowerSeries.C ε * PowerSeries.X : PowerSeries R) ^ 2 = 0 := by
    calc (PowerSeries.C ε * PowerSeries.X) ^ 2 = PowerSeries.C (ε ^ 2) * PowerSeries.X ^ 2 := by
          rw [map_pow]; ring
      _ = 0 := by rw [hε_sq, map_zero, zero_mul]
  have hφ₀ : (algHomEquivPowerSeries ℚ A R).symm (mkArc _ hs₀) (arcGen ℚ A 0 xbar) = ε := by
    rw [algHomEquivPowerSeries_symm_arcGen, hmk _ hs₀]; simp
  have hφ₁ : (algHomEquivPowerSeries ℚ A R).symm (mkArc _ hs₁) (arcGen ℚ A 1 xbar) = ε := by
    rw [algHomEquivPowerSeries_symm_arcGen, hmk _ hs₁]; simp
  have hx0_ne : arcGen ℚ A 0 xbar ≠ 0 := fun h ↦ hε_ne (by rw [← hφ₀, h, map_zero])
  have hx1_ne : arcGen ℚ A 1 xbar ≠ 0 := fun h ↦ hε_ne (by rw [← hφ₁, h, map_zero])
  have hx0_sq : arcGen ℚ A 0 xbar ^ 2 = 0 := by
    change ofBaseAlgHom ℚ A xbar ^ 2 = 0; rw [← map_pow, hxbar_sq, map_zero]
  exact ⟨⟨arcGen ℚ A 0 xbar, 0, hx0_ne⟩, hx0_sq, hx0_ne, hx1_ne⟩

/-- Separation witness on `HS^∞_{ℚ[x]/ℚ}`: `canonicalHigherDerivation` is normalized and
iterative, yet not locally finite. -/
theorem not_isLocallyFinite_canonicalHigherDerivation_mvPolynomial :
    (canonicalHigherDerivation ℚ (MvPolynomial Unit ℚ)).IsNormalized ∧
      (canonicalHigherDerivation ℚ (MvPolynomial Unit ℚ)).IsIterative ∧
      ¬ (canonicalHigherDerivation ℚ (MvPolynomial Unit ℚ)).IsLocallyFinite := by
  refine ⟨isNormalized_canonicalHigherDerivation ℚ _,
    isIterative_canonicalHigherDerivation ℚ _, fun hLF ↦ ?_⟩
  obtain ⟨N, hN⟩ := hLF (ofBaseAlgHom ℚ (MvPolynomial Unit ℚ) (MvPolynomial.X ()))
  have h0 := hN N le_rfl; rw [canonicalHigherDerivation_ofBaseAlgHom] at h0
  have hX := mvPolynomialEquiv_arcGen_X (k := ℚ) Unit N ()
  rw [h0, map_zero] at hX; exact MvPolynomial.X_ne_zero ((), N) hX.symm

/-- Exponents `(1, -1)` for the hyperbolic `GL_1`-coaction on `ℚ[a, b]`. -/
def hyperbolicWeight (i : Fin 2) : ℤ := if i = 0 then 1 else -1

/-- Hyperbolic `GL_1` coaction homomorphism `ℚ[a, b] →ₐ[ℚ] ℚ[a, b] ⊗_ℚ ℚ[T, T⁻¹]`. -/
def hyperbolicCoactAlgHom :
    MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ ⊗[ℚ] LaurentPolynomial ℚ :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    MvPolynomial.X i ⊗ₜ[ℚ] AddMonoidAlgebra.single (hyperbolicWeight i) (1 : ℚ)

/-- Scoped right `ℚ[T, T⁻¹]`-comodule structure on `ℚ[a, b]` with weights `(1, -1)`. -/
scoped instance instComoduleHyperbolicPlane :
    TauCeti.Comodule ℚ (LaurentPolynomial ℚ) (MvPolynomial (Fin 2) ℚ) where
  coact := hyperbolicCoactAlgHom.toLinearMap
  coassoc := by
    have hAlg : (Algebra.TensorProduct.assoc ℚ ℚ ℚ (MvPolynomial (Fin 2) ℚ)
          (LaurentPolynomial ℚ) (LaurentPolynomial ℚ)).toAlgHom.comp
        ((Algebra.TensorProduct.map hyperbolicCoactAlgHom (.id ℚ _)).comp hyperbolicCoactAlgHom) =
        (Algebra.TensorProduct.map (.id ℚ _) (Bialgebra.comulAlgHom ℚ (LaurentPolynomial ℚ))).comp
          hyperbolicCoactAlgHom := MvPolynomial.algHom_ext fun i ↦ by
      have hc := (AddMonoidAlgebra.isGroupLikeElem_single_one
        (R := ℚ) (A := ℚ) (hyperbolicWeight i)).comul_eq_tmul_self
      simp only [AlgHom.comp_apply, hyperbolicCoactAlgHom, MvPolynomial.aeval_X,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.assoc_tmul, Bialgebra.comulAlgHom_apply, hc]
    exact congr($(hAlg).toLinearMap)
  lTensor_counit_comp_coact := by
    have hAlg : (Algebra.TensorProduct.map (.id ℚ (MvPolynomial (Fin 2) ℚ))
          (Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ))).comp hyperbolicCoactAlgHom =
        (Algebra.TensorProduct.rid ℚ ℚ (MvPolynomial (Fin 2) ℚ)).symm.toAlgHom :=
      MvPolynomial.algHom_ext fun i ↦ by
        have hc := (AddMonoidAlgebra.isGroupLikeElem_single_one
          (R := ℚ) (A := ℚ) (hyperbolicWeight i)).counit_eq_one
        simp only [AlgHom.comp_apply, hyperbolicCoactAlgHom, MvPolynomial.aeval_X,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply, hc,
          AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_symm_apply]
    exact congr($(hAlg).toLinearMap)

/-- Scoped right `ℚ[T, T⁻¹]`-comodule algebra structure on `ℚ[a, b]` with weights `(1, -1)`. -/
scoped instance instComoduleAlgebraHyperbolicPlane :
    TauCeti.ComoduleAlgebra ℚ (LaurentPolynomial ℚ) (MvPolynomial (Fin 2) ℚ) where
  coact_one := map_one hyperbolicCoactAlgHom
  coact_mul := map_mul hyperbolicCoactAlgHom

/-- Formal arc `GL_1(ℚ⟦t⟧)` hyperbolic scaling witness on `P = ℚ[a, b]` (`H = ℚ[T, T⁻¹]`):
for all `n : ℕ`, `(a * b)^{(n)}` lies in `(HS^∞_{P/ℚ})^{co HS^∞_{H/ℚ}}` (in particular
`a^{(0)} * b^{(0)}`), whereas neither `a^{(0)}` nor `a^{(1)}` is coinvariant. -/
theorem hyperbolicScaling_coinvariants_witness :
    let P := MvPolynomial (Fin 2) ℚ
    let H := LaurentPolynomial ℚ
    let a : P := MvPolynomial.X 0
    let b : P := MvPolynomial.X 1
    let C := TauCeti.ComoduleAlgebra.coinvariants ℚ (ArcAlgebra ℚ H) (ArcAlgebra ℚ P)
    (∀ n : ℕ, arcGen ℚ P n (a * b) ∈ C) ∧
      arcGen ℚ P 0 a * arcGen ℚ P 0 b ∈ C ∧
      arcGen ℚ P 0 a ∉ C ∧ arcGen ℚ P 1 a ∉ C := by
  dsimp only
  set P := MvPolynomial (Fin 2) ℚ; set H := LaurentPolynomial ℚ
  set a : P := MvPolynomial.X 0; set b : P := MvPolynomial.X 1
  have hab_mem : a * b ∈ TauCeti.ComoduleAlgebra.coinvariants ℚ H P := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants]
    change hyperbolicCoactAlgHom (a * b) = (a * b) ⊗ₜ[ℚ] 1
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hmulT : (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) : H) *
        AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]; congr 1; norm_num
    rw [map_mul, show hyperbolicCoactAlgHom a = a ⊗ₜ[ℚ] AddMonoidAlgebra.single 1 1 by
        simp [a, hyperbolicCoactAlgHom, hyperbolicWeight],
      show hyperbolicCoactAlgHom b = b ⊗ₜ[ℚ] AddMonoidAlgebra.single (-1) 1 by
        simp [b, hyperbolicCoactAlgHom, hyperbolicWeight, hne],
      Algebra.TensorProduct.tmul_mul_tmul, hmulT]
  have hab_arc := arcGen_mem_coinvariants_of_mem hab_mem
  have hab0 : arcGen ℚ P 0 a * arcGen ℚ P 0 b ∈
      TauCeti.ComoduleAlgebra.coinvariants ℚ (ArcAlgebra ℚ H) (ArcAlgebra ℚ P) := by
    have hmul : arcGen ℚ P 0 (a * b) = arcGen ℚ P 0 a * arcGen ℚ P 0 b := by
      simpa using map_mul (ofBaseAlgHom ℚ P) a b
    exact hmul ▸ hab_arc 0
  let uSeries : PowerSeries ℚ := PowerSeries.C 2 + PowerSeries.X
  have hu : IsUnit uSeries := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [uSeries]
  let F : Multiplicative ℤ →* PowerSeries ℚ :=
    { toFun m := ↑(hu.unit ^ m.toAdd), map_one' := by simp, map_mul' x y := by simp [zpow_add] }
  let γ : H →ₐ[ℚ] PowerSeries ℚ := AddMonoidAlgebra.lift ℚ (PowerSeries ℚ) ℤ F
  have hγ1 : γ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) = uSeries := by
    change AddMonoidAlgebra.lift ℚ (PowerSeries ℚ) ℤ F (AddMonoidAlgebra.single 1 1) = uSeries
    rw [AddMonoidAlgebra.lift_single, one_smul]; simp [F]
  let ψx : P →ₐ[ℚ] PowerSeries ℚ := MvPolynomial.aeval fun _ ↦ 1
  let x : ArcAlgebra ℚ P →ₐ[ℚ] ℚ := (algHomEquivPowerSeries ℚ P ℚ).symm ψx
  let g : WithConv (ArcAlgebra ℚ H →ₐ[ℚ] ℚ) := (pointsMulEquiv ℚ H ℚ).symm (toConv γ)
  have hact_a : algHomEquivPowerSeries ℚ P ℚ (coactPoint x g) a = uSeries := by
    rw [algHomEquivPowerSeries_coactPoint, coactPoint_def, AlgHom.comp_apply]
    have hx : algHomEquivPowerSeries ℚ P ℚ x = ψx :=
      (algHomEquivPowerSeries ℚ P ℚ).apply_symm_apply _
    have hg : (pointsMulEquiv ℚ H ℚ g).ofConv = γ :=
      congrArg WithConv.ofConv ((pointsMulEquiv ℚ H ℚ).apply_symm_apply _)
    have hco : TauCeti.ComoduleAlgebra.coactAlgHom ℚ H P a = hyperbolicCoactAlgHom a := by
      rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]; rfl
    have hψa : ψx (MvPolynomial.X 0) = 1 := MvPolynomial.aeval_X _ 0
    rw [hco, hx, hg]
    simp only [a, hyperbolicCoactAlgHom, hyperbolicWeight, MvPolynomial.aeval_X, ↓reduceIte,
      Algebra.TensorProduct.lift_tmul, hγ1, hψa, one_mul]
  have hnot (n : ℕ) (hne : PowerSeries.coeff n uSeries ≠ PowerSeries.coeff n (1 : PowerSeries ℚ)) :
      arcGen ℚ P n a ∉
        TauCeti.ComoduleAlgebra.coinvariants ℚ (ArcAlgebra ℚ H) (ArcAlgebra ℚ P) := fun hn ↦ by
    have heq := coactPoint_apply_of_mem_coinvariants x g hn
    rw [← coeff_algHomEquivPowerSeries, hact_a, algHomEquivPowerSeries_symm_arcGen,
      show ψx a = 1 from MvPolynomial.aeval_X _ 0] at heq
    exact hne heq
  exact ⟨hab_arc, hab0, hnot 0 (by simp [uSeries]),
    hnot 1 (by simp [uSeries, PowerSeries.coeff_one])⟩
end Witnesses
end Algebra.ArcAlgebra

end
