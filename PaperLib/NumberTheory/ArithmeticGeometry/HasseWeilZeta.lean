module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.FieldTheory.Finite.Extension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

import PaperLib.AlgebraicGeometry.RationalPoint.Projective
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-!
# Hasse–Weil Zeta Series, Closed-Point Euler Products, and Cellular Rationality

For a finite field `F` and `a : X ⟶ Spec (.of F)`, counting rational points along degree-`n`
extensions defines `a.extensionPointCount : ℕ → ℕ` and `a.hasseWeilZeta : ℚ⟦X⟧` via
`PowerSeries.seqZeta`, developing logarithmic calculus, open–closed stratification, affine-space
Tate twists, closed-point Euler products, projective rationality, and `𝔽₂` quadratic witnesses.

## Main declarations

- `PowerSeries.seqZeta`, `PowerSeries.eulerFactor`, `PowerSeries.eulerFactor_mul_one_sub_X_pow`,
  `PowerSeries.logOf_eulerFactor`, `PowerSeries.prod_eulerFactor_eq_seqZeta`,
  `PowerSeries.seqZeta_cellular_mul_prod`
- `AlgebraicGeometry.Scheme.Hom.extensionPointCount`, `AlgebraicGeometry.Scheme.Hom.hasseWeilZeta`,
  `AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_eq_extensionPointCount`,
  `AlgebraicGeometry.Scheme.Hom.extensionPointCount_pullback`,
  `AlgebraicGeometry.Scheme.Hom.hasseWeilZeta_eq_mul_of_compl_of_finiteType`,
  `AlgebraicGeometry.Scheme.Hom.hasseWeilZeta_affineSpace_mul_one_sub`,
  `AlgebraicGeometry.Scheme.Hom.extensionPointCount_eq_finsum_closedPoints`,
  `AlgebraicGeometry.Scheme.Hom.hasseWeilZeta_eq_prod_eulerFactor`
- `TauCeti.SymmetricAlgebra.extensionPointCount_projToSpec`,
  `TauCeti.SymmetricAlgebra.hasseWeilZeta_projToSpec_mul_prod`
- `AlgebraicGeometry.zmod2IrredQuadHom`, `AlgebraicGeometry.zmod2SplitQuadHom`,
  `AlgebraicGeometry.hasseWeilZeta_zmod2IrredQuadHom_ne_zmod2SplitQuadHom`
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped PowerSeries

universe u

namespace PowerSeries

section SeqZeta
variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- For `c : ℕ → A` in a commutative `ℚ`-algebra `A`, its formal zeta power series is
`exp (∑_{n ≥ 1} (c n / n) X^n) ∈ A⟦X⟧` (`c 0` plays no role since `(0 : ℚ)⁻¹ = 0`). -/
def seqZeta (c : ℕ → A) : A⟦X⟧ := (exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • c n)

/-- Definitional unfolding of `PowerSeries.seqZeta`. -/
theorem seqZeta_def (c : ℕ → A) : seqZeta c = (exp A).subst (mk fun n ↦ (n : ℚ)⁻¹ • c n) := rfl

/-- Every formal zeta power series `seqZeta c` has constant coefficient `1`. -/
@[simp, grind =]
theorem constantCoeff_seqZeta (c : ℕ → A) : constantCoeff (seqZeta c) = 1 := by
  rw [seqZeta_def, constantCoeff_subst_exp (by simp)]

/-- Every formal zeta series `seqZeta c` is a unit in `A⟦X⟧`. -/
theorem isUnit_seqZeta (c : ℕ → A) : IsUnit (seqZeta c) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_seqZeta]; exact isUnit_one)

/-- `seqZeta c` depends only on the positive-index terms `(c n)_{n ≥ 1}`. -/
theorem seqZeta_congr {c₁ c₂ : ℕ → A} (h : ∀ n : ℕ, n ≠ 0 → c₁ n = c₂ n) :
    seqZeta c₁ = seqZeta c₂ := by
  rw [seqZeta_def, seqZeta_def]; congr 1; ext (_ | n); · simp
  simp [h (n + 1) (Nat.succ_ne_zero n)]

/-- Modifying the `0`-th entry of `c` does not change `seqZeta c`. -/
@[simp]
theorem seqZeta_update_zero [DecidableEq ℕ] (c : ℕ → A) (v : A) :
    seqZeta (Function.update c 0 v) = seqZeta c :=
  seqZeta_congr fun _ hn ↦ Function.update_of_ne hn v c

/-- The formal logarithm of `seqZeta c` recovers `∑_{n ≥ 1} (c n / n) X^n`. -/
@[simp, grind =]
theorem logOf_seqZeta (c : ℕ → A) : logOf (seqZeta c) = mk fun n ↦ (n : ℚ)⁻¹ • c n := by
  rw [seqZeta_def, logOf_subst_exp (by simp)]

/-- The formal logarithmic derivative of `seqZeta c` is `∑_{n ≥ 0} c (n + 1) X^n`. -/
@[simp]
theorem logDeriv_seqZeta (c : ℕ → A) : logDeriv (seqZeta c) = mk fun n ↦ c (n + 1) := by
  rw [logDeriv_def, logOf_seqZeta]
  exact derivative_mk_inv_smul (A := ℚ) c

/-- Characteristic differential equation `(∑_{n ≥ 0} c (n + 1) X^n) * seqZeta c = (seqZeta c)'`. -/
theorem mk_succ_mul_seqZeta (c : ℕ → A) :
    (mk fun n ↦ c (n + 1)) * seqZeta c = d⁄dX (seqZeta c) := by
  rw [← logDeriv_seqZeta, logDeriv_mul _ (constantCoeff_seqZeta c)]

/-- The formal zeta series of the zero sequence is `1`. -/
@[simp, grind =]
theorem seqZeta_zero : seqZeta (0 : ℕ → A) = 1 := by
  rw [← logOf_inj (constantCoeff_seqZeta 0) constantCoeff_one, logOf_seqZeta, logOf_one]; ext; simp

/-- Exponential homomorphism law `seqZeta (c₁ + c₂) = seqZeta c₁ * seqZeta c₂`. -/
theorem seqZeta_add (c₁ c₂ : ℕ → A) : seqZeta (c₁ + c₂) = seqZeta c₁ * seqZeta c₂ := by
  have hc : constantCoeff (seqZeta c₁ * seqZeta c₂) = 1 := by
    rw [map_mul, constantCoeff_seqZeta, constantCoeff_seqZeta, one_mul]
  rw [← logOf_inj (constantCoeff_seqZeta _) hc,
    logOf_mul (constantCoeff_seqZeta _) (constantCoeff_seqZeta _),
    logOf_seqZeta, logOf_seqZeta, logOf_seqZeta]; ext n; simp [smul_add]

/-- Pointwise form of the exponential homomorphism law `seqZeta_add`. -/
theorem seqZeta_add_apply (c₁ c₂ : ℕ → A) :
    seqZeta (fun n ↦ c₁ n + c₂ n) = seqZeta c₁ * seqZeta c₂ := seqZeta_add c₁ c₂

/-- Finite-sum product formula `seqZeta (∑ i ∈ I, c i) = ∏ i ∈ I, seqZeta (c i)`. -/
theorem seqZeta_sum {ι : Type*} (I : Finset ι) (c : ι → ℕ → A) :
    seqZeta (fun n ↦ ∑ i ∈ I, c i n) = ∏ i ∈ I, seqZeta (c i) := by
  classical
  induction I using Finset.induction with
  | empty => simp_rw [Finset.sum_empty, Finset.prod_empty]; exact seqZeta_zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; exact seqZeta_add_apply _ _

/-- Rescaling `X ↦ α X` transforms `seqZeta c` into `seqZeta (fun n ↦ α ^ n * c n)`. -/
theorem rescale_seqZeta (α : A) (c : ℕ → A) :
    rescale α (seqZeta c) = seqZeta (fun n ↦ α ^ n * c n) := by
  have h1 : HasSubst (mk fun n ↦ (n : ℚ)⁻¹ • c n : A⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [seqZeta_def, seqZeta_def, rescale_eq_subst, subst_comp_subst_apply h1 (HasSubst.smul_X' α)]
  congr 1; rw [← rescale_eq_subst, rescale_mk]; ext n; simp [Algebra.smul_def, mul_left_comm]

/-- Geometric scaling of coefficients: `[X^k] seqZeta (α^n c_n) = α^k [X^k] seqZeta c`. -/
theorem coeff_seqZeta_geom_mul (α : A) (c : ℕ → A) (k : ℕ) :
    coeff k (seqZeta fun n ↦ α ^ n * c n) = α ^ k * coeff k (seqZeta c) := by
  rw [← rescale_seqZeta, coeff_rescale]

/-- Rationality of the pure geometric zeta series: `seqZeta (fun n ↦ α ^ n) * (1 - C α * X) = 1`. -/
theorem seqZeta_geom_mul_one_sub (α : A) : seqZeta (fun n ↦ α ^ n) * (1 - C α * X) = 1 :=
  subst_exp_mul_one_sub_C_mul_X α

/-- Cellular polynomial denominator identity for a finite sum of geometric sequences. -/
theorem seqZeta_sum_pow_mul_prod {ι : Type*} (I : Finset ι) (α : ι → A) :
    (seqZeta fun n ↦ ∑ i ∈ I, (α i) ^ n) * ∏ i ∈ I, (1 - C (α i) * X) = 1 := by
  rw [seqZeta_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ seqZeta_geom_mul_one_sub (α i)

/-- Cellular polynomial denominator identity for any sequence agreeing on `n ≥ 1` with
`∑ i ∈ I, (α i) ^ n`. -/
theorem seqZeta_cellular_mul_prod {ι : Type*} (I : Finset ι) (α : ι → A) {c : ℕ → A}
    (hc : ∀ n : ℕ, 0 < n → c n = ∑ i ∈ I, (α i) ^ n) :
    seqZeta c * ∏ i ∈ I, (1 - C (α i) * X) = 1 := by
  rw [seqZeta_congr fun n hn ↦ hc n (Nat.pos_of_ne_zero hn)]; exact seqZeta_sum_pow_mul_prod I α
end SeqZeta

section EulerFactor

/-- The degree-`d` local Euler factor `∑_{m ≥ 0} X^{m d} ∈ R⟦X⟧`, whose `k`-th coefficient is `1`
when `d ∣ k` and `0` otherwise. -/
def eulerFactor (R : Type*) [CommRing R] (d : ℕ) : R⟦X⟧ := mk fun k ↦ if d ∣ k then 1 else 0

/-- Definitional unfolding of `PowerSeries.eulerFactor`. -/
theorem eulerFactor_def (R : Type*) [CommRing R] (d : ℕ) :
    eulerFactor R d = mk fun k ↦ if d ∣ k then 1 else 0 := rfl

/-- The `k`-th coefficient of `eulerFactor R d` is `1` if `d ∣ k` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_eulerFactor (R : Type*) [CommRing R] (d k : ℕ) :
    coeff k (eulerFactor R d) = if d ∣ k then 1 else 0 := by rw [eulerFactor_def, coeff_mk]

/-- The constant coefficient of `eulerFactor R d` is `1`. -/
@[simp, grind =]
theorem constantCoeff_eulerFactor (R : Type*) [CommRing R] (d : ℕ) :
    constantCoeff (eulerFactor R d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerFactor,
    ite_eq_left_iff.mpr fun h ↦ absurd (dvd_zero d) h]

/-- Local Euler-factor inversion: for `0 < d`, `eulerFactor R d * (1 - X ^ d) = 1` in `R⟦X⟧`. -/
theorem eulerFactor_mul_one_sub_X_pow (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    eulerFactor R d * (1 - X ^ d) = 1 := by
  rw [mul_sub, mul_one, mul_comm _ (X ^ d)]; ext k
  rw [map_sub, coeff_X_pow_mul', coeff_one, coeff_eulerFactor]
  rcases eq_or_ne k 0 with rfl | hk0; · simp [Nat.not_le.mpr hd]
  simp only [hk0, ↓reduceIte]
  by_cases hdk : d ≤ k
  · have hdvd : d ∣ k ↔ d ∣ k - d := by
      conv_lhs => rw [(Nat.sub_add_cancel hdk).symm]
      exact Nat.dvd_add_self_right
    simp only [hdk, ↓reduceIte, coeff_eulerFactor]
    by_cases h : d ∣ k - d
    · simp [hdvd.mpr h, h]
    · simp [mt hdvd.mp h, h]
  · have hnd : ¬ d ∣ k := fun h ↦ hdk (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h)
    simp [hdk, hnd]

/-- Formal logarithm of the degree-`d` local Euler factor in `ℚ⟦X⟧` (`0 < d`). -/
theorem logOf_eulerFactor {d : ℕ} (hd : 0 < d) :
    logOf (eulerFactor ℚ d) = mk fun n ↦ (n : ℚ)⁻¹ * (if d ∣ n then (d : ℚ) else 0) := by
  have heul := eulerFactor_mul_one_sub_X_pow ℚ hd
  have h : logOf (eulerFactor ℚ d) =
      mk fun n ↦ (n : ℚ)⁻¹ • (if d ∣ n then (d : ℚ) else 0) := by
    rw [logOf_eq_mk_iff (constantCoeff_eulerFactor ℚ d)]
    have hu : IsUnit (1 - (X : ℚ⟦X⟧) ^ d) := isUnit_iff_constantCoeff.mpr (by simp [hd.ne'])
    apply hu.mul_right_cancel; rw [mul_assoc, heul, mul_one]
    have hleib := congrArg (d⁄dX) heul
    rw [Derivation.leibniz, derivative_one] at hleib
    simp only [smul_eq_mul, map_sub, derivative_one, zero_sub, mul_neg] at hleib
    have hderiv : d⁄dX (eulerFactor ℚ d) * (1 - (X : ℚ⟦X⟧) ^ d) =
        eulerFactor ℚ d * d⁄dX ((X : ℚ⟦X⟧) ^ d) := by linear_combination hleib
    rw [hderiv]; ext k
    have hrhs : coeff k (eulerFactor ℚ d * d⁄dX ((X : ℚ⟦X⟧) ^ d)) =
        (d : ℚ) * (if d - 1 ≤ k then coeff (k - (d - 1)) (eulerFactor ℚ d) else 0) := by
      rw [derivative_pow, derivative_X, mul_one, ← map_natCast (C (R := ℚ)) d]
      have hc : eulerFactor ℚ d * (C (d : ℚ) * (X : ℚ⟦X⟧) ^ (d - 1)) =
          C (d : ℚ) * ((X : ℚ⟦X⟧) ^ (d - 1) * eulerFactor ℚ d) := by ring
      rw [hc, coeff_C_mul, coeff_X_pow_mul']
    rw [hrhs, coeff_mk]
    by_cases hkd1 : d - 1 ≤ k
    · have hdvd : d ∣ k + 1 ↔ d ∣ k - (d - 1) := by
        have hk : k + 1 = (k - (d - 1)) + d := by omega
        conv_lhs => rw [hk]
        exact Nat.dvd_add_self_right
      simp only [hkd1, ↓reduceIte, coeff_eulerFactor]
      by_cases h2 : d ∣ k - (d - 1)
      · simp [hdvd.mpr h2, h2]
      · simp [mt hdvd.mp h2, h2]
    · have hndvd : ¬ d ∣ k + 1 := fun h2 ↦ by have := Nat.le_of_dvd (Nat.succ_pos k) h2; omega
      simp [hkd1, hndvd]
  simpa only [smul_eq_mul] using h

/-- For `0 < d`, `eulerFactor ℚ d = seqZeta (fun n ↦ if d ∣ n then d else 0)`. -/
theorem eulerFactor_eq_seqZeta {d : ℕ} (hd : 0 < d) :
    eulerFactor ℚ d = seqZeta (fun n ↦ if d ∣ n then (d : ℚ) else 0) := by
  rw [← logOf_inj (constantCoeff_eulerFactor ℚ d) (constantCoeff_seqZeta _),
    logOf_eulerFactor hd, logOf_seqZeta]; ext n; simp [smul_eq_mul]

/-- Finite product of positive-degree local Euler factors as a formal zeta series. -/
theorem prod_eulerFactor_eq_seqZeta {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (hd : ∀ s ∈ S, 0 < d s) :
    (∏ s ∈ S, eulerFactor ℚ (d s)) = seqZeta (fun n ↦ ∑ s ∈ S with d s ∣ n, (d s : ℚ)) := by
  rw [Finset.prod_congr rfl fun s hs ↦ eulerFactor_eq_seqZeta (hd s hs), ← seqZeta_sum]
  exact seqZeta_congr fun n _ ↦ (Finset.sum_filter (fun s ↦ d s ∣ n) fun s ↦ (d s : ℚ)).symm

/-- Polynomial denominator identity for a finite product of positive-degree local Euler factors. -/
theorem prod_eulerFactor_mul_prod (R : Type*) [CommRing R] {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (hd : ∀ s ∈ S, 0 < d s) :
    (∏ s ∈ S, eulerFactor R (d s)) * (∏ s ∈ S, (1 - (X : R⟦X⟧) ^ (d s))) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun s hs ↦ eulerFactor_mul_one_sub_X_pow R (hd s hs)
end EulerFactor
end PowerSeries

namespace AlgebraicGeometry

/-- The ring characteristic of any finite field is prime. -/
scoped instance instFactPrimeRingCharOfFiniteField (F : Type*) [Field F] [Finite F] :
    Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩

namespace Scheme.Hom

section DefsAndInvariance
variable {F : Type u} [Field F] [Finite F] {X Y : Scheme.{u}}

/-- Degree-`n` extension point count `N_n(X / F) : ℕ` of an `F`-scheme `a : X ⟶ Spec (.of F)`:
`0` at `n = 0`, and `a.numberOfRationalPoints (ULift.{u} (FiniteField.Extension F (ringChar F) n))`
for `n ≥ 1`. -/
def extensionPointCount (a : X ⟶ Spec (.of F)) (n : ℕ) : ℕ :=
  let _ : CharP F (ringChar F) := ringChar.charP F
  match n with
  | 0 => 0
  | m + 1 => a.numberOfRationalPoints (ULift.{u} (FiniteField.Extension F (ringChar F) (m + 1)))

/-- Definitional unfolding of `Scheme.Hom.extensionPointCount`. -/
theorem extensionPointCount_def (a : X ⟶ Spec (.of F)) (n : ℕ) :
    let _ : CharP F (ringChar F) := ringChar.charP F
    a.extensionPointCount n =
      match n with
      | 0 => 0
      | m + 1 =>
        a.numberOfRationalPoints (ULift.{u} (FiniteField.Extension F (ringChar F) (m + 1))) := rfl

/-- At `n = 0`, `a.extensionPointCount 0` is `0`. -/
@[simp, grind =]
theorem extensionPointCount_zero (a : X ⟶ Spec (.of F)) : a.extensionPointCount 0 = 0 := rfl

/-- For `[NeZero n]`, `a.extensionPointCount n` counts rational points over
`ULift.{u} (FiniteField.Extension F (ringChar F) n)`. -/
theorem extensionPointCount_of_neZero (a : X ⟶ Spec (.of F)) (n : ℕ) [NeZero n] :
    let _ : CharP F (ringChar F) := ringChar.charP F
    a.extensionPointCount n =
      a.numberOfRationalPoints (ULift.{u} (FiniteField.Extension F (ringChar F) n)) := by
  rcases n with _ | m; · exact absurd rfl (NeZero.ne 0)
  rfl

/-- For `n ≠ 0`, `a.extensionPointCount n` counts rational points over
`ULift.{u} (FiniteField.Extension F (ringChar F) n)`. -/
theorem extensionPointCount_ne_zero (a : X ⟶ Spec (.of F)) {n : ℕ} (hn : n ≠ 0) :
    let _ : CharP F (ringChar F) := ringChar.charP F
    let _ : NeZero n := ⟨hn⟩
    a.extensionPointCount n =
      a.numberOfRationalPoints (ULift.{u} (FiniteField.Extension F (ringChar F) n)) := by
  let _ : NeZero n := ⟨hn⟩; exact a.extensionPointCount_of_neZero n

/-- The Hasse–Weil zeta series `Z(X / F, T) ∈ ℚ⟦X⟧` of an `F`-scheme `a : X ⟶ Spec (.of F)`. -/
def hasseWeilZeta (a : X ⟶ Spec (.of F)) : ℚ⟦X⟧ :=
  PowerSeries.seqZeta fun n ↦ (a.extensionPointCount n : ℚ)

/-- Definitional unfolding of `Scheme.Hom.hasseWeilZeta`. -/
theorem hasseWeilZeta_def (a : X ⟶ Spec (.of F)) :
    a.hasseWeilZeta = PowerSeries.seqZeta fun n ↦ (a.extensionPointCount n : ℚ) := rfl

/-- The constant coefficient of `a.hasseWeilZeta` is `1`. -/
@[simp, grind =]
theorem constantCoeff_hasseWeilZeta (a : X ⟶ Spec (.of F)) :
    PowerSeries.constantCoeff a.hasseWeilZeta = 1 := PowerSeries.constantCoeff_seqZeta _

/-- Every Hasse–Weil zeta series `a.hasseWeilZeta` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_hasseWeilZeta (a : X ⟶ Spec (.of F)) : IsUnit a.hasseWeilZeta :=
  PowerSeries.isUnit_seqZeta _

/-- The formal logarithm of `a.hasseWeilZeta` is `∑_{n ≥ 1} (N_n(X / F) / n) X^n`. -/
@[simp, grind =]
theorem logOf_hasseWeilZeta (a : X ⟶ Spec (.of F)) :
    PowerSeries.logOf a.hasseWeilZeta =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ * (a.extensionPointCount n : ℚ) := by
  simp [hasseWeilZeta_def, smul_eq_mul]

/-- Algebraically isomorphic `k`-field extensions induce equal rational point counts. -/
theorem numberOfRationalPoints_congr_algEquiv {k : Type u} [CommRing k] (a : X ⟶ Spec (.of k))
    {E₁ E₂ : Type u} [Field E₁] [Algebra k E₁] [Field E₂] [Algebra k E₂] (e : E₁ ≃ₐ[k] E₂) :
    a.numberOfRationalPoints E₁ = a.numberOfRationalPoints E₂ := by
  rw [← natCard_rationalPoint, ← natCard_rationalPoint]
  exact Nat.card_congr
    { toFun := RationalPoint.extendScalars e.toAlgHom
      invFun := RationalPoint.extendScalars e.symm.toAlgHom
      left_inv := fun x ↦ by
        rw [RationalPoint.extendScalars_comp, e.symm_comp, RationalPoint.extendScalars_id]
      right_inv := fun y ↦ by
        rw [RationalPoint.extendScalars_comp, e.comp_symm, RationalPoint.extendScalars_id] }

/-- **Extension-model invariance**: for any field extension `E / F` in `Type u` with
`Module.finrank F E = n` (`n ≠ 0`), `a.numberOfRationalPoints E = a.extensionPointCount n`. -/
theorem numberOfRationalPoints_eq_extensionPointCount (a : X ⟶ Spec (.of F))
    (E : Type u) [Field E] [Algebra F E] {n : ℕ}
    (hdeg : Module.finrank F E = n) (hn : n ≠ 0) :
    a.numberOfRationalPoints E = a.extensionPointCount n := by
  let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero n := ⟨hn⟩
  rw [a.extensionPointCount_of_neZero n]
  exact a.numberOfRationalPoints_congr_algEquiv
    ((FiniteField.algEquivExtension F (ringChar F) n E hdeg).trans ULift.algEquiv.symm)

/-- At `n = 1`, `a.extensionPointCount 1` equals `a.numberOfRationalPoints F`. -/
@[simp, grind =]
theorem extensionPointCount_one (a : X ⟶ Spec (.of F)) :
    a.extensionPointCount 1 = a.numberOfRationalPoints F :=
  (a.numberOfRationalPoints_eq_extensionPointCount F (Module.finrank_self F) one_ne_zero).symm

/-- Isomorphic `F`-schemes have identical degree-`n` extension point counts for all `n ≥ 0`. -/
theorem extensionPointCount_eq_of_iso {a : X ⟶ Spec (.of F)} {b : Y ⟶ Spec (.of F)}
    (e : X ≅ Y) (he : e.hom ≫ b = a) (n : ℕ) :
    a.extensionPointCount n = b.extensionPointCount n := by
  let _ : CharP F (ringChar F) := ringChar.charP F
  rcases n with _ | m; · rfl
  exact numberOfRationalPoints_eq_of_iso _ e he

/-- Isomorphic `F`-schemes have equal Hasse–Weil zeta series. -/
theorem hasseWeilZeta_eq_of_iso {a : X ⟶ Spec (.of F)} {b : Y ⟶ Spec (.of F)}
    (e : X ≅ Y) (he : e.hom ≫ b = a) : a.hasseWeilZeta = b.hasseWeilZeta := by
  rw [hasseWeilZeta_def, hasseWeilZeta_def]
  exact PowerSeries.seqZeta_congr fun n _ ↦ congrArg Nat.cast (extensionPointCount_eq_of_iso e he n)
end DefsAndInvariance

section PullbackAndStratification
variable {F : Type u} [Field F] [Finite F] {X Y U Z : Scheme.{u}}

private theorem finite_rationalPoint_of_finiteType {k : Type u} [CommRing k] {W : Scheme.{u}}
    (b : W ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    (E : Type u) [Field E] [Finite E] [Algebra k E] :
    Finite (b.RationalPoint E) := by
  classical
  have hcomp : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace b
  have hchart (p : W) : ∃ (R : CommRingCat.{u}) (g : Spec R ⟶ W),
      IsOpenImmersion g ∧ p ∈ Set.range g := by
    obtain ⟨R, g, hg, hp, -⟩ := W.exists_affine_mem_range_and_range_subset (x := p) (U := ⊤) trivial
    exact ⟨R, g, hg, hp⟩
  choose R g hg hp using hchart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ Set.range (g p))
    (fun p ↦ (g p).isOpenEmbedding.isOpen_range) (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hp p⟩)
  let bR (i : t) : Spec (R i.val) ⟶ Spec (.of k) := g i.val ≫ b
  let φ (i : t) : CommRingCat.of k ⟶ R i.val := Spec.preimage (bR i)
  have hfin_i (i : t) : Finite ((bR i).RationalPoint E) := by
    let _ : Algebra k (R i.val) := (φ i).hom.toAlgebra
    have hspec : bR i = Spec.map (CommRingCat.ofHom (algebraMap k (R i.val))) :=
      (Spec.map_preimage (bR i)).symm
    have hft_hom : LocallyOfFiniteType (Spec.map (φ i)) := by
      have : IsOpenImmersion (g i.val) := hg i.val; rw [Spec.map_preimage]; infer_instance
    have : Algebra.FiniteType k (R i.val) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ i)).mp hft_hom
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R i.val)
    have : Finite (R i.val →ₐ[k] E) :=
      Finite.of_injective (fun (ψ : R i.val →ₐ[k] E) (z : s) ↦ ψ z.val) fun ψ₁ ψ₂ h ↦ by
        have hle : (⊤ : Subalgebra k (R i.val)) ≤ AlgHom.equalizer ψ₁ ψ₂ := by
          rw [← hs, Algebra.adjoin_le_iff]; exact fun z hz ↦ congrFun h ⟨z, hz⟩
        ext z; exact hle trivial
    exact Finite.of_equiv _
      ((Equiv.subtypeEquivRight fun _ ↦ by rw [hspec]).trans rationalPointSpecEquivAlgHom).symm
  have hlift (x : b.RationalPoint E) :
      ∃ y : Σ i : t, (bR i).RationalPoint E,
        RationalPoint.map (rfl : g y.1.val ≫ b = bR y.1) y.2 = x := by
    obtain ⟨p, hp_mem, hxp⟩ :=
      Set.mem_iUnion₂.mp (ht (Set.mem_univ (x.hom (IsLocalRing.closedPoint E))))
    let i : t := ⟨p, hp_mem⟩; have : IsOpenImmersion (g i.val) := hg i.val
    obtain ⟨y, hy⟩ := (Set.ext_iff.mp
      (range_rationalPointMap_of_isPreimmersion (L := E) (rfl : g i.val ≫ b = bR i)) x).mpr hxp
    exact ⟨⟨i, y⟩, hy⟩
  choose f hf using hlift
  exact Finite.of_injective f fun x₁ x₂ h ↦ by rw [← hf x₁, ← hf x₂, h]

/-- Fibre-product multiplicativity of extension point counts:
`N_n(X ×_F Y / F) = N_n(X / F) * N_n(Y / F)` for all `n : ℕ` (`0 = 0 * 0` at `n = 0`). -/
theorem extensionPointCount_pullback (a : X ⟶ Spec (.of F)) (b : Y ⟶ Spec (.of F)) (n : ℕ) :
    (pullback.fst a b ≫ a).extensionPointCount n =
      a.extensionPointCount n * b.extensionPointCount n := by
  let _ : CharP F (ringChar F) := ringChar.charP F
  rcases n with _ | m; · simp
  exact numberOfRationalPoints_pullback a b

/-- Open–closed stratification additivity of extension point counts under explicit point-set
finiteness along the extension tower. -/
theorem extensionPointCount_eq_add_of_compl (a : X ⟶ Spec (.of F))
    (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
    (hcompl : Set.range i = (Set.range j)ᶜ)
    (hfin : ∀ n : ℕ, (hn : 0 < n) →
      let _ : CharP F (ringChar F) := ringChar.charP F
      let _ : NeZero n := ⟨hn.ne'⟩
      Finite (a.RationalPoint (ULift.{u} (FiniteField.Extension F (ringChar F) n)))) (n : ℕ) :
    a.extensionPointCount n =
      (j ≫ a).extensionPointCount n + (i ≫ a).extensionPointCount n := by
  rcases n with _ | m; · simp
  let _ : CharP F (ringChar F) := ringChar.charP F
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) (m + 1))
  have : Finite (a.RationalPoint E) := hfin (m + 1) (Nat.succ_pos m)
  have : Finite ((j ≫ a).RationalPoint E) :=
    Finite.of_injective _ (RationalPoint.map_injective_of_isPreimmersion (L := E) rfl)
  have : Finite ((i ≫ a).RationalPoint E) :=
    Finite.of_injective _ (RationalPoint.map_injective_of_isPreimmersion (L := E) rfl)
  rw [a.extensionPointCount_of_neZero (m + 1), (j ≫ a).extensionPointCount_of_neZero (m + 1),
    (i ≫ a).extensionPointCount_of_neZero (m + 1),
    numberOfRationalPoints_eq_add_of_compl E (rfl : i ≫ a = i ≫ a) (rfl : j ≫ a = j ≫ a)
      (hcompl ▸ disjoint_compl_left) (hcompl ▸ Set.compl_union_self (Set.range j)), add_comm]

/-- Open–closed stratification multiplicativity of Hasse–Weil zeta series under explicit
point-set finiteness along the extension tower. -/
theorem hasseWeilZeta_eq_mul_of_compl (a : X ⟶ Spec (.of F))
    (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
    (hcompl : Set.range i = (Set.range j)ᶜ)
    (hfin : ∀ n : ℕ, (hn : 0 < n) →
      let _ : CharP F (ringChar F) := ringChar.charP F
      let _ : NeZero n := ⟨hn.ne'⟩
      Finite (a.RationalPoint (ULift.{u} (FiniteField.Extension F (ringChar F) n)))) :
    a.hasseWeilZeta = (j ≫ a).hasseWeilZeta * (i ≫ a).hasseWeilZeta := by
  rw [hasseWeilZeta_def, hasseWeilZeta_def, hasseWeilZeta_def, ← PowerSeries.seqZeta_add_apply]
  congr 1; ext n; exact_mod_cast extensionPointCount_eq_add_of_compl a j i hcompl hfin n

/-- Unconditional open–closed stratification additivity of extension point counts for any
finite-type `F`-scheme `a : X ⟶ Spec (.of F)`. -/
theorem extensionPointCount_eq_add_of_compl_of_finiteType (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
    (hcompl : Set.range i = (Set.range j)ᶜ) (n : ℕ) :
    a.extensionPointCount n = (j ≫ a).extensionPointCount n + (i ≫ a).extensionPointCount n :=
  extensionPointCount_eq_add_of_compl a j i hcompl
    (fun m hm ↦ by
      let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero m := ⟨hm.ne'⟩
      exact finite_rationalPoint_of_finiteType a
        (ULift.{u} (FiniteField.Extension F (ringChar F) m))) n

/-- Unconditional open–closed stratification multiplicativity of Hasse–Weil zeta series for any
finite-type `F`-scheme `a : X ⟶ Spec (.of F)`. -/
theorem hasseWeilZeta_eq_mul_of_compl_of_finiteType (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]
    (hcompl : Set.range i = (Set.range j)ᶜ) :
    a.hasseWeilZeta = (j ≫ a).hasseWeilZeta * (i ≫ a).hasseWeilZeta :=
  hasseWeilZeta_eq_mul_of_compl a j i hcompl fun m hm ↦ by
    let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero m := ⟨hm.ne'⟩
    exact finite_rationalPoint_of_finiteType a (ULift.{u} (FiniteField.Extension F (ringChar F) m))
end PullbackAndStratification

section AffineSpaceAndTateTwist
variable {F : Type u} [Field F] [Finite F] {X : Scheme.{u}}

/-- Extension point count of the base scheme `Spec (.of F)`: `1` for every `n ≠ 0`. -/
theorem extensionPointCount_id {n : ℕ} (hn : n ≠ 0) :
    (𝟙 (Spec (.of F)) : Spec (.of F) ⟶ Spec (.of F)).extensionPointCount n = 1 := by
  let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero n := ⟨hn⟩
  rw [extensionPointCount_of_neZero _ n, numberOfRationalPoints_id]

/-- Rationality of `Z(Spec F / F, T)`: `(𝟙 (Spec (.of F))).hasseWeilZeta * (1 - X) = 1`. -/
theorem hasseWeilZeta_id_mul_one_sub_X :
    (𝟙 (Spec (.of F)) : Spec (.of F) ⟶ Spec (.of F)).hasseWeilZeta * (1 - PowerSeries.X) = 1 := by
  have h1 : (𝟙 (Spec (.of F)) : Spec (.of F) ⟶ Spec (.of F)).hasseWeilZeta =
      PowerSeries.seqZeta (fun n ↦ (1 : ℚ) ^ n) := by
    rw [hasseWeilZeta_def]
    exact PowerSeries.seqZeta_congr fun n hn ↦ by simp [extensionPointCount_id hn]
  rw [h1]; simpa using PowerSeries.seqZeta_geom_mul_one_sub (1 : ℚ)

private theorem numberOfRationalPoints_affineSpace_equiv {ι k : Type u} [CommRing k]
    (L : Type u) [Field L] [Algebra k L] {r : ℕ} (e : ι ≃ Fin r) :
    (𝔸(ι; Spec (.of k)) ↘ Spec (.of k)).numberOfRationalPoints L = Nat.card L ^ r := by
  let _ : (Spec (.of L)).Over (Spec (.of k)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap k L))⟩
  have heq :
      {x : Spec (.of L) ⟶ 𝔸(ι; Spec (.of k)) //
        x ≫ (𝔸(ι; Spec (.of k)) ↘ Spec (.of k)) =
          Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃ (Fin r → L) :=
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨h⟩, fun h ↦ h.comp_over⟩).trans <|
      (AffineSpace.homOverEquiv (n := ι) (S := Spec (.of k)) (X := Spec (.of L))).trans <|
      Equiv.arrowCongr e (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.toEquiv
  rw [numberOfRationalPoints_def, Nat.card_congr heq, Nat.card_fun, Nat.card_fin]

/-- Extension point count of relative affine `r`-space `𝔸(ULift.{u} (Fin r); Spec (.of F))`:
`(Nat.card F) ^ (r * n)` for `n ≠ 0`. -/
theorem extensionPointCount_affineSpace (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (𝔸(ULift.{u} (Fin r); Spec (.of F)) ↘ Spec (.of F)).extensionPointCount n =
      (Nat.card F) ^ (r * n) := by
  let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero n := ⟨hn⟩
  rw [extensionPointCount_of_neZero _ n, numberOfRationalPoints_affineSpace_equiv _ Equiv.ulift,
    Nat.card_congr Equiv.ulift, FiniteField.natCard_extension, ← pow_mul, mul_comm]

/-- Rationality `Z(𝔸^r_F / F, T) * (1 - q^r T) = 1` on `𝔸(ULift.{u} (Fin r); Spec (.of F))`. -/
theorem hasseWeilZeta_affineSpace_mul_one_sub (r : ℕ) :
    (𝔸(ULift.{u} (Fin r); Spec (.of F)) ↘ Spec (.of F)).hasseWeilZeta *
      (1 - PowerSeries.C ((Nat.card F : ℚ) ^ r) * PowerSeries.X) = 1 := by
  have h1 : (𝔸(ULift.{u} (Fin r); Spec (.of F)) ↘ Spec (.of F)).hasseWeilZeta =
      PowerSeries.seqZeta (fun n ↦ (((Nat.card F : ℚ) ^ r) ^ n)) := by
    rw [hasseWeilZeta_def]; refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    rw [extensionPointCount_affineSpace r hn, Nat.cast_pow, pow_mul]
  rw [h1]; exact PowerSeries.seqZeta_geom_mul_one_sub ((Nat.card F : ℚ) ^ r)

/-- Tate-twist coefficient scaling on `X ×_F 𝔸^r_F`:
`[X^k] Z(X ×_F 𝔸^r_F / F, X) = q^{r k} [X^k] Z(X / F, X)`. -/
theorem coeff_hasseWeilZeta_pullback_affineSpace (a : X ⟶ Spec (.of F)) (r k : ℕ) :
    PowerSeries.coeff k
      (pullback.fst a (𝔸(ULift.{u} (Fin r); Spec (.of F)) ↘ Spec (.of F)) ≫ a).hasseWeilZeta =
      ((Nat.card F : ℚ) ^ r) ^ k * PowerSeries.coeff k a.hasseWeilZeta := by
  have hzeta :
      (pullback.fst a (𝔸(ULift.{u} (Fin r); Spec (.of F)) ↘ Spec (.of F)) ≫ a).hasseWeilZeta =
        PowerSeries.seqZeta
          (fun n ↦ (((Nat.card F : ℚ) ^ r) ^ n * (a.extensionPointCount n : ℚ))) := by
    rw [hasseWeilZeta_def]; refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    rw [extensionPointCount_pullback, extensionPointCount_affineSpace r hn,
      Nat.cast_mul, Nat.cast_pow, pow_mul, mul_comm]
  rw [hzeta, PowerSeries.coeff_seqZeta_geom_mul, ← hasseWeilZeta_def]
end AffineSpaceAndTateTwist

section AffineSpaceTypeZero
variable {F₀ : Type} [Field F₀] [Finite F₀] {X₀ : Scheme.{0}}

/-- `Type 0` specialization of `extensionPointCount_affineSpace` for `𝔸(Fin r; Spec (.of F₀))`. -/
theorem extensionPointCount_affineSpace_fin (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (𝔸(Fin r; Spec (.of F₀)) ↘ Spec (.of F₀)).extensionPointCount n =
      (Nat.card F₀) ^ (r * n) := by
  let _ : CharP F₀ (ringChar F₀) := ringChar.charP F₀; let _ : NeZero n := ⟨hn⟩
  rw [extensionPointCount_of_neZero _ n,
    numberOfRationalPoints_affineSpace_equiv _ (Equiv.refl (Fin r)),
    Nat.card_congr Equiv.ulift, FiniteField.natCard_extension, ← pow_mul, mul_comm]

/-- `Type 0` specialization of `hasseWeilZeta_affineSpace_mul_one_sub`. -/
theorem hasseWeilZeta_affineSpace_fin_mul_one_sub (r : ℕ) :
    (𝔸(Fin r; Spec (.of F₀)) ↘ Spec (.of F₀)).hasseWeilZeta *
      (1 - PowerSeries.C ((Nat.card F₀ : ℚ) ^ r) * PowerSeries.X) = 1 := by
  have h1 : (𝔸(Fin r; Spec (.of F₀)) ↘ Spec (.of F₀)).hasseWeilZeta =
      PowerSeries.seqZeta (fun n ↦ (((Nat.card F₀ : ℚ) ^ r) ^ n)) := by
    rw [hasseWeilZeta_def]; refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    rw [extensionPointCount_affineSpace_fin r hn, Nat.cast_pow, pow_mul]
  rw [h1]; exact PowerSeries.seqZeta_geom_mul_one_sub ((Nat.card F₀ : ℚ) ^ r)

/-- `Type 0` specialization of `coeff_hasseWeilZeta_pullback_affineSpace`. -/
theorem coeff_hasseWeilZeta_pullback_affineSpace_fin (a : X₀ ⟶ Spec (.of F₀)) (r k : ℕ) :
    PowerSeries.coeff k
      (pullback.fst a (𝔸(Fin r; Spec (.of F₀)) ↘ Spec (.of F₀)) ≫ a).hasseWeilZeta =
      ((Nat.card F₀ : ℚ) ^ r) ^ k * PowerSeries.coeff k a.hasseWeilZeta := by
  have hzeta :
      (pullback.fst a (𝔸(Fin r; Spec (.of F₀)) ↘ Spec (.of F₀)) ≫ a).hasseWeilZeta =
        PowerSeries.seqZeta
          (fun n ↦ (((Nat.card F₀ : ℚ) ^ r) ^ n * (a.extensionPointCount n : ℚ))) := by
    rw [hasseWeilZeta_def]; refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    rw [extensionPointCount_pullback, extensionPointCount_affineSpace_fin r hn,
      Nat.cast_mul, Nat.cast_pow, pow_mul, mul_comm]
  rw [hzeta, PowerSeries.coeff_seqZeta_geom_mul, ← hasseWeilZeta_def]
end AffineSpaceTypeZero

section ClosedPointsEulerProduct

/-- Every closed point `x ∈ closedPoints X` of a scheme locally of finite type over a base field
`k` has positive residue degree `0 < a.residueDegree x`. -/
theorem residueDegree_pos_of_mem_closedPoints {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] {x : X} (hx : x ∈ closedPoints X) :
    0 < a.residueDegree x :=
  Nat.pos_of_ne_zero (a.residueDegree_ne_zero_of_isClosed (mem_closedPoints_iff.mp hx))

section FiniteFieldClosedPoints
variable {F : Type u} [Field F] [Finite F] {X : Scheme.{u}}

/-- For a finite-type `F`-scheme `a : X ⟶ Spec (.of F)` and `0 < n`,
`{x ∈ closedPoints X | a.residueDegree x ∣ n}` is finite. -/
theorem closedPoints_residueDegree_dvd_finite (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] {n : ℕ} (hn : 0 < n) :
    {x ∈ closedPoints X | a.residueDegree x ∣ n}.Finite := by
  let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero n := ⟨hn.ne'⟩
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) n)
  let _ : X.Over (Spec (.of F)) := ⟨a⟩
  have hover : (X ↘ Spec (.of F)) = a := rfl
  have : Finite ((X ↘ Spec (.of F)).RationalPoint E) := finite_rationalPoint_of_finiteType a E
  have hfinrankE : Module.finrank F E = n := by
    rw [(ULift.algEquiv (R := F)
      (A := FiniteField.Extension F (ringChar F) n)).toLinearEquiv.finrank_eq,
      FiniteField.finrank_extension]
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  let φ (x : {x : X // x ∈ closedPoints X ∧
      a.residueDegree x ∣ n}) : X.residueField x.val →ₐ[F] E :=
    (FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [← Scheme.residueDegree_over_eq_finrank X x.val, hover, hfinrankE]; exact
          x.property.2)).some
  exact Set.finite_coe_iff.mp <| Finite.of_injective
    (fun x : {x : X // x ∈ closedPoints X ∧ a.residueDegree x ∣ n} ↦
      (Scheme.rationalPointEquivSigmaClosedPointsAlgHom (k := F) (X := X) (L := E)).symm
        ⟨⟨x.val, x.property.1⟩, φ x⟩)
    fun _ _ h ↦ Subtype.ext <| congrArg (fun z ↦ z.1.val) <|
      (Scheme.rationalPointEquivSigmaClosedPointsAlgHom (k := F) (X := X) (L := E)).symm.injective h

/-- Closed-point degree formula (`Finset.sum` form): for `a : X ⟶ Spec (.of F)` of finite type and
`0 < n`, `a.extensionPointCount n = ∑ x ∈ ht.toFinset, a.residueDegree x`. -/
theorem extensionPointCount_eq_sum_closedPoints (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] {n : ℕ} (hn : 0 < n)
    (ht : {x ∈ closedPoints X | a.residueDegree x ∣ n}.Finite) :
    a.extensionPointCount n = ∑ x ∈ ht.toFinset, a.residueDegree x := by
  classical
  let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero n := ⟨hn.ne'⟩
  let E := ULift.{u} (FiniteField.Extension F (ringChar F) n)
  let _ : X.Over (Spec (.of F)) := ⟨a⟩
  have hover : (X ↘ Spec (.of F)) = a := rfl
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have hfinrankE : Module.finrank F E = n := by
    rw [(ULift.algEquiv (R := F)
      (A := FiniteField.Extension F (ringChar F) n)).toLinearEquiv.finrank_eq,
      FiniteField.finrank_extension]
  have hfin_rp : Finite (a.RationalPoint E) := finite_rationalPoint_of_finiteType a E
  rw [a.extensionPointCount_of_neZero n, ← natCard_rationalPoint]
  let heq1 : a.RationalPoint E ≃ Σ p : closedPoints X, (X.residueField p.val →ₐ[F] E) :=
    Scheme.rationalPointEquivSigmaClosedPointsAlgHom (k := F) (X := X) (L := E)
  have hempty (p : closedPoints X) (hp : ¬ a.residueDegree p.val ∣ n) :
      IsEmpty (X.residueField p.val →ₐ[F] E) := by
    rw [← not_nonempty_iff, FiniteField.nonempty_algHom_iff_finrank_dvd,
      ← Scheme.residueDegree_over_eq_finrank X p.val, hover, hfinrankE]; exact hp
  let S := ht.toFinset
  have hmemS (p : X) : p ∈ S ↔ p ∈ closedPoints X ∧ a.residueDegree p ∣ n :=
    Set.Finite.mem_toFinset ht
  let heq2 : (Σ p : closedPoints X, (X.residueField p.val →ₐ[F] E)) ≃
      (Σ p : S, (X.residueField p.val →ₐ[F] E)) :=
    { toFun := fun ⟨p, φ⟩ ↦
        ⟨⟨p.val, (hmemS p.val).mpr ⟨p.property, by by_contra hnd; exact (hempty p hnd).false φ⟩⟩, φ⟩
      invFun := fun ⟨p, φ⟩ ↦ ⟨⟨p.val, ((hmemS p.val).mp p.property).1⟩, φ⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (heq1.trans heq2)]
  have hfin_sig : Finite (Σ q : S, (X.residueField q.val →ₐ[F] E)) :=
    @Finite.of_equiv _ _ hfin_rp (heq1.trans heq2)
  let _ : ∀ p : S, Fintype (X.residueField p.val →ₐ[F] E) := fun p ↦
    have : Finite (X.residueField p.val →ₐ[F] E) :=
      @Finite.of_injective _ _ hfin_sig (fun φ : X.residueField p.val →ₐ[F] E ↦
        (⟨p, φ⟩ : Σ q : S, (X.residueField q.val →ₐ[F] E))) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.univ_eq_attach]
  refine Finset.sum_bij (fun (p : {x // x ∈ S}) _ ↦ p.val) (fun p _ ↦ p.property)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩) fun p _ ↦ ?_
  have hdvd : Module.finrank F (X.residueField p.val) ∣ Module.finrank F E := by
    rw [← Scheme.residueDegree_over_eq_finrank X p.val, hover, hfinrankE]
    exact ((hmemS p.val).mp p.property).2
  rw [← Nat.card_eq_fintype_card, FiniteField.natCard_algHom_of_finrank_dvd hdvd,
    ← Scheme.residueDegree_over_eq_finrank X p.val, hover]

/-- Closed-point degree formula (`finsum` form): for `a : X ⟶ Spec (.of F)` of finite type and
`0 < n`, `a.extensionPointCount n` equals the `finsum` of `a.residueDegree x` over closed points
with `a.residueDegree x ∣ n`. -/
theorem extensionPointCount_eq_finsum_closedPoints (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] {n : ℕ} (hn : 0 < n) :
    a.extensionPointCount n =
      ∑ᶠ x ∈ {x ∈ closedPoints X | a.residueDegree x ∣ n}, a.residueDegree x := by
  let ht := a.closedPoints_residueDegree_dvd_finite hn
  rw [finsum_mem_eq_finite_toFinset_sum _ ht]; exact a.extensionPointCount_eq_sum_closedPoints hn ht

/-- Finite-scheme Euler product: if `a : X ⟶ Spec (.of F)` is of finite type and
`hcl : (closedPoints X).Finite`, then
`a.hasseWeilZeta = ∏ x ∈ hcl.toFinset, eulerFactor ℚ (a.residueDegree x)`. -/
theorem hasseWeilZeta_eq_prod_eulerFactor (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] (hcl : (closedPoints X).Finite) :
    a.hasseWeilZeta = ∏ x ∈ hcl.toFinset, PowerSeries.eulerFactor ℚ (a.residueDegree x) := by
  classical
  have hpos : ∀ x ∈ hcl.toFinset, 0 < a.residueDegree x := fun x hx ↦
    a.residueDegree_pos_of_mem_closedPoints ((Set.Finite.mem_toFinset hcl).mp hx)
  rw [PowerSeries.prod_eulerFactor_eq_seqZeta hcl.toFinset (fun x ↦ a.residueDegree x) hpos,
    hasseWeilZeta_def]
  refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let ht := a.closedPoints_residueDegree_dvd_finite hn_pos
  have hset : ht.toFinset = {x ∈ hcl.toFinset | a.residueDegree x ∣ n} := by
    ext x; simp [Set.Finite.mem_toFinset]
  rw [a.extensionPointCount_eq_sum_closedPoints hn_pos ht, hset, Nat.cast_sum]

/-- Polynomial denominator identity for a finite-type `F`-scheme with `(closedPoints X).Finite`:
`a.hasseWeilZeta * ∏ x ∈ hcl.toFinset, (1 - X ^ (a.residueDegree x)) = 1`. -/
theorem hasseWeilZeta_mul_prod_closedPoints (a : X ⟶ Spec (.of F))
    [LocallyOfFiniteType a] [QuasiCompact a] (hcl : (closedPoints X).Finite) :
    a.hasseWeilZeta * ∏ x ∈ hcl.toFinset, (1 - PowerSeries.X ^ (a.residueDegree x)) = 1 := by
  have hpos : ∀ x ∈ hcl.toFinset, 0 < a.residueDegree x := fun x hx ↦
    a.residueDegree_pos_of_mem_closedPoints ((Set.Finite.mem_toFinset hcl).mp hx)
  rw [a.hasseWeilZeta_eq_prod_eulerFactor hcl]
  exact PowerSeries.prod_eulerFactor_mul_prod ℚ hcl.toFinset _ hpos
end FiniteFieldClosedPoints
end ClosedPointsEulerProduct
end Scheme.Hom
end AlgebraicGeometry

namespace TauCeti.SymmetricAlgebra

section ProjectiveSpaceZeta
open scoped AlgebraicGeometry

/-- For a finite `K`-module `N` over a field `K` and any finite extension `E / K`,
`projToSpec K N` has `∑ i ∈ Finset.range (Module.finrank K N), (Nat.card E) ^ i` `E`-rational
points. -/
theorem numberOfRationalPoints_projToSpec {K N : Type u} [Field K] [AddCommGroup N] [Module K N]
    [Module.Finite K N] (E : Type u) [Field E] [Finite E] [Algebra K E] :
    (projToSpec K N).numberOfRationalPoints E =
      ∑ i ∈ Finset.range (Module.finrank K N), (Nat.card E) ^ i := by
  rw [Scheme.Hom.numberOfRationalPoints_def,
    Nat.card_congr (projPointsEquivProjectivization K N E)]
  let r := Module.finrank K N
  let eN : N ≃ₗ[K] (Fin r → K) := LinearEquiv.ofFinrankEq N (Fin r → K) (by simp [r])
  let eHom : (N →ₗ[K] E) ≃ₗ[E] ((Fin r → K) →ₗ[K] E) :=
    { toFun := fun f ↦ f.comp eN.symm.toLinearMap, invFun := fun g ↦ g.comp eN.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp }
  have hfinrank : Module.finrank E (N →ₗ[K] E) = r := by
    rw [(eHom.trans (piLinearMapEquiv K E (Fin r))).finrank_eq, Module.finrank_fin_fun]
  exact Projectivization.card_of_finrank E (N →ₗ[K] E) hfinrank

/-- Degree-`n` extension point count of `Proj (Sym_F M) ⟶ Spec (.of F)` (`0 < n`):
`∑ i ∈ Finset.range (Module.finrank F M), (Nat.card F) ^ (i * n)`. -/
theorem extensionPointCount_projToSpec (F M : Type u) [Field F] [Finite F] [AddCommGroup M]
    [Module F M] [Module.Finite F M] {n : ℕ} (hn : 0 < n) :
    (projToSpec F M).extensionPointCount n =
      ∑ i ∈ Finset.range (Module.finrank F M), (Nat.card F) ^ (i * n) := by
  let _ : CharP F (ringChar F) := ringChar.charP F; let _ : NeZero n := ⟨hn.ne'⟩
  rw [(projToSpec F M).extensionPointCount_of_neZero n,
    numberOfRationalPoints_projToSpec (K := F) (N := M) _,
    Nat.card_congr Equiv.ulift, FiniteField.natCard_extension]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]

/-- Rationality of the Hasse–Weil zeta series of `Proj (Sym_F M)` over `Spec (.of F)` for any
finite `F`-module `M`:
`Z(Proj (Sym_F M) / F, T) * ∏ i ∈ Finset.range (Module.finrank F M), (1 - q^i T) = 1`. -/
theorem hasseWeilZeta_projToSpec_mul_prod (F M : Type u) [Field F] [Finite F] [AddCommGroup M]
    [Module F M] [Module.Finite F M] :
    (projToSpec F M).hasseWeilZeta *
      ∏ i ∈ Finset.range (Module.finrank F M),
        (1 - PowerSeries.C ((Nat.card F : ℚ) ^ i) * PowerSeries.X) = 1 := by
  rw [Scheme.Hom.hasseWeilZeta_def]
  refine PowerSeries.seqZeta_cellular_mul_prod (Finset.range (Module.finrank F M))
    (fun i ↦ (Nat.card F : ℚ) ^ i) fun n hn ↦ ?_
  rw [extensionPointCount_projToSpec F M hn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, pow_mul]
end ProjectiveSpaceZeta
end TauCeti.SymmetricAlgebra

namespace AlgebraicGeometry

section QuadraticWitnessesF2
open Polynomial Scheme.Hom

private def quotSpanSingletonAlgHomEquivF2 {k L : Type*} [CommRing k] [CommRing L]
    [Algebra k L] (P : k[X]) :
    ((k[X] ⧸ Ideal.span ({P} : Set k[X])) →ₐ[k] L) ≃ {r : L // aeval r P = 0} where
  toFun φ := ⟨φ (Ideal.Quotient.mk _ X), by
    have h : φ.comp (Ideal.Quotient.mkₐ k (Ideal.span ({P} : Set k[X]))) =
        aeval (φ (Ideal.Quotient.mk _ X)) := by ext; simp
    have hP : Ideal.Quotient.mk (Ideal.span ({P} : Set k[X])) P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h1 : (φ.comp (Ideal.Quotient.mkₐ k (Ideal.span ({P} : Set k[X])))) P = 0 := by simp [hP]
    rwa [h] at h1⟩
  invFun r := Ideal.Quotient.liftₐ (Ideal.span ({P} : Set k[X])) (aeval r.val) fun q hq ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq; simp [map_mul, r.property]
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext; ext
    change aeval (φ (Ideal.Quotient.mk _ X)) X = φ (Ideal.Quotient.mk _ X); simp
  right_inv r := by ext; change aeval r.val X = r.val; simp

private lemma irreducible_X_sq_add_X_add_one_zmod2 :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ ?_⟩
  by_cases ha : IsUnit a; · exact Or.inl ha
  right; by_contra hb
  have ha0 : a ≠ 0 := by rintro rfl; exact absurd (congrArg natDegree hab) (by simp [hdeg])
  have hb0 : b ≠ 0 := by rintro rfl; exact absurd (congrArg natDegree hab) (by simp [hdeg])
  have hadeg : 0 < a.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr <|
    lt_of_le_of_ne (Polynomial.zero_le_degree_iff.mpr ha0)
      (Ne.symm (mt Polynomial.isUnit_iff_degree_eq_zero.mpr ha))
  have hbdeg : 0 < b.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr <|
    lt_of_le_of_ne (Polynomial.zero_le_degree_iff.mpr hb0)
      (Ne.symm (mt Polynomial.isUnit_iff_degree_eq_zero.mpr hb))
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
    ((Polynomial.degree_eq_iff_natDegree_eq_of_pos zero_lt_one).mpr (by omega : a.natDegree = 1))
  have hroot : eval r (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := by rw [hab, eval_mul, hr, zero_mul]
  simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
  fin_cases r <;> revert hroot <;> decide

/-- `Fact` instance for irreducibility of `X^2 + X + 1` over `ZMod 2`. -/
scoped instance instFactIrreducibleXSqAddXAddOneZMod2 :
    Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) := ⟨irreducible_X_sq_add_X_add_one_zmod2⟩

/-- Structure morphism of the non-split quadratic point `Spec (𝔽₂[X] / (X^2 + X + 1)) ⟶ Spec 𝔽₂`. -/
def zmod2IrredQuadHom :
    Spec (.of ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X]))) ⟶
      Spec (.of (ZMod 2)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (ZMod 2) ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X]))))

/-- Definitional unfolding of `AlgebraicGeometry.zmod2IrredQuadHom`. -/
theorem zmod2IrredQuadHom_def :
    zmod2IrredQuadHom =
      Spec.map (CommRingCat.ofHom
        (algebraMap (ZMod 2) ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X])))) :=
  rfl

/-- Structure morphism of the split two-point cover `Spec (𝔽₂[X] / (X^2 + X)) ⟶ Spec 𝔽₂`. -/
def zmod2SplitQuadHom :
    Spec (.of ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X} : Set (ZMod 2)[X]))) ⟶
      Spec (.of (ZMod 2)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (ZMod 2) ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X} : Set (ZMod 2)[X]))))

/-- Definitional unfolding of `AlgebraicGeometry.zmod2SplitQuadHom`. -/
theorem zmod2SplitQuadHom_def :
    zmod2SplitQuadHom =
      Spec.map (CommRingCat.ofHom
        (algebraMap (ZMod 2) ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X} : Set (ZMod 2)[X])))) :=
  rfl

/-- `Spec (𝔽₂[X] / (X^2 + X))` has `[Nontrivial]` `𝔽₂`-rational points. -/
instance instNontrivialRationalPointZMod2SplitQuad :
    Nontrivial (zmod2SplitQuadHom.RationalPoint (ZMod 2)) := by
  let e := (rationalPointSpecEquivAlgHom (k := ZMod 2)
    (A := (ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X} : Set (ZMod 2)[X])) (L := ZMod 2)).trans
    (quotSpanSingletonAlgHomEquivF2 (X ^ 2 + X : (ZMod 2)[X]))
  have h1 : aeval (1 : ZMod 2) (X ^ 2 + X : (ZMod 2)[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, one_pow]; decide
  exact ⟨e.symm ⟨0, by simp⟩, e.symm ⟨1, h1⟩, fun h ↦
    zero_ne_one (congrArg Subtype.val (e.symm.injective h))⟩

/-- Over `AdjoinRoot (X^2 + X + 1 : (ZMod 2)[X])`, `zmod2IrredQuadHom` has `[Nontrivial]` rational
points. -/
instance instNontrivialRationalPointZMod2IrredQuad :
    Nontrivial (zmod2IrredQuadHom.RationalPoint (AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X]))) := by
  let K := AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])
  let α : K := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
  have hα : aeval α (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 :=
    (AdjoinRoot.aeval_eq (X ^ 2 + X + 1 : (ZMod 2)[X])).trans AdjoinRoot.mk_self
  have : CharP K 2 := (Algebra.charP_iff (ZMod 2) K 2).mp (ZMod.charP 2)
  have hα1 : aeval (α + 1) (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := by
    have h1 : aeval (α + 1) (X ^ 2 + X + 1 : (ZMod 2)[X]) = (α + 1) ^ 2 + (α + 1) + 1 := by simp
    have h2 : aeval α (X ^ 2 + X + 1 : (ZMod 2)[X]) = α ^ 2 + α + 1 := by simp
    have h2z : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [h1]
    calc (α + 1) ^ 2 + (α + 1) + 1 = (α ^ 2 + α + 1) + 2 * (α + 1) := by ring
      _ = 0 := by rw [← h2, hα, h2z, zero_mul, add_zero]
  have hne : α ≠ α + 1 := fun h ↦ one_ne_zero (by linear_combination h.symm : (1 : K) = 0)
  let e := (rationalPointSpecEquivAlgHom (k := ZMod 2)
    (A := (ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X])) (L := K)).trans
    (quotSpanSingletonAlgHomEquivF2 (X ^ 2 + X + 1 : (ZMod 2)[X]))
  exact ⟨e.symm ⟨α, hα⟩, e.symm ⟨α + 1, hα1⟩,
    fun h ↦ hne (congrArg Subtype.val (e.symm.injective h))⟩

/-- Degree-`n` extension point count of `zmod2IrredQuadHom` (`0 < n`): `2` if `2 ∣ n`, and `0`
otherwise. -/
theorem extensionPointCount_zmod2IrredQuadHom {n : ℕ} (hn : 0 < n) :
    zmod2IrredQuadHom.extensionPointCount n = if 2 ∣ n then 2 else 0 := by
  let _ : CharP (ZMod 2) (ringChar (ZMod 2)) := ringChar.charP (ZMod 2)
  let _ : NeZero n := ⟨hn.ne'⟩
  let E := ULift.{0} (FiniteField.Extension (ZMod 2) (ringChar (ZMod 2)) n)
  have hfinrankE : Module.finrank (ZMod 2) E = n := by
    rw [(ULift.algEquiv (R := ZMod 2)
      (A := FiniteField.Extension (ZMod 2) (ringChar (ZMod 2)) n)).toLinearEquiv.finrank_eq,
      FiniteField.finrank_extension]
  rw [zmod2IrredQuadHom.extensionPointCount_of_neZero n, zmod2IrredQuadHom_def,
    numberOfRationalPoints_spec_eq_natCard_algHom]
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have hfinrankK : Module.finrank (ZMod 2)
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X])) = 2 := by
    rw [finrank_quotient_span_eq_natDegree, hdeg]
  let _ : Field ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X])) :=
    inferInstanceAs (Field (AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])))
  by_cases hdvd : 2 ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
    have hdvd' : Module.finrank (ZMod 2)
        ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X])) ∣
        Module.finrank (ZMod 2) E := by rwa [hfinrankK, hfinrankE]
    rw [FiniteField.natCard_algHom_of_finrank_dvd hdvd', hfinrankK]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    have hempty : IsEmpty
        (((ZMod 2)[X] ⧸ Ideal.span ({X ^ 2 + X + 1} : Set (ZMod 2)[X])) →ₐ[ZMod 2] E) := by
      rw [← not_nonempty_iff, FiniteField.nonempty_algHom_iff_finrank_dvd, hfinrankK, hfinrankE]
      exact hdvd
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- Rationality `Z(X / 𝔽₂, T) * (1 - T^2) = 1` for `zmod2IrredQuadHom`. -/
theorem hasseWeilZeta_zmod2IrredQuadHom_mul :
    zmod2IrredQuadHom.hasseWeilZeta * (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) = 1 := by
  have heul : zmod2IrredQuadHom.hasseWeilZeta = PowerSeries.eulerFactor ℚ 2 := by
    rw [PowerSeries.eulerFactor_eq_seqZeta two_pos, hasseWeilZeta_def]
    refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    rw [extensionPointCount_zmod2IrredQuadHom (Nat.pos_of_ne_zero hn)]
    by_cases h : 2 ∣ n <;> simp [h]
  rw [heul]; exact PowerSeries.eulerFactor_mul_one_sub_X_pow ℚ two_pos

/-- Degree-`n` extension point count of `zmod2SplitQuadHom` (`0 < n`): `2` for every `n ≥ 1`. -/
theorem extensionPointCount_zmod2SplitQuadHom {n : ℕ} (hn : 0 < n) :
    zmod2SplitQuadHom.extensionPointCount n = 2 := by
  classical
  let _ : CharP (ZMod 2) (ringChar (ZMod 2)) := ringChar.charP (ZMod 2)
  let _ : NeZero n := ⟨hn.ne'⟩
  let E := ULift.{0} (FiniteField.Extension (ZMod 2) (ringChar (ZMod 2)) n)
  have : CharP E 2 := (Algebra.charP_iff (ZMod 2) E 2).mp (ZMod.charP 2)
  rw [zmod2SplitQuadHom.extensionPointCount_of_neZero n, zmod2SplitQuadHom_def,
    numberOfRationalPoints_spec_eq_natCard_algHom]
  let heq : {r : E // aeval r (X ^ 2 + X : (ZMod 2)[X]) = 0} ≃ Bool :=
    { toFun := fun r ↦ decide (r.val = 1)
      invFun := fun b ↦ if b then ⟨1, by
          simp only [map_add, map_pow, aeval_X, one_pow]; exact CharTwo.add_self_eq_zero (1 : E)⟩
        else ⟨0, by simp⟩
      left_inv := fun ⟨r, hr⟩ ↦ by
        simp only [map_add, map_pow, aeval_X] at hr
        rcases mul_eq_zero.mp (by linear_combination hr : r * (r + 1) = 0) with rfl | hr1
        · simp
        · obtain rfl : r = 1 := CharTwo.add_eq_zero.mp hr1; simp
      right_inv := fun b ↦ by cases b <;> simp }
  rw [Nat.card_congr ((quotSpanSingletonAlgHomEquivF2 _).trans heq)]; simp

/-- Rationality `Z(Y / 𝔽₂, T) * (1 - T)^2 = 1` for `zmod2SplitQuadHom`. -/
theorem hasseWeilZeta_zmod2SplitQuadHom_mul :
    zmod2SplitQuadHom.hasseWeilZeta * (1 - (PowerSeries.X : ℚ⟦X⟧)) ^ 2 = 1 := by
  rw [hasseWeilZeta_def]
  have hcel := PowerSeries.seqZeta_cellular_mul_prod (Finset.range 2) (fun _ ↦ (1 : ℚ))
    (c := fun n ↦ (zmod2SplitQuadHom.extensionPointCount n : ℚ)) fun n hn ↦ by
      rw [extensionPointCount_zmod2SplitQuadHom hn]; norm_num
  simpa [sq, Finset.prod_range_succ] using hcel

/-- Non-split and split degree-`2` covers over `𝔽₂` have distinct Hasse–Weil zeta series. -/
theorem hasseWeilZeta_zmod2IrredQuadHom_ne_zmod2SplitQuadHom :
    zmod2IrredQuadHom.hasseWeilZeta ≠ zmod2SplitQuadHom.hasseWeilZeta := by
  intro heq
  have hlog := congrArg (fun f ↦ PowerSeries.coeff 1 (PowerSeries.logOf f)) heq
  rw [logOf_hasseWeilZeta, logOf_hasseWeilZeta, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    extensionPointCount_zmod2IrredQuadHom one_pos,
    extensionPointCount_zmod2SplitQuadHom one_pos] at hlog
  norm_num at hlog
end QuadraticWitnessesF2
end AlgebraicGeometry
