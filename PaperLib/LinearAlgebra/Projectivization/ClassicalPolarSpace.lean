module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.Projectivization.PolarSpace
public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection

/-!
# Unified Classical Polar Spaces Across All Six Families and All Characteristics

This module develops a characteristic-free, unified linear-algebraic framework for all six
families of finite classical polar spaces of rank $d$: `symplectic` $W(2d - 1, q)$,
`parabolic` $Q(2d, q)$, `hyperbolic` $Q^+(2d - 1, q)$, `elliptic` $Q^-(2d + 1, q)$,
`hermitianEven` $H(2d - 1, q)$, and `hermitianOdd` $H(2d, q)$, covering every characteristic
(including characteristic $2$ for parabolic, elliptic, and hyperbolic quadrics).

## Main declarations

* `Projectivization.ClassicalPolarType`, `Projectivization.ClassicalPolarType.paramE`,
  `Projectivization.ClassicalPolarType.twiceParamE`,
  `Projectivization.ClassicalPolarType.coreDim`, `Projectivization.ClassicalPolarType.ambientDim`,
  `Projectivization.ClassicalPolarType.AdmissibleField`,
  `Projectivization.ClassicalPolarType.IsAdmissibleOrder`,
  `Projectivization.ClassicalPolarType.qPowE`: classification and numerical parameters.
* `Projectivization.exists_isQuadraticInvolution_of_isSquare`,
  `Projectivization.canonicalQuadInvolution`, `Projectivization.exists_irreducible_quadratic`,
  `Projectivization.canonicalAnisoCoeff`: canonical involutions and anisotropic binary cores.
* `Projectivization.ClassicalPolarCore`, `Projectivization.ClassicalPolarAmbient`,
  `Projectivization.polarEval`, `Projectivization.polarQuadForm`,
  `Projectivization.isSingularVec`, `Projectivization.IsSingularSubspace`,
  `Projectivization.perpSubmodule`, `Projectivization.polarRad`: unified ambient model.
* `Projectivization.finrank_perp_add_finrank_of_isSingular`, `Projectivization.IsPolarIsometry`,
  `Projectivization.swapHyperbolicIsometry`, `Projectivization.glExtensionIsometry`:
  polarity rank-nullity, hyperbolic-plane swaps, and $\mathrm{GL}_d$ extensions.
* `Projectivization.stdGenerator`, `Projectivization.IsGenerator`,
  `Projectivization.finrank_le_of_isSingular`,
  `Projectivization.isMaximalSingular_iff_isGenerator`, `Projectivization.exists_generator_le`,
  `Projectivization.exists_isPolarIsometry_map_generator_eq`,
  `Projectivization.exists_isPolarIsometry_map_generator_and_subspace_eq`:
  maximal singular dimension, generator extension, and Witt transitivity.

## References

* Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries*,
  arXiv:2608.27788 (2026) (source licensed under CC BY 4.0).
-/

public section
open scoped Matrix
open Polynomial
namespace Projectivization
/-! ### 1. Classical polar space types and parameters -/
/-- The six families of finite classical polar spaces of rank `d`. -/
inductive ClassicalPolarType where
  | symplectic | parabolic | hyperbolic | elliptic | hermitianEven | hermitianOdd
  deriving DecidableEq, Repr
namespace ClassicalPolarType
/-- Enumeration of all six classical polar space types. -/
instance instFintype : Fintype ClassicalPolarType where
  elems := {.symplectic, .parabolic, .hyperbolic, .elliptic, .hermitianEven, .hermitianOdd}
  complete x := by cases x <;> decide
/-- Twice the classical polar space parameter `e` (`2, 2, 0, 4, 1, 3`). -/
@[expose] def twiceParamE : ClassicalPolarType → ℕ
  | .symplectic | .parabolic => 2 | .hyperbolic => 0
  | .elliptic => 4 | .hermitianEven => 1 | .hermitianOdd => 3
theorem twiceParamE_def (t : ClassicalPolarType) : t.twiceParamE = match t with
    | .symplectic => 2 | .parabolic => 2 | .hyperbolic => 0 | .elliptic => 4
    | .hermitianEven => 1 | .hermitianOdd => 3 := by cases t <;> rfl
@[simp, grind =] theorem twiceParamE_symplectic : twiceParamE .symplectic = 2 := rfl
@[simp, grind =] theorem twiceParamE_parabolic : twiceParamE .parabolic = 2 := rfl
@[simp, grind =] theorem twiceParamE_hyperbolic : twiceParamE .hyperbolic = 0 := rfl
@[simp, grind =] theorem twiceParamE_elliptic : twiceParamE .elliptic = 4 := rfl
@[simp, grind =] theorem twiceParamE_hermitianEven : twiceParamE .hermitianEven = 1 := rfl
@[simp, grind =] theorem twiceParamE_hermitianOdd : twiceParamE .hermitianOdd = 3 := rfl
/-- Dimension of the anisotropic core space (`0, 1, 0, 2, 0, 1`). -/
@[expose] def coreDim : ClassicalPolarType → ℕ
  | .symplectic | .hyperbolic | .hermitianEven => 0
  | .parabolic | .hermitianOdd => 1 | .elliptic => 2
theorem coreDim_def (t : ClassicalPolarType) : t.coreDim = match t with
    | .symplectic => 0 | .parabolic => 1 | .hyperbolic => 0 | .elliptic => 2
    | .hermitianEven => 0 | .hermitianOdd => 1 := by cases t <;> rfl
@[simp, grind =] theorem coreDim_symplectic : coreDim .symplectic = 0 := rfl
@[simp, grind =] theorem coreDim_parabolic : coreDim .parabolic = 1 := rfl
@[simp, grind =] theorem coreDim_hyperbolic : coreDim .hyperbolic = 0 := rfl
@[simp, grind =] theorem coreDim_elliptic : coreDim .elliptic = 2 := rfl
@[simp, grind =] theorem coreDim_hermitianEven : coreDim .hermitianEven = 0 := rfl
@[simp, grind =] theorem coreDim_hermitianOdd : coreDim .hermitianOdd = 1 := rfl
/-- Ambient vector space dimension `2 * d + t.coreDim` for rank `d`. -/
@[expose] def ambientDim (t : ClassicalPolarType) (d : ℕ) : ℕ := 2 * d + t.coreDim
theorem ambientDim_def (t : ClassicalPolarType) (d : ℕ) :
    t.ambientDim d = 2 * d + t.coreDim := rfl
@[simp, grind =] theorem ambientDim_apply (t : ClassicalPolarType) (d : ℕ) :
    t.ambientDim d = 2 * d + t.coreDim := rfl
/-- Predicate distinguishing the two Hermitian families. -/
@[expose] def isHermitian : ClassicalPolarType → Bool
  | .hermitianEven | .hermitianOdd => true | _ => false
theorem isHermitian_def (t : ClassicalPolarType) : t.isHermitian = match t with
    | .hermitianEven => true | .hermitianOdd => true | _ => false := by cases t <;> rfl
@[simp, grind =] theorem isHermitian_symplectic : isHermitian .symplectic = false := rfl
@[simp, grind =] theorem isHermitian_parabolic : isHermitian .parabolic = false := rfl
@[simp, grind =] theorem isHermitian_hyperbolic : isHermitian .hyperbolic = false := rfl
@[simp, grind =] theorem isHermitian_elliptic : isHermitian .elliptic = false := rfl
@[simp, grind =] theorem isHermitian_hermitianEven : isHermitian .hermitianEven = true := rfl
@[simp, grind =] theorem isHermitian_hermitianOdd : isHermitian .hermitianOdd = true := rfl
/-- Predicate distinguishing the three quadratic/orthogonal families. -/
@[expose] def isQuadratic : ClassicalPolarType → Bool
  | .parabolic | .hyperbolic | .elliptic => true | _ => false
theorem isQuadratic_def (t : ClassicalPolarType) : t.isQuadratic = match t with
    | .parabolic => true | .hyperbolic => true | .elliptic => true
    | _ => false := by cases t <;> rfl
@[simp, grind =] theorem isQuadratic_symplectic : isQuadratic .symplectic = false := rfl
@[simp, grind =] theorem isQuadratic_parabolic : isQuadratic .parabolic = true := rfl
@[simp, grind =] theorem isQuadratic_hyperbolic : isQuadratic .hyperbolic = true := rfl
@[simp, grind =] theorem isQuadratic_elliptic : isQuadratic .elliptic = true := rfl
@[simp, grind =] theorem isQuadratic_hermitianEven : isQuadratic .hermitianEven = false := rfl
@[simp, grind =] theorem isQuadratic_hermitianOdd : isQuadratic .hermitianOdd = false := rfl
/-- Classical polar space parameter `e : ℝ` (`1, 1, 0, 2, 1/2, 3/2`). -/
@[expose] noncomputable def paramE : ClassicalPolarType → ℝ
  | .symplectic | .parabolic => 1 | .hyperbolic => 0
  | .elliptic => 2 | .hermitianEven => 1 / 2 | .hermitianOdd => 3 / 2
theorem paramE_def (t : ClassicalPolarType) : t.paramE = match t with
    | .symplectic => (1 : ℝ) | .parabolic => 1 | .hyperbolic => 0 | .elliptic => 2
    | .hermitianEven => 1 / 2 | .hermitianOdd => 3 / 2 := by cases t <;> rfl
@[simp, grind =] theorem paramE_symplectic : paramE .symplectic = 1 := rfl
@[simp, grind =] theorem paramE_parabolic : paramE .parabolic = 1 := rfl
@[simp, grind =] theorem paramE_hyperbolic : paramE .hyperbolic = 0 := rfl
@[simp, grind =] theorem paramE_elliptic : paramE .elliptic = 2 := rfl
@[simp, grind =] theorem paramE_hermitianEven : paramE .hermitianEven = 1 / 2 := rfl
@[simp, grind =] theorem paramE_hermitianOdd : paramE .hermitianOdd = 3 / 2 := rfl
/-- Exact relation `2 * t.paramE = t.twiceParamE`. -/
theorem two_mul_paramE (t : ClassicalPolarType) : 2 * t.paramE = (t.twiceParamE : ℝ) := by
  cases t <;> norm_num
/-- Finite field admissibility condition (`|F|` is a square for Hermitian types). -/
@[expose] def AdmissibleField (t : ClassicalPolarType) (F : Type*) [Fintype F] : Prop :=
  t.isHermitian = true → IsSquare (Fintype.card F)
theorem admissibleField_def (t : ClassicalPolarType) (F : Type*) [Fintype F] :
    t.AdmissibleField F = (t.isHermitian = true → IsSquare (Fintype.card F)) := rfl
@[simp, grind =] theorem admissibleField_iff {t : ClassicalPolarType} {F : Type*} [Fintype F] :
    t.AdmissibleField F ↔ (t.isHermitian = true → IsSquare (Fintype.card F)) := Iff.rfl
/-- Admissible prime-power order predicate (`q` is a prime power and a square if Hermitian). -/
@[expose] def IsAdmissibleOrder (t : ClassicalPolarType) (q : ℕ) : Prop :=
  IsPrimePow q ∧ (t.isHermitian = true → IsSquare q)
theorem isAdmissibleOrder_def (t : ClassicalPolarType) (q : ℕ) :
    t.IsAdmissibleOrder q = (IsPrimePow q ∧ (t.isHermitian = true → IsSquare q)) := rfl
@[simp, grind =] theorem isAdmissibleOrder_iff {t : ClassicalPolarType} {q : ℕ} :
    t.IsAdmissibleOrder q ↔ IsPrimePow q ∧ (t.isHermitian = true → IsSquare q) := Iff.rfl
theorem isAdmissibleOrder_card_of_admissibleField {t : ClassicalPolarType} {F : Type*}
    [Field F] [Fintype F] (ht : t.AdmissibleField F) : t.IsAdmissibleOrder (Fintype.card F) :=
  ⟨FiniteField.isPrimePow_card F, ht⟩
/-- Natural-number value of $q^e$ for an admissible prime power $q$. -/
@[expose] def qPowE (t : ClassicalPolarType) (q : ℕ) : ℕ := match t with
  | .symplectic | .parabolic => q | .hyperbolic => 1
  | .elliptic => q ^ 2 | .hermitianEven => Nat.sqrt q | .hermitianOdd => q * Nat.sqrt q
theorem qPowE_def (t : ClassicalPolarType) (q : ℕ) : t.qPowE q = match t with
    | .symplectic => q | .parabolic => q | .hyperbolic => 1 | .elliptic => q ^ 2
    | .hermitianEven => Nat.sqrt q | .hermitianOdd => q * Nat.sqrt q := by cases t <;> rfl
@[simp, grind =] theorem qPowE_symplectic (q : ℕ) : qPowE .symplectic q = q := rfl
@[simp, grind =] theorem qPowE_parabolic (q : ℕ) : qPowE .parabolic q = q := rfl
@[simp, grind =] theorem qPowE_hyperbolic (q : ℕ) : qPowE .hyperbolic q = 1 := rfl
@[simp, grind =] theorem qPowE_elliptic (q : ℕ) : qPowE .elliptic q = q ^ 2 := rfl
@[simp, grind =] theorem qPowE_hermitianEven (q : ℕ) : qPowE .hermitianEven q = Nat.sqrt q := rfl
@[simp, grind =] theorem qPowE_hermitianOdd (q : ℕ) :
    qPowE .hermitianOdd q = q * Nat.sqrt q := rfl
/-- Over an admissible finite field `F`, `t.qPowE |F|` equals `|F| ^ t.paramE` in `ℝ`. -/
theorem natCast_qPowE_eq_rpow_paramE {t : ClassicalPolarType} {F : Type*}
    [Field F] [Fintype F] (ht : t.AdmissibleField F) :
    ((t.qPowE (Fintype.card F) : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ t.paramE := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : IsSquare (Fintype.card F) →
      ((Nat.sqrt (Fintype.card F) : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) :=
    fun ⟨k, hk⟩ ↦ by
      have hq : (Fintype.card F : ℝ) = (k : ℝ) ^ 2 := by exact_mod_cast hk.trans (sq k).symm
      rw [show Nat.sqrt (Fintype.card F) = k by rw [hk, Nat.sqrt_eq], ← Real.sqrt_eq_rpow, hq,
        Real.sqrt_sq (Nat.cast_nonneg k)]
  cases t with
  | symplectic | parabolic => simp [Real.rpow_one]
  | hyperbolic => simp [Real.rpow_zero]
  | elliptic => rw [qPowE_elliptic, paramE_elliptic, Nat.cast_pow]; norm_num
  | hermitianEven => rw [qPowE_hermitianEven, paramE_hermitianEven, hsqrt (ht rfl)]
  | hermitianOdd =>
    rw [qPowE_hermitianOdd, Nat.cast_mul, paramE_hermitianOdd,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hqpos, Real.rpow_one,
      hsqrt (ht rfl)]
end ClassicalPolarType
/-! ### 2. Canonical quadratic involutions and irreducible quadratics over finite fields -/
/-- Every finite field of square cardinality admits a quadratic involution. -/
theorem exists_isQuadraticInvolution_of_isSquare {F : Type*} [Field F] [Fintype F]
    (h : IsSquare (Fintype.card F)) : ∃ σ : F →+* F, FiniteField.IsQuadraticInvolution σ := by
  obtain ⟨p, _, m, hp, hcard⟩ := FiniteField.card' (K := F)
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := fun h0 ↦ Fintype.card_ne_zero (by rw [hk, h0, mul_zero])
  have hfac : (p ^ (m : ℕ)).factorization p = (k * k).factorization p := by rw [← hcard, hk]
  rw [Nat.factorization_pow, smul_apply, hp.factorization_self, smul_eq_mul, mul_one,
    Nat.factorization_mul hk0 hk0, add_apply, ← mul_two] at hfac
  exact ⟨_root_.iterateFrobenius F p (k.factorization p),
    FiniteField.isQuadraticInvolution_iterateFrobenius
      (by rw [Nat.card_eq_fintype_card, hcard, hfac])⟩
/-- Canonical quadratic involution on a finite field of square cardinality. -/
noncomputable def canonicalQuadInvolution {F : Type*} [Field F] [Fintype F]
    (h : IsSquare (Fintype.card F)) : F →+* F :=
  Classical.choose (exists_isQuadraticInvolution_of_isSquare h)
theorem isQuadraticInvolution_canonicalQuadInvolution {F : Type*} [Field F] [Fintype F]
    (h : IsSquare (Fintype.card F)) :
    FiniteField.IsQuadraticInvolution (canonicalQuadInvolution h) :=
  Classical.choose_spec (exists_isQuadraticInvolution_of_isSquare h)
/-- Every finite field `F` admits `α, β : F` with $X^2 - \beta X - \alpha$ irreducible. -/
theorem exists_irreducible_quadratic (F : Type*) [Field F] [Finite F] :
    ∃ α β : F, Irreducible (X ^ 2 - C β * X - C α) := by
  let Φ : F × F → F × F := fun p ↦ (p.1 + p.2, -(p.1 * p.2))
  have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦
    zero_ne_one (congrArg Prod.fst (@hinj (0, 1) (1, 0) (by simp [Φ])))
  obtain ⟨⟨β, α⟩, hmiss⟩ :=
    not_forall.mp fun hs ↦ hnot_inj (Finite.injective_iff_surjective.mpr hs)
  have hdeg : (X ^ 2 - C β * X - C α).natDegree = 2 := by compute_degree!
  refine ⟨α, β, Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun r hr ↦ ?_⟩
  rw [IsRoot.def] at hr; simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X] at hr
  exact hmiss ⟨(r, β - r), Prod.ext (by simp [Φ]) (by dsimp only [Φ]; linear_combination hr)⟩
/-- Canonical coefficients `(α, β)` making $X^2 - \beta X - \alpha$ irreducible over `F`. -/
noncomputable def canonicalAnisoCoeff (F : Type*) [Field F] [Finite F] : F × F :=
  ((exists_irreducible_quadratic F).choose, (exists_irreducible_quadratic F).choose_spec.choose)
theorem irreducible_canonicalAnisoCoeff (F : Type*) [Field F] [Finite F] :
    Irreducible (X ^ 2 - C (canonicalAnisoCoeff F).2 * X - C (canonicalAnisoCoeff F).1) :=
  (exists_irreducible_quadratic F).choose_spec.choose_spec
theorem anisotropic_anisoBinaryForm_canonicalAnisoCoeff (F : Type*) [Field F] [Finite F] :
    (anisoBinaryForm (canonicalAnisoCoeff F).1 (canonicalAnisoCoeff F).2).Anisotropic :=
  anisotropic_anisoBinaryForm_of_irreducible (irreducible_canonicalAnisoCoeff F)
/-- Over any finite field `F` (including char `2`), `4 * α + β ^ 2 ≠ 0`. -/
theorem four_mul_add_sq_ne_zero_canonicalAnisoCoeff (F : Type*) [Field F] [Finite F] :
    4 * (canonicalAnisoCoeff F).1 + (canonicalAnisoCoeff F).2 ^ 2 ≠ 0 := by
  by_cases h2 : (2 : F) = 0
  · intro hdisc
    have h4 : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, h2, mul_zero]
    rw [h4, zero_mul, zero_add, sq_eq_zero_iff] at hdisc
    have hsq_inj : Function.Injective (fun x : F ↦ x ^ 2) := fun x y hxy ↦ by
      have hsub : (x - y) ^ 2 = x ^ 2 - y ^ 2 - (2 : F) * x * y + (2 : F) * y ^ 2 := by ring
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by rw [hsub, show x ^ 2 = y ^ 2 from hxy, h2]; ring))
    obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.mp hsq_inj (canonicalAnisoCoeff F).1
    exact one_ne_zero <| congrArg Prod.fst <| anisotropic_anisoBinaryForm_canonicalAnisoCoeff F
      (1, c) (by rw [anisoBinaryForm_apply, hdisc,
        show c ^ 2 = (canonicalAnisoCoeff F).1 from hc]; ring)
  · let _ : Invertible (2 : F) := invertibleOfNonzero h2
    exact four_mul_add_sq_ne_zero_of_irreducible (irreducible_canonicalAnisoCoeff F)
/-! ### 3. Unified ambient model, polarity, singular vectors, and perpendiculars -/
universe u
/-- Anisotropic core vector space `Fin t.coreDim → F` attached to `t` over `F`. -/
abbrev ClassicalPolarCore (F : Type u) (t : ClassicalPolarType) : Type u := Fin t.coreDim → F
/-- Dimension of `ClassicalPolarCore F t` over `F` equals `t.coreDim`. -/
theorem finrank_classicalPolarCore (F : Type u) [Field F] (t : ClassicalPolarType) :
    Module.finrank F (ClassicalPolarCore F t) = t.coreDim := Module.finrank_fin_fun F
/-- Unified ambient vector space `(Fin d → F) × (Fin d → F) × ClassicalPolarCore F t`. -/
abbrev ClassicalPolarAmbient (F : Type u) (t : ClassicalPolarType) (d : ℕ) : Type u :=
  (Fin d → F) × (Fin d → F) × ClassicalPolarCore F t
/-- Total vector space dimension of `ClassicalPolarAmbient F t d` over `F`. -/
theorem finrank_classicalPolarAmbient (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) :
    Module.finrank F (ClassicalPolarAmbient F t d) = t.ambientDim d := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
    finrank_classicalPolarCore, ClassicalPolarType.ambientDim_apply]; ring
section PolarPairing
variable {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)
include ht
/-- Ring involution `σ : F →+* F` attached to `(t, ht)`. -/
noncomputable def polarInvolution : F →+* F :=
  if h : t.isHermitian = true then canonicalQuadInvolution (ht h) else RingHom.id F
theorem polarInvolution_involutive : Function.Involutive (polarInvolution ht) := fun x ↦ by
  unfold polarInvolution; split_ifs with h
  · exact (isQuadraticInvolution_canonicalQuadInvolution (ht h)).involutive x
  · rfl
theorem polarInvolution_of_isHermitian_eq_false (h : t.isHermitian = false) :
    polarInvolution ht = RingHom.id F := by unfold polarInvolution; simp [h]
theorem isQuadraticInvolution_polarInvolution (h : t.isHermitian = true) :
    FiniteField.IsQuadraticInvolution (polarInvolution ht) := by
  unfold polarInvolution; simp only [h, ↓reduceDIte]
  exact isQuadraticInvolution_canonicalQuadInvolution (ht h)
end PolarPairing
/-- Core pairing on `ClassicalPolarCore F t`. -/
noncomputable def corePolarEval {F : Type u} [Field F] [Fintype F] :
    (t : ClassicalPolarType) → t.AdmissibleField F →
    ClassicalPolarCore F t → ClassicalPolarCore F t → F
  | .symplectic, _, _, _ | .hyperbolic, _, _, _ | .hermitianEven, _, _, _ => 0
  | .parabolic, _, a, b => 2 * a ⟨0, by simp⟩ * b ⟨0, by simp⟩
  | .elliptic, _, a, b =>
      QuadraticMap.polar (anisoBinaryForm (canonicalAnisoCoeff F).1 (canonicalAnisoCoeff F).2)
        (a ⟨0, by simp⟩, a ⟨1, by simp⟩) (b ⟨0, by simp⟩, b ⟨1, by simp⟩)
  | .hermitianOdd, ht, a, b => polarInvolution ht (a ⟨0, by simp⟩) * b ⟨0, by simp⟩
section CoreAndAmbientPairing
variable {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)
include ht
private lemma corePolarEval_add_right (a b c : ClassicalPolarCore F t) :
    corePolarEval t ht a (b + c) = corePolarEval t ht a b + corePolarEval t ht a c := by
  cases t with
  | elliptic =>
    simp only [corePolarEval, Pi.add_apply, ← Prod.mk_add_mk]
    exact QuadraticMap.polar_add_right ..
  | parabolic | hermitianOdd => simp only [corePolarEval, Pi.add_apply]; ring
  | _ => simp [corePolarEval]
private lemma corePolarEval_smul_right (r : F) (a b : ClassicalPolarCore F t) :
    corePolarEval t ht a (r • b) = r * corePolarEval t ht a b := by
  cases t with
  | elliptic =>
    simp only [corePolarEval, QuadraticMap.polar, anisoBinaryForm_apply, Pi.smul_apply,
      smul_eq_mul, Prod.fst_add, Prod.snd_add]; ring
  | parabolic | hermitianOdd => simp only [corePolarEval, Pi.smul_apply, smul_eq_mul]; ring
  | _ => simp [corePolarEval]
private lemma corePolarEval_add_left (a b c : ClassicalPolarCore F t) :
    corePolarEval t ht (a + b) c = corePolarEval t ht a c + corePolarEval t ht b c := by
  cases t with
  | elliptic =>
    simp only [corePolarEval, Pi.add_apply, ← Prod.mk_add_mk]
    exact QuadraticMap.polar_add_left ..
  | parabolic => simp only [corePolarEval, Pi.add_apply]; ring
  | hermitianOdd => simp only [corePolarEval, Pi.add_apply, map_add, add_mul]
  | _ => simp [corePolarEval]
private lemma corePolarEval_smul_left (r : F) (a b : ClassicalPolarCore F t) :
    corePolarEval t ht (r • a) b = polarInvolution ht r * corePolarEval t ht a b := by
  cases t with
  | elliptic =>
    simp only [corePolarEval, QuadraticMap.polar, anisoBinaryForm_apply, Pi.smul_apply,
      smul_eq_mul, Prod.fst_add, Prod.snd_add, polarInvolution_of_isHermitian_eq_false ht rfl,
      RingHom.id_apply]; ring
  | parabolic =>
    simp only [corePolarEval, Pi.smul_apply, smul_eq_mul,
      polarInvolution_of_isHermitian_eq_false ht rfl, RingHom.id_apply]; ring
  | hermitianOdd => simp only [corePolarEval, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  | _ => simp [corePolarEval]
private lemma map_corePolarEval (a b : ClassicalPolarCore F t) :
    polarInvolution ht (corePolarEval t ht a b) = corePolarEval t ht b a := by
  cases t with
  | elliptic =>
    simp only [corePolarEval, polarInvolution_of_isHermitian_eq_false ht rfl,
      RingHom.id_apply, QuadraticMap.polar_comm]
  | parabolic =>
    simp only [corePolarEval, polarInvolution_of_isHermitian_eq_false ht rfl,
      RingHom.id_apply]; ring
  | hermitianOdd =>
    rw [corePolarEval, corePolarEval, map_mul, polarInvolution_involutive ht, mul_comm]
  | _ => simp [corePolarEval]
/-- Unified ambient sesquilinear/bilinear polar pairing on `ClassicalPolarAmbient F t d`. -/
noncomputable def polarEval (d : ℕ) (u v : ClassicalPolarAmbient F t d) : F :=
  if t = .symplectic then dotProduct u.1 v.2.1 - dotProduct u.2.1 v.1
  else dotProduct (polarInvolution ht ∘ u.1) v.2.1 +
    dotProduct (polarInvolution ht ∘ u.2.1) v.1 + corePolarEval t ht u.2.2 v.2.2
theorem polarEval_def (d : ℕ) (u v : ClassicalPolarAmbient F t d) :
    polarEval ht d u v =
      if t = .symplectic then dotProduct u.1 v.2.1 - dotProduct u.2.1 v.1
      else dotProduct (polarInvolution ht ∘ u.1) v.2.1 +
        dotProduct (polarInvolution ht ∘ u.2.1) v.1 + corePolarEval t ht u.2.2 v.2.2 := by rfl
theorem polarEval_add_right (d : ℕ) (u v w : ClassicalPolarAmbient F t d) :
    polarEval ht d u (v + w) = polarEval ht d u v + polarEval ht d u w := by
  unfold polarEval; split_ifs <;>
    simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, corePolarEval_add_right] <;> ring
theorem polarEval_smul_right (d : ℕ) (c : F) (u v : ClassicalPolarAmbient F t d) :
    polarEval ht d u (c • v) = c * polarEval ht d u v := by
  unfold polarEval; split_ifs <;>
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
      corePolarEval_smul_right] <;> ring
theorem polarEval_add_left (d : ℕ) (u v w : ClassicalPolarAmbient F t d) :
    polarEval ht d (u + v) w = polarEval ht d u w + polarEval ht d v w := by
  have hc : ∀ x y : Fin d → F, polarInvolution ht ∘ (x + y) =
      polarInvolution ht ∘ x + polarInvolution ht ∘ y := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
  unfold polarEval; split_ifs <;>
    simp only [Prod.fst_add, Prod.snd_add, hc, add_dotProduct, corePolarEval_add_left] <;> ring
theorem polarEval_smul_left (d : ℕ) (c : F) (u v : ClassicalPolarAmbient F t d) :
    polarEval ht d (c • u) v = polarInvolution ht c * polarEval ht d u v := by
  have hs : ∀ x : Fin d → F, polarInvolution ht ∘ (c • x) =
      polarInvolution ht c • (polarInvolution ht ∘ x) := fun _ ↦ funext fun _ ↦ map_mul _ _ _
  unfold polarEval; split_ifs with h
  · subst h; rw [polarInvolution_of_isHermitian_eq_false ht rfl, RingHom.id_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring
  · simp only [Prod.smul_fst, Prod.smul_snd, hs, smul_dotProduct, smul_eq_mul,
      corePolarEval_smul_left]; ring
@[simp] theorem polarEval_zero_left (d : ℕ) (v : ClassicalPolarAmbient F t d) :
    polarEval ht d 0 v = 0 := by simpa using polarEval_smul_left ht d 0 0 v
@[simp] theorem polarEval_zero_right (d : ℕ) (u : ClassicalPolarAmbient F t d) :
    polarEval ht d u 0 = 0 := by simpa using polarEval_smul_right ht d 0 u 0
theorem map_polarEval (d : ℕ) (u v : ClassicalPolarAmbient F t d) :
    polarInvolution ht (polarEval ht d u v) =
      if t = .symplectic then -polarEval ht d v u else polarEval ht d v u := by
  unfold polarEval; split_ifs with h
  · subst h; rw [polarInvolution_of_isHermitian_eq_false ht rfl, RingHom.id_apply,
      dotProduct_comm u.1 v.2.1, dotProduct_comm u.2.1 v.1]; ring
  · have hmap : ∀ x y : Fin d → F, polarInvolution ht (dotProduct (polarInvolution ht ∘ x) y) =
        dotProduct (polarInvolution ht ∘ y) x := fun x y ↦ by
      simp only [dotProduct, map_sum, map_mul, Function.comp_apply,
        polarInvolution_involutive ht _]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [map_add, hmap, map_corePolarEval]; ring
theorem polarEval_eq_zero_comm (d : ℕ) (u v : ClassicalPolarAmbient F t d) :
    polarEval ht d u v = 0 ↔ polarEval ht d v u = 0 := by
  rw [← map_eq_zero_iff (polarInvolution ht) (polarInvolution ht).injective, map_polarEval]
  split_ifs <;> simp
end CoreAndAmbientPairing
/-- Core quadratic form on `ClassicalPolarCore F t`. -/
noncomputable def coreQuadraticForm (F : Type u) [Field F] [Finite F] :
    (t : ClassicalPolarType) → QuadraticForm F (ClassicalPolarCore F t)
  | .symplectic | .hyperbolic | .hermitianEven | .hermitianOdd => 0
  | .parabolic => (QuadraticMap.sq (R := F)).comp (LinearMap.proj ⟨0, by simp⟩)
  | .elliptic =>
      (anisoBinaryForm (canonicalAnisoCoeff F).1 (canonicalAnisoCoeff F).2).comp
        ((LinearMap.proj ⟨0, by simp⟩).prod (LinearMap.proj ⟨1, by simp⟩))
private noncomputable def hypSplitQuad (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) :
    QuadraticForm F (ClassicalPolarAmbient F t d) where
  toFun v := dotProduct v.1 v.2.1
  toFun_smul _ _ := by simp [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  exists_companion' :=
    ⟨⟨⟨fun u ↦ ⟨⟨fun v ↦ dotProduct u.1 v.2.1 + dotProduct u.2.1 v.1,
        fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring⟩,
        fun _ _ ↦ by simp [dotProduct_smul, smul_eq_mul]; ring⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_dotProduct]; ring⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_dotProduct, smul_eq_mul]; ring⟩,
     fun u v ↦ by simp [add_dotProduct, dotProduct_add, dotProduct_comm v.1 u.2.1]; ring⟩
/-- Ambient quadratic form `(x, y, a) ↦ x ⬝ᵥ y + coreQuadraticForm F t a`. -/
noncomputable def polarQuadForm (F : Type u) [Field F] [Finite F]
    (t : ClassicalPolarType) (d : ℕ) : QuadraticForm F (ClassicalPolarAmbient F t d) :=
  hypSplitQuad F t d +
    (coreQuadraticForm F t).comp ((LinearMap.snd F _ _).comp (LinearMap.snd F _ _))
@[simp, grind =] theorem polarQuadForm_apply {F : Type u} [Field F] [Finite F]
    (t : ClassicalPolarType) (d : ℕ) (v : ClassicalPolarAmbient F t d) :
    polarQuadForm F t d v = dotProduct v.1 v.2.1 + coreQuadraticForm F t v.2.2 := by rfl
/-- Evaluation of `corePolarEval` on the hyperbolic polar type. -/
theorem corePolarEval_hyperbolic {F : Type u} [Field F] [Fintype F]
    (ht : ClassicalPolarType.hyperbolic.AdmissibleField F)
    (a b : ClassicalPolarCore F .hyperbolic) :
    corePolarEval .hyperbolic ht a b = 0 := by rfl
/-- Evaluation of `corePolarEval` on the parabolic polar type. -/
theorem corePolarEval_parabolic {F : Type u} [Field F] [Fintype F]
    (ht : ClassicalPolarType.parabolic.AdmissibleField F)
    (a b : ClassicalPolarCore F .parabolic) :
    corePolarEval .parabolic ht a b = 2 * a ⟨0, by simp⟩ * b ⟨0, by simp⟩ := by rfl
/-- Evaluation of `coreQuadraticForm` on the hyperbolic polar type. -/
theorem coreQuadraticForm_hyperbolic {F : Type u} [Field F] [Finite F]
    (a : ClassicalPolarCore F .hyperbolic) :
    coreQuadraticForm F .hyperbolic a = 0 := by rfl
/-- Evaluation of `coreQuadraticForm` on the parabolic polar type. -/
theorem coreQuadraticForm_parabolic {F : Type u} [Field F] [Finite F]
    (a : ClassicalPolarCore F .parabolic) :
    coreQuadraticForm F .parabolic a = a ⟨0, by simp⟩ ^ 2 := by
  rw [sq]; rfl
section SingularAndPerp
variable {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)
include ht
theorem polar_polarQuadForm_eq_polarEval (hq : t.isQuadratic = true) (d : ℕ)
    (u v : ClassicalPolarAmbient F t d) :
    QuadraticMap.polar (polarQuadForm F t d) u v = polarEval ht d u v := by
  have hid : ∀ x : Fin d → F, RingHom.id F ∘ x = x := fun _ ↦ rfl
  cases t with
  | symplectic | hermitianEven | hermitianOdd => simp at hq
  | parabolic | hyperbolic =>
    simp only [QuadraticMap.polar, polarQuadForm_apply, Prod.fst_add, Prod.snd_add,
      dotProduct_add, add_dotProduct, polarEval_def,
      polarInvolution_of_isHermitian_eq_false ht rfl, hid, corePolarEval,
      dotProduct_comm u.2.1 v.1, reduceCtorEq, ↓reduceIte, coreQuadraticForm,
      QuadraticMap.comp_apply, LinearMap.proj_apply, QuadraticMap.sq_apply,
      Pi.add_apply, zero_apply]; ring
  | elliptic =>
    simp only [QuadraticMap.polar, polarQuadForm_apply, Prod.fst_add, Prod.snd_add,
      dotProduct_add, add_dotProduct, polarEval_def,
      polarInvolution_of_isHermitian_eq_false ht rfl, hid, corePolarEval,
      dotProduct_comm u.2.1 v.1, reduceCtorEq, ↓reduceIte, coreQuadraticForm,
      QuadraticMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.proj_apply, Pi.add_apply, anisoBinaryForm_apply]; ring
/-- Singularity predicate on vectors of `ClassicalPolarAmbient F t d`. -/
def isSingularVec (d : ℕ) (v : ClassicalPolarAmbient F t d) : Prop :=
  if t.isQuadratic = true then polarQuadForm F t d v = 0
  else if t.isHermitian = true then polarEval ht d v v = 0 else True
theorem isSingularVec_def (d : ℕ) (v : ClassicalPolarAmbient F t d) :
    isSingularVec ht d v = if t.isQuadratic = true then polarQuadForm F t d v = 0
      else if t.isHermitian = true then polarEval ht d v v = 0 else True := by rfl
theorem isSingularVec_of_isQuadratic (hq : t.isQuadratic = true) (d : ℕ)
    (v : ClassicalPolarAmbient F t d) :
    isSingularVec ht d v ↔ polarQuadForm F t d v = 0 := by simp [isSingularVec_def, hq]
theorem isSingularVec_of_isHermitian (hh : t.isHermitian = true) (d : ℕ)
    (v : ClassicalPolarAmbient F t d) : isSingularVec ht d v ↔ polarEval ht d v v = 0 := by
  have hnq : t.isQuadratic ≠ true := by cases t <;> simp at hh ⊢
  simp [isSingularVec_def, hnq, hh]
@[simp] theorem isSingularVec_zero (d : ℕ) : isSingularVec ht d 0 := by
  unfold isSingularVec; split_ifs <;> simp
theorem isSingularVec_smul {d : ℕ} (c : F) {v : ClassicalPolarAmbient F t d}
    (hv : isSingularVec ht d v) : isSingularVec ht d (c • v) := by
  by_cases hq : t.isQuadratic = true
  · rw [isSingularVec_of_isQuadratic ht hq] at hv ⊢; rw [QuadraticMap.map_smul, hv, smul_zero]
  · by_cases hh : t.isHermitian = true
    · rw [isSingularVec_of_isHermitian ht hh] at hv ⊢
      rw [polarEval_smul_left, polarEval_smul_right, hv, mul_zero, mul_zero]
    · simp [isSingularVec_def, hq, hh]
theorem isSingularVec_imp_polarEval_self {d : ℕ} {v : ClassicalPolarAmbient F t d}
    (hv : isSingularVec ht d v) : polarEval ht d v v = 0 := by
  cases t with
  | symplectic => simp [polarEval, dotProduct_comm]
  | parabolic | hyperbolic | elliptic =>
    rw [← polar_polarQuadForm_eq_polarEval ht rfl d, QuadraticMap.polar_self,
      (isSingularVec_of_isQuadratic ht rfl d v).mp hv, smul_zero]
  | hermitianEven | hermitianOdd => exact (isSingularVec_of_isHermitian ht rfl d v).mp hv
theorem isSingularVec_add_of_polarEval_eq_zero {d : ℕ} {u v : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hv : isSingularVec ht d v) (huv : polarEval ht d u v = 0) :
    isSingularVec ht d (u + v) := by
  by_cases hq : t.isQuadratic = true
  · rw [isSingularVec_of_isQuadratic ht hq] at hu hv ⊢
    rw [QuadraticMap.map_add (polarQuadForm F t d), hu, hv,
      polar_polarQuadForm_eq_polarEval ht hq, huv, add_zero, add_zero]
  · by_cases hh : t.isHermitian = true
    · rw [isSingularVec_of_isHermitian ht hh] at hu hv ⊢
      rw [polarEval_add_left, polarEval_add_right, polarEval_add_right, hu, hv, huv,
        (polarEval_eq_zero_comm ht d u v).mp huv]; simp
    · simp [isSingularVec_def, hq, hh]
/-- Totally singular subspace predicate for all six polar space types. -/
def IsSingularSubspace (d : ℕ) (W : Submodule F (ClassicalPolarAmbient F t d)) : Prop :=
  ∀ v ∈ W, isSingularVec ht d v ∧ ∀ w ∈ W, polarEval ht d v w = 0
theorem isSingularSubspace_def (d : ℕ) (W : Submodule F (ClassicalPolarAmbient F t d)) :
    IsSingularSubspace ht d W =
      (∀ v ∈ W, isSingularVec ht d v ∧ ∀ w ∈ W, polarEval ht d v w = 0) := by rfl
@[simp, grind =] theorem isSingularSubspace_iff (d : ℕ)
    {W : Submodule F (ClassicalPolarAmbient F t d)} : IsSingularSubspace ht d W ↔
      ∀ v ∈ W, isSingularVec ht d v ∧ ∀ w ∈ W, polarEval ht d v w = 0 := by exact Iff.rfl
theorem isSingularSubspace_bot (d : ℕ) : IsSingularSubspace ht d ⊥ := fun v hv ↦ by
  rw [Submodule.mem_bot] at hv; subst hv
  exact ⟨isSingularVec_zero ht d, fun _ _ ↦ polarEval_zero_left ht d _⟩
/-- Polar perpendicular submodule `S^⊥`. -/
noncomputable def perpSubmodule (d : ℕ) (S : Submodule F (ClassicalPolarAmbient F t d)) :
    Submodule F (ClassicalPolarAmbient F t d) where
  carrier := {v | ∀ s ∈ S, polarEval ht d s v = 0}
  add_mem' {u v} hu hv s hs := by rw [polarEval_add_right, hu s hs, hv s hs, add_zero]
  zero_mem' s _ := polarEval_zero_right ht d s
  smul_mem' c {v} hv s hs := by rw [polarEval_smul_right, hv s hs, mul_zero]
theorem perpSubmodule_def (d : ℕ) (S : Submodule F (ClassicalPolarAmbient F t d)) :
    (perpSubmodule ht d S : Set (ClassicalPolarAmbient F t d)) =
      {v | ∀ s ∈ S, polarEval ht d s v = 0} := by rfl
@[simp, grind =] theorem mem_perpSubmodule_iff {d : ℕ}
    {S : Submodule F (ClassicalPolarAmbient F t d)} {v : ClassicalPolarAmbient F t d} :
    v ∈ perpSubmodule ht d S ↔ ∀ s ∈ S, polarEval ht d s v = 0 := by exact Iff.rfl
/-- Radical of `polarEval ht d` (1-dimensional for parabolic forms in char `2`, `⊥` otherwise). -/
noncomputable def polarRad (d : ℕ) : Submodule F (ClassicalPolarAmbient F t d) :=
  perpSubmodule ht d ⊤
theorem polarRad_def (d : ℕ) : polarRad ht d = perpSubmodule ht d ⊤ := by rfl
@[simp, grind =] theorem mem_polarRad_iff {d : ℕ} {v : ClassicalPolarAmbient F t d} :
    v ∈ polarRad ht d ↔ ∀ s, polarEval ht d s v = 0 := by simp [polarRad_def]
private lemma core_eq_zero_of_isSingularVec {d : ℕ} {v : ClassicalPolarAmbient F t d}
    (hv1 : v.1 = 0) (hv21 : v.2.1 = 0) (hv_sing : isSingularVec ht d v) : v.2.2 = 0 := by
  cases t with
  | symplectic | hyperbolic | hermitianEven => ext i; exact Fin.elim0 i
  | parabolic =>
    have hq := (isSingularVec_of_isQuadratic ht rfl d v).mp hv_sing
    simp only [polarQuadForm_apply, hv1, hv21, dotProduct_zero, zero_add, coreQuadraticForm,
      QuadraticMap.comp_apply, LinearMap.proj_apply, QuadraticMap.sq_apply,
      mul_self_eq_zero] at hq; ext i; fin_cases i; exact hq
  | elliptic =>
    have hq := (isSingularVec_of_isQuadratic ht rfl d v).mp hv_sing
    simp only [polarQuadForm_apply, hv1, hv21, dotProduct_zero, zero_add, coreQuadraticForm] at hq
    have han := anisotropic_anisoBinaryForm_canonicalAnisoCoeff F _ hq
    ext i; fin_cases i; exacts [congrArg Prod.fst han, congrArg Prod.snd han]
  | hermitianOdd =>
    have hh := (isSingularVec_of_isHermitian ht rfl d v).mp hv_sing
    have h0 : polarInvolution ht ∘ (0 : Fin d → F) = 0 := funext fun _ ↦ map_zero _
    simp only [polarEval, reduceCtorEq, ↓reduceIte, hv1, hv21, h0, dotProduct_zero, zero_add,
      corePolarEval] at hh
    ext i; fin_cases i; rcases mul_eq_zero.mp hh with h1 | h2
    · exact (map_eq_zero_iff (polarInvolution ht) (polarInvolution ht).injective).mp h1
    · exact h2
/-- Every singular vector in `polarRad ht d` vanishes (including char `2` parabolic). -/
theorem eq_zero_of_mem_polarRad_of_isSingularVec {d : ℕ} {v : ClassicalPolarAmbient F t d}
    (hv_rad : v ∈ polarRad ht d) (hv_sing : isSingularVec ht d v) : v = 0 := by
  rw [mem_polarRad_iff] at hv_rad
  have ht0 : polarInvolution ht ∘ (0 : Fin d → F) = 0 := funext fun _ ↦ map_zero _
  have ht1 : ∀ i : Fin d,
      polarInvolution ht ∘ (Pi.single i (1 : F) : Fin d → F) = Pi.single i 1 :=
    fun i ↦ funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
  have hc0 : corePolarEval t ht 0 v.2.2 = 0 := by simpa using corePolarEval_smul_left ht 0 0 v.2.2
  have hv1 : v.1 = 0 := funext fun i ↦ by
    have h := hv_rad (0, Pi.single i 1, 0); unfold polarEval at h; split_ifs at h <;>
      simpa [dotProduct_single, ht0, ht1, hc0, single_dotProduct] using h
  have hv21 : v.2.1 = 0 := funext fun i ↦ by
    have h := hv_rad (Pi.single i 1, 0, 0); unfold polarEval at h; split_ifs at h <;>
      simpa [dotProduct_single, ht0, ht1, hc0, single_dotProduct] using h
  exact Prod.ext hv1 (Prod.ext hv21 (core_eq_zero_of_isSingularVec ht hv1 hv21 hv_sing))
end SingularAndPerp
@[simp] theorem isSingularVec_symplectic {F : Type u} [Field F] [Fintype F]
    (ht : ClassicalPolarType.symplectic.AdmissibleField F) (d : ℕ)
    (v : ClassicalPolarAmbient F .symplectic d) : isSingularVec ht d v := by
  simp [isSingularVec_def]
theorem IsSingularSubspace.mono {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType}
    {ht : t.AdmissibleField F} {d : ℕ} {U W : Submodule F (ClassicalPolarAmbient F t d)}
    (hW : IsSingularSubspace ht d W) (hUW : U ≤ W) : IsSingularSubspace ht d U :=
  fun v hv ↦ ⟨(hW v (hUW hv)).1, fun w hw ↦ (hW v (hUW hv)).2 w (hUW hw)⟩
theorem disjoint_polarRad_of_isSingularSubspace {F : Type u} [Field F] [Fintype F]
    {t : ClassicalPolarType} {ht : t.AdmissibleField F} {d : ℕ}
    {S : Submodule F (ClassicalPolarAmbient F t d)} (hS : IsSingularSubspace ht d S) :
    Disjoint S (polarRad ht d) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  exact fun _ ⟨hvS, hvR⟩ ↦ eq_zero_of_mem_polarRad_of_isSingularVec ht hvR (hS _ hvS).1
/-! ### 4. Polarity rank-nullity, hyperbolic-plane swaps, and GL_d extensions -/
section RankNullityAndIsometries
variable {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)
include ht
/-- Polarity rank-nullity for any subspace `S` disjoint from `polarRad ht d`. -/
theorem finrank_perp_add_finrank_of_disjoint_polarRad {d : ℕ}
    {S : Submodule F (ClassicalPolarAmbient F t d)} (hdisj : Disjoint S (polarRad ht d)) :
    Module.finrank F (perpSubmodule ht d S) + Module.finrank F S =
      Module.finrank F (ClassicalPolarAmbient F t d) := by
  classical
  set V := ClassicalPolarAmbient F t d; set k := Module.finrank F S
  let b : Module.Basis (Fin k) F S :=
    (Module.finBasis F S).reindex (Fintype.equivFinOfCardEq (by simp [k]))
  let T : V →ₗ[F] (Fin k → F) :=
    ⟨⟨fun v i ↦ polarEval ht d (b i).val v,
      fun v w ↦ funext fun i ↦ polarEval_add_right ht d _ v w⟩,
      fun c v ↦ funext fun i ↦ polarEval_smul_right ht d c _ v⟩
  have hsumL : ∀ (fs : Finset (Fin k)) (g : Fin k → V) (v : V),
      polarEval ht d (∑ i ∈ fs, g i) v = ∑ i ∈ fs, polarEval ht d (g i) v := fun fs g v ↦
    Finset.induction_on fs (by simp) fun a fs ha ih ↦ by
      rw [Finset.sum_insert ha, polarEval_add_left, ih, Finset.sum_insert ha]
  have hker : LinearMap.ker T = perpSubmodule ht d S := by
    ext v; rw [LinearMap.mem_ker, mem_perpSubmodule_iff]
    refine ⟨fun hv s hs ↦ ?_, fun hv ↦ funext fun i ↦ hv (b i).val (b i).property⟩
    have hs_rep : (s : V) = ∑ i : Fin k, b.repr ⟨s, hs⟩ i • (b i).val := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨s, hs⟩).symm
    rw [hs_rep, hsumL]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [polarEval_smul_left, show polarEval ht d (b i).val v = 0 from congrFun hv i, mul_zero]
  have hsurj : LinearMap.range T = ⊤ := by
    by_contra hne
    have hdual : (LinearMap.range T).dualAnnihilator ≠ ⊥ := fun hbot ↦ hne <|
      Submodule.eq_top_of_finrank_eq <| by
        have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
        rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hdim
        rw [hdim, Module.finrank_fin_fun]
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual
    let c : Fin k → F := fun i ↦ φ (Pi.single i 1)
    have hpi : ∀ x : Fin k → F, x = ∑ i : Fin k, x i • Pi.single i 1 := fun x ↦
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    have hc_ne : c ≠ 0 := fun hc0 ↦ hφ_ne <| LinearMap.ext fun x ↦ by
      rw [hpi x, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_eq_mul]; change x i * c i = 0; rw [hc0, Pi.zero_apply, mul_zero]
    let s₀ : V := ∑ i : Fin k, polarInvolution ht (c i) • (b i).val
    have hs₀_R : s₀ ∈ polarRad ht d := (mem_polarRad_iff ht).mpr fun v ↦ by
      have hv_ann : φ (T v) = 0 := (Submodule.mem_dualAnnihilator _).mp hφ_mem (T v) ⟨v, rfl⟩
      rw [polarEval_eq_zero_comm]; dsimp only [s₀]; rw [hsumL]
      have hcongr : ∑ i : Fin k, polarEval ht d (polarInvolution ht (c i) • (b i).val) v =
          ∑ i : Fin k, T v i • c i := Finset.sum_congr rfl fun i _ ↦ by
        rw [polarEval_smul_left, polarInvolution_involutive ht, mul_comm, smul_eq_mul]; rfl
      have hsum_pi : φ (∑ i : Fin k, T v i • Pi.single i 1) = ∑ i : Fin k, T v i • c i := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
      rw [hcongr, ← hsum_pi, ← hpi (T v)]; exact hv_ann
    have hs₀_zero : s₀ = 0 := hdisj.le_bot
      ⟨Submodule.sum_mem S fun i _ ↦ Submodule.smul_mem S _ (b i).property, hs₀_R⟩
    exact hc_ne <| funext fun i ↦
      (map_eq_zero_iff (polarInvolution ht) (polarInvolution ht).injective).mp
        (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ polarInvolution ht (c j))
          (Subtype.ext (by simpa [s₀] using hs₀_zero)) i)
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hsurj, finrank_top, Module.finrank_fin_fun, hker] at hrn; linarith
/-- **Polarity rank-nullity theorem**: for every singular subspace `S`,
`finrank F (perpSubmodule ht d S) + finrank F S = finrank F (ClassicalPolarAmbient F t d)`. -/
theorem finrank_perp_add_finrank_of_isSingular {d : ℕ}
    {S : Submodule F (ClassicalPolarAmbient F t d)} (hS : IsSingularSubspace ht d S) :
    Module.finrank F (perpSubmodule ht d S) + Module.finrank F S =
      Module.finrank F (ClassicalPolarAmbient F t d) :=
  finrank_perp_add_finrank_of_disjoint_polarRad ht (disjoint_polarRad_of_isSingularSubspace hS)
/-- Linear automorphism preserving `isSingularVec` and `polarEval`. -/
def IsPolarIsometry (d : ℕ)
    (Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d) : Prop :=
  (∀ v, isSingularVec ht d (Φ v) ↔ isSingularVec ht d v) ∧
    ∀ u v, polarEval ht d (Φ u) (Φ v) = polarEval ht d u v
theorem isPolarIsometry_def (d : ℕ)
    (Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d) :
    IsPolarIsometry ht d Φ = ((∀ v, isSingularVec ht d (Φ v) ↔ isSingularVec ht d v) ∧
      ∀ u v, polarEval ht d (Φ u) (Φ v) = polarEval ht d u v) := by rfl
@[simp, grind =] theorem isPolarIsometry_iff {d : ℕ}
    {Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d} :
    IsPolarIsometry ht d Φ ↔ (∀ v, isSingularVec ht d (Φ v) ↔ isSingularVec ht d v) ∧
      ∀ u v, polarEval ht d (Φ u) (Φ v) = polarEval ht d u v := by exact Iff.rfl
private lemma isPolarIsometry_of_preserves (d : ℕ)
    (Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d)
    (heval : ∀ u v, polarEval ht d (Φ u) (Φ v) = polarEval ht d u v)
    (hquad : t.isQuadratic = true → ∀ v, polarQuadForm F t d (Φ v) = polarQuadForm F t d v) :
    IsPolarIsometry ht d Φ := by
  refine ⟨fun v ↦ ?_, heval⟩; by_cases hq : t.isQuadratic = true
  · simp [isSingularVec_of_isQuadratic ht hq, hquad hq v]
  · by_cases hh : t.isHermitian = true
    · rw [isSingularVec_of_isHermitian ht hh, isSingularVec_of_isHermitian ht hh, heval]
    · simp [isSingularVec_def, hq, hh]
theorem isPolarIsometry_refl (d : ℕ) :
    IsPolarIsometry ht d (LinearEquiv.refl F (ClassicalPolarAmbient F t d)) :=
  ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
private lemma hyperbolic_pair_scalars_eq_zero {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1)
    {a b : F} (h1 : polarEval ht d u (a • u + b • w) = 0)
    (h2 : polarEval ht d (a • u + b • w) w = 0) : a = 0 ∧ b = 0 := by
  rw [polarEval_add_right, polarEval_smul_right, polarEval_smul_right,
    isSingularVec_imp_polarEval_self ht hu, huw, mul_zero, mul_one, zero_add] at h1
  rw [polarEval_add_left, polarEval_smul_left, polarEval_smul_left, huw,
    isSingularVec_imp_polarEval_self ht hw, mul_one, mul_zero, add_zero] at h2
  exact ⟨(map_eq_zero_iff (polarInvolution ht) (polarInvolution ht).injective).mp h2, h1⟩
theorem linearIndependent_hyperbolicPair {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1) :
    LinearIndependent F ![u, w] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • u + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
  obtain ⟨hc0, hc1⟩ := hyperbolic_pair_scalars_eq_zero ht hu hw huw
    (by rw [hsum, polarEval_zero_right]) (by rw [hsum, polarEval_zero_left])
  intro i; fin_cases i <;> assumption
/-- Any hyperbolic pair `(u, w)` satisfies `IsCompl (span {u, w}) (span {u, w})^⊥`. -/
theorem isCompl_span_pair_perpSubmodule {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1) :
    IsCompl (Submodule.span F {u, w}) (perpSubmodule ht d (Submodule.span F {u, w})) := by
  set P := Submodule.span F {u, w}; set Pperp := perpSubmodule ht d P
  have hdisj : Disjoint P Pperp := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro v ⟨hvP, hvPerp⟩
    change v ∈ Submodule.span F {u, w} at hvP
    rw [Set.insert_eq, Submodule.span_union, Submodule.mem_sup] at hvP
    obtain ⟨_, hx, _, hy, rfl⟩ := hvP
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change a • u + b • w ∈ perpSubmodule ht d P at hvPerp; rw [mem_perpSubmodule_iff] at hvPerp
    obtain ⟨ha, hb⟩ := hyperbolic_pair_scalars_eq_zero ht hu hw huw
      (hvPerp u (Submodule.subset_span (Set.mem_insert u {w})))
      ((polarEval_eq_zero_comm ht d w _).mp
        (hvPerp w (Submodule.subset_span (Set.mem_insert_of_mem u rfl))))
    simp [ha, hb]
  have hrank := finrank_perp_add_finrank_of_disjoint_polarRad ht
    (hdisj.mono_right fun v hv s _ ↦ (mem_polarRad_iff ht).mp hv s)
  refine ⟨hdisj, codisjoint_iff.mpr <| Submodule.eq_top_of_finrank_eq ?_⟩
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq P Pperp
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hgr; linarith
private noncomputable def hypAlpha {d : ℕ} (w : ClassicalPolarAmbient F t d) :
    ClassicalPolarAmbient F t d →ₗ[F] F where
  toFun v := polarInvolution ht (polarEval ht d v w)
  map_add' x y := by rw [polarEval_add_left, map_add]
  map_smul' c x := by rw [polarEval_smul_left, map_mul, polarInvolution_involutive ht c]; rfl
private noncomputable def hypBeta {d : ℕ} (u : ClassicalPolarAmbient F t d) :
    ClassicalPolarAmbient F t d →ₗ[F] F where
  toFun v := polarEval ht d u v; map_add' := polarEval_add_right ht d u
  map_smul' c x := by rw [polarEval_smul_right, smul_eq_mul, RingHom.id_apply]
/-- **Hyperbolic-plane swap isometry**: swaps `a • u + b • w ↦ b • u ∓ a • w` on `span {u, w}`
and fixes `span {u, w}^⊥` pointwise across all six families and all characteristics. -/
noncomputable def swapHyperbolicIsometry {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1) :
    ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d :=
  let α := hypAlpha ht w; let β := hypBeta ht u
  let mkFwd : ClassicalPolarAmbient F t d →ₗ[F] ClassicalPolarAmbient F t d :=
    if t = .symplectic then LinearMap.id + (β - α).smulRight u - (α + β).smulRight w
    else LinearMap.id + (β - α).smulRight u + (α - β).smulRight w
  let mkInv : ClassicalPolarAmbient F t d →ₗ[F] ClassicalPolarAmbient F t d :=
    if t = .symplectic then LinearMap.id - (α + β).smulRight u + (α - β).smulRight w
    else LinearMap.id + (β - α).smulRight u + (α - β).smulRight w
  have hαu : α u = 1 := by simp [α, hypAlpha, huw]
  have hαw : α w = 0 := by simp [α, hypAlpha, isSingularVec_imp_polarEval_self ht hw]
  have hβu : β u = 0 := by simp [β, hypBeta, isSingularVec_imp_polarEval_self ht hu]
  have hβw : β w = 1 := by simp [β, hypBeta, huw]
  LinearEquiv.ofLinearMap mkFwd mkInv
    (LinearMap.ext fun _ ↦ by
      dsimp only [mkFwd, mkInv]; split_ifs <;>
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.smulRight_apply, map_add, map_sub, map_smul,
          hαu, hαw, hβu, hβw, add_zero, sub_zero] <;> module)
    (LinearMap.ext fun _ ↦ by
      dsimp only [mkFwd, mkInv]; split_ifs <;>
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.smulRight_apply, map_add, map_sub, map_smul,
          hαu, hαw, hβu, hβw, add_zero, sub_zero] <;> module)
theorem swapHyperbolicIsometry_apply_left {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1) :
    swapHyperbolicIsometry ht hu hw huw u = if t = .symplectic then -w else w := by
  change (if t = .symplectic then LinearMap.id + _ - _ else LinearMap.id + _ + _) u = _
  split_ifs <;> simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, hypAlpha, hypBeta, LinearMap.coe_mk, AddHom.coe_mk, huw, map_one,
    isSingularVec_imp_polarEval_self ht hu] <;> module
theorem swapHyperbolicIsometry_apply_right {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1) :
    swapHyperbolicIsometry ht hu hw huw w = u := by
  change (if t = .symplectic then LinearMap.id + _ - _ else LinearMap.id + _ + _) w = u
  split_ifs <;> simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, hypAlpha, hypBeta, LinearMap.coe_mk, AddHom.coe_mk, huw,
    isSingularVec_imp_polarEval_self ht hw, map_zero] <;> module
theorem swapHyperbolicIsometry_apply_of_mem_perp {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1)
    {z : ClassicalPolarAmbient F t d} (hz : z ∈ perpSubmodule ht d (Submodule.span F {u, w})) :
    swapHyperbolicIsometry ht hu hw huw z = z := by
  have hzu : polarEval ht d u z = 0 :=
    (mem_perpSubmodule_iff ht).mp hz u (Submodule.subset_span (Set.mem_insert u {w}))
  have hzw : polarEval ht d z w = 0 := (polarEval_eq_zero_comm ht d w z).mp
    ((mem_perpSubmodule_iff ht).mp hz w (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))
  change (if t = .symplectic then LinearMap.id + _ - _ else LinearMap.id + _ + _) z = z
  split_ifs <;> simp [LinearMap.smulRight_apply, hypAlpha, hypBeta, hzu, hzw]
theorem isPolarIsometry_swapHyperbolicIsometry {d : ℕ} {u w : ClassicalPolarAmbient F t d}
    (hu : isSingularVec ht d u) (hw : isSingularVec ht d w) (huw : polarEval ht d u w = 1) :
    IsPolarIsometry ht d (swapHyperbolicIsometry ht hu hw huw) := by
  have huu := isSingularVec_imp_polarEval_self ht hu
  have hww := isSingularVec_imp_polarEval_self ht hw
  have hsym : ∀ a b, polarEval ht d a b =
      if t = .symplectic then -(polarInvolution ht (polarEval ht d b a))
      else polarInvolution ht (polarEval ht d b a) := fun a b ↦ by
    have hm := congrArg (polarInvolution ht) (map_polarEval ht d a b)
    rw [polarInvolution_involutive ht] at hm; by_cases hs : t = .symplectic
    · simp only [hs, ↓reduceIte, map_neg] at hm ⊢; linear_combination hm
    · simp only [hs, ↓reduceIte] at hm ⊢; exact hm
  have hwu : polarEval ht d w u = if t = .symplectic then -1 else 1 := by
    rw [hsym w u, huw, map_one]
  have hvw : ∀ v, polarEval ht d v w = polarInvolution ht (hypAlpha ht w v) := fun v ↦
    (polarInvolution_involutive ht (polarEval ht d v w)).symm
  have hvu : ∀ v, polarEval ht d v u =
      if t = .symplectic then -(polarInvolution ht (hypBeta ht u v))
      else polarInvolution ht (hypBeta ht u v) := fun v ↦ hsym v u
  have hwv : ∀ v, polarEval ht d w v =
      if t = .symplectic then -(hypAlpha ht w v) else hypAlpha ht w v := fun v ↦ hsym w v
  have happ : ∀ v, swapHyperbolicIsometry ht hu hw huw v =
      if t = .symplectic then v + (hypBeta ht u v - hypAlpha ht w v) • u -
        (hypAlpha ht w v + hypBeta ht u v) • w
      else v + (hypBeta ht u v - hypAlpha ht w v) • u +
        (hypAlpha ht w v - hypBeta ht u v) • w := fun v ↦ by
    change (if t = .symplectic then LinearMap.id + _ - _ else LinearMap.id + _ + _) v = _
    split_ifs <;> rfl
  refine isPolarIsometry_of_preserves ht d _ (fun v₁ v₂ ↦ ?_) (fun hq v ↦ ?_)
  · rw [happ v₁, happ v₂]; split_ifs with hs
    · have hσ := polarInvolution_of_isHermitian_eq_false ht (by simp [hs])
      have hwu' : polarEval ht d w u = -1 := by simpa [hs] using hwu
      have hvu' : polarEval ht d v₁ u = -(hypBeta ht u v₁) := by
        rw [hvu v₁, ite_eq_left_iff.mpr fun h ↦ absurd hs h, hσ, RingHom.id_apply]
      have hwv' : polarEval ht d w v₂ = -(hypAlpha ht w v₂) := by
        rw [hwv v₂, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      have hvw' : polarEval ht d v₁ w = hypAlpha ht w v₁ := by rw [hvw v₁, hσ, RingHom.id_apply]
      simp only [sub_eq_add_neg, ← neg_smul, polarEval_add_left, polarEval_add_right,
        polarEval_smul_left, polarEval_smul_right, huu, hww, huw, hwu',
        show ∀ z, polarEval ht d u z = hypBeta ht u z from fun _ ↦ rfl, hvu', hwv', hvw',
        hσ, RingHom.id_apply]; ring
    · have hwu' : polarEval ht d w u = 1 := by
        rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hs] at hwu
      have hvu' : polarEval ht d v₁ u = polarInvolution ht (hypBeta ht u v₁) := by
        have h := hvu v₁; rwa [ite_eq_right_iff.mpr fun hc ↦ absurd hc hs] at h
      have hwv' : polarEval ht d w v₂ = hypAlpha ht w v₂ := by
        have h := hwv v₂; rwa [ite_eq_right_iff.mpr fun hc ↦ absurd hc hs] at h
      simp only [polarEval_add_left, polarEval_add_right, polarEval_smul_left,
        polarEval_smul_right, huu, hww, huw, hwu',
        show ∀ z, polarEval ht d u z = hypBeta ht u z from fun _ ↦ rfl, hvu', hwv',
        hvw v₁, map_sub]; ring
  · have hns : t ≠ .symplectic := by rintro rfl; simp at hq
    have hσ := polarInvolution_of_isHermitian_eq_false ht (by cases t <;> simp at hq ⊢)
    have hvu' : polarEval ht d v u = hypBeta ht u v := by
      have h := hvu v
      rwa [ite_eq_right_iff.mpr fun hc ↦ absurd hc hns, hσ, RingHom.id_apply] at h
    have hvw' : polarEval ht d v w = hypAlpha ht w v := by
      have h := hvw v; rwa [hσ, RingHom.id_apply] at h
    rw [happ v, ite_eq_right_iff.mpr fun hc ↦ absurd hc hns,
      QuadraticMap.map_add (polarQuadForm F t d), QuadraticMap.map_add (polarQuadForm F t d),
      QuadraticMap.map_smul, QuadraticMap.map_smul,
      (isSingularVec_of_isQuadratic ht hq d u).mp hu,
      (isSingularVec_of_isQuadratic ht hq d w).mp hw, smul_zero, smul_zero, add_zero, add_zero,
      polar_polarQuadForm_eq_polarEval ht hq, polar_polarQuadForm_eq_polarEval ht hq,
      polarEval_smul_right, polarEval_smul_right, polarEval_add_left, polarEval_smul_left,
      hσ, RingHom.id_apply, huw, hvu', hvw']; ring
end RankNullityAndIsometries
theorem IsPolarIsometry.symm {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType}
    {ht : t.AdmissibleField F} {d : ℕ}
    {Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d}
    (hΦ : IsPolarIsometry ht d Φ) : IsPolarIsometry ht d Φ.symm :=
  ⟨fun v ↦ by simpa using (hΦ.1 (Φ.symm v)).symm,
   fun u v ↦ by simpa using (hΦ.2 (Φ.symm u) (Φ.symm v)).symm⟩
theorem IsPolarIsometry.trans {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType}
    {ht : t.AdmissibleField F} {d : ℕ}
    {Φ Ψ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d}
    (hΦ : IsPolarIsometry ht d Φ) (hΨ : IsPolarIsometry ht d Ψ) :
    IsPolarIsometry ht d (Φ.trans Ψ) :=
  ⟨fun v ↦ (hΨ.1 (Φ v)).trans (hΦ.1 v), fun u v ↦ (hΨ.2 (Φ u) (Φ v)).trans (hΦ.2 u v)⟩
theorem IsPolarIsometry.map_isSingularSubspace_iff {F : Type u} [Field F] [Fintype F]
    {t : ClassicalPolarType} {ht : t.AdmissibleField F} {d : ℕ}
    {Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d}
    (hΦ : IsPolarIsometry ht d Φ) {W : Submodule F (ClassicalPolarAmbient F t d)} :
    IsSingularSubspace ht d (W.map Φ.toLinearMap) ↔ IsSingularSubspace ht d W :=
  ⟨fun hW v hv ↦ ⟨(hΦ.1 v).mp (hW (Φ v) (Submodule.mem_map_of_mem hv)).1, fun w hw ↦ by
      simpa [hΦ.2] using (hW (Φ v) (Submodule.mem_map_of_mem hv)).2 (Φ w)
        (Submodule.mem_map_of_mem hw)⟩,
   fun hW _ ⟨v, hv, hve⟩ ↦ hve ▸ ⟨(hΦ.1 v).mpr (hW v hv).1, fun _ ⟨w, hw, hwe⟩ ↦ by
      subst hwe; change polarEval ht d (Φ v) (Φ w) = 0; rw [hΦ.2]; exact (hW v hv).2 w hw⟩⟩
/-- Coordinate permutation isometry on `ClassicalPolarAmbient F t d`. -/
def coordPermIsometry {F : Type u} [Field F] {t : ClassicalPolarType} (d : ℕ)
    (σ : Equiv.Perm (Fin d)) :
    ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d where
  toFun v := (v.1 ∘ σ.symm, v.2.1 ∘ σ.symm, v.2.2); invFun v := (v.1 ∘ σ, v.2.1 ∘ σ, v.2.2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := Prod.ext (funext fun _ ↦ by simp) (Prod.ext (funext fun _ ↦ by simp) rfl)
  right_inv _ := Prod.ext (funext fun _ ↦ by simp) (Prod.ext (funext fun _ ↦ by simp) rfl)
@[simp, grind =] theorem coordPermIsometry_apply {F : Type u} [Field F] {t : ClassicalPolarType}
    (d : ℕ) (σ : Equiv.Perm (Fin d)) (v : ClassicalPolarAmbient F t d) :
    coordPermIsometry d σ v = (v.1 ∘ σ.symm, v.2.1 ∘ σ.symm, v.2.2) := by rfl
private lemma toMatrix_symm_mul_piBasis {F : Type u} [Field F] (d : ℕ)
    (A : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    LinearMap.toMatrix (Pi.basisFun F (Fin d)) (Pi.basisFun F (Fin d)) A.symm.toLinearMap *
      LinearMap.toMatrix (Pi.basisFun F (Fin d)) (Pi.basisFun F (Fin d)) A.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix_mul, show A.symm.toLinearMap * A.toLinearMap = LinearMap.id from
    LinearMap.ext fun x ↦ A.symm_apply_apply x, LinearMap.toMatrix_id]
section CoordPermAndGL
variable {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)
include ht
theorem isPolarIsometry_coordPermIsometry (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    IsPolarIsometry ht d (coordPermIsometry d σ) := by
  have hdot : ∀ a b : Fin d → F, dotProduct (a ∘ σ.symm) (b ∘ σ.symm) = dotProduct a b :=
    fun a b ↦ Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
  refine isPolarIsometry_of_preserves ht d _ (fun u v ↦ ?_) (fun _ v ↦ ?_)
  · unfold polarEval; split_ifs <;> simp [coordPermIsometry_apply, Function.comp_assoc, hdot]
  · simp [coordPermIsometry_apply, hdot]
/-- Extension of any `A : (Fin d → F) ≃ₗ[F] (Fin d → F)` on `stdGenerator` to an ambient
polar isometry `(x, y, a) ↦ (A x, A* y, a)` where `A*` has matrix `(A⁻¹.map σ)ᵀ`. -/
noncomputable def glExtensionIsometry (d : ℕ) (A : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d :=
  let b := Pi.basisFun F (Fin d); let σ := polarInvolution ht
  let M := LinearMap.toMatrix b b A.toLinearMap
  let Minv := LinearMap.toMatrix b b A.symm.toLinearMap
  let N : Matrix (Fin d) (Fin d) F := (Minv.map σ)ᵀ
  let Ninv : Matrix (Fin d) (Fin d) F := (M.map σ)ᵀ
  have hMM : M * Minv = 1 := by
    rw [← LinearMap.toMatrix_mul, show A.toLinearMap * A.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ A.apply_symm_apply x, LinearMap.toMatrix_id]
  have hmap1 : ∀ K : Matrix (Fin d) (Fin d) F, K = 1 → K.map σ = 1 := fun K hK ↦ by
    subst hK; ext i j; simp [Matrix.one_apply]
  have hNN : N * Ninv = 1 := by
    change (Minv.map σ)ᵀ * (M.map σ)ᵀ = 1
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hmap1 _ hMM, Matrix.transpose_one]
  have hNinvN : Ninv * N = 1 := by
    change (M.map σ)ᵀ * (Minv.map σ)ᵀ = 1
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, hmap1 _ (toMatrix_symm_mul_piBasis d A),
      Matrix.transpose_one]
  A.prodCongr ((LinearEquiv.ofLinearMap N.mulVecLin Ninv.mulVecLin
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, hNN])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, hNinvN])).prodCongr
    (LinearEquiv.refl F (ClassicalPolarCore F t)))
@[simp] theorem glExtensionIsometry_fst_zero (d : ℕ) (A : (Fin d → F) ≃ₗ[F] (Fin d → F))
    (x : Fin d → F) :
    glExtensionIsometry ht d A (x, 0, 0) = (A x, 0, 0) := by simp [glExtensionIsometry]
theorem isPolarIsometry_glExtensionIsometry (d : ℕ) (A : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    IsPolarIsometry ht d (glExtensionIsometry ht d A) := by
  let b := Pi.basisFun F (Fin d); let σ := polarInvolution ht
  let M := LinearMap.toMatrix b b A.toLinearMap
  let Minv := LinearMap.toMatrix b b A.symm.toLinearMap
  have hA : ∀ x : Fin d → F, A x = M.mulVec x := fun x ↦ by simp [M, b]
  have hMinvM : Minv * M = 1 := toMatrix_symm_mul_piBasis d A
  have hσ_mulVec : ∀ (K : Matrix (Fin d) (Fin d) F) (x : Fin d → F),
      σ ∘ K.mulVec x = (K.map σ).mulVec (σ ∘ x) := fun K x ↦
    funext fun i ↦ by simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hdot_adj : ∀ (K : Matrix (Fin d) (Fin d) F) (u v : Fin d → F),
      dotProduct (K.mulVec u) v = dotProduct u (Kᵀ.mulVec v) := fun K u v ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmap1 : (1 : Matrix (Fin d) (Fin d) F).map σ = 1 := by ext i j; simp [Matrix.one_apply]
  have hpair1 : ∀ x y : Fin d → F,
      dotProduct (σ ∘ A x) ((Minv.map σ)ᵀ.mulVec y) = dotProduct (σ ∘ x) y := fun x y ↦ by
    rw [hA x, hσ_mulVec M x, hdot_adj, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      ← Matrix.map_mul, hMinvM, hmap1, Matrix.transpose_one, Matrix.one_mulVec]
  have hpair2 : ∀ y x : Fin d → F,
      dotProduct (σ ∘ (Minv.map σ)ᵀ.mulVec y) (A x) = dotProduct (σ ∘ y) x := fun y x ↦ by
    have hmap2 : (((Minv.map σ)ᵀ).map σ)ᵀ = Minv := by
      ext i j; simp [σ, polarInvolution_involutive ht _]
    rw [hA x, hσ_mulVec _ y, hdot_adj, Matrix.mulVec_mulVec, hmap2, hMinvM, Matrix.one_mulVec]
  have hgl : ∀ u : ClassicalPolarAmbient F t d,
      glExtensionIsometry ht d A u = (A u.1, (Minv.map σ)ᵀ.mulVec u.2.1, u.2.2) := fun _ ↦ rfl
  refine isPolarIsometry_of_preserves ht d _ (fun u v ↦ ?_) (fun hq v ↦ ?_)
  · rw [hgl u, hgl v]; unfold polarEval; split_ifs with hs
    · have hσid : σ = RingHom.id F := polarInvolution_of_isHermitian_eq_false ht (by simp [hs])
      dsimp only; rw [show dotProduct (A u.1) ((Minv.map σ)ᵀ.mulVec v.2.1) = dotProduct u.1 v.2.1
        by simpa [hσid] using hpair1 u.1 v.2.1,
        show dotProduct ((Minv.map σ)ᵀ.mulVec u.2.1) (A v.1) = dotProduct u.2.1 v.1
        by simpa [hσid] using hpair2 u.2.1 v.1]
    · dsimp only; rw [hpair1, hpair2]
  · have hσid : σ = RingHom.id F :=
      polarInvolution_of_isHermitian_eq_false ht (by cases t <;> simp_all)
    rw [hgl v, polarQuadForm_apply, polarQuadForm_apply]; dsimp only
    rw [show dotProduct (A v.1) ((Minv.map σ)ᵀ.mulVec v.2.1) = dotProduct v.1 v.2.1
      by simpa [hσid] using hpair1 v.1 v.2.1]
end CoordPermAndGL
/-! ### 5. Standard generator, chain-of-swaps normal form, and Witt transitivity -/
/-- Standard first-coordinate basis vector `e_i = (Pi.single i 1, 0, 0)`. -/
def stdBasisE (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) (i : Fin d) :
    ClassicalPolarAmbient F t d := (Pi.single i 1, 0, 0)
/-- Standard dual basis vector `f_i = (0, Pi.single i 1, 0)`. -/
@[expose] def stdBasisF (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) (i : Fin d) :
    ClassicalPolarAmbient F t d := (0, Pi.single i 1, 0)
/-- Standard generator `stdGenerator F t d = {(x, 0, 0) | x : Fin d → F}`. -/
def stdGenerator (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) :
    Submodule F (ClassicalPolarAmbient F t d) where
  carrier := {v | v.2.1 = 0 ∧ v.2.2 = 0}
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  zero_mem' := ⟨rfl, rfl⟩; smul_mem' c {v} hv := ⟨by simp [hv.1], by simp [hv.2]⟩
/-- Standard singular prefix submodule spanned by `e_0, ..., e_{m-1}`. -/
def stdSingularPrefix (F : Type u) [Field F] (t : ClassicalPolarType) (d m : ℕ) :
    Submodule F (ClassicalPolarAmbient F t d) where
  carrier := {v | (∀ i : Fin d, m ≤ i.val → v.1 i = 0) ∧ v.2.1 = 0 ∧ v.2.2 = 0}
  add_mem' {u v} hu hv := ⟨fun i hi ↦ by simp [hu.1 i hi, hv.1 i hi],
    by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, rfl, rfl⟩
  smul_mem' c {v} hv := ⟨fun i hi ↦ by simp [hv.1 i hi], by simp [hv.2.1], by simp [hv.2.2]⟩
@[simp] theorem mem_stdGenerator_iff {F : Type u} [Field F] {t : ClassicalPolarType} {d : ℕ}
    {v : ClassicalPolarAmbient F t d} :
    v ∈ stdGenerator F t d ↔ v.2.1 = 0 ∧ v.2.2 = 0 := by exact Iff.rfl
@[simp] theorem mem_stdSingularPrefix_iff {F : Type u} [Field F] {t : ClassicalPolarType}
    {d m : ℕ} {v : ClassicalPolarAmbient F t d} :
    v ∈ stdSingularPrefix F t d m ↔
      (∀ i : Fin d, m ≤ i.val → v.1 i = 0) ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by exact Iff.rfl
theorem stdSingularPrefix_zero (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) :
    stdSingularPrefix F t d 0 = ⊥ := by ext v; simp [Prod.ext_iff, funext_iff]
theorem stdSingularPrefix_self (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) :
    stdSingularPrefix F t d d = stdGenerator F t d := by
  ext v; simp only [mem_stdSingularPrefix_iff, mem_stdGenerator_iff, and_iff_right_iff_imp]
  exact fun _ i hi ↦ absurd hi (not_le_of_gt i.isLt)
theorem stdSingularPrefix_le_stdGenerator (F : Type u) [Field F] (t : ClassicalPolarType)
    (d m : ℕ) : stdSingularPrefix F t d m ≤ stdGenerator F t d := fun _ h ↦ h.2
theorem stdBasisE_mem_stdSingularPrefix_iff {F : Type u} [Field F] {t : ClassicalPolarType}
    {d m : ℕ} {i : Fin d} : stdBasisE F t d i ∈ stdSingularPrefix F t d m ↔ i.val < m := by
  simp only [mem_stdSingularPrefix_iff, stdBasisE, and_true]
  refine ⟨fun h ↦ by_contra fun hge ↦ ?_,
    fun him j hjm ↦ by simp [show i ≠ j from fun heq ↦ by omega]⟩
  have h1 := h i (not_lt.mp hge); simp only [Pi.single_eq_same] at h1; exact one_ne_zero h1
private def stdPrefixSum {F : Type u} [Field F] (t : ClassicalPolarType) (d m : ℕ)
    (x : Fin d → F) : ClassicalPolarAmbient F t d :=
  ∑ i : Fin d, if i.val < m then x i • stdBasisE F t d i else 0
private lemma stdPrefixSum_fst {F : Type u} [Field F] (t : ClassicalPolarType) (d m : ℕ)
    (x : Fin d → F) (j : Fin d) :
    (stdPrefixSum t d m x).1 j = if j.val < m then x j else 0 := by
  simp only [stdPrefixSum, Prod.fst_sum, Finset.sum_apply]; rw [Finset.sum_eq_single j]
  · split_ifs <;> simp [stdBasisE]
  · intro i _ hij; split_ifs <;> simp [stdBasisE, hij]
  · intro h; exact absurd (Finset.mem_univ j) h
theorem span_stdBasisE_lt_eq_stdSingularPrefix {F : Type u} [Field F] (t : ClassicalPolarType)
    (d m : ℕ) :
    Submodule.span F {v | ∃ i : Fin d, i.val < m ∧ v = stdBasisE F t d i} =
      stdSingularPrefix F t d m := by
  refine le_antisymm (Submodule.span_le.mpr fun v ⟨i, hi, hv⟩ ↦ by
    subst hv; exact stdBasisE_mem_stdSingularPrefix_iff.mpr hi) fun v hv ↦ ?_
  have hv_eq : v = stdPrefixSum t d m v.1 := Prod.ext
    (funext fun j ↦ by
      rw [stdPrefixSum_fst]; split_ifs with hj; exacts [rfl, hv.1 j (not_lt.mp hj)])
    (Prod.ext (by rw [hv.2.1]; simp only [stdPrefixSum, Prod.snd_sum, Prod.fst_sum]
                  exact (Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp [stdBasisE]).symm)
      (by rw [hv.2.2]; simp only [stdPrefixSum, Prod.snd_sum]
          exact (Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp [stdBasisE]).symm))
  rw [hv_eq]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  split_ifs with hi
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · exact Submodule.zero_mem _
theorem finrank_stdSingularPrefix {F : Type u} [Field F] (t : ClassicalPolarType) {d m : ℕ}
    (hm : m ≤ d) : Module.finrank F (stdSingularPrefix F t d m) = m := by
  let e : stdSingularPrefix F t d m ≃ₗ[F] (Fin m → F) :=
    ⟨⟨⟨fun v j ↦ v.val.1 ⟨j.val, lt_of_lt_of_le j.isLt hm⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun x ↦ ⟨(fun i ↦ if hi : i.val < m then x ⟨i.val, hi⟩ else 0, 0, 0),
        ⟨fun i hi ↦ by simp [not_lt_of_ge hi], rfl, rfl⟩⟩,
      fun ⟨v, hv⟩ ↦ Subtype.ext <| Prod.ext (funext fun i ↦ by
        by_cases hi : i.val < m
        · simp [hi]
        · simp [hi, (hv.1 i (not_lt.mp hi)).symm]) (Prod.ext hv.2.1.symm hv.2.2.symm),
      fun _ ↦ funext fun _ ↦ by simp⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
theorem finrank_stdGenerator (F : Type u) [Field F] (t : ClassicalPolarType) (d : ℕ) :
    Module.finrank F (stdGenerator F t d) = d := by
  rw [← stdSingularPrefix_self, finrank_stdSingularPrefix t (F := F) le_rfl]
private lemma coordPermIsometry_stdBasisE {F : Type u} [Field F] {t : ClassicalPolarType}
    {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    coordPermIsometry (t := t) d σ (stdBasisE F t d r) = stdBasisE F t d (σ r) :=
  Prod.ext (funext fun _ ↦ by
    simp only [coordPermIsometry_apply, Function.comp_apply, stdBasisE, Pi.single_apply,
      Equiv.symm_apply_eq]) (Prod.ext rfl rfl)
private lemma map_trans_eq {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    (Φ₁ Φ₂ : V ≃ₗ[F] V) (S : Submodule F V) :
    S.map (Φ₁.trans Φ₂).toLinearMap = (S.map Φ₁.toLinearMap).map Φ₂.toLinearMap := by
  ext x; simp [LinearEquiv.trans_apply]
private lemma map_symm_eq_iff {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    (Φ : V ≃ₗ[F] V) (S T : Submodule F V) (h : T.map Φ.toLinearMap = S) :
    S.map Φ.symm.toLinearMap = T := by rw [← h, ← map_trans_eq]; ext x; simp
section WittTransitivity
variable {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType} (ht : t.AdmissibleField F)
include ht
/-- Generator predicate: a singular subspace of vectorial dimension `d`. -/
def IsGenerator (d : ℕ) (W : Submodule F (ClassicalPolarAmbient F t d)) : Prop :=
  IsSingularSubspace ht d W ∧ Module.finrank F W = d
theorem isGenerator_def (d : ℕ) (W : Submodule F (ClassicalPolarAmbient F t d)) :
    IsGenerator ht d W = (IsSingularSubspace ht d W ∧ Module.finrank F W = d) := by rfl
@[simp, grind =] theorem isGenerator_iff (d : ℕ)
    {W : Submodule F (ClassicalPolarAmbient F t d)} :
    IsGenerator ht d W ↔ IsSingularSubspace ht d W ∧ Module.finrank F W = d := by exact Iff.rfl
private lemma isSingularVec_of_zero_off_diag {d : ℕ} {v : ClassicalPolarAmbient F t d}
    (hdot : dotProduct v.1 v.2.1 = 0)
    (hdot2 : dotProduct (polarInvolution ht ∘ v.1) v.2.1 = 0) (hc : v.2.2 = 0) :
    isSingularVec ht d v := by
  by_cases hq : t.isQuadratic = true
  · rw [isSingularVec_of_isQuadratic ht hq, polarQuadForm_apply, hdot, hc]; simp [map_zero]
  · by_cases hh : t.isHermitian = true
    · rw [isSingularVec_of_isHermitian ht hh]
      have hcc : corePolarEval t ht v.2.2 v.2.2 = 0 := by
        rw [hc]; simpa using corePolarEval_smul_left ht 0 0 0
      have hdot3 : dotProduct (polarInvolution ht ∘ v.2.1) v.1 = 0 := by
        have hm := congrArg (polarInvolution ht) hdot2; rw [map_zero] at hm
        simp only [dotProduct, map_sum, map_mul, Function.comp_apply,
          polarInvolution_involutive ht _] at hm
        rw [dotProduct]; simpa [Function.comp_apply] using
          (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans hm
      unfold polarEval; rw [ite_eq_right_iff.mpr (by rintro rfl; simp at hh)]
      simp [hdot2, hdot3, hcc]
    · simp [isSingularVec_def, hq, hh]
private lemma isSingularVec_stdBasisE {d : ℕ} (i : Fin d) :
    isSingularVec ht d (stdBasisE F t d i) :=
  isSingularVec_of_zero_off_diag ht (by simp [stdBasisE]) (by simp [stdBasisE]) rfl
private lemma isSingularVec_stdBasisF {d : ℕ} (i : Fin d) :
    isSingularVec ht d (stdBasisF F t d i) :=
  isSingularVec_of_zero_off_diag ht (by simp [stdBasisF]) (by simp [stdBasisF]) rfl
private lemma polarEval_stdBasisE_left {d : ℕ} (i : Fin d) (v : ClassicalPolarAmbient F t d) :
    polarEval ht d (stdBasisE F t d i) v = v.2.1 i := by
  have h0 : polarInvolution ht ∘ (0 : Fin d → F) = 0 := funext fun _ ↦ map_zero _
  have h1 : polarInvolution ht ∘ (Pi.single i (1 : F) : Fin d → F) = Pi.single i 1 :=
    funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
  have hc : corePolarEval t ht 0 v.2.2 = 0 := by simpa using corePolarEval_smul_left ht 0 0 v.2.2
  unfold polarEval stdBasisE; split_ifs <;> simp [h0, h1, hc, single_dotProduct]
private lemma polarEval_stdBasisF_right {d : ℕ} (v : ClassicalPolarAmbient F t d) (i : Fin d) :
    polarEval ht d v (stdBasisF F t d i) = polarInvolution ht (v.1 i) := by
  have hc : corePolarEval t ht v.2.2 0 = 0 := by simpa using corePolarEval_smul_right ht 0 v.2.2 0
  unfold polarEval stdBasisF; split_ifs with hs
  · subst hs; rw [polarInvolution_of_isHermitian_eq_false ht rfl, RingHom.id_apply]
    simp [dotProduct_single]
  · simp [dotProduct_single, hc]
private lemma polarEval_stdBasisE_stdBasisF {d : ℕ} (i j : Fin d) :
    polarEval ht d (stdBasisE F t d i) (stdBasisF F t d j) = if i = j then 1 else 0 := by
  rw [polarEval_stdBasisE_left]; simp only [stdBasisF, Pi.single_apply]
theorem isSingularSubspace_stdGenerator (d : ℕ) :
    IsSingularSubspace ht d (stdGenerator F t d) := fun v ⟨hv1, hv2⟩ ↦
  ⟨isSingularVec_of_zero_off_diag ht (by simp [hv1]) (by simp [hv1]) hv2, fun w hw ↦ by
    have hc : corePolarEval t ht v.2.2 w.2.2 = 0 := by
      rw [hv2]; simpa using corePolarEval_smul_left ht 0 0 w.2.2
    unfold polarEval; split_ifs <;> simp [hv1, hw.1, hc]⟩
theorem isGenerator_stdGenerator (d : ℕ) : IsGenerator ht d (stdGenerator F t d) :=
  ⟨isSingularSubspace_stdGenerator ht d, finrank_stdGenerator F t d⟩
theorem mem_stdGenerator_of_mem_perp_of_isSingularVec {d : ℕ} {v : ClassicalPolarAmbient F t d}
    (hv_perp : v ∈ perpSubmodule ht d (stdGenerator F t d)) (hv_sing : isSingularVec ht d v) :
    v ∈ stdGenerator F t d := by
  have hv21 : v.2.1 = 0 := funext fun i ↦ by
    simpa [polarEval_stdBasisE_left] using
      (mem_perpSubmodule_iff ht).mp hv_perp (stdBasisE F t d i) ⟨rfl, rfl⟩
  set u : ClassicalPolarAmbient F t d := (-v.1, 0, 0)
  have hw_sing : isSingularVec ht d (v + u) := isSingularVec_add_of_polarEval_eq_zero ht
    hv_sing (isSingularSubspace_stdGenerator ht d u ⟨rfl, rfl⟩).1
    ((polarEval_eq_zero_comm ht d u v).mp ((mem_perpSubmodule_iff ht).mp hv_perp u ⟨rfl, rfl⟩))
  have hcore := core_eq_zero_of_isSingularVec ht (v := v + u)
    (funext fun _ ↦ by simp [u]) (by simp [u, hv21]) hw_sing
  exact ⟨hv21, by simpa [u] using hcore⟩
theorem isMaximalSingular_stdGenerator (d : ℕ) :
    Maximal (IsSingularSubspace ht d) (stdGenerator F t d) :=
  ⟨isSingularSubspace_stdGenerator ht d, fun _ hW hle v hv ↦
    mem_stdGenerator_of_mem_perp_of_isSingularVec ht
      (fun s hs ↦ (hW s (hle hs)).2 v hv) (hW v hv).1⟩
private lemma mem_perpSubmodule_span_pair {d : ℕ} {a b z : ClassicalPolarAmbient F t d}
    (ha0 : polarEval ht d a z = 0) (hb0 : polarEval ht d b z = 0) :
    z ∈ perpSubmodule ht d (Submodule.span F {a, b}) := by
  intro s hs; rw [Set.insert_eq, Submodule.span_union, Submodule.mem_sup] at hs
  obtain ⟨_, ha, _, hb, rfl⟩ := hs
  obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hb
  simp [polarEval_add_left, polarEval_smul_left, ha0, hb0]
/-- **Chain-of-swaps induction**: any singular subspace `W` of dimension `≥ m` satisfies `m ≤ d`
and can be mapped by a polar isometry to contain `stdSingularPrefix F t d m`. -/
private theorem exists_isPolarIsometry_prefix_le {d : ℕ}
    {W : Submodule F (ClassicalPolarAmbient F t d)} (hW : IsSingularSubspace ht d W) :
    ∀ m, m ≤ Module.finrank F W →
      m ≤ d ∧ ∃ Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d,
        IsPolarIsometry ht d Φ ∧ stdSingularPrefix F t d m ≤ W.map Φ.toLinearMap := by
  intro m hm; induction m with
  | zero => exact ⟨Nat.zero_le d, LinearEquiv.refl F _, isPolarIsometry_refl ht d,
      by rw [stdSingularPrefix_zero]; exact bot_le⟩
  | succ m ih =>
    obtain ⟨hm_le, Φ, hΦ, hpre⟩ := ih (Nat.le_of_succ_le hm)
    set W' := W.map Φ.toLinearMap
    have hW' : IsSingularSubspace ht d W' := hΦ.map_isSingularSubspace_iff.mpr hW
    have hlt : stdSingularPrefix F t d m < W' := lt_of_le_of_ne hpre fun heq ↦ by
      have hdim := finrank_stdSingularPrefix t (F := F) hm_le
      rw [heq, LinearEquiv.finrank_map_eq] at hdim; omega
    obtain ⟨v, hvW', hvS⟩ := exists_mem_notMem_of_lt hlt
    let corr := stdPrefixSum t d m v.1
    have hcorr_S : corr ∈ stdSingularPrefix F t d m := Submodule.sum_mem _ fun i _ ↦ by
      split_ifs with hi
      · exact Submodule.smul_mem _ _ (stdBasisE_mem_stdSingularPrefix_iff.mpr hi)
      · exact Submodule.zero_mem _
    set v' := v - corr; have hv'W' : v' ∈ W' := W'.sub_mem hvW' (hpre hcorr_S)
    have hv'S : v' ∉ stdSingularPrefix F t d m := fun hmem ↦
      hvS (by simpa [v'] using (stdSingularPrefix F t d m).add_mem hmem hcorr_S)
    have hv'1 : ∀ i : Fin d, i.val < m → v'.1 i = 0 := fun i hi ↦ by
      simp [v', corr, stdPrefixSum_fst, hi]
    have hv'21 : ∀ i : Fin d, i.val < m → v'.2.1 i = 0 := fun i hi ↦ by
      have hp := (hW' _ (hpre (stdBasisE_mem_stdSingularPrefix_iff.mpr hi))).2 v' hv'W'
      rwa [polarEval_stdBasisE_left] at hp
    have hstep_j : ∃ (j : Fin d), m ≤ j.val ∧
        ∃ (Ψ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d),
          IsPolarIsometry ht d Ψ ∧
          (∀ i : Fin d, i.val < m → Ψ (stdBasisE F t d i) = stdBasisE F t d i) ∧
          stdBasisE F t d j ∈ W'.map Ψ.toLinearMap := by
      by_cases hy : ∃ j : Fin d, v'.2.1 j ≠ 0
      · obtain ⟨j, hj⟩ := hy
        have hmj : m ≤ j.val := by_contra fun hlt ↦ hj (hv'21 j (not_le.mp hlt))
        set w := (v'.2.1 j)⁻¹ • v'; have hwW' : w ∈ W' := W'.smul_mem _ hv'W'
        have hws : isSingularVec ht d w := (hW' w hwW').1
        have hew : polarEval ht d (stdBasisE F t d j) w = 1 := by
          rw [polarEval_stdBasisE_left]; simp [w, hj]
        exact ⟨j, hmj, swapHyperbolicIsometry ht (isSingularVec_stdBasisE ht j) hws hew,
          isPolarIsometry_swapHyperbolicIsometry ht _ hws hew, fun i hi ↦
          swapHyperbolicIsometry_apply_of_mem_perp ht _ hws hew (mem_perpSubmodule_span_pair ht
            (by rw [polarEval_stdBasisE_left]; rfl)
            ((hW' w hwW').2 _ (hpre (stdBasisE_mem_stdSingularPrefix_iff.mpr hi)))),
          ⟨w, hwW', swapHyperbolicIsometry_apply_right ht _ hws hew⟩⟩
      · push Not at hy; have hv'21_0 : v'.2.1 = 0 := funext hy
        have hv'_gen : v' ∈ stdGenerator F t d :=
          mem_stdGenerator_of_mem_perp_of_isSingularVec ht (fun s hs ↦ by
            have hc0 : corePolarEval t ht s.2.2 v'.2.2 = 0 := by
              rw [hs.2]; simpa using corePolarEval_smul_left ht 0 0 v'.2.2
            unfold polarEval; split_ifs <;> simp [hs.1, hv'21_0, hc0]) (hW' v' hv'W').1
        obtain ⟨j, hj⟩ : ∃ j : Fin d, v'.1 j ≠ 0 := by
          by_contra hall; push Not at hall; exact hv'S ⟨fun i _ ↦ hall i, hv'21_0, hv'_gen.2⟩
        have hmj : m ≤ j.val := by_contra fun hlt ↦ hj (hv'1 j (not_le.mp hlt))
        set w := (v'.1 j)⁻¹ • v'; have hwW' : w ∈ W' := W'.smul_mem _ hv'W'
        have hws : isSingularVec ht d w := (hW' w hwW').1
        have hwf : polarEval ht d w (stdBasisF F t d j) = 1 := by
          rw [polarEval_stdBasisF_right]; simp [w, hj]
        let Ψ₁ := swapHyperbolicIsometry ht hws (isSingularVec_stdBasisF ht j) hwf
        let Ψ₂ := swapHyperbolicIsometry ht (isSingularVec_stdBasisE ht j)
          (isSingularVec_stdBasisF ht j) (by rw [polarEval_stdBasisE_stdBasisF]; simp)
        refine ⟨j, hmj, Ψ₁.trans Ψ₂,
          (isPolarIsometry_swapHyperbolicIsometry ht _ _ hwf).trans
            (isPolarIsometry_swapHyperbolicIsometry ht _ _ _), fun i hi ↦ ?_, ?_⟩
        · have hij : j ≠ i := fun h ↦ by omega
          have hfi : polarEval ht d (stdBasisF F t d j) (stdBasisE F t d i) = 0 := by
            rw [polarEval_eq_zero_comm, polarEval_stdBasisE_stdBasisF]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij
          have hwi : polarEval ht d w (stdBasisE F t d i) = 0 :=
            (hW' w hwW').2 _ (hpre (stdBasisE_mem_stdSingularPrefix_iff.mpr hi))
          have hei : polarEval ht d (stdBasisE F t d j) (stdBasisE F t d i) = 0 := by
            rw [polarEval_stdBasisE_left]; rfl
          rw [LinearEquiv.trans_apply, swapHyperbolicIsometry_apply_of_mem_perp ht _ _ hwf
            (mem_perpSubmodule_span_pair ht hwi hfi), swapHyperbolicIsometry_apply_of_mem_perp ht
            _ _ _ (mem_perpSubmodule_span_pair ht hei hfi)]
        · let c : F := if t = .symplectic then -1 else 1
          refine ⟨c • w, W'.smul_mem _ hwW', ?_⟩; change Ψ₂ (Ψ₁ (c • w)) = stdBasisE F t d j
          rw [LinearEquiv.map_smul, swapHyperbolicIsometry_apply_left]
          have hfj : c • (if t = .symplectic then -stdBasisF F t d j else stdBasisF F t d j) =
              stdBasisF F t d j := by dsimp only [c]; split_ifs <;> simp
          rw [hfj]; exact swapHyperbolicIsometry_apply_right ht _ _ _
    obtain ⟨j, hmj, Ψ₀, hΨ₀, hfix₀, hej⟩ := hstep_j
    have hm_lt : m < d := lt_of_le_of_lt hmj j.isLt
    let σ := Equiv.swap ⟨m, hm_lt⟩ j; let Ψ := Ψ₀.trans (coordPermIsometry (t := t) d σ)
    refine ⟨hm_lt, Φ.trans Ψ, hΦ.trans (hΨ₀.trans (isPolarIsometry_coordPermIsometry ht d σ)), ?_⟩
    rw [← span_stdBasisE_lt_eq_stdSingularPrefix, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩; change stdBasisE F t d i ∈ W.map (Φ.trans Ψ).toLinearMap
    have hmap : W.map (Φ.trans Ψ).toLinearMap = (W'.map Ψ₀.toLinearMap).map
        (coordPermIsometry (t := t) d σ).toLinearMap := by ext x; simp [W', Ψ]
    rw [hmap]; by_cases him : i.val < m
    · refine ⟨stdBasisE F t d i, hfix₀ i him ▸ Submodule.mem_map_of_mem
        (hpre (stdBasisE_mem_stdSingularPrefix_iff.mpr him)), ?_⟩
      rw [LinearEquiv.coe_toLinearMap, coordPermIsometry_stdBasisE, Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by omega))]
    · have him_eq : i = ⟨m, hm_lt⟩ := Fin.ext (by simp; omega); subst him_eq
      exact ⟨stdBasisE F t d j, hej,
        by rw [LinearEquiv.coe_toLinearMap, coordPermIsometry_stdBasisE, Equiv.swap_apply_right]⟩
/-- Any singular subspace is carried by a polar isometry onto `stdSingularPrefix`. -/
theorem exists_isPolarIsometry_map_eq_stdSingularPrefix {d : ℕ}
    {W : Submodule F (ClassicalPolarAmbient F t d)} (hW : IsSingularSubspace ht d W) :
    ∃ Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d,
      IsPolarIsometry ht d Φ ∧
        W.map Φ.toLinearMap = stdSingularPrefix F t d (Module.finrank F W) := by
  obtain ⟨hle, Φ, hΦ, hsub⟩ := exists_isPolarIsometry_prefix_le ht hW (Module.finrank F W) le_rfl
  exact ⟨Φ, hΦ, (Submodule.eq_of_le_of_finrank_eq hsub
    (by rw [finrank_stdSingularPrefix t (F := F) hle, LinearEquiv.finrank_map_eq])).symm⟩
/-- Every singular subspace `R` extends to a generator `W ≥ R`. -/
theorem exists_generator_le {d : ℕ} {R : Submodule F (ClassicalPolarAmbient F t d)}
    (hR : IsSingularSubspace ht d R) :
    ∃ W : Submodule F (ClassicalPolarAmbient F t d), R ≤ W ∧ IsGenerator ht d W := by
  obtain ⟨Φ, hΦ, hmap⟩ := exists_isPolarIsometry_map_eq_stdSingularPrefix ht hR
  exact ⟨(stdGenerator F t d).map Φ.symm.toLinearMap, fun v hv ↦ ⟨Φ v,
    stdSingularPrefix_le_stdGenerator F t d _ (hmap ▸ Submodule.mem_map_of_mem hv), by simp⟩,
    hΦ.symm.map_isSingularSubspace_iff.mpr (isSingularSubspace_stdGenerator ht d),
    by rw [LinearEquiv.finrank_map_eq, finrank_stdGenerator]⟩
/-- Every generator is isometric to `stdGenerator F t d`. -/
theorem exists_isPolarIsometry_map_eq_stdGenerator {d : ℕ}
    {W : Submodule F (ClassicalPolarAmbient F t d)} (hW : IsGenerator ht d W) :
    ∃ Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d,
      IsPolarIsometry ht d Φ ∧ W.map Φ.toLinearMap = stdGenerator F t d := by
  obtain ⟨Φ, hΦ, hmap⟩ := exists_isPolarIsometry_map_eq_stdSingularPrefix ht hW.1
  rw [hW.2, stdSingularPrefix_self] at hmap; exact ⟨Φ, hΦ, hmap⟩
/-- A singular subspace is maximal singular if and only if it is a generator (`finrank = d`). -/
theorem isMaximalSingular_iff_isGenerator {d : ℕ}
    {W : Submodule F (ClassicalPolarAmbient F t d)} :
    Maximal (IsSingularSubspace ht d) W ↔ IsGenerator ht d W := by
  refine ⟨fun hmax ↦ ?_, fun hgen ↦ ⟨hgen.1, fun U hU hWU u hu ↦ ?_⟩⟩
  · obtain ⟨G, hWG, hG⟩ := exists_generator_le ht hmax.1
    exact le_antisymm hWG (hmax.2 hG.1 hWG) ▸ hG
  · obtain ⟨Φ, hΦ, hmap⟩ := exists_isPolarIsometry_map_eq_stdGenerator ht hgen
    obtain ⟨w, hw, hweq⟩ := hmap ▸ (isMaximalSingular_stdGenerator ht d).2
      (hΦ.map_isSingularSubspace_iff.mpr hU) (hmap ▸ Submodule.map_mono hWU)
      (Submodule.mem_map_of_mem hu)
    exact (Φ.injective hweq) ▸ hw
/-- **Witt transitivity on generators**: any two generators are mapped to one another by an
ambient polar isometry. -/
theorem exists_isPolarIsometry_map_generator_eq {d : ℕ}
    {U W : Submodule F (ClassicalPolarAmbient F t d)}
    (hU : IsGenerator ht d U) (hW : IsGenerator ht d W) :
    ∃ Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d,
      IsPolarIsometry ht d Φ ∧ U.map Φ.toLinearMap = W := by
  obtain ⟨Φ₁, hΦ₁, h1⟩ := exists_isPolarIsometry_map_eq_stdGenerator ht hU
  obtain ⟨Φ₂, hΦ₂, h2⟩ := exists_isPolarIsometry_map_eq_stdGenerator ht hW
  exact ⟨Φ₁.trans Φ₂.symm, hΦ₁.trans hΦ₂.symm,
    by rw [map_trans_eq, h1]; exact map_symm_eq_iff Φ₂ _ _ h2⟩
/-- **Witt transitivity on `(U, R)` pairs**: given generators `U₁, U₂` and subspaces `R₁ ≤ U₁`,
`R₂ ≤ U₂` of equal dimension, there is a polar isometry mapping `U₁ ↦ U₂` and `R₁ ↦ R₂`. -/
theorem exists_isPolarIsometry_map_generator_and_subspace_eq {d : ℕ}
    {U₁ U₂ R₁ R₂ : Submodule F (ClassicalPolarAmbient F t d)}
    (hU₁ : IsGenerator ht d U₁) (hU₂ : IsGenerator ht d U₂)
    (hR₁ : R₁ ≤ U₁) (hR₂ : R₂ ≤ U₂) (hdim : Module.finrank F R₁ = Module.finrank F R₂) :
    ∃ Φ : ClassicalPolarAmbient F t d ≃ₗ[F] ClassicalPolarAmbient F t d,
      IsPolarIsometry ht d Φ ∧ U₁.map Φ.toLinearMap = U₂ ∧ R₁.map Φ.toLinearMap = R₂ := by
  obtain ⟨Φ₁, hΦ₁, h1⟩ := exists_isPolarIsometry_map_eq_stdGenerator ht hU₁
  obtain ⟨Φ₂, hΦ₂, h2⟩ := exists_isPolarIsometry_map_eq_stdGenerator ht hU₂
  set R₁' := R₁.map Φ₁.toLinearMap; set R₂' := R₂.map Φ₂.toLinearMap
  have hle₁ : R₁' ≤ stdGenerator F t d := h1 ▸ Submodule.map_mono hR₁
  have hle₂ : R₂' ≤ stdGenerator F t d := h2 ▸ Submodule.map_mono hR₂
  let proj : ClassicalPolarAmbient F t d →ₗ[F] (Fin d → F) := LinearMap.fst F _ _
  set S₁ := R₁'.map proj; set S₂ := R₂'.map proj
  have hstd_eq : ∀ {R : Submodule F (ClassicalPolarAmbient F t d)},
      R ≤ stdGenerator F t d → ∀ {v : ClassicalPolarAmbient F t d}, v ∈ R → v = (v.1, 0, 0) :=
    fun hR _ hv ↦ Prod.ext rfl (Prod.ext (hR hv).1 (hR hv).2)
  have hdim_proj : ∀ (R : Submodule F (ClassicalPolarAmbient F t d)),
      R ≤ stdGenerator F t d → Module.finrank F R = Module.finrank F (R.map proj) := fun R hR ↦ by
    have hinj : Function.Injective (proj.domRestrict R) := fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦
      Subtype.ext (Prod.ext h (Prod.ext ((hR ha).1.trans (hR hb).1.symm)
        ((hR ha).2.trans (hR hb).2.symm)))
    have hrg : LinearMap.range (proj.domRestrict R) = R.map proj := by
      ext x; simp [Submodule.mem_map]
    rw [← hrg]; exact (LinearEquiv.ofInjective (proj.domRestrict R) hinj).finrank_eq
  have hsdim : Module.finrank F S₁ = Module.finrank F S₂ := by
    rw [← hdim_proj R₁' hle₁, ← hdim_proj R₂' hle₂,
      LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hdim]
  obtain ⟨C₁, hC₁⟩ := S₁.exists_isCompl; obtain ⟨C₂, hC₂⟩ := S₂.exists_isCompl
  have hcdim : Module.finrank F C₁ = Module.finrank F C₂ := by
    have hd₁ := Submodule.finrank_add_eq_of_isCompl hC₁
    have hd₂ := Submodule.finrank_add_eq_of_isCompl hC₂; omega
  let e₁ := Submodule.prodEquivOfIsCompl S₁ C₁ hC₁
  let e₂ := Submodule.prodEquivOfIsCompl S₂ C₂ hC₂
  let A_S := LinearEquiv.ofFinrankEq S₁ S₂ hsdim; let A_C := LinearEquiv.ofFinrankEq C₁ C₂ hcdim
  let A : (Fin d → F) ≃ₗ[F] (Fin d → F) := e₁.symm.trans ((A_S.prodCongr A_C).trans e₂)
  have he2_fst : ∀ p : S₂, (e₂ (p, 0) : Fin d → F) = p.val := fun _ ↦ by simp [e₂]
  have hAS_map : S₁.map A.toLinearMap = S₂ := by
    ext x; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩; change e₂ (A_S (e₁.symm y).1, A_C (e₁.symm y).2) ∈ S₂
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left S₁ C₁ hC₁ ⟨y, hy⟩, map_zero, he2_fst]
      exact (A_S ⟨y, hy⟩).property
    · refine ⟨(A_S.symm ⟨x, hx⟩).val, (A_S.symm ⟨x, hx⟩).property, ?_⟩
      change e₂ (A_S (e₁.symm _).1, A_C (e₁.symm _).2) = x
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left S₁ C₁ hC₁ (A_S.symm ⟨x, hx⟩), map_zero,
        LinearEquiv.apply_symm_apply, he2_fst]
  let Ψ := glExtensionIsometry ht d A
  have hΨ_sub : ∀ (M₁ M₂ : Submodule F (ClassicalPolarAmbient F t d))
      (hm₁ : M₁ ≤ stdGenerator F t d) (hm₂ : M₂ ≤ stdGenerator F t d),
      (M₁.map proj).map A.toLinearMap = M₂.map proj → M₁.map Ψ.toLinearMap = M₂ := by
    intro M₁ M₂ hm₁ hm₂ hmap; ext ⟨x, y, a⟩; simp only [Submodule.mem_map,
        LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨v, hv, hveq⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rw [hstd_eq hm₁ hv, glExtensionIsometry_fst_zero] at hveq; cases hveq
      obtain ⟨w, hw, hwx⟩ := (hmap ▸ Submodule.mem_map_of_mem ⟨v, hv, rfl⟩ : A v.1 ∈ M₂.map proj)
      rw [← hwx]; change (w.1, 0, 0) ∈ M₂; rwa [← hstd_eq hm₂ hw]
    · have hvM : x ∈ M₂.map proj := ⟨(x, y, a), hv, rfl⟩; rw [← hmap] at hvM
      obtain ⟨u₁, ⟨w₁, hw₁, rfl⟩, rfl⟩ := hvM
      exact ⟨w₁, hw₁, by
        change Ψ w₁ = (A (proj w₁), y, a)
        rw [hstd_eq hm₁ hw₁, glExtensionIsometry_fst_zero]; exact (hstd_eq hm₂ hv).symm⟩
  have hstd_proj : (stdGenerator F t d).map proj = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ ⟨(x, 0, 0), ⟨rfl, rfl⟩, rfl⟩
  have hΨ_gen : (stdGenerator F t d).map Ψ.toLinearMap = stdGenerator F t d :=
    hΨ_sub _ _ le_rfl le_rfl (by
      rw [hstd_proj]
      exact Submodule.eq_top_iff'.mpr fun x ↦ ⟨A.symm x, trivial, A.apply_symm_apply x⟩)
  exact ⟨(Φ₁.trans Ψ).trans Φ₂.symm,
    (hΦ₁.trans (isPolarIsometry_glExtensionIsometry ht d A)).trans hΦ₂.symm,
    by rw [map_trans_eq, map_trans_eq, h1, hΨ_gen]; exact map_symm_eq_iff Φ₂ _ _ h2,
    by rw [map_trans_eq, map_trans_eq, hΨ_sub R₁' R₂' hle₁ hle₂ hAS_map]
       exact map_symm_eq_iff Φ₂ R₂' R₂ rfl⟩
end WittTransitivity
/-- Every singular subspace has dimension at most `d` across all six families and all
characteristics. -/
theorem finrank_le_of_isSingular {F : Type u} [Field F] [Fintype F] {t : ClassicalPolarType}
    {ht : t.AdmissibleField F} {d : ℕ} {W : Submodule F (ClassicalPolarAmbient F t d)}
    (hW : IsSingularSubspace ht d W) : Module.finrank F W ≤ d :=
  (exists_isPolarIsometry_prefix_le ht hW (Module.finrank F W) le_rfl).1
/-! ### 6. Bridges to canonical forms and characteristic-2 non-vacuity witnesses -/
/-- Equivalence identifying `ClassicalPolarAmbient F .symplectic d` with
`(Fin d → F) × (Fin d → F)`. -/
def symplecticAmbientEquiv (F : Type u) [Field F] (d : ℕ) :
    ClassicalPolarAmbient F .symplectic d ≃ₗ[F] ((Fin d → F) × (Fin d → F)) where
  toFun v := (v.1, v.2.1); invFun v := (v.1, v.2, fun i ↦ Fin.elim0 i)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)); right_inv _ := rfl
@[simp] theorem symplecticAmbientEquiv_apply (F : Type u) [Field F] (d : ℕ)
    (v : ClassicalPolarAmbient F .symplectic d) :
    symplecticAmbientEquiv F d v = (v.1, v.2.1) := by rfl
theorem isSingularSubspace_symplectic_iff {F : Type u} [Field F] [Fintype F]
    (ht : ClassicalPolarType.symplectic.AdmissibleField F) {d : ℕ}
    {W : Submodule F (ClassicalPolarAmbient F .symplectic d)} :
    IsSingularSubspace ht d W ↔
      IsSymplecticIsotropic (W.map (symplecticAmbientEquiv F d).toLinearMap) :=
  ⟨fun hW _ ⟨_, hu, hue⟩ _ ⟨_, hv, hve⟩ ↦ hue ▸ hve ▸ (hW _ hu).2 _ hv,
   fun hW _ hu ↦ ⟨trivial, fun _ hv ↦ hW _ (Submodule.mem_map_of_mem hu) _
      (Submodule.mem_map_of_mem hv)⟩⟩
/-- Over any quadratic polar type, `IsSingularSubspace` coincides with
`QuadraticMap.IsTotallyIsotropic (polarQuadForm F t d)`. -/
theorem isSingularSubspace_iff_isTotallyIsotropic {F : Type u} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) (hq : t.isQuadratic = true) {d : ℕ}
    {W : Submodule F (ClassicalPolarAmbient F t d)} :
    IsSingularSubspace ht d W ↔ (polarQuadForm F t d).IsTotallyIsotropic W :=
  ⟨fun hW ↦ QuadraticMap.isTotallyIsotropic_iff.mpr fun v hv ↦
      (isSingularVec_of_isQuadratic ht hq d v).mp (hW v hv).1,
   fun hW v hv ↦ ⟨(isSingularVec_of_isQuadratic ht hq d v).mpr (hW.apply_eq_zero hv),
      fun _ hw ↦ by rw [← polar_polarQuadForm_eq_polarEval ht hq]; exact hW.polar_eq_zero hv hw⟩⟩
/-- Concrete characteristic-2 parabolic witness on `Q(4, 2)` (`ZMod 2`, `d = 2`). -/
theorem exists_witt_witness_char_two_parabolic :
    let ht : ClassicalPolarType.parabolic.AdmissibleField (ZMod 2) := fun h ↦ Bool.noConfusion h
    Module.finrank (ZMod 2) (perpSubmodule ht 2 (stdGenerator (ZMod 2) .parabolic 2)) = 3 ∧
      IsGenerator ht 2 (stdGenerator (ZMod 2) .parabolic 2) ∧
      ∀ W, IsSingularSubspace ht 2 W → Module.finrank (ZMod 2) W ≤ 2 := by
  intro ht; have hgen := isGenerator_stdGenerator ht 2
  have hrk := finrank_perp_add_finrank_of_isSingular ht hgen.1
  simp only [hgen.2, finrank_classicalPolarAmbient, ClassicalPolarType.ambientDim_apply,
    ClassicalPolarType.coreDim_parabolic] at hrk
  exact ⟨by omega, hgen, fun _ ↦ finrank_le_of_isSingular⟩
/-- Concrete characteristic-2 elliptic witness on `Q^-(3, 2)` (`ZMod 2`, `d = 1`). -/
theorem exists_witt_witness_char_two_elliptic :
    let ht : ClassicalPolarType.elliptic.AdmissibleField (ZMod 2) := fun h ↦ Bool.noConfusion h
    Module.finrank (ZMod 2) (perpSubmodule ht 1 (stdGenerator (ZMod 2) .elliptic 1)) = 3 ∧
      IsGenerator ht 1 (stdGenerator (ZMod 2) .elliptic 1) ∧
      ∀ W, IsSingularSubspace ht 1 W → Module.finrank (ZMod 2) W ≤ 1 := by
  intro ht; have hgen := isGenerator_stdGenerator ht 1
  have hrk := finrank_perp_add_finrank_of_isSingular ht hgen.1
  simp only [hgen.2, finrank_classicalPolarAmbient, ClassicalPolarType.ambientDim_apply,
    ClassicalPolarType.coreDim_elliptic] at hrk
  exact ⟨by omega, hgen, fun _ ↦ finrank_le_of_isSingular⟩
end Projectivization
