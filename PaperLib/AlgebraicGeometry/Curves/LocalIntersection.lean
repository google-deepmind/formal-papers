/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Local Intersection Multiplicity of Plane Algebraic Curves

For a field `K`, a point `p : Fin 2 → K`, and polynomials `f g : MvPolynomial (Fin 2) K`, this
module develops local intersection multiplicity on `Localization.AtPrime (pointMaximalIdeal p)`
under standard Lean axioms:

1. **Point maximal ideals and coordinate translation**: `pointMaximalIdeal p`, generator span
   `⟨X i - C (p i)⟩`, and `translatePointAlgEquiv p`.
2. **Local intersection length and multiplicity**: `ℕ∞`-valued `affineIntersectionLength K p f g`,
   `ℕ`-valued `affineIntersectionMult K p f g`, finite-dimensionality under `IsRelPrime f g`, and
   infinite length `⊤` along a shared component.
3. **Fulton's properties**: translation invariance, symmetry, non-meeting vanishing, positivity at
   common zeros under `IsRelPrime`, ideal-shear and unit/scalar invariance, and product additivity.
4. **Jacobian transverse criterion and monomial branches**: multiplicity `1` when the Jacobian
   determinant is nonzero, the coprime monomial-branch `natTrailingDegree` formula, and `ℚ`
   witnesses (transverse axes, tangent parabola, and semicubical cusp).

## Main declarations

* `MvPolynomial.pointMaximalIdeal`, `MvPolynomial.pointMaximalIdeal_isMaximal`,
  `MvPolynomial.pointMaximalIdeal_isPrime`, `MvPolynomial.pointMaximalIdeal_eq_span_X_sub_C`,
  `MvPolynomial.translatePointAlgEquiv`.
* `MvPolynomial.localIntersectionIdeal`, `MvPolynomial.localIntersectionQuotient`,
  `MvPolynomial.affineIntersectionLength`, `MvPolynomial.affineIntersectionMult`,
  `MvPolynomial.affineIntersectionLength_eq_natCast`,
  `MvPolynomial.finiteDimensional_localQuotient_of_isRelPrime`,
  `MvPolynomial.affineIntersectionLength_X_zero_self`.
* `MvPolynomial.affineIntersectionMult_translate`, `MvPolynomial.affineIntersectionMult_comm`,
  `MvPolynomial.affineIntersectionMult_eq_zero_of_eval_ne_zero`,
  `MvPolynomial.affineIntersectionMult_pos_iff_of_isRelPrime`,
  `MvPolynomial.affineIntersectionMult_add_mul_right`,
  `MvPolynomial.affineIntersectionMult_add_mul_left`,
  `MvPolynomial.affineIntersectionMult_C_mul_left`,
  `MvPolynomial.affineIntersectionMult_C_mul_right`,
  `MvPolynomial.affineIntersectionMult_mul_right`, `MvPolynomial.affineIntersectionMult_mul_left`,
  `MvPolynomial.affineIntersectionMult_prod_right`.
* `MvPolynomial.finiteDimensional_localQuotient_of_jacobian_ne_zero`,
  `MvPolynomial.affineIntersectionMult_eq_one_of_jacobian_ne_zero`,
  `MvPolynomial.isRelPrime_monomialBranch_of_aeval_ne_zero`,
  `MvPolynomial.affineIntersectionMult_monomialBranch_eq_natTrailingDegree`,
  `MvPolynomial.affineIntersectionMult_rat_transverse_axes`,
  `MvPolynomial.affineIntersectionMult_rat_tangent_parabola`,
  `MvPolynomial.affineIntersectionMult_rat_cusp`.

## References

* Adriano De Santana, Rene Baltazar, Robson Vinciguerra, Wilian De Araujo, *On Isotropy Groups
  of Quantum Plane*, arXiv:2505.19295 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace MvPolynomial
open scoped nonZeroDivisors

/-! ### 1. Point maximal ideals and coordinate translation -/

section PointIdeal
variable {σ K : Type*} [Field K]

/-- The maximal ideal of polynomials in `MvPolynomial σ K` vanishing at the point `p : σ → K`. -/
def pointMaximalIdeal (p : σ → K) : Ideal (MvPolynomial σ K) := RingHom.ker (eval p)

/-- Definitional unfolding of `pointMaximalIdeal`. -/
theorem pointMaximalIdeal_def (p : σ → K) : pointMaximalIdeal p = RingHom.ker (eval p) := by rfl

@[simp, grind =]
theorem mem_pointMaximalIdeal_iff {p : σ → K} {f : MvPolynomial σ K} :
    f ∈ pointMaximalIdeal p ↔ eval p f = 0 := by rw [pointMaximalIdeal_def, RingHom.mem_ker]

/-- Evaluation at `p : σ → K` is surjective onto `K`, so `pointMaximalIdeal p` is maximal. -/
instance pointMaximalIdeal_isMaximal (p : σ → K) : (pointMaximalIdeal p).IsMaximal := by
  rw [pointMaximalIdeal_def]
  exact RingHom.ker_isMaximal_of_surjective (eval p) fun c ↦ ⟨C c, eval_C c⟩

/-- Every `pointMaximalIdeal p` is a prime ideal of `MvPolynomial σ K`. -/
instance pointMaximalIdeal_isPrime (p : σ → K) : (pointMaximalIdeal p).IsPrime :=
  Ideal.IsMaximal.isPrime inferInstance

private lemma sub_C_eval_mem_span_X_sub_C {R : Type*} [CommRing R] (p : σ → R)
    (f : MvPolynomial σ R) :
    f - C (eval p f) ∈ Ideal.span (Set.range fun i : σ ↦ X i - C (p i)) := by
  let I : Ideal (MvPolynomial σ R) := Ideal.span (Set.range fun i : σ ↦ X i - C (p i))
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    exact (show f + g - C (eval p (f + g)) = (f - C (eval p f)) + (g - C (eval p g)) by
      simp only [map_add]; ring) ▸ I.add_mem hf hg
  | mul_X f i hf =>
    exact (show f * X i - C (eval p (f * X i)) =
        f * (X i - C (p i)) + (f - C (eval p f)) * C (p i) by
      simp only [map_mul, eval_X]; ring) ▸
      I.add_mem (I.mul_mem_left f (Ideal.subset_span ⟨i, rfl⟩)) (I.mul_mem_right (C (p i)) hf)

/-- The vanishing ideal `pointMaximalIdeal p` is generated by the linear forms `X i - C (p i)`. -/
theorem pointMaximalIdeal_eq_span_X_sub_C (p : σ → K) :
    pointMaximalIdeal p = Ideal.span (Set.range fun i : σ ↦ X i - C (p i)) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · simpa [mem_pointMaximalIdeal_iff.mp hf] using sub_C_eval_mem_span_X_sub_C p f
  · rintro _ ⟨i, rfl⟩; simp

end PointIdeal

section Translation
variable {σ R : Type*} [CommRing R]

/-- The `R`-algebra automorphism of `MvPolynomial σ R` translating coordinates by `p : σ → R`,
sending `X i` to `X i + C (p i)` with inverse sending `X i` to `X i - C (p i)`. -/
def translatePointAlgEquiv (p : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval fun i : σ ↦ X i + C (p i)) (aeval fun i : σ ↦ X i - C (p i))
    (by ext i; simp) (by ext i; simp)

@[simp, grind =]
theorem translatePointAlgEquiv_X (p : σ → R) (i : σ) :
    translatePointAlgEquiv p (X i) = X i + C (p i) := by simp [translatePointAlgEquiv]

@[simp, grind =]
theorem translatePointAlgEquiv_symm_X (p : σ → R) (i : σ) :
    (translatePointAlgEquiv p).symm (X i) = X i - C (p i) := by simp [translatePointAlgEquiv]

@[simp, grind =]
theorem translatePointAlgEquiv_C (p : σ → R) (r : R) :
    translatePointAlgEquiv p (C r) = C r := by simp [translatePointAlgEquiv]

@[simp]
theorem translatePointAlgEquiv_zero : translatePointAlgEquiv (0 : σ → R) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun f ↦ ?_
  change (aeval fun i : σ ↦ X i + C (0 : R)) f = AlgHom.id R _ f; congr 1; ext i; simp

/-- Evaluating `translatePointAlgEquiv p f` at `q` agrees with evaluating `f` at `q + p`. -/
theorem eval_translatePointAlgEquiv (p q : σ → R) (f : MvPolynomial σ R) :
    eval q (translatePointAlgEquiv p f) = eval (q + p) f := by
  change ((aeval q).comp (translatePointAlgEquiv p).toAlgHom) f = aeval (q + p) f
  congr 1; ext i; simp [Pi.add_apply]

/-- Evaluating `translatePointAlgEquiv p f` at `0` recovers `eval p f`. -/
theorem eval_zero_translatePointAlgEquiv (p : σ → R) (f : MvPolynomial σ R) :
    eval 0 (translatePointAlgEquiv p f) = eval p f := by rw [eval_translatePointAlgEquiv, zero_add]

@[simp, grind =]
theorem constantCoeff_translatePointAlgEquiv (p : σ → R) (f : MvPolynomial σ R) :
    constantCoeff (translatePointAlgEquiv p f) = eval p f := by
  rw [← eval_zero, eval_zero_translatePointAlgEquiv]

/-- Partial differentiation commutes with coordinate translation `translatePointAlgEquiv p`. -/
theorem pderiv_translatePointAlgEquiv (p : σ → R) (i : σ) (f : MvPolynomial σ R) :
    pderiv i (translatePointAlgEquiv p f) = translatePointAlgEquiv p (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    simp only [map_mul, translatePointAlgEquiv_X, Derivation.leibniz, hf, map_add, pderiv_X,
      pderiv_C, add_zero, Pi.single_apply]
    split_ifs <;> simp

/-- Evaluating `pderiv i (translatePointAlgEquiv p f)` at `0` recovers `eval p (pderiv i f)`. -/
theorem eval_zero_pderiv_translatePointAlgEquiv (p : σ → R) (i : σ) (f : MvPolynomial σ R) :
    eval 0 (pderiv i (translatePointAlgEquiv p f)) = eval p (pderiv i f) := by
  rw [pderiv_translatePointAlgEquiv, eval_zero_translatePointAlgEquiv]

/-- Pulling back `pointMaximalIdeal 0` along `translatePointAlgEquiv p` recovers
`pointMaximalIdeal p`. -/
theorem pointMaximalIdeal_comap_translatePointAlgEquiv {K : Type*} [Field K] (p : σ → K) :
    (pointMaximalIdeal (0 : σ → K)).comap (translatePointAlgEquiv p).toRingHom =
      pointMaximalIdeal p := by ext f; simp [mem_pointMaximalIdeal_iff]

/-- Mapping `pointMaximalIdeal p` along `translatePointAlgEquiv p` yields `pointMaximalIdeal 0`. -/
theorem pointMaximalIdeal_map_translatePointAlgEquiv {K : Type*} [Field K] (p : σ → K) :
    (pointMaximalIdeal p).map (translatePointAlgEquiv p).toRingHom =
      pointMaximalIdeal (0 : σ → K) := by
  rw [← pointMaximalIdeal_comap_translatePointAlgEquiv p]
  exact Ideal.map_comap_of_surjective _ (translatePointAlgEquiv p).surjective _

end Translation

/-! ### 2. Affine local intersection length, multiplicity, and finiteness -/

section Definitions

/-- The ideal generated by `f` and `g` in the stalk `Localization.AtPrime (pointMaximalIdeal p)`. -/
abbrev localIntersectionIdeal (K : Type*) [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) : Ideal (Localization.AtPrime (pointMaximalIdeal p)) :=
  Ideal.span
    {algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime (pointMaximalIdeal p)) f,
     algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime (pointMaximalIdeal p)) g}

/-- The local intersection algebra `O_{𝔸², p} / ⟨f, g⟩` of two plane polynomials at `p`. -/
abbrev localIntersectionQuotient (K : Type*) [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) : Type _ :=
  Localization.AtPrime (pointMaximalIdeal p) ⧸ localIntersectionIdeal K p f g

/-- The `ℕ∞`-valued `K`-module length of the local intersection algebra at `p`. -/
def affineIntersectionLength (K : Type*) [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) : ℕ∞ :=
  Module.length K (localIntersectionQuotient K p f g)

/-- Definitional unfolding of `affineIntersectionLength`. -/
theorem affineIntersectionLength_def (K : Type*) [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionLength K p f g = Module.length K (localIntersectionQuotient K p f g) := by rfl

/-- Fulton's `ℕ`-valued affine local intersection multiplicity `I(p, f ∩ g)` as the `K`-vector-space
dimension `Module.finrank K` of the local quotient at `p`. -/
def affineIntersectionMult (K : Type*) [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) : ℕ :=
  Module.finrank K (localIntersectionQuotient K p f g)

/-- Definitional unfolding of `affineIntersectionMult`. -/
theorem affineIntersectionMult_def (K : Type*) [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p f g = Module.finrank K (localIntersectionQuotient K p f g) := by rfl

/-- Whenever the local intersection quotient is finite-dimensional over `K`, the `ℕ∞`-valued
intersection length equals the `ℕ`-cast of `affineIntersectionMult`. -/
theorem affineIntersectionLength_eq_natCast {K : Type*} [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) [Module.Finite K (localIntersectionQuotient K p f g)] :
    affineIntersectionLength K p f g = (affineIntersectionMult K p f g : ℕ∞) := by
  rw [affineIntersectionLength_def, affineIntersectionMult_def, Module.length_eq_finrank]

end Definitions

section FinitenessAndTranslation
variable {K : Type*} [Field K]

private def translateStalkAlgEquiv (p : Fin 2 → K) :
    Localization.AtPrime (pointMaximalIdeal p) ≃ₐ[K]
      Localization.AtPrime (pointMaximalIdeal (0 : Fin 2 → K)) :=
  Localization.localAlgEquiv (pointMaximalIdeal p) (pointMaximalIdeal (0 : Fin 2 → K))
    (translatePointAlgEquiv p) (pointMaximalIdeal_comap_translatePointAlgEquiv p).symm

private lemma map_localIntersectionIdeal_translate (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) :
    (localIntersectionIdeal K p f g).map (translateStalkAlgEquiv p).toRingHom =
      localIntersectionIdeal K 0 (translatePointAlgEquiv p f) (translatePointAlgEquiv p g) := by
  have halg : ∀ h : MvPolynomial (Fin 2) K, translateStalkAlgEquiv p (algebraMap _ _ h) =
      algebraMap _ _ (translatePointAlgEquiv p h) := fun h ↦ by
    simp [translateStalkAlgEquiv, Localization.localAlgEquiv, Localization.localAlgHom,
      Localization.localRingEquiv, Localization.localRingHom]
  rw [localIntersectionIdeal, localIntersectionIdeal, Ideal.map_span]
  congr 1; ext x; simp [Set.mem_insert_iff, Set.mem_singleton_iff, ← halg]

private def localIntersectionQuotientTranslateAlgEquiv (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) :
    localIntersectionQuotient K p f g ≃ₐ[K]
      localIntersectionQuotient K 0 (translatePointAlgEquiv p f) (translatePointAlgEquiv p g) :=
  Ideal.quotientEquivAlg _ _ (translateStalkAlgEquiv p)
    (map_localIntersectionIdeal_translate p f g).symm

private lemma isRelPrime_map_algEquiv {A B : Type*} [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (e : A ≃ₐ[K] B) {x y : A} (hxy : IsRelPrime x y) : IsRelPrime (e x) (e y) := by
  intro d hdx hdy
  have hdx' : e.symm d ∣ x := by simpa using map_dvd e.symm.toRingHom hdx
  have hdy' : e.symm d ∣ y := by simpa using map_dvd e.symm.toRingHom hdy
  simpa using (hxy hdx' hdy').map e.toRingHom

private lemma exists_X_pow_mul_eval_zero_ne_zero {r : Polynomial K} (hr : r ≠ 0) :
    ∃ u : Polynomial K, r = Polynomial.X ^ r.natTrailingDegree * u ∧ u.eval 0 ≠ 0 := by
  obtain ⟨u, hu⟩ : Polynomial.X ^ r.natTrailingDegree ∣ r :=
    Polynomial.X_pow_dvd_iff.mpr fun k hk ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hr)
  have hdeg : u.natTrailingDegree = 0 := by
    have hmul := Polynomial.natTrailingDegree_mul
      (pow_ne_zero r.natTrailingDegree Polynomial.X_ne_zero) hu0
    rw [← hu, Polynomial.natTrailingDegree_X_pow] at hmul; omega
  exact ⟨u, hu, Polynomial.coeff_zero_eq_eval_zero u ▸
    (Polynomial.natTrailingDegree_eq_zero.mp hdeg).resolve_left hu0⟩

private lemma sup_pow_le_pow_sup_pow {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) :
    ∀ n u v : ℕ, u + v = n → (I₁ ⊔ I₂) ^ n ≤ I₁ ^ u ⊔ I₂ ^ v
  | 0, u, v, huv => by obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := (by omega); simp [Ideal.one_eq_top]
  | _ + 1, 0, _, _ => by simp [Ideal.one_eq_top]
  | _ + 1, _ + 1, 0, _ => by simp [Ideal.one_eq_top]
  | n + 1, u + 1, v + 1, huv => by
    rw [pow_succ', ← Submodule.add_eq_sup, add_mul, Submodule.add_eq_sup]
    refine sup_le ?_ ?_
    · refine (Ideal.mul_mono_right (sup_pow_le_pow_sup_pow I₁ I₂ n u (v + 1) (by omega))).trans ?_
      rw [← Submodule.add_eq_sup, mul_add, ← pow_succ', Submodule.add_eq_sup]
      exact sup_le_sup_left Ideal.mul_le_right _
    · refine (Ideal.mul_mono_right (sup_pow_le_pow_sup_pow I₁ I₂ n (u + 1) v (by omega))).trans ?_
      rw [← Submodule.add_eq_sup, mul_add, ← pow_succ', Submodule.add_eq_sup]
      exact sup_le_sup_right Ideal.mul_le_right _

private lemma exists_univariate_mem_span_of_isRelPrime_X0 {f g : MvPolynomial (Fin 2) K}
    (hfg : IsRelPrime f g) :
    ∃ r : Polynomial K, r ≠ 0 ∧ Polynomial.aeval (X 0) r ∈ Ideal.span {f, g} := by
  let R := Polynomial K; let _ : NormalizedGCDMonoid R := Nonempty.some inferInstance
  let F := FractionRing R; let e := Polynomial.Bivariate.equivMvPolynomial K
  let P : Polynomial R := e.symm f; let Q : Polynomial R := e.symm g
  have hPQ : IsRelPrime P Q := isRelPrime_map_algEquiv e.symm hfg
  by_cases hP : P = 0
  · have hQunit : IsUnit g := isRelPrime_zero_left.mp ((by simpa [P] using congrArg e hP) ▸ hfg)
    refine ⟨1, one_ne_zero, ?_⟩
    rw [map_one]; exact Ideal.mem_span_pair.mpr ⟨0, ↑hQunit.unit⁻¹, by simp⟩
  by_cases hQ : Q = 0
  · have hPunit : IsUnit f := isRelPrime_zero_right.mp ((by simpa [Q] using congrArg e hQ) ▸ hfg)
    refine ⟨1, one_ne_zero, ?_⟩
    rw [map_one]; exact Ideal.mem_span_pair.mpr ⟨↑hPunit.unit⁻¹, 0, by simp⟩
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hRelF : IsRelPrime (P.map (algebraMap R F)) (Q.map (algebraMap R F)) := by
    intro d hdP hdQ
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Polynomial.map_ne_zero_iff hinj |>.mpr hP) hdP
    let N : Polynomial R := IsLocalization.integerNormalization R⁰ d
    have hN0 : N ≠ 0 := fun h0 ↦ hd0 (IsFractionRing.integerNormalization_eq_zero_iff.mp h0)
    let D : Polynomial R := N.primPart
    have hDprim : D.IsPrimitive := Polynomial.isPrimitive_primPart N
    obtain ⟨b, hb, hbd⟩ := IsLocalization.integerNormalization_spec R⁰ d
    have hb0 : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hb)
    have hc0 : algebraMap R F N.content ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (Polynomial.content_eq_zero_iff.not.mpr hN0)
    have hNdecomp : N.map (algebraMap R F) =
        Polynomial.C (algebraMap R F N.content) * D.map (algebraMap R F) := by
      simpa [D] using congrArg (Polynomial.map (algebraMap R F)) N.eq_C_content_mul_primPart
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hbd
    have hd_eq : d = Polynomial.C ((algebraMap R F b)⁻¹ * algebraMap R F N.content) *
        D.map (algebraMap R F) := by
      calc d = Polynomial.C (algebraMap R F b)⁻¹ * (Polynomial.C (algebraMap R F b) * d) := by
              rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb0, Polynomial.C_1, one_mul]
        _ = Polynomial.C ((algebraMap R F b)⁻¹ * algebraMap R F N.content) *
              D.map (algebraMap R F) := by rw [← hbd, hNdecomp, ← mul_assoc, ← Polynomial.C_mul]
    have hDdvd : D.map (algebraMap R F) ∣ d := ⟨_, by rw [hd_eq, mul_comm]⟩
    have hDunit : IsUnit D := hPQ
      (hDprim.dvd_of_fraction_map_dvd_fraction_map (hDdvd.trans hdP))
      (hDprim.dvd_of_fraction_map_dvd_fraction_map (hDdvd.trans hdQ))
    rw [hd_eq]
    exact IsUnit.mul (Polynomial.isUnit_C.mpr ((mul_ne_zero (inv_ne_zero hb0) hc0).isUnit))
      ((Polynomial.mapRingHom (algebraMap R F)).isUnit_map hDunit)
  obtain ⟨A, B, hAB⟩ := isRelPrime_iff_isCoprime.mp hRelF
  let A' := IsLocalization.integerNormalization R⁰ A
  let B' := IsLocalization.integerNormalization R⁰ B
  obtain ⟨b₁, hb₁, hbA⟩ := IsLocalization.integerNormalization_spec R⁰ A
  obtain ⟨b₂, hb₂, hbB⟩ := IsLocalization.integerNormalization_spec R⁰ B
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hbA hbB
  have hEqR : (Polynomial.C (b₂ : R) * A') * P + (Polynomial.C (b₁ : R) * B') * Q =
      Polynomial.C ((b₁ : R) * (b₂ : R)) := by
    apply Polynomial.map_injective (algebraMap R F) hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    change Polynomial.C (algebraMap R F b₂) * (IsLocalization.integerNormalization R⁰ A).map _ * _ +
      Polynomial.C (algebraMap R F b₁) * (IsLocalization.integerNormalization R⁰ B).map _ * _ = _
    rw [hbA, hbB]
    calc Polynomial.C (algebraMap R F b₂) * (Polynomial.C (algebraMap R F b₁) * A) *
            P.map (algebraMap R F) +
          Polynomial.C (algebraMap R F b₁) * (Polynomial.C (algebraMap R F b₂) * B) *
            Q.map (algebraMap R F)
        = Polynomial.C (algebraMap R F b₁) * Polynomial.C (algebraMap R F b₂) *
            (A * P.map (algebraMap R F) + B * Q.map (algebraMap R F)) := by ring
      _ = Polynomial.C (algebraMap R F ((b₁ : R) * (b₂ : R))) := by
          rw [hAB, mul_one, ← Polynomial.C_mul, ← map_mul]
  have heC : e (Polynomial.C ((b₁ : R) * (b₂ : R))) = Polynomial.aeval (X 0) ((b₁ : R) * b₂) := by
    change (e.toAlgHom.comp Polynomial.CAlgHom) _ = Polynomial.aeval (X 0) _
    congr 1; apply Polynomial.algHom_ext; simp [e]
  refine ⟨(b₁ : R) * b₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
  rw [← heC, ← hEqR]
  refine Ideal.mem_span_pair.mpr
    ⟨e (Polynomial.C (b₂ : R) * A'), e (Polynomial.C (b₁ : R) * B'), ?_⟩
  simp [map_add, map_mul, P, Q, e.apply_symm_apply]

private lemma exists_univariate_mem_span_of_isRelPrime_X1 {f g : MvPolynomial (Fin 2) K}
    (hfg : IsRelPrime f g) :
    ∃ r : Polynomial K, r ≠ 0 ∧ Polynomial.aeval (X 1) r ∈ Ideal.span {f, g} := by
  let sw : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  obtain ⟨r, hr0, hr⟩ :=
    exists_univariate_mem_span_of_isRelPrime_X0 (isRelPrime_map_algEquiv sw hfg)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hr
  have hX : sw.symm (Polynomial.aeval (X 0) r) = Polynomial.aeval (X 1) r := by
    change (sw.symm.toAlgHom.comp (Polynomial.aeval (X 0))) r = Polynomial.aeval (X 1) r
    congr 1; apply Polynomial.algHom_ext; simp [sw]
  exact ⟨r, hr0, Ideal.mem_span_pair.mpr ⟨sw.symm a, sw.symm b,
    by simpa [map_add, map_mul, hX] using congrArg sw.symm hab⟩⟩

private lemma moduleFinite_quotient_pointMaximalIdeal_zero_pow (N : ℕ) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ pointMaximalIdeal (0 : Fin 2 → K) ^ N) := by
  classical
  let I₀ := pointMaximalIdeal (0 : Fin 2 → K); let mkA := Ideal.Quotient.mkₐ K (I₀ ^ N)
  let S : Finset (MvPolynomial (Fin 2) K ⧸ I₀ ^ N) :=
    (Finset.range N ×ˢ Finset.range N).image (fun ij ↦ mkA (X 0 ^ ij.1 * X 1 ^ ij.2))
  refine ⟨⟨S, eq_top_iff.mpr fun q _ ↦ ?_⟩⟩
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  change mkA h ∈ Submodule.span K ↑S; rw [h.as_sum, map_sum]; refine sum_mem fun d _ ↦ ?_
  have hmon : monomial d (h.coeff d) = h.coeff d • (X 0 ^ d 0 * X 1 ^ d 1) := by
    rw [monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two, C_mul']
  rw [hmon, map_smul]; refine Submodule.smul_mem _ _ ?_
  by_cases hd : d 0 < N ∧ d 1 < N
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(d 0, d 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hd.1, Finset.mem_range.mpr hd.2⟩,
        rfl⟩))
  · have hmem : X 0 ^ d 0 * X 1 ^ d 1 ∈ I₀ ^ N := by
      rcases not_and_or.mp hd with hd0 | hd1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.mp hd0)
        rw [hk, pow_add, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (by simp [I₀]) N)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.mp hd1)
        rw [hk, pow_add, ← mul_assoc, mul_comm (X 0 ^ d 0) (X 1 ^ N), mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (by simp [I₀]) N)
    change Ideal.Quotient.mk (I₀ ^ N) _ ∈ _
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem]; exact zero_mem _

private lemma maximalIdeal_localization_pointMaximalIdeal_zero :
    IsLocalRing.maximalIdeal (Localization.AtPrime (pointMaximalIdeal (0 : Fin 2 → K))) =
      Ideal.span {algebraMap (MvPolynomial (Fin 2) K) _ (X 0),
        algebraMap (MvPolynomial (Fin 2) K) _ (X 1)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  conv_lhs => arg 2; rw [pointMaximalIdeal_eq_span_X_sub_C 0]
  rw [Ideal.map_span]; congr 1; ext z
  simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hz ↦ hz ▸ ⟨X 0 - C 0, ⟨0, rfl⟩, by simp⟩)
    (fun hz ↦ hz ▸ ⟨X 1 - C 0, ⟨1, rfl⟩, by simp⟩)⟩
  rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i <;> simp

/-- Whenever `f` and `g` are relatively prime in `MvPolynomial (Fin 2) K`, their local
intersection algebra at `p` is finite-dimensional over `K`. -/
theorem finiteDimensional_localQuotient_of_isRelPrime (p : Fin 2 → K)
    {f g : MvPolynomial (Fin 2) K} (hfg : IsRelPrime f g) :
    FiniteDimensional K (localIntersectionQuotient K p f g) := by
  suffices h0 : ∀ {f₀ g₀ : MvPolynomial (Fin 2) K}, IsRelPrime f₀ g₀ →
      FiniteDimensional K (localIntersectionQuotient K 0 f₀ g₀) by
    have := h0 (isRelPrime_map_algEquiv (translatePointAlgEquiv p) hfg)
    exact Module.Finite.equiv (localIntersectionQuotientTranslateAlgEquiv p f g).symm.toLinearEquiv
  intro f₀ g₀ hfg₀
  obtain ⟨r₀, hr₀0, hr₀⟩ := exists_univariate_mem_span_of_isRelPrime_X0 hfg₀
  obtain ⟨r₁, hr₁0, hr₁⟩ := exists_univariate_mem_span_of_isRelPrime_X1 hfg₀
  obtain ⟨u₀, hu₀eq, hu₀0⟩ := exists_X_pow_mul_eval_zero_ne_zero hr₀0
  obtain ⟨u₁, hu₁eq, hu₁0⟩ := exists_X_pow_mul_eval_zero_ne_zero hr₁0
  let I₀ := pointMaximalIdeal (0 : Fin 2 → K); let O₀ := Localization.AtPrime I₀
  let J := localIntersectionIdeal K 0 f₀ g₀
  have hJspan : (Ideal.span {f₀, g₀}).map (algebraMap (MvPolynomial (Fin 2) K) O₀) = J := by
    dsimp only [O₀, I₀, J, localIntersectionIdeal]
    rw [Ideal.map_span]; congr 1; ext x; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hXpow : ∀ (i : Fin 2) (r u : Polynomial K),
      Polynomial.aeval (X i) r ∈ Ideal.span {f₀, g₀} → r = Polynomial.X ^ r.natTrailingDegree * u →
      u.eval 0 ≠ 0 → algebraMap (MvPolynomial (Fin 2) K) O₀ (X i) ^ r.natTrailingDegree ∈ J := by
    intro i r u hr hu hu0
    have hmem : algebraMap (MvPolynomial (Fin 2) K) O₀ (Polynomial.aeval (X i) r) ∈ J :=
      hJspan ▸ Ideal.mem_map_of_mem _ hr
    rw [hu, map_mul, map_pow, Polynomial.aeval_X, map_mul, map_pow] at hmem
    have hs : Polynomial.aeval (X i : MvPolynomial (Fin 2) K) u ∈ I₀.primeCompl := by
      change ¬ _ ∈ I₀; rw [mem_pointMaximalIdeal_iff]
      have hev : eval 0 (Polynomial.aeval (X i : MvPolynomial (Fin 2) K) u) = u.eval 0 := by
        change ((aeval (0 : Fin 2 → K)).comp
          (Polynomial.aeval (X i : MvPolynomial (Fin 2) K))) u = (Polynomial.aeval (0 : K)) u
        congr 1; apply Polynomial.algHom_ext; simp
      rwa [hev]
    rcases IsLocalization.map_units O₀ ⟨_, hs⟩ with ⟨v, hv⟩
    simpa [← hv] using J.mul_mem_right (↑v⁻¹ : O₀) hmem
  let N := r₀.natTrailingDegree + r₁.natTrailingDegree
  have hle : IsLocalRing.maximalIdeal O₀ ^ N ≤ J := by
    have hmax : IsLocalRing.maximalIdeal O₀ =
        Ideal.span {algebraMap (MvPolynomial (Fin 2) K) O₀ (X 0)} ⊔
          Ideal.span {algebraMap (MvPolynomial (Fin 2) K) O₀ (X 1)} := by
      dsimp only [O₀, I₀]
      rw [maximalIdeal_localization_pointMaximalIdeal_zero, ← Set.singleton_union, Ideal.span_union]
    rw [hmax]
    refine (sup_pow_le_pow_sup_pow _ _ N _ _ rfl).trans (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hXpow 0 r₀ u₀ hr₀ hu₀eq hu₀0
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hXpow 1 r₁ u₁ hr₁ hu₁eq hu₁0
  have : Module.Finite K (MvPolynomial (Fin 2) K ⧸ I₀ ^ N) :=
    moduleFinite_quotient_pointMaximalIdeal_zero_pow N
  have hpow_le : I₀ ^ N ≤ J.comap (algebraMap (MvPolynomial (Fin 2) K) O₀) := by
    dsimp only [O₀, I₀]
    rwa [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  let π : (MvPolynomial (Fin 2) K ⧸ I₀ ^ N) →ₐ[K] localIntersectionQuotient K 0 f₀ g₀ :=
    Ideal.Quotient.liftₐ (I₀ ^ N)
      ((Ideal.Quotient.mkₐ K J).comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) O₀))
      fun x hx ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (hpow_le hx)
  refine Module.Finite.of_surjective π.toLinearMap fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq I₀.primeCompl z
  rcases Ideal.Quotient.isUnit_mk_pow_of_notMem (I := I₀) (n := N) s.property with ⟨u, hu⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : MvPolynomial (Fin 2) K ⧸ I₀ ^ N)
  have hbs : b * (s : MvPolynomial (Fin 2) K) - 1 ∈ I₀ ^ N := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hb, ← hu]; simp
  refine ⟨Ideal.Quotient.mk (I₀ ^ N) (b * a), ?_⟩
  change Ideal.Quotient.mk J (algebraMap _ O₀ (b * a)) =
    Ideal.Quotient.mk J (IsLocalization.mk' O₀ a s)
  rw [Ideal.Quotient.eq]
  have hdiff : algebraMap (MvPolynomial (Fin 2) K) O₀ (b * a) - IsLocalization.mk' O₀ a s =
      algebraMap _ O₀ (b * (s : MvPolynomial (Fin 2) K) - 1) * IsLocalization.mk' O₀ a s := by
    simp only [map_sub, map_mul, map_one, sub_mul, one_mul, mul_assoc, IsLocalization.mk'_spec']
  exact hdiff ▸ J.mul_mem_right _ (hpow_le hbs)

/-- Under `IsRelPrime f g`, the `ℕ∞`-valued intersection length agrees with the `ℕ`-cast of
`affineIntersectionMult`. -/
theorem affineIntersectionLength_eq_natCast_of_isRelPrime (p : Fin 2 → K)
    {f g : MvPolynomial (Fin 2) K} (hfg : IsRelPrime f g) :
    affineIntersectionLength K p f g = (affineIntersectionMult K p f g : ℕ∞) := by
  have := finiteDimensional_localQuotient_of_isRelPrime p hfg
  exact affineIntersectionLength_eq_natCast p f g

end FinitenessAndTranslation

/-- When two curves share the component `X 0 = 0` at the origin, the local intersection algebra
has infinite `K`-module length `⊤`. -/
theorem affineIntersectionLength_X_zero_self (K : Type*) [Field K] :
    affineIntersectionLength K 0 (X 0) (X 0) = ⊤ := by
  let I₀ := pointMaximalIdeal (0 : Fin 2 → K); let O₀ := Localization.AtPrime I₀
  let J := localIntersectionIdeal K 0 (X 0) (X 0)
  let ι : Polynomial K →ₐ[K] localIntersectionQuotient K 0 (X 0) (X 0) :=
    (Ideal.Quotient.mkₐ K J).comp ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) O₀).comp
      (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K)))
  have hinj : Function.Injective ι.toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro P hP
    have hmem : algebraMap (MvPolynomial (Fin 2) K) O₀
        (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) P) ∈ J :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hP
    have hJ : J = Ideal.span {algebraMap (MvPolynomial (Fin 2) K) O₀ (X 0)} := by
      dsimp only [O₀, I₀, J, localIntersectionIdeal]; simp
    rw [hJ, Ideal.mem_span_singleton] at hmem; obtain ⟨q, hq⟩ := hmem
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq I₀.primeCompl q
    have hmul : algebraMap (MvPolynomial (Fin 2) K) O₀
        ((s : MvPolynomial (Fin 2) K) * Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) P) =
        algebraMap (MvPolynomial (Fin 2) K) O₀ (X 0 * a) := by
      calc algebraMap (MvPolynomial (Fin 2) K) O₀
            ((s : MvPolynomial (Fin 2) K) * Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) P)
          = (algebraMap (MvPolynomial (Fin 2) K) O₀ (X 0) * IsLocalization.mk' O₀ a s) *
              algebraMap (MvPolynomial (Fin 2) K) O₀ (s : MvPolynomial (Fin 2) K) := by
            rw [map_mul, mul_comm, hq]
        _ = algebraMap (MvPolynomial (Fin 2) K) O₀ (X 0 * a) := by
            rw [mul_assoc, IsLocalization.mk'_spec, map_mul]
    have hEq : (s : MvPolynomial (Fin 2) K) * Polynomial.aeval (X 1) P = X 0 * a :=
      IsLocalization.injective O₀ I₀.primeCompl_le_nonZeroDivisors hmul
    let evY : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![0, Polynomial.X]
    have hevEq := congrArg evY hEq
    have hevP : evY (Polynomial.aeval (X 1) P) = P := by
      change (evY.comp (Polynomial.aeval (X 1))) P = AlgHom.id K (Polynomial K) P
      congr 1; apply Polynomial.algHom_ext; simp [evY]
    have hevs0 : evY (s : MvPolynomial (Fin 2) K) ≠ 0 := fun hs0 ↦ by
      have hs0' : eval (0 : Fin 2 → K) (s : MvPolynomial (Fin 2) K) = 0 := by
        have hcomp : ((Polynomial.aeval (0 : K)).comp evY) (s : MvPolynomial (Fin 2) K) =
            aeval (0 : Fin 2 → K) (s : MvPolynomial (Fin 2) K) := by
          congr 1; ext i; fin_cases i <;> simp [evY]
        simpa [hs0] using hcomp.symm
      exact s.property (mem_pointMaximalIdeal_iff.mpr hs0')
    rw [map_mul, map_mul, hevP, show evY (X 0) = 0 by simp [evY], zero_mul] at hevEq
    exact (mul_eq_zero.mp hevEq).resolve_left hevs0
  have hlenK : Module.length K (Polynomial K) = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]; intro n
    let Jn : Ideal (Polynomial K) := Ideal.span {(Polynomial.X : Polynomial K) ^ n}
    have : Module.Finite K (Polynomial K ⧸ Jn) := (Polynomial.monic_X_pow n).finite_quotient
    have hfn : Module.length K (Polynomial K ⧸ Jn) = n := by
      rw [Module.length_eq_finrank, finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]
    exact hfn ▸ Module.length_le_of_surjective (Ideal.Quotient.mkₐ K Jn).toLinearMap
      Ideal.Quotient.mk_surjective
  rw [affineIntersectionLength_def, ← top_le_iff, ← hlenK]
  exact Module.length_le_of_injective ι.toLinearMap hinj

/-! ### 3. Fulton's basic properties of local intersection multiplicity -/

section FultonProperties
variable {K : Type*} [Field K]

/-- Coordinate translation invariance of `affineIntersectionLength`. -/
theorem affineIntersectionLength_translate (p : Fin 2 → K) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionLength K p f g =
      affineIntersectionLength K 0 (translatePointAlgEquiv p f) (translatePointAlgEquiv p g) := by
  rw [affineIntersectionLength_def, affineIntersectionLength_def]
  exact (localIntersectionQuotientTranslateAlgEquiv p f g).toLinearEquiv.length_eq

/-- Coordinate translation invariance of `affineIntersectionMult`. -/
theorem affineIntersectionMult_translate (p : Fin 2 → K) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p f g =
      affineIntersectionMult K 0 (translatePointAlgEquiv p f) (translatePointAlgEquiv p g) := by
  rw [affineIntersectionMult_def, affineIntersectionMult_def]
  exact (localIntersectionQuotientTranslateAlgEquiv p f g).toLinearEquiv.finrank_eq

/-- Symmetry of `affineIntersectionLength` in `f` and `g`. -/
theorem affineIntersectionLength_comm (p : Fin 2 → K) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionLength K p f g = affineIntersectionLength K p g f := by
  have hEq : localIntersectionIdeal K p f g = localIntersectionIdeal K p g f := by
    simp [localIntersectionIdeal, Set.pair_comm]
  rw [affineIntersectionLength_def, affineIntersectionLength_def]
  exact (Ideal.quotientEquivAlgOfEq K hEq).toLinearEquiv.length_eq

/-- Symmetry of `affineIntersectionMult` in `f` and `g`. -/
theorem affineIntersectionMult_comm (p : Fin 2 → K) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p f g = affineIntersectionMult K p g f := by
  have hEq : localIntersectionIdeal K p f g = localIntersectionIdeal K p g f := by
    simp [localIntersectionIdeal, Set.pair_comm]
  rw [affineIntersectionMult_def, affineIntersectionMult_def]
  exact (Ideal.quotientEquivAlgOfEq K hEq).toLinearEquiv.finrank_eq

private lemma localIntersectionIdeal_eq_top_of_eval_ne_zero {p : Fin 2 → K}
    {f g : MvPolynomial (Fin 2) K} (h : eval p f ≠ 0 ∨ eval p g ≠ 0) :
    localIntersectionIdeal K p f g = ⊤ := by
  have hleft : ∀ {a b : MvPolynomial (Fin 2) K}, eval p a ≠ 0 →
      localIntersectionIdeal K p a b = ⊤ := fun {a b} ha ↦ by
    rcases IsLocalization.map_units (Localization.AtPrime (pointMaximalIdeal p))
      (⟨a, fun hm ↦ ha (mem_pointMaximalIdeal_iff.mp hm)⟩ : (pointMaximalIdeal p).primeCompl)
      with ⟨u, hu⟩
    rw [Ideal.eq_top_iff_one]
    simpa [← hu] using (localIntersectionIdeal K p a b).mul_mem_left
      (↑u⁻¹) (Ideal.subset_span (Set.mem_insert _ _))
  rcases h with hf | hg
  · exact hleft hf
  · simpa [localIntersectionIdeal, Set.pair_comm] using hleft (b := f) hg

/-- If either `f` or `g` does not vanish at `p`, their local intersection length at `p` is `0`. -/
theorem affineIntersectionLength_eq_zero_of_eval_ne_zero {p : Fin 2 → K}
    {f g : MvPolynomial (Fin 2) K} (h : eval p f ≠ 0 ∨ eval p g ≠ 0) :
    affineIntersectionLength K p f g = 0 := by
  have : Subsingleton (localIntersectionQuotient K p f g) :=
    Ideal.Quotient.subsingleton_iff.mpr (localIntersectionIdeal_eq_top_of_eval_ne_zero h)
  rw [affineIntersectionLength_def, Module.length_eq_zero]

/-- If either `f` or `g` does not vanish at `p`, `affineIntersectionMult K p f g = 0`. -/
theorem affineIntersectionMult_eq_zero_of_eval_ne_zero {p : Fin 2 → K}
    {f g : MvPolynomial (Fin 2) K} (h : eval p f ≠ 0 ∨ eval p g ≠ 0) :
    affineIntersectionMult K p f g = 0 := by
  have : Subsingleton (localIntersectionQuotient K p f g) :=
    Ideal.Quotient.subsingleton_iff.mpr (localIntersectionIdeal_eq_top_of_eval_ne_zero h)
  rw [affineIntersectionMult_def, Module.finrank_zero_of_subsingleton]

private def evalStalkAlgHom (p : Fin 2 → K) :
    Localization.AtPrime (pointMaximalIdeal p) →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (pointMaximalIdeal p).primeCompl) (f := aeval p) fun s ↦
    isUnit_iff_ne_zero.mpr fun hs0 ↦ s.property (mem_pointMaximalIdeal_iff.mpr hs0)

/-- For relatively prime `f` and `g`, `0 < affineIntersectionMult K p f g` holds if and only if
both `f` and `g` vanish at `p`. -/
theorem affineIntersectionMult_pos_iff_of_isRelPrime {p : Fin 2 → K}
    {f g : MvPolynomial (Fin 2) K} (hfg : IsRelPrime f g) :
    0 < affineIntersectionMult K p f g ↔ eval p f = 0 ∧ eval p g = 0 := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hf, hg⟩ ↦ ?_⟩
  · by_contra hnot; rw [not_and_or, ← ne_eq, ← ne_eq] at hnot
    exact hpos.ne' (affineIntersectionMult_eq_zero_of_eval_ne_zero hnot)
  · have := finiteDimensional_localQuotient_of_isRelPrime p hfg
    let π : localIntersectionQuotient K p f g →ₐ[K] K :=
      Ideal.Quotient.liftₐ (localIntersectionIdeal K p f g) (evalStalkAlgHom p) fun x hx ↦ by
        refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero _)
          (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hx
        rcases hy with rfl | rfl <;> simpa [evalStalkAlgHom, IsLocalization.lift_eq] using ‹_›
    have : Nontrivial (localIntersectionQuotient K p f g) := RingHom.domain_nontrivial π.toRingHom
    rw [affineIntersectionMult_def]; exact Module.finrank_pos

/-- Ideal-shear invariance on the right: adding a polynomial multiple of `f` to `g` preserves
`affineIntersectionMult`. -/
theorem affineIntersectionMult_add_mul_right (p : Fin 2 → K)
    (f g h : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p f (g + h * f) = affineIntersectionMult K p f g := by
  have hEq : localIntersectionIdeal K p f (g + h * f) = localIntersectionIdeal K p f g := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · rw [map_add, map_mul]
        exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    · rintro _ (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have h1 : algebraMap _ (Localization.AtPrime (pointMaximalIdeal p)) (g + h * f) ∈
            localIntersectionIdeal K p f (g + h * f) :=
          Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have h2 : algebraMap _ (Localization.AtPrime (pointMaximalIdeal p)) (h * f) ∈
            localIntersectionIdeal K p f (g + h * f) := by
          rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        simpa [map_add] using Ideal.sub_mem _ h1 h2
  rw [affineIntersectionMult_def, affineIntersectionMult_def]
  exact (Ideal.quotientEquivAlgOfEq K hEq).toLinearEquiv.finrank_eq

/-- Ideal-shear invariance on the left: adding a polynomial multiple of `g` to `f` preserves
`affineIntersectionMult`. -/
theorem affineIntersectionMult_add_mul_left (p : Fin 2 → K)
    (f g h : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p (f + h * g) g = affineIntersectionMult K p f g := by
  rw [affineIntersectionMult_comm, affineIntersectionMult_add_mul_right,
    affineIntersectionMult_comm]

/-- Multiplying `f` by a polynomial nonvanishing at `p` preserves `affineIntersectionMult`. -/
theorem affineIntersectionMult_mul_of_eval_ne_zero_left {p : Fin 2 → K}
    {u : MvPolynomial (Fin 2) K} (hu : eval p u ≠ 0) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p (u * f) g = affineIntersectionMult K p f g := by
  rcases IsLocalization.map_units (Localization.AtPrime (pointMaximalIdeal p))
    (⟨u, fun hm ↦ hu (mem_pointMaximalIdeal_iff.mp hm)⟩ : (pointMaximalIdeal p).primeCompl)
    with ⟨v, hv⟩
  have hEq : localIntersectionIdeal K p (u * f) g = localIntersectionIdeal K p f g := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ (rfl | rfl)
      · rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rintro _ (rfl | rfl)
      · have hmem : algebraMap _ (Localization.AtPrime (pointMaximalIdeal p)) (u * f) ∈
            localIntersectionIdeal K p (u * f) g := Ideal.subset_span (Set.mem_insert _ _)
        rw [map_mul, ← hv] at hmem; simpa using Ideal.mul_mem_left _ (↑v⁻¹) hmem
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [affineIntersectionMult_def, affineIntersectionMult_def]
  exact (Ideal.quotientEquivAlgOfEq K hEq).toLinearEquiv.finrank_eq

/-- Multiplying `g` by a polynomial nonvanishing at `p` preserves `affineIntersectionMult`. -/
theorem affineIntersectionMult_mul_of_eval_ne_zero_right {p : Fin 2 → K}
    {u : MvPolynomial (Fin 2) K} (hu : eval p u ≠ 0) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p f (u * g) = affineIntersectionMult K p f g := by
  rw [affineIntersectionMult_comm, affineIntersectionMult_mul_of_eval_ne_zero_left hu,
    affineIntersectionMult_comm]

/-- Nonzero scalar invariance of `affineIntersectionMult` in the left argument. -/
theorem affineIntersectionMult_C_mul_left (p : Fin 2 → K) {c : K} (hc : c ≠ 0)
    (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p (C c * f) g = affineIntersectionMult K p f g :=
  affineIntersectionMult_mul_of_eval_ne_zero_left (by simpa using hc) f g

/-- Nonzero scalar invariance of `affineIntersectionMult` in the right argument. -/
theorem affineIntersectionMult_C_mul_right (p : Fin 2 → K) {c : K} (hc : c ≠ 0)
    (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p f (C c * g) = affineIntersectionMult K p f g :=
  affineIntersectionMult_mul_of_eval_ne_zero_right (by simpa using hc) f g

@[simp]
theorem affineIntersectionMult_neg_left (p : Fin 2 → K) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p (-f) g = affineIntersectionMult K p f g := by
  simpa using affineIntersectionMult_C_mul_left p (c := (-1 : K)) (neg_ne_zero.mpr one_ne_zero) f g

@[simp]
theorem affineIntersectionMult_neg_right (p : Fin 2 → K) (f g : MvPolynomial (Fin 2) K) :
    affineIntersectionMult K p f (-g) = affineIntersectionMult K p f g := by
  simpa using affineIntersectionMult_C_mul_right p (c := (-1 : K)) (neg_ne_zero.mpr one_ne_zero) f g

private lemma mem_span_singleton_stalk_of_mul_mem_of_isRelPrime (p : Fin 2 → K)
    {f g₁ : MvPolynomial (Fin 2) K} (hg₁ : IsRelPrime f g₁)
    {z : Localization.AtPrime (pointMaximalIdeal p)}
    (hz : algebraMap _ _ g₁ * z ∈
      Ideal.span {algebraMap _ (Localization.AtPrime (pointMaximalIdeal p)) f}) :
    z ∈ Ideal.span {algebraMap _ (Localization.AtPrime (pointMaximalIdeal p)) f} := by
  let I := pointMaximalIdeal p; let O_p := Localization.AtPrime I
  rw [Ideal.mem_span_singleton] at hz ⊢; obtain ⟨q, hq⟩ := hz
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq I.primeCompl z
  obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq I.primeCompl q
  have hmul : algebraMap (MvPolynomial (Fin 2) K) O_p ((t : MvPolynomial (Fin 2) K) * g₁ * a) =
      algebraMap (MvPolynomial (Fin 2) K) O_p ((s : MvPolynomial (Fin 2) K) * f * b) := by
    have hs := IsLocalization.mk'_spec' O_p a s; have ht := IsLocalization.mk'_spec' O_p b t
    calc algebraMap _ O_p ((t : MvPolynomial (Fin 2) K) * g₁ * a)
        = algebraMap _ O_p (t : MvPolynomial (Fin 2) K) *
            algebraMap _ O_p (s : MvPolynomial (Fin 2) K) *
            (algebraMap _ O_p g₁ * IsLocalization.mk' O_p a s) := by simp only [map_mul, ← hs]; ring
      _ = algebraMap _ O_p (s : MvPolynomial (Fin 2) K) * algebraMap _ O_p f *
            (algebraMap _ O_p (t : MvPolynomial (Fin 2) K) * IsLocalization.mk' O_p b t) := by
          rw [hq]; ring
      _ = algebraMap _ O_p ((s : MvPolynomial (Fin 2) K) * f * b) := by
          rw [ht]; simp [map_mul, mul_assoc]
  have hEq : (t : MvPolynomial (Fin 2) K) * g₁ * a = (s : MvPolynomial (Fin 2) K) * f * b :=
    IsLocalization.injective O_p I.primeCompl_le_nonZeroDivisors hmul
  obtain ⟨c, hc⟩ := hg₁.dvd_of_dvd_mul_left
    (⟨(s : MvPolynomial (Fin 2) K) * b, by linear_combination hEq⟩ :
      f ∣ g₁ * ((t : MvPolynomial (Fin 2) K) * a))
  refine ⟨IsLocalization.mk' O_p c (t * s), ?_⟩
  apply (IsLocalization.map_units O_p (t * s)).mul_right_inj.mp
  have hts : algebraMap (MvPolynomial (Fin 2) K) O_p
      ((t * s : I.primeCompl) : MvPolynomial (Fin 2) K) =
      algebraMap _ O_p (t : MvPolynomial (Fin 2) K) *
        algebraMap _ O_p (s : MvPolynomial (Fin 2) K) := by rw [Submonoid.coe_mul, map_mul]
  calc algebraMap (MvPolynomial (Fin 2) K) O_p ((t * s : I.primeCompl) : MvPolynomial (Fin 2) K) *
          IsLocalization.mk' O_p a s
      = algebraMap _ O_p ((t : MvPolynomial (Fin 2) K) * a) := by
          rw [hts, mul_assoc, IsLocalization.mk'_spec', map_mul]
    _ = algebraMap _ O_p f *
          (algebraMap _ O_p ((t * s : I.primeCompl) : MvPolynomial (Fin 2) K) *
            IsLocalization.mk' O_p c (t * s)) := by rw [IsLocalization.mk'_spec', hc, map_mul]
    _ = algebraMap _ O_p ((t * s : I.primeCompl) : MvPolynomial (Fin 2) K) *
          (algebraMap _ O_p f * IsLocalization.mk' O_p c (t * s)) := by ring

/-- Product additivity on the right: for `f` relatively prime to `g₁ * g₂`,
`affineIntersectionMult K p f (g₁ * g₂) = affineIntersectionMult K p f g₁ +
affineIntersectionMult K p f g₂`. -/
theorem affineIntersectionMult_mul_right (p : Fin 2 → K) {f g₁ g₂ : MvPolynomial (Fin 2) K}
    (hfg : IsRelPrime f (g₁ * g₂)) :
    affineIntersectionMult K p f (g₁ * g₂) =
      affineIntersectionMult K p f g₁ + affineIntersectionMult K p f g₂ := by
  have hg₁ : IsRelPrime f g₁ := hfg.of_mul_right_left
  have : FiniteDimensional K (localIntersectionQuotient K p f (g₁ * g₂)) :=
    finiteDimensional_localQuotient_of_isRelPrime p hfg
  let J₁₂ := localIntersectionIdeal K p f (g₁ * g₂)
  let J₁ := localIntersectionIdeal K p f g₁; let J₂ := localIntersectionIdeal K p f g₂
  have hle : J₁₂ ≤ J₁ := by
    refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [map_mul]; exact J₁.mul_mem_right _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let μ : Localization.AtPrime (pointMaximalIdeal p) →ₗ[K]
      localIntersectionQuotient K p f (g₁ * g₂) :=
    (J₁₂.restrictScalars K).mkQ.comp
      (LinearMap.mulLeft K (algebraMap (MvPolynomial (Fin 2) K) _ g₁))
  let W : Submodule K (localIntersectionQuotient K p f (g₁ * g₂)) :=
    (J₁.restrictScalars K).map (J₁₂.restrictScalars K).mkQ
  have hrange : LinearMap.range μ = W := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, J₁.mul_mem_right x
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), rfl⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hy; refine ⟨v, ?_⟩
      change Ideal.Quotient.mk J₁₂ (algebraMap _ _ g₁ * v) = Ideal.Quotient.mk J₁₂ y
      rw [Ideal.Quotient.eq]
      exact (show algebraMap (MvPolynomial (Fin 2) K)
          (Localization.AtPrime (pointMaximalIdeal p)) g₁ * v - y =
          -(u * algebraMap _ _ f) by linear_combination huv) ▸
        J₁₂.neg_mem (J₁₂.mul_mem_left u (Ideal.subset_span (Set.mem_insert _ _)))
  have hker : LinearMap.ker μ = J₂.restrictScalars K := by
    ext x; change Ideal.Quotient.mk J₁₂ (algebraMap _ _ g₁ * x) = 0 ↔ x ∈ J₂
    rw [Ideal.Quotient.eq_zero_iff_mem]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hx; rw [map_mul] at huv
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
        (mem_span_singleton_stalk_of_mul_mem_of_isRelPrime p hg₁ (z := x - v * algebraMap _ _ g₂)
          (Ideal.mem_span_singleton.mpr ⟨u, by linear_combination -huv⟩))
      exact Ideal.mem_span_pair.mpr ⟨w, v, by linear_combination -hw⟩
    · obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hx
      exact Ideal.mem_span_pair.mpr ⟨algebraMap _ _ g₁ * u, v, by
        rw [map_mul]; linear_combination algebraMap _ _ g₁ * huv⟩
  have eqW : localIntersectionQuotient K p f g₂ ≃ₗ[K] W :=
    ((Submodule.quotEquivOfEq _ _ hker).symm.trans μ.quotKerEquivRange).trans
      (LinearEquiv.ofEq _ _ hrange)
  have eqQuot : (localIntersectionQuotient K p f (g₁ * g₂) ⧸ W) ≃ₗ[K]
      localIntersectionQuotient K p f g₁ :=
    Submodule.quotientQuotientEquivQuotient (J₁₂.restrictScalars K) (J₁.restrictScalars K) hle
  have hsum := Submodule.finrank_quotient_add_finrank W
  rw [eqQuot.finrank_eq, ← eqW.finrank_eq] at hsum
  simpa [affineIntersectionMult_def] using hsum.symm

/-- Product additivity on the left: for `f₁ * f₂` relatively prime to `g`,
`affineIntersectionMult K p (f₁ * f₂) g = affineIntersectionMult K p f₁ g +
affineIntersectionMult K p f₂ g`. -/
theorem affineIntersectionMult_mul_left (p : Fin 2 → K) {f₁ f₂ g : MvPolynomial (Fin 2) K}
    (hfg : IsRelPrime (f₁ * f₂) g) :
    affineIntersectionMult K p (f₁ * f₂) g =
      affineIntersectionMult K p f₁ g + affineIntersectionMult K p f₂ g := by
  rw [affineIntersectionMult_comm, affineIntersectionMult_mul_right p hfg.symm,
    affineIntersectionMult_comm p g f₁, affineIntersectionMult_comm p g f₂]

/-- Finite-product additivity on the right under `IsRelPrime f (∏ i ∈ s, g i)`. -/
theorem affineIntersectionMult_prod_right {ι : Type*} (p : Fin 2 → K)
    (f : MvPolynomial (Fin 2) K) (s : Finset ι) (g : ι → MvPolynomial (Fin 2) K)
    (hfg : IsRelPrime f (∏ i ∈ s, g i)) :
    affineIntersectionMult K p f (∏ i ∈ s, g i) =
      ∑ i ∈ s, affineIntersectionMult K p f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using affineIntersectionMult_eq_zero_of_eval_ne_zero (p := p) (f := f) (g := 1)
      (Or.inr (by simp))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hfg ⊢
    rw [affineIntersectionMult_mul_right p hfg, Finset.sum_insert ha, ih hfg.of_mul_right_right]
end FultonProperties

/-! ### 4. Jacobian transverse intersection criterion -/

section Jacobian
variable {K : Type*} [Field K]

private lemma sub_linear_mem_pointMaximalIdeal_zero_sq (h : MvPolynomial (Fin 2) K) :
    h - C (eval 0 h) - C (eval 0 (pderiv 0 h)) * X 0 - C (eval 0 (pderiv 1 h)) * X 1 ∈
      pointMaximalIdeal (0 : Fin 2 → K) ^ 2 := by
  let I₀ := pointMaximalIdeal (0 : Fin 2 → K)
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    exact (show (f + g) - C (eval 0 (f + g)) - C (eval 0 (pderiv 0 (f + g))) * X 0 -
        C (eval 0 (pderiv 1 (f + g))) * X 1 =
        (f - C (eval 0 f) - C (eval 0 (pderiv 0 f)) * X 0 - C (eval 0 (pderiv 1 f)) * X 1) +
        (g - C (eval 0 g) - C (eval 0 (pderiv 0 g)) * X 0 - C (eval 0 (pderiv 1 g)) * X 1) by
      simp only [map_add]; ring) ▸ (I₀ ^ 2).add_mem hf hg
  | mul_X f i _ =>
    have hfI : f - C (eval 0 f) ∈ I₀ := by simp [I₀]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hEq : f * X 0 - C (eval 0 (f * X 0)) - C (eval 0 (pderiv 0 (f * X 0))) * X 0 -
          C (eval 0 (pderiv 1 (f * X 0))) * X 1 = (f - C (eval 0 f)) * X 0 := by
        simp [Derivation.leibniz, pderiv_X]; ring
      rw [hEq, sq]; exact Ideal.mul_mem_mul hfI (by simp)
    · have hEq : f * X 1 - C (eval 0 (f * X 1)) - C (eval 0 (pderiv 0 (f * X 1))) * X 0 -
          C (eval 0 (pderiv 1 (f * X 1))) * X 1 = (f - C (eval 0 f)) * X 1 := by
        simp [Derivation.leibniz, pderiv_X]; ring
      rw [hEq, sq]; exact Ideal.mul_mem_mul hfI (by simp)

private def stalkQuotMaximalAlgEquiv (p : Fin 2 → K) :
    (Localization.AtPrime (pointMaximalIdeal p) ⧸
      IsLocalRing.maximalIdeal (Localization.AtPrime (pointMaximalIdeal p))) ≃ₐ[K] K := by
  have hker : RingHom.ker (evalStalkAlgHom p).toRingHom =
      IsLocalRing.maximalIdeal (Localization.AtPrime (pointMaximalIdeal p)) := by
    ext z; obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (pointMaximalIdeal p).primeCompl z
    rw [RingHom.mem_ker,
      IsLocalization.AtPrime.mk'_mem_maximal_iff
        (Localization.AtPrime (pointMaximalIdeal p)) (pointMaximalIdeal p),
      mem_pointMaximalIdeal_iff]
    change evalStalkAlgHom p (IsLocalization.mk' _ a s) = 0 ↔ eval p a = 0
    simp only [evalStalkAlgHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_mk',
      Units.mul_left_eq_zero]; rfl
  exact (Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := evalStalkAlgHom p) fun c ↦
      ⟨algebraMap K _ c, (evalStalkAlgHom p).commutes c⟩)

private def jacobianZeroQuotAlgEquiv {p : Fin 2 → K} {f g : MvPolynomial (Fin 2) K}
    (hf : eval p f = 0) (hg : eval p g = 0)
    (hjac : eval p (pderiv 0 f) * eval p (pderiv 1 g) -
      eval p (pderiv 1 f) * eval p (pderiv 0 g) ≠ 0) :
    localIntersectionQuotient K p f g ≃ₐ[K] K := by
  classical
  let f₀ := translatePointAlgEquiv p f; let g₀ := translatePointAlgEquiv p g
  have hf₀ : eval 0 f₀ = 0 := (eval_zero_translatePointAlgEquiv p f).trans hf
  have hg₀ : eval 0 g₀ = 0 := (eval_zero_translatePointAlgEquiv p g).trans hg
  have hjac₀ : eval 0 (pderiv 0 f₀) * eval 0 (pderiv 1 g₀) -
      eval 0 (pderiv 1 f₀) * eval 0 (pderiv 0 g₀) ≠ 0 := by
    rwa [eval_zero_pderiv_translatePointAlgEquiv, eval_zero_pderiv_translatePointAlgEquiv,
      eval_zero_pderiv_translatePointAlgEquiv, eval_zero_pderiv_translatePointAlgEquiv]
  let I₀ := pointMaximalIdeal (0 : Fin 2 → K); let O₀ := Localization.AtPrime I₀
  let J := localIntersectionIdeal K 0 f₀ g₀; let 𝔪 := IsLocalRing.maximalIdeal O₀
  let a₀₀ := eval 0 (pderiv 0 f₀); let a₀₁ := eval 0 (pderiv 1 f₀)
  let a₁₀ := eval 0 (pderiv 0 g₀); let a₁₁ := eval 0 (pderiv 1 g₀)
  let Δ := a₀₀ * a₁₁ - a₀₁ * a₁₀
  let rf := f₀ - C a₀₀ * X 0 - C a₀₁ * X 1; let rg := g₀ - C a₁₀ * X 0 - C a₁₁ * X 1
  have hrf : rf ∈ I₀ ^ 2 := by
    have h := sub_linear_mem_pointMaximalIdeal_zero_sq f₀; rwa [hf₀, map_zero, sub_zero] at h
  have hrg : rg ∈ I₀ ^ 2 := by
    have h := sub_linear_mem_pointMaximalIdeal_zero_sq g₀; rwa [hg₀, map_zero, sub_zero] at h
  have hX0 : X 0 ∈ Ideal.span {f₀, g₀} ⊔ I₀ ^ 2 := by
    have hid : (X 0 : MvPolynomial (Fin 2) K) =
        (C (Δ⁻¹ * a₁₁) * f₀ - C (Δ⁻¹ * a₀₁) * g₀) - (C (Δ⁻¹ * a₁₁) * rf - C (Δ⁻¹ * a₀₁) * rg) := by
      rw [← mul_one (X 0 : MvPolynomial (Fin 2) K), ← map_one C, ← inv_mul_cancel₀ hjac₀]
      simp only [Δ, rf, rg, map_mul, map_sub]; ring
    rw [hid]
    exact Submodule.sub_mem_sup
      (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ <| Ideal.subset_span <| Set.mem_insert_of_mem _ <|
          Set.mem_singleton _))
      (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hrf) (Ideal.mul_mem_left _ _ hrg))
  have hX1 : X 1 ∈ Ideal.span {f₀, g₀} ⊔ I₀ ^ 2 := by
    have hid : (X 1 : MvPolynomial (Fin 2) K) =
        (C (Δ⁻¹ * a₀₀) * g₀ - C (Δ⁻¹ * a₁₀) * f₀) - (C (Δ⁻¹ * a₀₀) * rg - C (Δ⁻¹ * a₁₀) * rf) := by
      rw [← mul_one (X 1 : MvPolynomial (Fin 2) K), ← map_one C, ← inv_mul_cancel₀ hjac₀]
      simp only [Δ, rf, rg, map_mul, map_sub]; ring
    rw [hid]
    exact Submodule.sub_mem_sup
      (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ <| Ideal.subset_span <|
          Set.mem_insert_of_mem _ <| Set.mem_singleton _)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))
      (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hrg) (Ideal.mul_mem_left _ _ hrf))
  have hI₀le : I₀ ≤ Ideal.span {f₀, g₀} ⊔ I₀ ^ 2 := by
    conv_lhs => dsimp only [I₀]; rw [pointMaximalIdeal_eq_span_X_sub_C 0]
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · simpa using hX0
    · simpa using hX1
  have h𝔪le : 𝔪 ≤ J ⊔ 𝔪 • 𝔪 := by
    have hmap := Ideal.map_mono (f := algebraMap (MvPolynomial (Fin 2) K) O₀) hI₀le
    dsimp only [O₀, I₀, 𝔪, J, localIntersectionIdeal] at hmap ⊢
    rw [Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_sup, Ideal.map_pow,
      Localization.AtPrime.map_eq_maximalIdeal, sq, ← Ideal.smul_eq_mul, Ideal.map_span] at hmap
    refine hmap.trans (sup_le_sup_right (Ideal.span_mono ?_) _)
    rintro _ ⟨y, rfl | rfl, rfl⟩ <;> simp
  have h𝔪FG : 𝔪.FG := ⟨{algebraMap (MvPolynomial (Fin 2) K) O₀ (X 0),
      algebraMap (MvPolynomial (Fin 2) K) O₀ (X 1)}, by
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact maximalIdeal_localization_pointMaximalIdeal_zero.symm⟩
  have hsup := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson (I := 𝔪) (J := ⊥) (N := J)
    (N' := 𝔪) h𝔪FG (IsLocalRing.maximalIdeal_le_jacobson ⊥) h𝔪le
  rw [Submodule.bot_smul, sup_bot_eq, sup_eq_left] at hsup
  have hJle : J ≤ 𝔪 := by
    dsimp only [𝔪, O₀, I₀, J, localIntersectionIdeal]
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_map_of_mem _ (mem_pointMaximalIdeal_iff.mpr hf₀)
    · exact Ideal.mem_map_of_mem _ (mem_pointMaximalIdeal_iff.mpr hg₀)
  exact (localIntersectionQuotientTranslateAlgEquiv p f g).trans
    ((Ideal.quotientEquivAlgOfEq K (le_antisymm hJle hsup)).trans (stalkQuotMaximalAlgEquiv 0))

/-- At a common zero `p` with nonzero Jacobian determinant, the local intersection algebra is
finite-dimensional over `K`. -/
theorem finiteDimensional_localQuotient_of_jacobian_ne_zero {p : Fin 2 → K}
    {f g : MvPolynomial (Fin 2) K} (hf : eval p f = 0) (hg : eval p g = 0)
    (hjac : eval p (pderiv 0 f) * eval p (pderiv 1 g) -
      eval p (pderiv 1 f) * eval p (pderiv 0 g) ≠ 0) :
    FiniteDimensional K (localIntersectionQuotient K p f g) :=
  Module.Finite.equiv (jacobianZeroQuotAlgEquiv hf hg hjac).symm.toLinearEquiv

/-- **Jacobian transverse criterion**: if `f` and `g` vanish at `p` with nonzero Jacobian
determinant, their affine local intersection multiplicity at `p` equals `1`. -/
theorem affineIntersectionMult_eq_one_of_jacobian_ne_zero {p : Fin 2 → K}
    {f g : MvPolynomial (Fin 2) K} (hf : eval p f = 0) (hg : eval p g = 0)
    (hjac : eval p (pderiv 0 f) * eval p (pderiv 1 g) -
      eval p (pderiv 1 f) * eval p (pderiv 0 g) ≠ 0) :
    affineIntersectionMult K p f g = 1 := by
  rw [affineIntersectionMult_def, (jacobianZeroQuotAlgEquiv hf hg hjac).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end Jacobian

/-! ### 5. Coprime monomial-branch parameterization formula -/

section MonomialBranch
variable {K : Type*} [Field K]

private lemma ker_aeval_monomialBranch {m n : ℕ} (hn : 0 < n) (hcop : Nat.Coprime m n) :
    RingHom.ker
        (aeval (R := K) (![Polynomial.X ^ m, Polynomial.X ^ n] : Fin 2 → Polynomial K)).toRingHom =
      Ideal.span {X 0 ^ n - X 1 ^ m} := by
  classical
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval (R := K) (![Polynomial.X ^ m, Polynomial.X ^ n] : Fin 2 → Polynomial K)
  let f₀ : MvPolynomial (Fin 2) K := X 0 ^ n - X 1 ^ m
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f₀}
  have hI_le : I ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change φ (X 0 ^ n - X 1 ^ m) = 0; simp [φ, ← pow_mul, mul_comm m n]
  refine le_antisymm (fun h hh ↦ ?_) hI_le
  let red : MvPolynomial (Fin 2) K :=
    ∑ d ∈ h.support, C (h.coeff d) * X 0 ^ (d 0 % n) * X 1 ^ ((d 0 / n) * m + d 1)
  have hsub : h - red ∈ I := by
    rw [h.as_sum, ← Finset.sum_sub_distrib]; refine sum_mem fun d _ ↦ ?_
    rw [monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    have hq : (Ideal.Quotient.mk I (X 0)) ^ n = (Ideal.Quotient.mk I (X 1)) ^ m := by
      rw [← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton f₀))
    rw [← Ideal.Quotient.eq]
    conv_lhs => rw [← Nat.div_add_mod (d 0) n]
    conv_rhs => rw [mul_comm (d 0 / n) m]
    simp only [map_mul, map_pow, pow_add, pow_mul, hq]; ring
  have hφred : φ red = 0 := by
    have h0 : φ (h - red) = 0 := hI_le hsub
    rw [map_sub, show φ h = 0 from hh, zero_sub, neg_eq_zero] at h0; exact h0
  have hsupp : ∀ e ∈ red.support, e 0 < n := fun e he ↦ by
    obtain ⟨d, _, he_mem⟩ := Finset.mem_biUnion.mp (support_sum he)
    have hterm : C (h.coeff d) * X 0 ^ (d 0 % n) * X 1 ^ ((d 0 / n) * m + d 1) =
        monomial (Finsupp.equivFunOnFinite.symm ![d 0 % n, (d 0 / n) * m + d 1]) (h.coeff d) := by
      rw [monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_two]; simp [mul_assoc]
    rw [hterm] at he_mem
    simpa [Finset.mem_singleton.mp (support_monomial_subset he_mem)] using Nat.mod_lt (d 0) hn
  have hred0 : red = 0 := by
    by_contra hne; obtain ⟨e, he⟩ := support_nonempty.mpr hne
    have hcoeff0 : (φ red).coeff (e 0 * m + e 1 * n) = 0 := by rw [hφred, Polynomial.coeff_zero]
    rw [red.as_sum, map_sum, ← Polynomial.lcoeff_apply (R := K), map_sum] at hcoeff0
    simp only [Polynomial.lcoeff_apply] at hcoeff0
    have hterm_φ : ∀ d : Fin 2 →₀ ℕ, ∀ c : K,
        φ (monomial d c) = Polynomial.monomial (d 0 * m + d 1 * n) c := fun d c ↦ by
      rw [monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp [φ, ← pow_mul, mul_comm m, mul_comm n, ← pow_add, Polynomial.C_mul_X_pow_eq_monomial]
    have hinj_deg : ∀ e' ∈ red.support,
        e' 0 * m + e' 1 * n = e 0 * m + e 1 * n → e' = e := fun e' he' hdeg ↦ by
      have he0 := hsupp e he; have he'0 := hsupp e' he'
      have h0eq : e' 0 = e 0 := by
        rcases le_total (e' 0) (e 0) with hle | hle
        · have h1 : e 1 ≤ e' 1 := by have := Nat.mul_le_mul_right m hle; nlinarith
          have hdvd : n ∣ (e 0 - e' 0) * m := ⟨e' 1 - e 1, by
            rw [Nat.sub_mul, Nat.mul_sub, mul_comm n, mul_comm n]; omega⟩
          have := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_right hdvd) (by omega); omega
        · have h1 : e' 1 ≤ e 1 := by have := Nat.mul_le_mul_right m hle; nlinarith
          have hdvd : n ∣ (e' 0 - e 0) * m := ⟨e 1 - e' 1, by
            rw [Nat.sub_mul, Nat.mul_sub, mul_comm n, mul_comm n]; omega⟩
          have := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_right hdvd) (by omega); omega
      ext i; fin_cases i
      · exact h0eq
      · change e' 1 = e 1
        rw [h0eq] at hdeg; exact Nat.eq_of_mul_eq_mul_right hn (add_left_cancel hdeg)
    rw [Finset.sum_eq_single e] at hcoeff0
    · rw [hterm_φ, Polynomial.coeff_monomial_same] at hcoeff0; exact (mem_support_iff.mp he) hcoeff0
    · intro e' he' hnee'; rw [hterm_φ, Polynomial.coeff_monomial, Finsupp.single_apply]
      exact ite_eq_right_iff.mpr fun hdeg ↦ (hnee' (hinj_deg e' he' hdeg.symm)).elim
    · exact fun hnot ↦ (hnot he).elim
  simpa [hred0] using hsub

/-- If `0 < m`, `0 < n`, `Nat.Coprime m n`, and `g(t^m, t^n) ≠ 0`, then the cuspidal branch
`X 0 ^ n - X 1 ^ m` is relatively prime to `g` in `MvPolynomial (Fin 2) K`. -/
theorem isRelPrime_monomialBranch_of_aeval_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {g : MvPolynomial (Fin 2) K}
    (hg : aeval (![Polynomial.X ^ m, Polynomial.X ^ n] : Fin 2 → Polynomial K) g ≠ 0) :
    IsRelPrime (X 0 ^ n - X 1 ^ m) g := by
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval (![Polynomial.X ^ m, Polynomial.X ^ n] : Fin 2 → Polynomial K)
  let f₀ : MvPolynomial (Fin 2) K := X 0 ^ n - X 1 ^ m
  have hker := ker_aeval_monomialBranch (K := K) hn hcop
  have hprimeIdeal : (Ideal.span {f₀}).IsPrime := hker ▸ RingHom.ker_isPrime φ.toRingHom
  have hf₀0 : f₀ ≠ 0 := fun h0 ↦ by
    have hev : eval (![(1 : K), 0]) f₀ = 0 := by rw [h0, map_zero]
    simp [f₀, zero_pow hm.ne'] at hev
  have hf₀_irr : Irreducible f₀ := (Ideal.span_singleton_prime hf₀0 |>.mp hprimeIdeal).irreducible
  intro d ⟨c, hc⟩ hdg
  rcases hf₀_irr.isUnit_or_isUnit hc with hu | ⟨u, rfl⟩
  · exact hu
  · refine (hg ?_).elim; change g ∈ RingHom.ker φ.toRingHom; rw [hker, Ideal.mem_span_singleton]
    exact dvd_trans ⟨↑u⁻¹, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩ hdg

private lemma exists_nat_linear_comb_of_coprime {m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) {k : ℕ} (hk : m * n ≤ k) :
    ∃ i j : ℕ, i * m + j * n = k := by
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n; rw [hcop.gcd_eq_one, Nat.cast_one] at h; linarith
  let i₀ : ℤ := ((k : ℤ) * Nat.gcdA m n) % (n : ℤ); have hnZ : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  let i : ℕ := i₀.toNat; have hiZ : (i : ℤ) = i₀ := Int.toNat_of_nonneg (Int.emod_nonneg _ hnZ.ne')
  have hi_lt : i < n := by have := Int.emod_lt_of_pos ((k : ℤ) * Nat.gcdA m n) hnZ; omega
  have him_le : i * m ≤ k := by
    have := Nat.mul_le_mul_right m (show i + 1 ≤ n from hi_lt); nlinarith
  have hdvdZ : (n : ℤ) ∣ ((k - i * m : ℕ) : ℤ) := by
    rw [Nat.cast_sub him_le, Nat.cast_mul, hiZ]
    refine ⟨(k : ℤ) * Nat.gcdB m n + (((k : ℤ) * Nat.gcdA m n) / (n : ℤ)) * m, ?_⟩
    have hmod := Int.mul_ediv_add_emod ((k : ℤ) * Nat.gcdA m n) (n : ℤ)
    conv_lhs => rw [show (k : ℤ) = (k : ℤ) * ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) by
      rw [hbez, mul_one]]
    dsimp only [i₀]; linear_combination -m * hmod
  obtain ⟨j, hj⟩ := Int.ofNat_dvd.mp hdvdZ; exact ⟨i, j, by rw [mul_comm j n, ← hj]; omega⟩

private lemma span_X_isMaximal : (Ideal.span {(Polynomial.X : Polynomial K)}).IsMaximal := by
  have hker : Ideal.span {(Polynomial.X : Polynomial K)} =
      RingHom.ker (Polynomial.evalRingHom 0) := by
    ext P; rw [Ideal.mem_span_singleton, RingHom.mem_ker, Polynomial.coe_evalRingHom,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  exact hker ▸ RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩

private def idealQuotRestrictScalarsLinearEquiv {B : Type*} [CommRing B] [Algebra K B]
    (J : Ideal B) : (B ⧸ J) ≃ₗ[K] (B ⧸ J.restrictScalars K) where
  toFun := Quotient.map' id fun _ _ h ↦ h
  invFun := Quotient.map' id fun _ _ h ↦ h
  map_add' x y := Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  map_smul' _ x := Quotient.inductionOn x fun _ ↦ rfl
  left_inv x := Quotient.inductionOn x fun _ ↦ rfl
  right_inv x := Quotient.inductionOn x fun _ ↦ rfl

private lemma nonempty_polyStalkQuotXPowLinearEquiv
    [(Ideal.span {(Polynomial.X : Polynomial K)}).IsMaximal]
    [(Ideal.span {(Polynomial.X : Polynomial K)}).IsPrime] (d : ℕ) :
    Nonempty ((Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ d}) ≃ₗ[K]
      (Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial K)}) ⧸
        (Ideal.span (Set.singleton (algebraMap (Polynomial K)
          (Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial K)}))
          (Polynomial.X ^ d))) : Ideal _).restrictScalars K)) := by
  let P₀ : Ideal (Polynomial K) := Ideal.span {Polynomial.X}; let B := Localization.AtPrime P₀
  let J_K : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ d}
  let J_B : Ideal B := Ideal.span {algebraMap (Polynomial K) B (Polynomial.X ^ d)}
  let fwd : (Polynomial K ⧸ J_K) →ₐ[K] (B ⧸ J_B) := Ideal.Quotient.liftₐ J_K
    ((Ideal.Quotient.mkₐ K J_B).comp (IsScalarTower.toAlgHom K (Polynomial K) B)) fun P hP ↦ by
      obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
      change Ideal.Quotient.mk J_B (algebraMap (Polynomial K) B (Polynomial.X ^ d * Q)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact J_B.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))
  have hs_unit : ∀ s : P₀.primeCompl, IsUnit ((Ideal.Quotient.mkₐ K J_K) s) := fun s ↦
    (Ideal.quotientEquivAlgOfEq K
      (Ideal.span_singleton_pow (Polynomial.X : Polynomial K) d)).toRingHom.isUnit_map
      (Ideal.Quotient.isUnit_mk_pow_of_notMem (I := P₀) (n := d) s.property)
  let liftB : B →ₐ[K] (Polynomial K ⧸ J_K) :=
    IsLocalization.liftAlgHom (M := P₀.primeCompl) (f := Ideal.Quotient.mkₐ K J_K) hs_unit
  let bwd : (B ⧸ J_B) →ₐ[K] (Polynomial K ⧸ J_K) :=
    Ideal.Quotient.liftₐ J_B liftB fun z hz ↦ by
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz; rw [map_mul]
      have h0 : liftB (algebraMap (Polynomial K) B (Polynomial.X ^ d)) = 0 := by
        rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [h0, zero_mul]
  refine ⟨(AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext fun q ↦ ?_)
      (AlgHom.ext fun q ↦ ?_)).toLinearEquiv.trans (idealQuotRestrictScalarsLinearEquiv J_B)⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (fwd.comp liftB) z = Ideal.Quotient.mkₐ K J_B z; congr 1
    apply AlgHom.toRingHom_injective; refine IsLocalization.ringHom_ext P₀.primeCompl ?_
    refine RingHom.ext fun P ↦ ?_
    change fwd (liftB (algebraMap (Polynomial K) B P)) = Ideal.Quotient.mk J_B (algebraMap _ B P)
    rw [show liftB (algebraMap (Polynomial K) B P) = Ideal.Quotient.mk J_K P from
      IsLocalization.lift_eq _ P]; rfl
  · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    change bwd (fwd (Ideal.Quotient.mk J_K P)) = Ideal.Quotient.mk J_K P
    have h1 : fwd (Ideal.Quotient.mk J_K P) = Ideal.Quotient.mk J_B (algebraMap _ B P) := rfl
    have h2 : bwd (Ideal.Quotient.mk J_B (algebraMap _ B P)) = liftB (algebraMap _ B P) := rfl
    rw [h1, h2]; exact IsLocalization.lift_eq _ P

private lemma finrank_quotient_span_pair_of_ker_eq_span {O B : Type*} [CommRing O] [Algebra K O]
    [CommRing B] [IsDomain B] [Algebra K B] (φLoc : O →ₐ[K] B) {f₀ g : O} (hf₀ : φLoc f₀ = 0)
    (hker : RingHom.ker φLoc.toRingHom = Ideal.span {f₀}) (hψ0 : φLoc g ≠ 0)
    [Module.Finite K (B ⧸ LinearMap.range φLoc.toLinearMap)]
    [Module.Finite K (B ⧸ (Ideal.span {φLoc g} : Ideal B).restrictScalars K)] :
    Module.finrank K (O ⧸ Ideal.span {f₀, g}) =
      Module.finrank K (B ⧸ (Ideal.span {φLoc g} : Ideal B).restrictScalars K) := by
  let M₁ : Submodule K B := LinearMap.range φLoc.toLinearMap; let ψ : B := φLoc g
  let M₂ : Submodule K B := (Ideal.span {ψ} : Ideal B).restrictScalars K
  let M₀ : Submodule K B := M₁.map (LinearMap.mulLeft K ψ)
  have hM₀₁ : M₀ ≤ M₁ := by rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨g * y, by simp [ψ, map_mul]⟩
  have hM₀₂ : M₀ ≤ M₂ := by rintro _ ⟨x, _, rfl⟩; exact Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  let Q := B ⧸ M₀; let N₁ : Submodule K Q := M₁.map M₀.mkQ; let N₂ : Submodule K Q := M₂.map M₀.mkQ
  have eqQ₁ : (Q ⧸ N₁) ≃ₗ[K] (B ⧸ M₁) := Submodule.quotientQuotientEquivQuotient M₀ M₁ hM₀₁
  have eqQ₂ : (Q ⧸ N₂) ≃ₗ[K] (B ⧸ M₂) := Submodule.quotientQuotientEquivQuotient M₀ M₂ hM₀₂
  let μψ : B →ₗ[K] Q := M₀.mkQ.comp (LinearMap.mulLeft K ψ)
  have hrange_μψ : LinearMap.range μψ = N₂ := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩; exact ⟨ψ * b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hy; exact ⟨b, rfl⟩
  have hker_μψ : LinearMap.ker μψ = M₁ := by
    ext b; change M₀.mkQ (ψ * b) = 0 ↔ b ∈ M₁
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨a, ha, hab⟩ ↦ mul_left_cancel₀ hψ0 hab ▸ ha, fun hb ↦ ⟨b, hb, rfl⟩⟩
  have eqN₂ : (B ⧸ M₁) ≃ₗ[K] N₂ :=
    ((Submodule.quotEquivOfEq _ _ hker_μψ).symm.trans μψ.quotKerEquivRange).trans
      (LinearEquiv.ofEq _ _ hrange_μψ)
  have : Module.Finite K N₂ := Module.Finite.equiv eqN₂
  have : Module.Finite K (Q ⧸ N₂) := Module.Finite.equiv eqQ₂.symm
  have : Module.Finite K Q := Module.Finite.of_submodule_quotient N₂
  let ν : O →ₗ[K] Q := M₀.mkQ.comp φLoc.toLinearMap
  have hrange_ν : LinearMap.range ν = N₁ := by
    ext q; exact ⟨fun ⟨x, hq⟩ ↦ hq ▸ ⟨φLoc x, ⟨x, rfl⟩, rfl⟩,
      fun ⟨_, ⟨x, rfl⟩, hq⟩ ↦ hq ▸ ⟨x, rfl⟩⟩
  have hker_ν : LinearMap.ker ν = (Ideal.span {f₀, g} : Ideal O).restrictScalars K := by
    ext x; change M₀.mkQ (φLoc x) = 0 ↔ x ∈ Ideal.span {f₀, g}
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, hyx⟩; change φLoc g * φLoc y = φLoc x at hyx
      have hsub : x - g * y ∈ RingHom.ker φLoc.toRingHom := by
        change φLoc (x - g * y) = 0; rw [map_sub, map_mul, hyx, sub_self]
      rw [hker, Ideal.mem_span_singleton] at hsub
      obtain ⟨w, hw⟩ := hsub; exact Ideal.mem_span_pair.mpr ⟨w, y, by linear_combination -hw⟩
    · intro hx; obtain ⟨w, y, hwy⟩ := Ideal.mem_span_pair.mp hx
      refine ⟨φLoc y, ⟨y, rfl⟩, ?_⟩; change φLoc g * φLoc y = φLoc x
      rw [← hwy, map_add, map_mul, map_mul, hf₀, mul_zero, zero_add, mul_comm]
  have eqN₁ : (O ⧸ Ideal.span {f₀, g}) ≃ₗ[K] N₁ :=
    (idealQuotRestrictScalarsLinearEquiv (Ideal.span {f₀, g})).trans
      (((Submodule.quotEquivOfEq _ _ hker_ν).symm.trans ν.quotKerEquivRange).trans
        (LinearEquiv.ofEq _ _ hrange_ν))
  have hsum₁ := Submodule.finrank_quotient_add_finrank N₁
  have hsum₂ := Submodule.finrank_quotient_add_finrank N₂
  rw [eqQ₁.finrank_eq, ← eqN₁.finrank_eq] at hsum₁; rw [eqQ₂.finrank_eq, ← eqN₂.finrank_eq] at hsum₂
  change Module.finrank K (O ⧸ Ideal.span {f₀, g}) = Module.finrank K (B ⧸ M₂); omega

/-- **Coprime monomial-branch parameterization formula**: for `0 < m`, `0 < n` with
`Nat.Coprime m n` and `g : MvPolynomial (Fin 2) K` satisfying
`aeval ![Polynomial.X ^ m, Polynomial.X ^ n] g ≠ 0`, the affine local intersection multiplicity of
`X 0 ^ n - X 1 ^ m` and `g` at `0` equals
`(aeval ![Polynomial.X ^ m, Polynomial.X ^ n] g).natTrailingDegree`. -/
theorem affineIntersectionMult_monomialBranch_eq_natTrailingDegree {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) {g : MvPolynomial (Fin 2) K}
    (hg : aeval (![Polynomial.X ^ m, Polynomial.X ^ n] : Fin 2 → Polynomial K) g ≠ 0) :
    affineIntersectionMult K 0 (X 0 ^ n - X 1 ^ m) g =
      (aeval (![Polynomial.X ^ m, Polynomial.X ^ n] :
        Fin 2 → Polynomial K) g).natTrailingDegree := by
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval (![Polynomial.X ^ m, Polynomial.X ^ n] : Fin 2 → Polynomial K)
  let f₀ : MvPolynomial (Fin 2) K := X 0 ^ n - X 1 ^ m
  let I₀ := pointMaximalIdeal (0 : Fin 2 → K); let O₀ := Localization.AtPrime I₀
  let P₀ : Ideal (Polynomial K) := Ideal.span {Polynomial.X}
  have : (Ideal.span {(Polynomial.X : Polynomial K)}).IsMaximal := span_X_isMaximal
  have : (Ideal.span {(Polynomial.X : Polynomial K)}).IsPrime :=
    Ideal.IsMaximal.isPrime inferInstance
  let B := Localization.AtPrime P₀
  have : IsDomain B := IsLocalization.isDomain_localization P₀.primeCompl_le_nonZeroDivisors
  have hev0 : ∀ h : MvPolynomial (Fin 2) K, (φ h).eval 0 = eval 0 h := fun h ↦ by
    change ((Polynomial.aeval (0 : K)).comp φ) h = aeval (0 : Fin 2 → K) h
    congr 1; ext i; fin_cases i <;> simp [φ, zero_pow hm.ne', zero_pow hn.ne']
  have hs_unit : ∀ s : I₀.primeCompl,
      IsUnit (((IsScalarTower.toAlgHom K (Polynomial K) B).comp φ) s) := fun s ↦
    IsLocalization.map_units B
      (⟨φ s, fun (hmP : φ s ∈ P₀) ↦ s.property (mem_pointMaximalIdeal_iff.mpr <| by
        rwa [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero,
          hev0] at hmP)⟩ : P₀.primeCompl)
  let φLoc : O₀ →ₐ[K] B :=
    IsLocalization.liftAlgHom (M := I₀.primeCompl)
      (f := (IsScalarTower.toAlgHom K (Polynomial K) B).comp φ) hs_unit
  have hφLoc_alg : ∀ h, φLoc (algebraMap _ O₀ h) = algebraMap (Polynomial K) B (φ h) :=
    fun h ↦ IsLocalization.lift_eq _ h
  have hφf₀ : φ f₀ = 0 := by simp [φ, f₀, ← pow_mul, mul_comm m n]
  have hker_φLoc : RingHom.ker φLoc.toRingHom = Ideal.span {algebraMap _ O₀ f₀} := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq I₀.primeCompl z
      change φLoc (IsLocalization.mk' O₀ a s) = 0 at hz
      have hφa0 : algebraMap (Polynomial K) B (φ a) = 0 := by
        rw [← hφLoc_alg, ← IsLocalization.mk'_spec' O₀ a s, map_mul, hz, mul_zero]
      have ha_mem : a ∈ RingHom.ker φ.toRingHom := (injective_iff_map_eq_zero _).mp
        (IsLocalization.injective B P₀.primeCompl_le_nonZeroDivisors) _ hφa0
      rw [ker_aeval_monomialBranch hn hcop, Ideal.mem_span_singleton] at ha_mem
      obtain ⟨c, rfl⟩ := ha_mem
      exact Ideal.mem_span_singleton.mpr ⟨IsLocalization.mk' O₀ c s,
        by rw [← IsLocalization.mk'_one (M := I₀.primeCompl) O₀ f₀, ← IsLocalization.mk'_mul,
          one_mul]⟩
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hz
      change φLoc (algebraMap _ O₀ f₀ * q) = 0
      rw [map_mul, hφLoc_alg, hφf₀, map_zero, zero_mul]
  let M₁ : Submodule K B := LinearMap.range φLoc.toLinearMap
  let ψ : B := φLoc (algebraMap _ O₀ g)
  have hψ0 : ψ ≠ 0 := by
    rw [show ψ = algebraMap (Polynomial K) B (φ g) from hφLoc_alg g]
    exact (map_ne_zero_iff _ (IsLocalization.injective B P₀.primeCompl_le_nonZeroDivisors)).mpr hg
  let N := m * n; have hNpos : 0 < N := Nat.mul_pos hm hn
  have hrange_gap : ∀ P : Polynomial K,
      (∀ k, 0 < k → k < N → P.coeff k = 0) → P ∈ Set.range φ := fun P hgap ↦ by
    change P ∈ φ.range; rw [P.as_sum_support_C_mul_X_pow]; refine sum_mem fun k _ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨C (P.coeff 0), by simp [φ]⟩
    by_cases hkN : k < N
    · rw [hgap k (Nat.pos_of_ne_zero hk0) hkN, map_zero, zero_mul]; exact zero_mem _
    · obtain ⟨i, j, hij⟩ := exists_nat_linear_comb_of_coprime hm hn hcop (not_lt.mp hkN)
      exact ⟨C (P.coeff k) * X 0 ^ i * X 1 ^ j, by
        simp [φ, ← pow_mul, mul_comm m i, mul_comm n j, ← pow_add, hij, mul_assoc]⟩
  have hXN_le_M₁ : (Ideal.span {algebraMap (Polynomial K) B (Polynomial.X ^ N)} :
      Ideal B).restrictScalars K ≤ M₁ := by
    intro b hb; obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨h, s, rfl⟩ := IsLocalization.exists_mk'_eq P₀.primeCompl z
    have hs0 : (s : Polynomial K).eval 0 ≠ 0 := fun h0 ↦
      s.property (Ideal.mem_span_singleton.mpr
        (Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero (s : Polynomial K) ▸ h0)))
    have hXcop : IsCoprime Polynomial.X (s : Polynomial K) := by
      refine isRelPrime_iff_isCoprime.mp fun d ⟨c, hc⟩ hds ↦ ?_
      rcases Polynomial.irreducible_X.isUnit_or_isUnit hc with hu | ⟨u, rfl⟩
      · exact hu
      · exact (hs0 (Polynomial.coeff_zero_eq_eval_zero (s : Polynomial K) ▸
          Polynomial.X_dvd_iff.mp
            (dvd_trans ⟨↑u⁻¹, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩ hds))).elim
    obtain ⟨r, w, hrw⟩ := hXcop.pow_left (m := N)
    have hws_eq : w * (s : Polynomial K) = 1 - r * Polynomial.X ^ N := by linear_combination hrw
    obtain ⟨u₁, hu₁⟩ := hrange_gap (w * (s : Polynomial K)) fun k hk0 hkN ↦ by
      rw [hws_eq, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul_X_pow']
      simp [hk0.ne', not_le_of_gt hkN]
    obtain ⟨u₂, hu₂⟩ := hrange_gap (Polynomial.X ^ N * h * w) fun k _ hkN ↦ by
      rw [show Polynomial.X ^ N * h * w = h * w * Polynomial.X ^ N by ring,
        Polynomial.coeff_mul_X_pow']; simp [not_le_of_gt hkN]
    have hu₁_compl : u₁ ∈ I₀.primeCompl := fun hm0 ↦ by
      have := mem_pointMaximalIdeal_iff.mp hm0
      rw [← hev0, hu₁, hws_eq] at this; simp [zero_pow hNpos.ne'] at this
    refine ⟨IsLocalization.mk' O₀ u₂ ⟨u₁, hu₁_compl⟩, ?_⟩
    have hspec := congrArg φLoc (IsLocalization.mk'_spec' O₀ u₂ ⟨u₁, hu₁_compl⟩)
    rw [map_mul, hφLoc_alg, hφLoc_alg, hu₁, hu₂] at hspec
    have hw_compl : w ∈ P₀.primeCompl := fun (hm0 : w ∈ P₀) ↦ by
      have hw0 := Polynomial.coeff_zero_eq_eval_zero w ▸
        Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hm0)
      have h0 : (w * (s : Polynomial K)).eval 0 = 0 := by simp [hw0]
      rw [hws_eq] at h0; simp [zero_pow hNpos.ne'] at h0
    apply (IsLocalization.map_units B (⟨w, hw_compl⟩ * s)).mul_right_inj.mp
    have hwsB : algebraMap (Polynomial K) B ((⟨w, hw_compl⟩ * s : P₀.primeCompl) : Polynomial K) =
        algebraMap (Polynomial K) B w * algebraMap (Polynomial K) B (s : Polynomial K) := by
      rw [Submonoid.coe_mul, map_mul]
    calc algebraMap (Polynomial K) B ((⟨w, hw_compl⟩ * s : P₀.primeCompl) : Polynomial K) *
            φLoc (IsLocalization.mk' O₀ u₂ ⟨u₁, hu₁_compl⟩)
        = algebraMap (Polynomial K) B (Polynomial.X ^ N * h * w) := by
            rw [hwsB, ← map_mul]; exact hspec
      _ = algebraMap (Polynomial K) B ((⟨w, hw_compl⟩ * s : P₀.primeCompl) : Polynomial K) *
            (algebraMap (Polynomial K) B (Polynomial.X ^ N) * IsLocalization.mk' B h s) := by
            rw [hwsB, show Polynomial.X ^ N * h * w = w * (Polynomial.X ^ N * h) by ring, map_mul,
              map_mul (algebraMap _ B) (Polynomial.X ^ N), ← IsLocalization.mk'_spec B h s]
            ring
  have : Module.Finite K (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) :=
    (Polynomial.monic_X_pow N).finite_quotient
  obtain ⟨eN⟩ := nonempty_polyStalkQuotXPowLinearEquiv (K := K) N
  have : Module.Finite K (B ⧸ (Ideal.span {algebraMap (Polynomial K) B (Polynomial.X ^ N)} :
        Ideal B).restrictScalars K) := Module.Finite.equiv eN
  have : Module.Finite K (B ⧸ M₁) :=
    Module.Finite.of_surjective (Submodule.factor hXN_le_M₁) (Submodule.factor_surjective hXN_le_M₁)
  let d := (φ g).natTrailingDegree
  obtain ⟨u, hu_eq, hu0⟩ := exists_X_pow_mul_eval_zero_ne_zero (r := φ g) hg
  rcases IsLocalization.map_units B (⟨u, fun (hm0 : u ∈ P₀) ↦ hu0
      (Polynomial.coeff_zero_eq_eval_zero u ▸ Polynomial.X_dvd_iff.mp
        (Ideal.mem_span_singleton.mp hm0))⟩ : P₀.primeCompl) with ⟨v, hv⟩
  have hM₂_eq : (Ideal.span {ψ} : Ideal B) =
      Ideal.span {algebraMap (Polynomial K) B (Polynomial.X ^ d)} := by
    change Ideal.span {φLoc (algebraMap _ O₀ g)} = _; rw [hφLoc_alg, hu_eq, map_mul, ← hv]
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    simpa [mul_assoc] using Ideal.mul_mem_right (↑v⁻¹ : B) _
      (Ideal.subset_span (Set.mem_singleton (algebraMap (Polynomial K) B (Polynomial.X ^ d) * ↑v)))
  have : Module.Finite K (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ d}) :=
    (Polynomial.monic_X_pow d).finite_quotient
  obtain ⟨ed⟩ := nonempty_polyStalkQuotXPowLinearEquiv (K := K) d
  let M₂ : Submodule K B := (Ideal.span {ψ} : Ideal B).restrictScalars K
  let eqM₂ : (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ d}) ≃ₗ[K] (B ⧸ M₂) :=
    ed.trans (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.restrictScalars K) hM₂_eq.symm))
  have : Module.Finite K (B ⧸ M₂) := Module.Finite.equiv eqM₂
  rw [affineIntersectionMult_def]; dsimp only [localIntersectionQuotient, localIntersectionIdeal]
  rw [finrank_quotient_span_pair_of_ker_eq_span φLoc
      ((hφLoc_alg f₀).trans (by rw [hφf₀, map_zero])) hker_φLoc hψ0,
    ← eqM₂.finrank_eq, finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]

end MonomialBranch

/-! ### 6. Concrete rational witnesses -/

section RationalWitnesses

/-- Transverse coordinate axes `X 0` and `X 1` intersect with multiplicity `1` at `0 ∈ ℚ²`. -/
theorem affineIntersectionMult_rat_transverse_axes :
    affineIntersectionMult ℚ 0 (X 0) (X 1) = 1 :=
  affineIntersectionMult_eq_one_of_jacobian_ne_zero (by simp) (by simp) (by simp [pderiv_X])

/-- The parabola `X 1 - X 0 ^ 2` and its tangent line `X 1` intersect with multiplicity `2` at
`0 ∈ ℚ²`. -/
theorem affineIntersectionMult_rat_tangent_parabola :
    affineIntersectionMult ℚ 0 (X 1 - X 0 ^ 2) (X 1) = 2 := by
  have hneg : (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = -(X 0 ^ 2 - X 1 ^ 1) := by ring
  have haev : aeval (![Polynomial.X ^ 1, Polynomial.X ^ 2] : Fin 2 → Polynomial ℚ)
      (X 1 : MvPolynomial (Fin 2) ℚ) = Polynomial.X ^ 2 := by simp
  rw [hneg, affineIntersectionMult_neg_left,
    affineIntersectionMult_monomialBranch_eq_natTrailingDegree (by decide) (by decide) (by decide)]
  · rw [haev, Polynomial.natTrailingDegree_X_pow]
  · rw [haev]; exact pow_ne_zero 2 Polynomial.X_ne_zero

/-- The semicubical cusp `X 0 ^ 2 - X 1 ^ 3` and its cuspidal tangent `X 0` intersect with
multiplicity `3` at `0 ∈ ℚ²`. -/
theorem affineIntersectionMult_rat_cusp :
    affineIntersectionMult ℚ 0 (X 0 ^ 2 - X 1 ^ 3) (X 0) = 3 := by
  have haev : aeval (![Polynomial.X ^ 3, Polynomial.X ^ 2] : Fin 2 → Polynomial ℚ)
      (X 0 : MvPolynomial (Fin 2) ℚ) = Polynomial.X ^ 3 := by simp
  rw [affineIntersectionMult_monomialBranch_eq_natTrailingDegree
      (by decide) (by decide) (by decide)]
  · rw [haev, Polynomial.natTrailingDegree_X_pow]
  · rw [haev]; exact pow_ne_zero 3 Polynomial.X_ne_zero

end RationalWitnesses
end MvPolynomial
