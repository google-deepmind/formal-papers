module

public import PaperLib.Order.Monotone.TrapezoidalSequence
public import PaperLib.KnotTheory.Burau.HeckeTower
public import PaperLib.KnotTheory.PDCode.Alternating
public import PaperLib.KnotTheory.RandomDiagram.AlexanderDeterminant
public import PaperLib.KnotTheory.JonesPolynomial.SpecialValues

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Birman's Three-Strand Jones–Burau Trace Formula and Fox's Trapezoidal Conjecture

This module establishes:

1. **Birman's 1985 three-strand Jones–Burau trace formula**: on three strands ($n = 3$), the
   writhe-normalized Temperley–Lieb Markov trace `TauCeti.MarkovBraid.jonesTrace ⟨2, b⟩ a` and the
   closed-braid Jones polynomial `TauCeti.MarkovBraid.jonesPolynomial ⟨2, b⟩` are expressed
   explicitly in terms of the trace of the $2 \times 2$ reduced Burau representation
   `TauCeti.KnotTheory.reducedBurauCol 3`. When the exponent sum $w(b) = 2k$ is even (in particular
   for zero-writhe 3-braids), compressing the Jones polynomial into integral powers of $t = T^2$ via
   `TauCeti.halfExponentCompress` yields
   $$V(\langle 2, b \rangle)\big|_{T^2 = t}
     = t^k \bigl(t + t^{-1} + \mathrm{tr}(\overline{\beta}_3(t)(b))\bigr).$$
2. **Fox's trapezoidal conjecture** (`PaperLib.KnotTheory.FoxTrapezoidalConjecture`): the canonical
   open-conjecture predicate (Fox, 1962) asserting that for every planar alternating knot diagram
   $D$, the alternating-sign coefficients of the Conway-normalized Alexander polynomial
   $\Delta_D(t) = \pm \sum_{i=0}^{2n} \alpha_i (-t)^i$ form a trapezoidal sequence
   (`IsTrapezoidalFin`).

## Main declarations

- `PaperLib.MarkovBraid.jonesTrace_threeStrand_eq`: writhe-normalized Temperley–Lieb Markov trace
  on 3-braids in terms of `TauCeti.KnotTheory.reducedBurauCol 3`.
- `PaperLib.MarkovBraid.eval₂_jonesPolynomial_threeStrand_eq`: evaluation of
  `TauCeti.MarkovBraid.jonesPolynomial ⟨2, b⟩` at any unit $u \in R^\times$ via
  `reducedBurauCol 3 (u ^ 2)`.
- `PaperLib.MarkovBraid.eval₂_halfExponentCompress_jonesPolynomial_threeStrand_of_exponentSum_eq`:
  even-writhe specialization of `halfExponentCompress (jonesPolynomial ⟨2, b⟩)` at any unit
  $t \in R^\times$ via `reducedBurauCol 3 t`.
- `PaperLib.KnotTheory.FoxTrapezoidalConjecture`,
  `PaperLib.KnotTheory.foxTrapezoidalConjecture_def`,
  `PaperLib.KnotTheory.foxTrapezoidalConjecture_iff`,
  `PaperLib.KnotTheory.FoxTrapezoidalConjecture.isUnimodalFin`:
  canonical open-conjecture `Prop` predicate and unimodality corollary.

## References

* Mark E. AlSukaiti, Nafaa Chbili, *Alexander and Jones Polynomials of weaving 3-braid links and
  Whitney rank polynomials of Lucas lattice*, arXiv:2303.11398 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open scoped LaurentPolynomial Matrix Polynomial

/-! ### 1. Birman's Three-Strand Jones–Burau Trace Formula -/

namespace PaperLib.MarkovBraid

open _root_.TauCeti _root_.TauCeti.BraidGroup _root_.TauCeti.KnotTheory _root_.LaurentPolynomial
  _root_.TauCeti.TemperleyLieb _root_.TauCeti.MarkovBraid

private def tlThreeAug (R : Type*) [CommRing R] (δ : R) : TemperleyLieb R δ 3 →ₐ[R] R :=
  TemperleyLieb.lift (fun _ ↦ 0) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun h ↦ by omega)

@[simp]
private lemma tlThreeAug_e {R : Type*} [CommRing R] (δ : R) (i : Fin (3 - 1)) :
    tlThreeAug R δ (TemperleyLieb.e δ i) = 0 := by
  rw [tlThreeAug, TemperleyLieb.lift_e]

private lemma neg_inv_sq_inv_eq_neg_sq {R : Type*} [CommRing R] (a : Rˣ) :
    ((-a⁻¹ ^ 2 : Rˣ)⁻¹ : Rˣ) = -(a ^ 2) := by
  rw [inv_eq_iff_mul_eq_one]
  calc (-a⁻¹ ^ 2 : Rˣ) * -(a ^ 2) = a⁻¹ ^ 2 * a ^ 2 := neg_mul_neg _ _
    _ = 1 := by group

private lemma tlThreeAug_jones {R : Type*} [CommRing R] (a : Rˣ) (b : BraidGroup 3) :
    tlThreeAug R (jonesDelta a)
        (jones 3 a b : TemperleyLieb R (jonesDelta a) 3) =
      ((a ^ Multiplicative.toAdd
        (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [BraidGroup.exponentSum_sigma, toAdd_ofAdd, zpow_one, jones_sigma, jonesUnit_val,
      crossing_def, map_add, map_smul, map_one, map_smul, tlThreeAug_e, smul_zero, add_zero,
      smul_eq_mul, mul_one]
  | one =>
    simp
  | mul b c hb hc =>
    simp only [map_mul, Units.val_mul, hb, hc, toAdd_mul, zpow_add]
  | inv b hb =>
    rw [MonoidHom.map_inv (jones 3 a) b, map_inv, toAdd_inv, zpow_neg]
    set u : Rˣ := a ^ Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b)
    have hmul :
        tlThreeAug R (jonesDelta a) (jones 3 a b : TemperleyLieb R (jonesDelta a) 3) *
          tlThreeAug R (jonesDelta a)
            (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [hb] at hmul
    calc tlThreeAug R (jonesDelta a)
          (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _)
        = 1 * tlThreeAug R (jonesDelta a)
            (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _) :=
          (one_mul _).symm
      _ = (((u⁻¹ : Rˣ) : R) * (u : R)) *
            tlThreeAug R (jonesDelta a)
              (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _) := by
          rw [u.inv_mul]
      _ = ((u⁻¹ : Rˣ) : R) *
            ((u : R) *
              tlThreeAug R (jonesDelta a)
                (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _)) := by
          rw [mul_assoc]
      _ = ((u⁻¹ : Rˣ) : R) := by rw [hmul, mul_one]

private def tlThreeBurauHom {R : Type*} [CommRing R] (a : Rˣ) :
    TemperleyLieb R (jonesDelta a) 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  TemperleyLieb.lift
    (fun i ↦ heckeReducedBurauMatrix (n := 3) (-a⁻¹ ^ 2) i +
      (((-a⁻¹ ^ 2 : Rˣ)⁻¹ : Rˣ) : R) • 1)
    (fun i ↦ by
      have h := heckeReducedBurauMatrix_add_inv_mul_self (n := 3) (-a⁻¹ ^ 2) i
      simpa only [← jonesDelta_eq_add_inv] using h)
    (fun h ↦ heckeReducedBurauMatrix_three_add_inv_adjacent (-a⁻¹ ^ 2) h)
    (fun h ↦ by omega)

@[simp]
private lemma tlThreeBurauHom_e {R : Type*} [CommRing R] (a : Rˣ) (i : Fin (3 - 1)) :
    tlThreeBurauHom a (TemperleyLieb.e (jonesDelta a) i) =
      heckeReducedBurauMatrix (n := 3) (-a⁻¹ ^ 2) i +
        (((-a⁻¹ ^ 2 : Rˣ)⁻¹ : Rˣ) : R) • 1 := by
  rw [tlThreeBurauHom, TemperleyLieb.lift_e]

private lemma tlThreeBurauHom_jones_sigma {R : Type*} [CommRing R] (a : Rˣ) (i : Fin (3 - 1)) :
    tlThreeBurauHom a (jones 3 a (BraidGroup.sigma i) : TemperleyLieb R (jonesDelta a) 3) =
      ((-a⁻¹ ^ 3 : Rˣ) : R) •
        (reducedBurauCol 3 (a ^ 4) (BraidGroup.sigma i) : Matrix (Fin 2) (Fin 2) R) := by
  have hparam : (((-(a ^ 2) : Rˣ) ^ 2 : Rˣ) : R) = ((a ^ 4 : Rˣ) : R) := by
    simp only [Units.val_neg, Units.val_pow_eq_pow_val]
    ring
  rw [jones_sigma, jonesUnit_val, crossing_def, map_add, map_smul, map_one, map_smul,
    tlThreeBurauHom_e, heckeReducedBurauMatrix_def, neg_inv_sq_inv_eq_neg_sq, hparam,
    coe_reducedBurauCol_sigma]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Units.val_neg, Units.val_pow_eq_pow_val]
  have hinv_pow : ((a⁻¹ : Rˣ) : R) ^ 3 * (a : R) = ((a⁻¹ : Rˣ) : R) ^ 2 := by
    calc ((a⁻¹ : Rˣ) : R) ^ 3 * (a : R)
        = ((a⁻¹ : Rˣ) : R) ^ 2 * (((a⁻¹ : Rˣ) : R) * (a : R)) := by ring
      _ = ((a⁻¹ : Rˣ) : R) ^ 2 := by rw [a.inv_mul, mul_one]
  have ha1 : (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) = (a : R) := by
    calc (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R)
        = (a : R) * ((a : R) * ((a⁻¹ : Rˣ) : R)) := by ring
      _ = (a : R) := by rw [a.mul_inv, mul_one]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, mul_one]
    linear_combination -ha1
  · simp only [hrc, ↓reduceIte, mul_zero, add_zero]
    ring

private lemma tlThreeBurauHom_jones {R : Type*} [CommRing R] (a : Rˣ) (b : BraidGroup 3) :
    tlThreeBurauHom a (jones 3 a b : TemperleyLieb R (jonesDelta a) 3) =
      (((-a⁻¹ ^ 3) ^ Multiplicative.toAdd
        (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R) •
        (reducedBurauCol 3 (a ^ 4) b : Matrix (Fin 2) (Fin 2) R) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [BraidGroup.exponentSum_sigma, toAdd_ofAdd, zpow_one]
    exact tlThreeBurauHom_jones_sigma a i
  | one =>
    simp
  | mul b c hb hc =>
    simp only [map_mul, Units.val_mul, hb, hc, toAdd_mul, zpow_add, smul_mul_smul_comm]
  | inv b hb =>
    rw [MonoidHom.map_inv (jones 3 a) b, MonoidHom.map_inv (reducedBurauCol 3 (a ^ 4)) b,
      map_inv, toAdd_inv, zpow_neg]
    set u : Rˣ := (-a⁻¹ ^ 3) ^ Multiplicative.toAdd
      (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b)
    have hmul :
        tlThreeBurauHom a (jones 3 a b : TemperleyLieb R (jonesDelta a) 3) *
          tlThreeBurauHom a
            (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [hb] at hmul
    have hunit_inv :
        (((u⁻¹ : Rˣ) : R) •
            (((reducedBurauCol 3 (a ^ 4) b)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : _)) *
          ((u : R) • (reducedBurauCol 3 (a ^ 4) b : Matrix (Fin 2) (Fin 2) R)) = 1 := by
      rw [smul_mul_smul_comm, u.inv_mul, one_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc tlThreeBurauHom a
          (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _)
        = 1 * tlThreeBurauHom a
            (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _) :=
          (Matrix.one_mul _).symm
      _ = ((((u⁻¹ : Rˣ) : R) •
              (((reducedBurauCol 3 (a ^ 4) b)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : _)) *
            ((u : R) • (reducedBurauCol 3 (a ^ 4) b : Matrix (Fin 2) (Fin 2) R))) *
          tlThreeBurauHom a
            (((jones 3 a b)⁻¹ : (TemperleyLieb R (jonesDelta a) 3)ˣ) : _) := by
          rw [hunit_inv]
      _ = ((u⁻¹ : Rˣ) : R) •
            (((reducedBurauCol 3 (a ^ 4) b)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : _) := by
          rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

private lemma markovTrace_three_eq_aug_add_trace {R : Type*} [CommRing R] (a : Rˣ)
    (x : TemperleyLieb R (jonesDelta a) 3) :
    markovTrace (n := 3) (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) x =
      jonesDelta a *
        (((a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4) * tlThreeAug R (jonesDelta a) x +
          Matrix.trace (tlThreeBurauHom a x)) := by
  let δ : R := jonesDelta a
  let L : TemperleyLieb R δ 3 →ₗ[R] R :=
    markovTrace (n := 3) (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
  let RHS : TemperleyLieb R δ 3 →ₗ[R] R :=
    δ •
      (((a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4) • (tlThreeAug R δ).toLinearMap +
        (Matrix.traceLinearMap (Fin 2) R R).comp (tlThreeBurauHom a).toLinearMap)
  suffices h : L x = RHS x from h
  let e₀ : TemperleyLieb R δ 3 := TemperleyLieb.e δ (0 : Fin 2)
  let e₁ : TemperleyLieb R δ 3 := TemperleyLieb.e δ (1 : Fin 2)
  let S : Submodule R (TemperleyLieb R δ 3) :=
    Submodule.span R ({1, e₀, e₁, e₀ * e₁, e₁ * e₀} : Set (TemperleyLieb R δ 3))
  have hx_mem : x ∈ S := by
    have hadj : x ∈ Algebra.adjoin R (Set.range (TemperleyLieb.e (n := 3) δ)) := by
      rw [TemperleyLieb.adjoin_range_e]
      trivial
    have hmul_e₀ : ∀ y ∈ S, e₀ * y ∈ S := by
      intro y hy
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp [S])
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
        (fun r u _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem r hu) hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rw [mul_one]
        exact Submodule.subset_span (by simp [e₀])
      · rw [TemperleyLieb.e_mul_self]
        exact S.smul_mem δ (Submodule.subset_span (by simp [e₀]))
      · exact Submodule.subset_span (by simp [e₀, e₁])
      · rw [← mul_assoc, TemperleyLieb.e_mul_self, smul_mul_assoc]
        exact S.smul_mem δ (Submodule.subset_span (by simp [e₀, e₁]))
      · have hbraid : e₀ * e₁ * e₀ = e₀ := TemperleyLieb.e_mul_e_mul_e (Or.inl rfl)
        rw [← mul_assoc, hbraid]
        exact Submodule.subset_span (by simp [e₀])
    have hmul_e₁ : ∀ y ∈ S, e₁ * y ∈ S := by
      intro y hy
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp [S])
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
        (fun r u _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem r hu) hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rw [mul_one]
        exact Submodule.subset_span (by simp [e₁])
      · exact Submodule.subset_span (by simp [e₀, e₁])
      · rw [TemperleyLieb.e_mul_self]
        exact S.smul_mem δ (Submodule.subset_span (by simp [e₁]))
      · have hbraid : e₁ * e₀ * e₁ = e₁ := TemperleyLieb.e_mul_e_mul_e (Or.inr rfl)
        rw [← mul_assoc, hbraid]
        exact Submodule.subset_span (by simp [e₁])
      · rw [← mul_assoc, TemperleyLieb.e_mul_self, smul_mul_assoc]
        exact S.smul_mem δ (Submodule.subset_span (by simp [e₀, e₁]))
    have hmul_closed : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
      intro u hu
      refine Submodule.span_induction (fun z hz v hv ↦ ?_)
        (fun v _ ↦ by rw [zero_mul]; exact S.zero_mem)
        (fun u₁ u₂ _ _ hu₁ hu₂ v hv ↦ by rw [add_mul]; exact S.add_mem (hu₁ v hv) (hu₂ v hv))
        (fun r u₁ _ hu₁ v hv ↦ by rw [smul_mul_assoc]; exact S.smul_mem r (hu₁ v hv)) hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rwa [one_mul]
      · exact hmul_e₀ v hv
      · exact hmul_e₁ v hv
      · rw [mul_assoc]
        exact hmul_e₀ _ (hmul_e₁ v hv)
      · rw [mul_assoc]
        exact hmul_e₁ _ (hmul_e₀ v hv)
    induction hadj using Algebra.adjoin_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy
      fin_cases i
      · exact Submodule.subset_span (by simp [e₀])
      · exact Submodule.subset_span (by simp [e₁])
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem r (Submodule.subset_span (by simp))
    | add _ _ _ _ hu hv => exact S.add_mem hu hv
    | mul _ _ _ _ hu hv => exact hmul_closed _ hu _ hv
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := a.mul_inv
  have ha2 : (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    calc (a : R) ^ 2 * ((a⁻¹ : Rˣ) : R) ^ 2 = ((a : R) * ((a⁻¹ : Rˣ) : R)) ^ 2 := by ring
      _ = 1 := by rw [ha, one_pow]
  have ha4 : (a : R) ^ 4 * ((a⁻¹ : Rˣ) : R) ^ 4 = 1 := by
    calc (a : R) ^ 4 * ((a⁻¹ : Rˣ) : R) ^ 4 = ((a : R) * ((a⁻¹ : Rˣ) : R)) ^ 4 := by ring
      _ = 1 := by rw [ha, one_pow]
  have htr2_one :
      markovTrace (n := 2) (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) 1 = δ ^ 2 := by
    have h := markovTrace_strandIncl (n := 0) (a ^ 2)
      (jonesDelta_eq_neg_sq_add_inv_sq a) (1 : TemperleyLieb R δ 1)
    rw [map_one, markovTrace_one] at h
    simp [δ, sq]
  have htr3_one : L 1 = δ ^ 3 := by
    have h := markovTrace_strandIncl (n := 1) (a ^ 2)
      (jonesDelta_eq_neg_sq_add_inv_sq a) (1 : TemperleyLieb R δ 2)
    rw [map_one, htr2_one] at h
    simp [L, pow_succ]
  have htr2_e₀ :
      markovTrace (n := 2) (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a)
        (TemperleyLieb.e δ (0 : Fin 1)) = δ := by
    have h := markovTrace_strandIncl_mul_e_last (n := 0) (a ^ 2)
      (jonesDelta_eq_neg_sq_add_inv_sq a) (1 : TemperleyLieb R δ 1)
    rw [map_one, one_mul, markovTrace_one] at h
    simpa [δ] using h
  have hL_e₀ : L e₀ = δ ^ 2 := by
    have h := markovTrace_strandIncl (n := 1) (a ^ 2)
      (jonesDelta_eq_neg_sq_add_inv_sq a) (TemperleyLieb.e δ (0 : Fin 1))
    rw [TemperleyLieb.strandIncl_e, htr2_e₀] at h
    dsimp only [L, e₀, δ] at h ⊢
    simpa [sq] using h
  have hL_e₁ : L e₁ = δ ^ 2 := by
    have h := markovTrace_strandIncl_mul_e_last (n := 1) (a ^ 2)
      (jonesDelta_eq_neg_sq_add_inv_sq a) (1 : TemperleyLieb R δ 2)
    rw [map_one, one_mul, htr2_one] at h
    simpa [L, e₁] using h
  have hL_e₀e₁ : L (e₀ * e₁) = δ := by
    have h := markovTrace_strandIncl_mul_e_last (n := 1) (a ^ 2)
      (jonesDelta_eq_neg_sq_add_inv_sq a) (TemperleyLieb.e δ (0 : Fin 1))
    rw [TemperleyLieb.strandIncl_e, htr2_e₀] at h
    simpa [L, e₀, e₁] using h
  have hL_e₁e₀ : L (e₁ * e₀) = δ := by
    rw [show L (e₁ * e₀) = L (e₀ * e₁) from
      markovTrace_mul_comm (a ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq a) e₁ e₀, hL_e₀e₁]
  have htr_e (i : Fin (3 - 1)) :
      Matrix.trace (tlThreeBurauHom a (TemperleyLieb.e δ i)) = δ := by
    rw [tlThreeBurauHom_e, heckeReducedBurauMatrix_def, neg_inv_sq_inv_eq_neg_sq,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have hcol : Matrix.trace (reducedBurauColMatrix (((-(a ^ 2) : Rˣ) ^ 2 : Rˣ) : R) i) =
        1 - ((a : R) ^ 4) := by
      fin_cases i
      · have h0 : (⟨0, by omega⟩ : Fin (3 - 1)) = 0 := rfl
        rw [h0, reducedBurauColMatrix_three_zero, Matrix.trace_fin_two]
        simp only [Units.val_pow_eq_pow_val, Units.val_neg]
        simp
        ring
      · have h1 : (⟨1, by omega⟩ : Fin (3 - 1)) = 1 := rfl
        rw [h1, reducedBurauColMatrix_three_one, Matrix.trace_fin_two]
        simp only [Units.val_pow_eq_pow_val, Units.val_neg]
        simp
        ring
    rw [hcol]
    simp only [δ, jonesDelta_def, smul_eq_mul, Units.val_neg, Units.val_pow_eq_pow_val]
    linear_combination (a : R) ^ 2 * ha2
  have htr_e₀e₁ : Matrix.trace (tlThreeBurauHom a (e₀ * e₁)) = 1 := by
    rw [map_mul, tlThreeBurauHom_e, tlThreeBurauHom_e]
    simp only [heckeReducedBurauMatrix_def, neg_inv_sq_inv_eq_neg_sq, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Matrix.trace_add, Matrix.trace_smul]
    have hparam : (((-(a ^ 2) : Rˣ) ^ 2 : Rˣ) : R) = (a : R) ^ 4 := by
      simp only [Units.val_pow_eq_pow_val, Units.val_neg]
      ring
    rw [hparam, reducedBurauColMatrix_three_zero, reducedBurauColMatrix_three_one]
    have htr0 : Matrix.trace !![-((a : R) ^ 4), (a : R) ^ 4; (0 : R), 1] = 1 - (a : R) ^ 4 := by
      rw [Matrix.trace_fin_two]; simp; ring
    have htr1 : Matrix.trace !![(1 : R), 0; 1, -((a : R) ^ 4)] = 1 - (a : R) ^ 4 := by
      rw [Matrix.trace_fin_two]; simp; ring
    have htr01 :
        Matrix.trace (!![-((a : R) ^ 4), (a : R) ^ 4; (0 : R), 1] *
          !![(1 : R), 0; 1, -((a : R) ^ 4)]) = -(a : R) ^ 4 := by
      rw [Matrix.trace_fin_two]
      simp [Matrix.mul_apply]
    rw [htr0, htr1, htr01]
    simp only [smul_eq_mul, Units.val_neg, Units.val_pow_eq_pow_val, Matrix.trace_one,
      Fintype.card_fin]
    linear_combination (2 - 2 * (a : R) ^ 4) * ha2 - ha4
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
    (fun r u _ hu ↦ by rw [map_smul, map_smul, hu]) hx_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · rw [htr3_one]
    simp only [RHS, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, AlgHom.toLinearMap_apply, map_one, Matrix.traceLinearMap_apply,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_one, δ, jonesDelta_def]
    linear_combination (-2 * (a : R) ^ 2 - 2 * ((a⁻¹ : Rˣ) : R) ^ 2) * ha2
  · rw [hL_e₀]
    have ht0 : tlThreeAug R δ e₀ = 0 := tlThreeAug_e δ 0
    have hb0 : Matrix.trace (tlThreeBurauHom a e₀) = δ := htr_e 0
    simp only [RHS, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
      ht0, hb0, mul_zero, zero_add, smul_eq_mul, sq]
  · rw [hL_e₁]
    have ht1 : tlThreeAug R δ e₁ = 0 := tlThreeAug_e δ 1
    have hb1 : Matrix.trace (tlThreeBurauHom a e₁) = δ := htr_e 1
    simp only [RHS, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
      ht1, hb1, mul_zero, zero_add, smul_eq_mul, sq]
  · rw [hL_e₀e₁]
    have ht01 : tlThreeAug R δ (e₀ * e₁) = 0 := by simp [e₀, e₁]
    simp only [RHS, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
      ht01, htr_e₀e₁, mul_zero, zero_add, smul_eq_mul, mul_one]
  · rw [hL_e₁e₀]
    have ht10 : tlThreeAug R δ (e₁ * e₀) = 0 := by simp [e₀, e₁]
    have htr_e₁e₀ : Matrix.trace (tlThreeBurauHom a (e₁ * e₀)) = 1 := by
      rw [map_mul, Matrix.trace_mul_comm, ← map_mul, htr_e₀e₁]
    simp only [RHS, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
      ht10, htr_e₁e₀, mul_zero, zero_add, smul_eq_mul, mul_one]

/-- **Birman's three-strand Markov trace formula**: for any commutative ring $R$, unit
$a \in R^\times$, and 3-braid $b \in B_3$, the writhe-normalized Temperley–Lieb Markov trace of
$\langle 2, b \rangle$ is expressed via the trace of `reducedBurauCol 3 (a ^ 4) b`. -/
theorem jonesTrace_threeStrand_eq {R : Type*} [CommRing R] (a : Rˣ)
    (b : BraidGroup 3) :
    (⟨2, b⟩ : MarkovBraid).jonesTrace a =
      jonesDelta a *
        ((((-a⁻¹ ^ 2) ^ Multiplicative.toAdd
            (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R) *
            ((a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4) +
          (((a⁻¹ ^ 6) ^ Multiplicative.toAdd
            (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R) *
            Matrix.trace (reducedBurauCol 3 (a ^ 4) b : Matrix (Fin 2) (Fin 2) R)) := by
  rw [MarkovBraid.jonesTrace_def, markovTrace_three_eq_aug_add_trace, tlThreeAug_jones,
    tlThreeBurauHom_jones, Matrix.trace_smul, smul_eq_mul]
  generalize Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) = w
  rw [mul_left_comm (((-a ^ 3) ^ (-w) : Rˣ) : R) (jonesDelta a)]
  congr 1
  have h1 :
      (((-a ^ 3) ^ (-w) : Rˣ) : R) * ((a ^ w : Rˣ) : R) =
        (((-a⁻¹ ^ 2) ^ w : Rˣ) : R) := by
    rw [← Units.val_mul, zpow_neg, ← inv_zpow, ← mul_zpow]
    congr 2
    apply Units.ext
    simp only [inv_neg, Units.val_mul, Units.val_neg, inv_pow]
    calc (-((a⁻¹ : Rˣ) : R) ^ 3) * (a : R)
        = -((a⁻¹ : Rˣ) : R) ^ 2 * (((a⁻¹ : Rˣ) : R) * (a : R)) := by ring
      _ = -((a⁻¹ : Rˣ) : R) ^ 2 := by rw [a.inv_mul, mul_one]
  have h2 :
      (((-a ^ 3) ^ (-w) : Rˣ) : R) * (((-a⁻¹ ^ 3) ^ w : Rˣ) : R) =
        (((a⁻¹ ^ 6) ^ w : Rˣ) : R) := by
    rw [← Units.val_mul, zpow_neg, ← inv_zpow, ← mul_zpow]
    congr 2
    simp only [inv_neg, neg_mul_neg, ← inv_pow, ← pow_add]
  dsimp only
  rw [mul_add, ← mul_assoc,
    mul_right_comm (((-a ^ 3) ^ (-w) : Rˣ) : R) ((a : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 4)
      ((a ^ w : Rˣ) : R),
    h1, ← mul_assoc, h2]

private lemma trace_reducedBurauCol_three_inv {R : Type*} [CommRing R] (t : Rˣ)
    (b : BraidGroup 3) :
    Matrix.trace (reducedBurauCol 3 t b⁻¹ : Matrix (Fin 2) (Fin 2) R) =
      ((((-t) ^ (-Multiplicative.toAdd
        (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b)) : Rˣ) : R)) *
        Matrix.trace (reducedBurauCol 3 t b : Matrix (Fin 2) (Fin 2) R) := by
  set M : Matrix (Fin 2) (Fin 2) R := (reducedBurauCol 3 t b : Matrix (Fin 2) (Fin 2) R)
  set Minv : Matrix (Fin 2) (Fin 2) R := (reducedBurauCol 3 t b⁻¹ : Matrix (Fin 2) (Fin 2) R)
  have hmul : Minv * M = 1 := by
    simp only [Minv, M, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hdet : M.det =
      ((((-t) ^ Multiplicative.toAdd
        (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R)) := by
    have hd := congrArg Units.val (det_reducedBurauCol t b)
    simpa [M] using hd
  have hch : Minv 0 0 * M 0 0 + Minv 0 1 * M 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 0
  have hch01 : Minv 0 0 * M 0 1 + Minv 0 1 * M 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 1
  have hch10 : Minv 1 0 * M 0 0 + Minv 1 1 * M 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 0
  have hch11 : Minv 1 0 * M 0 1 + Minv 1 1 * M 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 1
  have hdet_mul_tr : M.det * (Minv 0 0 + Minv 1 1) = M 0 0 + M 1 1 := by
    rw [Matrix.det_fin_two]
    linear_combination M 1 1 * hch - M 0 1 * hch10 - M 1 0 * hch01 + M 0 0 * hch11
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ← hdet_mul_tr, hdet, ← mul_assoc,
    ← Units.val_mul, ← zpow_add]
  simp

private lemma jonesPolynomial_threeStrand_genericUnit (b : BraidGroup 3) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ) (⟨2, b⟩ : MarkovBraid).jonesPolynomial =
      (((-genericUnit ℤ) ^ Multiplicative.toAdd
        (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        ((genericUnit ℤ : ℤ[T;T⁻¹]) ^ 2 + (((genericUnit ℤ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
          Matrix.trace (reducedBurauCol 3 (genericUnit ℤ ^ 2) b :
            Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])) := by
  let a : ℤ[T;T⁻¹]ˣ := genericUnit ℤ
  have hrev_mir :
      (⟨2, b⁻¹⟩ : MarkovBraid).jonesPolynomial =
        LaurentPolynomial.invert (⟨2, b⟩ : MarkovBraid).jonesPolynomial := by
    have hbm : BraidGroup.reverse (BraidGroup.mirror b) = b⁻¹ := by
      induction b using BraidGroup.sigma_induction_on with
      | sigma i => simp
      | one => simp
      | mul x y hx hy => simp [hx, hy, mul_inv_rev]
      | inv x hx => simp [hx]
    have h1 : (⟨2, b⁻¹⟩ : MarkovBraid) = (⟨2, b⟩ : MarkovBraid).mirror.reverse := by
      simp [MarkovBraid.mirror_mk, MarkovBraid.reverse_mk, hbm]
    rw [h1, MarkovBraid.jonesPolynomial_reverse, MarkovBraid.jonesPolynomial_mirror]
  have htr := jonesTrace_threeStrand_eq a b⁻¹
  rw [MarkovBraid.jonesTrace_eq_jonesDelta_mul_eval₂_jonesPolynomial, hrev_mir] at htr
  have hδ : jonesDelta a ≠ 0 := by
    intro h
    rw [jonesDelta_def] at h
    have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 2) h
    simp [a, genericUnit_val, genericUnit_inv, T_pow] at hc
  have hcancel := mul_left_cancel₀ hδ htr
  have heval_inv :
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (a⁻¹ ^ 2)
          (LaurentPolynomial.invert (⟨2, b⟩ : MarkovBraid).jonesPolynomial) =
        eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (a ^ 2) (⟨2, b⟩ : MarkovBraid).jonesPolynomial := by
    induction (⟨2, b⟩ : MarkovBraid).jonesPolynomial using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n c =>
      simp only [map_mul, invert_C, eval₂_C, invert_T, eval₂_T, inv_pow, inv_zpow, zpow_neg,
        inv_inv]
  rw [heval_inv] at hcancel
  have hinv_tr := trace_reducedBurauCol_three_inv (a ^ 4) b
  rw [hinv_tr] at hcancel
  simp only [map_inv, toAdd_inv] at hcancel
  generalize Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) = w
    at hcancel ⊢
  have hexp1 :
      (((-a⁻¹ ^ 2) ^ (-w) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (((-a ^ 2) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    rw [zpow_neg, ← inv_zpow]
    congr 2
  have hexp2 :
      (((a⁻¹ ^ 6) ^ (-w) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        ((((-a ^ 4) ^ (-w) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) =
      (((-a ^ 2) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    rw [← Units.val_mul, zpow_neg, ← inv_zpow, zpow_neg, ← inv_zpow, ← mul_zpow]
    congr 2
    apply Units.ext
    simp only [inv_neg, inv_pow, inv_inv, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val]
    have ha4 : (a : ℤ[T;T⁻¹]) ^ 4 * (((a ^ 4)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 :=
      (a ^ 4).mul_inv
    linear_combination -((a : ℤ[T;T⁻¹]) ^ 2) * ha4
  rw [hexp1, ← mul_assoc, hexp2, ← mul_add] at hcancel
  have hcast : Int.castRingHom ℤ[T;T⁻¹] = C := Subsingleton.elim _ _
  have hpoly :
      (⟨2, b⟩ : MarkovBraid).jonesPolynomial =
        (((-genericUnit ℤ) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          ((genericUnit ℤ : ℤ[T;T⁻¹]) ^ 2 + (((genericUnit ℤ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
            Matrix.trace (reducedBurauCol 3 (genericUnit ℤ ^ 2) b :
              Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])) := by
    apply eval₂_C_genericUnit_sq_injective
    rw [← hcast]
    refine hcancel.trans ?_
    simp only [a, map_mul, map_add, map_pow, genericUnit_val, genericUnit_inv]
    congr 1
    · have hu_neg :
          Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2)).toMonoidHom
            (-genericUnit ℤ) = -(genericUnit ℤ ^ 2) :=
        Units.ext (by simp [genericUnit_val])
      have hz :
          (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2)).toMonoidHom
              (((-genericUnit ℤ) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
            ((Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2)).toMonoidHom
              (-genericUnit ℤ) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
        rw [← Units.coe_map, map_zpow]
      have hz' :
          eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2)
              (((-genericUnit ℤ) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
            (((-(genericUnit ℤ ^ 2)) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
        change (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2)).toMonoidHom _ = _
        rw [hz, hu_neg]
      exact hz'.symm
    · congr 1
      · simp [genericUnit_val, genericUnit_inv, T_pow]
      · rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
        have hmat := map_coe_reducedBurauCol_of_eq
          (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2)) 3
          (t := genericUnit ℤ ^ 2) (t' := genericUnit ℤ ^ 4) (by
            simp [genericUnit_val, ← pow_mul]) b
        have h00 := congrFun (congrFun hmat 0) 0
        have h11 := congrFun (congrFun hmat 1) 1
        simp only [Matrix.map_apply] at h00 h11
        rw [h00, h11]
  have heval_id :
      ∀ p : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ) p = p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ => simp [hq₁, hq₂]
    | C_mul_T n c => simp [genericUnit_zpow_val]
  rw [hpoly, heval_id]

/-- **Birman's 1985 three-strand Jones–Burau trace formula**: for any commutative ring $R$, unit
$u \in R^\times$, and 3-braid $b \in B_3$, evaluating `MarkovBraid.jonesPolynomial ⟨2, b⟩` at $u$
equals $(-u)^{w(b)} (u^2 + u^{-2} + \mathrm{tr}(\overline{\beta}_3(u^2)(b)))$. -/
theorem eval₂_jonesPolynomial_threeStrand_eq {R : Type*} [CommRing R] (u : Rˣ)
    (b : BraidGroup 3) :
    eval₂ (Int.castRingHom R) u (⟨2, b⟩ : MarkovBraid).jonesPolynomial =
      (((-u) ^ Multiplicative.toAdd
        (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R) *
        ((u : R) ^ 2 + ((u⁻¹ : Rˣ) : R) ^ 2 +
          Matrix.trace (reducedBurauCol 3 (u ^ 2) b : Matrix (Fin 2) (Fin 2) R)) := by
  let φ : ℤ[T;T⁻¹] →+* R := eval₂ (Int.castRingHom R) u
  have hφ_gen : φ (genericUnit ℤ : ℤ[T;T⁻¹]) = (u : R) := by
    simp [φ, genericUnit_val]
  have hφ_gen_inv : φ (((genericUnit ℤ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = ((u⁻¹ : Rˣ) : R) := by
    simp [φ, genericUnit_inv]
  have hbase := congrArg φ (jonesPolynomial_threeStrand_genericUnit b)
  have hcomp :
      φ (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ) (⟨2, b⟩ : MarkovBraid).jonesPolynomial) =
        eval₂ (Int.castRingHom R) u (⟨2, b⟩ : MarkovBraid).jonesPolynomial := by
    induction (⟨2, b⟩ : MarkovBraid).jonesPolynomial using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | C_mul_T n c => simp [φ, genericUnit_zpow_val]
  rw [hcomp] at hbase
  rw [hbase]
  have htr_map :
      φ (Matrix.trace (reducedBurauCol 3 (genericUnit ℤ ^ 2) b :
          Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])) =
        Matrix.trace (reducedBurauCol 3 (u ^ 2) b : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    have hmat := map_coe_reducedBurauCol_of_eq φ 3
      (t := genericUnit ℤ ^ 2) (t' := u ^ 2) (by simp [φ, genericUnit_val]) b
    have h00 := congrFun (congrFun hmat 0) 0
    have h11 := congrFun (congrFun hmat 1) 1
    simp only [Matrix.map_apply] at h00 h11
    rw [h00, h11]
  have hexp_map :
      φ ((((-genericUnit ℤ) ^ Multiplicative.toAdd
          (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) =
        (((-u) ^ Multiplicative.toAdd
          (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) : Rˣ) : R) := by
    generalize Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) = w
    have hu : Units.map φ.toMonoidHom (-genericUnit ℤ) = -u :=
      Units.ext (by simp [φ])
    have hz :
        φ.toMonoidHom (((-genericUnit ℤ) ^ w : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
          ((Units.map φ.toMonoidHom (-genericUnit ℤ) ^ w : Rˣ) : R) := by
      rw [← Units.coe_map, map_zpow]
    change φ.toMonoidHom _ = _
    rw [hz, hu]
  simp only [map_mul, map_add, map_pow, hφ_gen, hφ_gen_inv, htr_map, hexp_map]

private lemma odd_componentCount_threeStrand_iff_even_exponentSum (b : BraidGroup 3) :
    Odd (⟨2, b⟩ : MarkovBraid).componentCount ↔
      Even (Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b)) := by
  have hmul_step :
      ∀ u v : BraidGroup 3,
        (Odd (⟨2, u * v⟩ : MarkovBraid).componentCount ↔
          Even (Multiplicative.toAdd
            (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (u * v)))) ↔
        (Odd (⟨2, v⟩ : MarkovBraid).componentCount ↔
          Even (Multiplicative.toAdd
            (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) v))) := by
    intro u
    induction u using BraidGroup.sigma_induction_on with
    | sigma i =>
      intro v
      have hflip := MarkovBraid.odd_componentCount_sigma_mul_iff (n := 2) v i
      rw [hflip, ← Nat.not_odd_iff_even, map_mul, toAdd_mul, exponentSum_sigma, toAdd_ofAdd,
        Int.even_add]
      have h1 : ¬ Even (1 : ℤ) := by decide
      tauto
    | one =>
      intro v
      simp
    | mul u₁ u₂ hu₁ hu₂ =>
      intro v
      rw [mul_assoc, hu₁ (u₂ * v), hu₂ v]
    | inv u₁ hu₁ =>
      intro v
      have h := hu₁ (u₁⁻¹ * v)
      rw [mul_inv_cancel_left] at h
      exact h.symm
  have h1 := hmul_step b 1
  rw [mul_one, MarkovBraid.componentCount_one, map_one, toAdd_one] at h1
  have h3 : Odd (2 + 1) := by decide
  have h0 : Even (0 : ℤ) := by decide
  tauto

/-- **Compressed even-writhe three-strand Jones–Burau trace formula**: when a 3-braid $b \in B_3$
has even exponent sum $w(b) = 2k$ (hence odd closure component count), evaluating
`halfExponentCompress (jonesPolynomial ⟨2, b⟩)` at any unit $t \in R^\times$ equals
$t^k (t + t^{-1} + \mathrm{tr}(\overline{\beta}_3(t)(b)))$. -/
theorem eval₂_halfExponentCompress_jonesPolynomial_threeStrand_of_exponentSum_eq
    {R : Type*} [CommRing R] (t : Rˣ) (b : BraidGroup 3) {k : ℤ}
    (hw : Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) b) = 2 * k) :
    eval₂ (Int.castRingHom R) t
        (halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial) =
      ((t ^ k : Rˣ) : R) *
        ((t : R) + ((t⁻¹ : Rˣ) : R) +
          Matrix.trace (reducedBurauCol 3 t b : Matrix (Fin 2) (Fin 2) R)) := by
  have hodd_comp : Odd (⟨2, b⟩ : MarkovBraid).componentCount :=
    (odd_componentCount_threeStrand_iff_even_exponentSum b).mpr ⟨k, by omega⟩
  have hcomp_poly :=
    MarkovBraid.eval₂_sq_halfExponentCompress_of_odd (β := ⟨2, b⟩) hodd_comp
  have h3 := congrArg (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ)) hcomp_poly
  have hcast : Int.castRingHom ℤ[T;T⁻¹] = C := Subsingleton.elim _ _
  have h3_lhs :
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ)
          (eval₂ C (genericUnit ℤ ^ 2)
            (halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial)) =
        eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2)
          (halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial) := by
    rw [hcast]
    induction halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial using
      LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n c =>
      simp only [map_mul, eval₂_C, eval₂_T]
      congr 1
      have hu : ((genericUnit ℤ ^ 2 : ℤ[T;T⁻¹]ˣ) ^ n) = genericUnit ℤ ^ (2 * n) :=
        (zpow_mul (genericUnit ℤ) 2 n).symm
      rw [hu, genericUnit_zpow_val, eval₂_T, genericUnit_zpow_val]
  rw [h3_lhs, MarkovBraid.eval₂_jonesPolynomial_threeStrand_eq (genericUnit ℤ) b, hw] at h3
  have hpow_neg :
      (((-genericUnit ℤ) ^ (2 * k) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        (((genericUnit ℤ ^ 2) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    congr 1
    rw [zpow_mul, zpow_two, neg_mul_neg, sq]
  rw [hpow_neg, hcast] at h3
  have hpoly_eq :
      halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial =
        (((genericUnit ℤ) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          ((genericUnit ℤ : ℤ[T;T⁻¹]) + (((genericUnit ℤ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) +
            Matrix.trace (reducedBurauCol 3 (genericUnit ℤ) b :
              Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])) := by
    apply eval₂_C_genericUnit_sq_injective
    rw [h3]
    simp only [map_mul, map_add, genericUnit_val, genericUnit_inv]
    congr 1
    · have hu :
          Units.map (eval₂ C (genericUnit ℤ ^ 2)).toMonoidHom (genericUnit ℤ) =
            genericUnit ℤ ^ 2 :=
        Units.ext (by simp [genericUnit_val])
      have hz :
          (eval₂ C (genericUnit ℤ ^ 2)).toMonoidHom
              (((genericUnit ℤ) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
            ((Units.map (eval₂ C (genericUnit ℤ ^ 2)).toMonoidHom (genericUnit ℤ) ^ k :
              ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
        rw [← Units.coe_map, map_zpow]
      have hz' :
          eval₂ C (genericUnit ℤ ^ 2) (((genericUnit ℤ) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
            (((genericUnit ℤ ^ 2) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
        simp
      exact hz'.symm
    · congr 1
      · simp [genericUnit_val, genericUnit_inv, T_pow]
      · rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
        have hmat := map_coe_reducedBurauCol_of_eq (eval₂ C (genericUnit ℤ ^ 2)) 3
          (t := genericUnit ℤ) (t' := genericUnit ℤ ^ 2) (by simp [genericUnit_val]) b
        have h00 := congrFun (congrFun hmat 0) 0
        have h11 := congrFun (congrFun hmat 1) 1
        simp only [Matrix.map_apply] at h00 h11
        rw [h00, h11]
  let φ : ℤ[T;T⁻¹] →+* R := eval₂ (Int.castRingHom R) t
  have heval := congrArg φ hpoly_eq
  have hcomp_eval :
      φ (halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial) =
        eval₂ (Int.castRingHom R) t
          (halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial) := by
    induction halfExponentCompress (⟨2, b⟩ : MarkovBraid).jonesPolynomial using
      LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n c => simp only [map_mul, eval₂_C, eval₂_T, φ]
  rw [hcomp_eval] at heval
  rw [heval]
  have hu : Units.map φ.toMonoidHom (genericUnit ℤ) = t :=
    Units.ext (by simp [φ])
  have hz :
      φ.toMonoidHom (((genericUnit ℤ) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        ((Units.map φ.toMonoidHom (genericUnit ℤ) ^ k : Rˣ) : R) := by
    rw [← Units.coe_map, map_zpow]
  have hz' : φ ((((genericUnit ℤ) ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) =
      ((t ^ k : Rˣ) : R) := by
    change φ.toMonoidHom _ = _
    rw [hz, hu]
  have htr_map :
      φ (Matrix.trace (reducedBurauCol 3 (genericUnit ℤ) b :
          Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])) =
        Matrix.trace (reducedBurauCol 3 t b : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]
    have hmat := map_coe_reducedBurauCol_of_eq φ 3
      (t := genericUnit ℤ) (t' := t) (by simp [φ, genericUnit_val]) b
    have h00 := congrFun (congrFun hmat 0) 0
    have h11 := congrFun (congrFun hmat 1) 1
    simp only [Matrix.map_apply] at h00 h11
    rw [h00, h11]
  simp only [map_mul, map_add, hz', htr_map, genericUnit_val, genericUnit_inv, φ,
    eval₂_T, zpow_one, zpow_neg_one]

end PaperLib.MarkovBraid

/-! ### 2. Fox's Trapezoidal Conjecture (Canonical Open Conjecture) -/

namespace PaperLib.KnotTheory

open TauCeti _root_.LaurentPolynomial

/-- **Fox's trapezoidal conjecture** (Fox, 1962, Problem 12): for every planar alternating knot
diagram $D$, the alternating-sign coefficients $\alpha_0, \dots, \alpha_{2n}$ of its normalized
Alexander polynomial $\Delta_D(t) = \pm \sum_{i=0}^{2n} \alpha_i (-t)^i$ form a trapezoidal
sequence (`IsTrapezoidalFin`). -/
def FoxTrapezoidalConjecture : Prop :=
  ∀ {m : ℕ} (D : OrientedPDCode m),
    D.toPDCode.IsPlanar → D.toPDCode.IsAlternating → D.componentCount = 1 →
      ∃ (n : ℕ) (ε : ℤˣ) (α : Fin (2 * n + 1) → ℤ),
        D.normalizedAlexanderPoly =
          (ε : ℤ) • ∑ i : Fin (2 * n + 1),
            C (α i * (-1 : ℤ) ^ (i : ℕ)) * T ((i : ℤ) - (n : ℤ)) ∧
        IsTrapezoidalFin α

/-- Definitional equation for `FoxTrapezoidalConjecture`. -/
lemma foxTrapezoidalConjecture_def :
    FoxTrapezoidalConjecture =
      (∀ {m : ℕ} (D : OrientedPDCode m),
        D.toPDCode.IsPlanar → D.toPDCode.IsAlternating → D.componentCount = 1 →
          ∃ (n : ℕ) (ε : ℤˣ) (α : Fin (2 * n + 1) → ℤ),
            D.normalizedAlexanderPoly =
              (ε : ℤ) • ∑ i : Fin (2 * n + 1),
                C (α i * (-1 : ℤ) ^ (i : ℕ)) * T ((i : ℤ) - (n : ℤ)) ∧
            IsTrapezoidalFin α) := by
  rfl

/-- Characterization of `FoxTrapezoidalConjecture`. -/
@[grind =]
lemma foxTrapezoidalConjecture_iff :
    FoxTrapezoidalConjecture ↔
      ∀ {m : ℕ} (D : OrientedPDCode m),
        D.toPDCode.IsPlanar → D.toPDCode.IsAlternating → D.componentCount = 1 →
          ∃ (n : ℕ) (ε : ℤˣ) (α : Fin (2 * n + 1) → ℤ),
            D.normalizedAlexanderPoly =
              (ε : ℤ) • ∑ i : Fin (2 * n + 1),
                C (α i * (-1 : ℤ) ^ (i : ℕ)) * T ((i : ℤ) - (n : ℤ)) ∧
            IsTrapezoidalFin α := by
  exact Iff.rfl

/-- Conditional on `FoxTrapezoidalConjecture`, the alternating-sign Alexander coefficients of
every planar alternating knot diagram are unimodal. -/
theorem FoxTrapezoidalConjecture.isUnimodalFin (h : FoxTrapezoidalConjecture)
    {m : ℕ} (D : OrientedPDCode m)
    (hpl : D.toPDCode.IsPlanar) (halt : D.toPDCode.IsAlternating) (hknot : D.componentCount = 1) :
    ∃ (n : ℕ) (ε : ℤˣ) (α : Fin (2 * n + 1) → ℤ),
      D.normalizedAlexanderPoly =
        (ε : ℤ) • ∑ i : Fin (2 * n + 1),
          C (α i * (-1 : ℤ) ^ (i : ℕ)) * T ((i : ℤ) - (n : ℤ)) ∧
      IsUnimodalFin α := by
  obtain ⟨n, ε, α, heq, htrap⟩ := h D hpl halt hknot
  exact ⟨n, ε, α, heq, htrap.isUnimodalFin⟩

end PaperLib.KnotTheory
