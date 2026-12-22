module

public import PaperLib.Probability.Control.AbsorbingGame.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs

import PaperLib.Probability.Control.AbsorbingGame.ShapleySnow
import Mathlib.Topology.Algebra.Polynomial

/-!
# Limit Value of Finite Absorbing Games, Kohlberg's Existence Theorem, and Algebraicity

This module develops the asymptotic (vanishing-discount) value theory for finite two-player
zero-sum absorbing games:
(1) the limit value $v(G) = \lim_{\lambda \to 0^+} v_\lambda(G)$ (`limitValue`), Kohlberg's
existence theorem (`tendsto_discountedValue_limitValue`) via bivariate Shapley--Snow minor
determinant elimination and interval connectedness/compactness, and fundamental bounds and
symmetry/scaling laws (`abs_limitValue_le`, `limitValue_affineScale_of_nonneg`,
`limitValue_transposeNeg`, `IsSymmetric.limitValue_affineScale`);
(2) the pointwise stationary limit payoff $\gamma_0(x, y)$ (`limitPayoff`), convergence
$\gamma_\lambda(x, y) \to \gamma_0(x, y)$ (`tendsto_discountedPayoff_limitPayoff`), stationary
security bounds (`inf'_limitPayoff_le_limitValue`, `limitValue_le_sup'_limitPayoff`), and the
equalizer criterion (`limitValue_eq_of_equalizer`);
(3) Everett's Big Match (`bigMatch`), proving $v_\lambda(\mathrm{BigMatch}) = v(\mathrm{BigMatch})
= 1/2$ while every stationary strategy of Player $1$ guarantees at most $0$;
(4) algebraicity over $\mathbb{Q}$ of $v(G)$ for every rational absorbing game $G$
(`IsRational.exists_poly_aeval_limitValue_eq_zero`, `IsRational.isAlgebraic_limitValue`); and
(5) canonical open conjecture predicates (`TightAlgebraicDegreeConjecture`,
`AlgebraicLimitValueUniversalityConjecture`).

## Main declarations

* `PaperLib.ProbabilityTheory.AbsorbingGame.limitValue`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.tendsto_discountedValue_limitValue`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.abs_limitValue_le`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.limitValue_affineScale_of_nonneg`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.limitValue_transposeNeg`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.IsSymmetric.limitValue_affineScale`.
* `PaperLib.ProbabilityTheory.AbsorbingGame.limitPayoff`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.tendsto_discountedPayoff_limitPayoff`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.inf'_limitPayoff_le_limitValue`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.limitValue_le_sup'_limitPayoff`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.limitValue_eq_of_equalizer`.
* `PaperLib.ProbabilityTheory.AbsorbingGame.bigMatch`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.bigMatch_discountedValue`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.bigMatch_isOptimalStationary`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.bigMatch_limitValue`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.bigMatch_inf'_limitPayoff_eq_zero`.
* `PaperLib.ProbabilityTheory.AbsorbingGame.IsRational.exists_poly_aeval_limitValue_eq_zero`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.IsRational.isAlgebraic_limitValue`.
* `PaperLib.ProbabilityTheory.AbsorbingGame.TightAlgebraicDegreeConjecture`,
  `PaperLib.ProbabilityTheory.AbsorbingGame.AlgebraicLimitValueUniversalityConjecture`.

## References

* D. Blackwell and T. S. Ferguson, *The Big Match*, The Annals of Mathematical Statistics (1968),
  doi:10.1214/aoms/1177698513.
* E. Kohlberg, *Repeated Games with Absorbing States*, The Annals of Statistics (1974),
  doi:10.1214/aos/1176342760.
* T. Bewley and E. Kohlberg, *The Asymptotic Theory of Stochastic Games*, Mathematics of Operations
  Research (1976), doi:10.1287/moor.1.3.197.
* J. Filar and K. Vrieze, *Competitive Markov Decision Processes*, Springer (1996),
  doi:10.1007/978-1-4612-4054-9.
* L. Attia and M. Oliu-Barton, *A formula for the value of a stochastic game*, Proceedings of the
  National Academy of Sciences (2019), doi:10.1073/pnas.1908643116.
* O. Kallenberg, *Foundations of Modern Probability*, Springer (2021),
  doi:10.1007/978-3-030-61871-1.
* Miquel Oliu-Barton, *Absorbing games with irrational values*, arXiv:2307.03570 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

namespace AbsorbingGame

open Convexity Filter Finset Matrix Polynomial Topology

/-! ### 1. Bivariate minor elimination and Kohlberg's existence theorem -/

section BivariateElimination

private noncomputable def minorBivariatePoly {I J K : Type*} [CommRing K]
    (g q w : Matrix I J K) (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J) :
    Polynomial (Polynomial K) :=
  (Matrix.of fun (a b : Fin r) ↦
    Polynomial.C
      (Polynomial.X * Polynomial.C (g (eI a) (eJ b)) +
        (1 - Polynomial.X) * Polynomial.C (q (eI a) (eJ b) * w (eI a) (eJ b))) -
    Polynomial.C
      (Polynomial.X + (1 - Polynomial.X) * Polynomial.C (q (eI a) (eJ b))) *
        Polynomial.X).det

private lemma minorBivariatePoly_map_eval {I J K : Type*} [CommRing K]
    (g q w : Matrix I J K) (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J) (lam : K) :
    (minorBivariatePoly g q w r eI eJ).map (Polynomial.evalRingHom lam) =
      (Matrix.of fun (a b : Fin r) ↦
        Polynomial.C
          (lam * g (eI a) (eJ b) + (1 - lam) * q (eI a) (eJ b) * w (eI a) (eJ b)) -
        Polynomial.C (lam + (1 - lam) * q (eI a) (eJ b)) * Polynomial.X).det := by
  change (Polynomial.mapRingHom (Polynomial.evalRingHom lam)) _ = _
  rw [minorBivariatePoly, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, map_mul,
    mul_assoc]

private lemma minorBivariatePoly_map_map {I J K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (g q w : Matrix I J K) (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J) :
    (minorBivariatePoly g q w r eI eJ).map (Polynomial.mapRingHom φ) =
      minorBivariatePoly (g.map φ) (q.map φ) (w.map φ) r eI eJ := by
  change (Polynomial.mapRingHom (Polynomial.mapRingHom φ)) _ = _
  rw [minorBivariatePoly, minorBivariatePoly, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_add, Polynomial.map_one, map_mul]

private lemma continuous_bivariate_eval {K : Type*} [Field K] [Algebra K ℝ]
    (P : Polynomial (Polynomial K)) :
    Continuous
      (fun p : ℝ × ℝ ↦ (P.map (Polynomial.aeval (R := K) p.1).toRingHom).eval p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ (P.map (Polynomial.aeval (R := K) p.1).toRingHom).eval p.2) =
      fun p : ℝ × ℝ ↦ ∑ k ∈ P.support, ((P.coeff k).map (algebraMap K ℝ)).eval p.1 * p.2 ^ k := by
    ext ⟨lam, z⟩
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Polynomial.aeval (R := K) lam (P.coeff k) * z ^ k = _
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  have hterm : ∀ k ∈ P.support,
      Continuous (fun p : ℝ × ℝ ↦ ((P.coeff k).map (algebraMap K ℝ)).eval p.1 * p.2 ^ k) :=
    fun k _ ↦ (((P.coeff k).map (algebraMap K ℝ)).continuous.comp continuous_fst).mul (by fun_prop)
  fun_prop

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (k : ℕ) : (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma exists_nonzero_poly_vanishing_on_cluster {K : Type*} [Field K] [Algebra K ℝ]
    {ι : Type*} [Finite ι] (P : ι → Polynomial (Polynomial K)) (hne : ∃ i, P i ≠ 0)
    (S : Set (ℝ × ℝ))
    (hS : ∀ p ∈ S,
      p.1 ≠ 0 ∧ ∃ i, P i ≠ 0 ∧
        ((P i).map (Polynomial.aeval (R := K) p.1).toRingHom).eval p.2 = 0) :
    ∃ R : Polynomial K, R ≠ 0 ∧ ∀ z : ℝ, (0, z) ∈ closure S → Polynomial.aeval z R = 0 := by
  let _ := Fintype.ofFinite ι
  classical
  let F := { i : ι // P i ≠ 0 }
  obtain ⟨i₀, hi₀⟩ := hne
  have : Nonempty F := ⟨⟨i₀, hi₀⟩⟩
  let Q : Polynomial (Polynomial K) := ∏ α : F, P α.val
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ ↦ α.property
  have hQ_supp : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ_ne
  let d : ℕ := Q.support.inf' hQ_supp fun k ↦ (Q.coeff k).rootMultiplicity 0
  have hd_dvd : ∀ k : ℕ, (Polynomial.X : Polynomial K) ^ d ∣ Q.coeff k := by
    intro k
    by_cases hk : k ∈ Q.support
    · have hle : d ≤ (Q.coeff k).rootMultiplicity 0 := Finset.inf'_le _ hk
      have hdvd0 : (Polynomial.X - Polynomial.C 0) ^ d ∣ Q.coeff k :=
        (Polynomial.le_rootMultiplicity_iff (Polynomial.mem_support_iff.mp hk)).mp hle
      simpa using hdvd0
    · rw [Polynomial.notMem_support_iff.mp hk]
      exact dvd_zero _
  let Qtilde : Polynomial (Polynomial K) :=
    ∑ k ∈ Q.support, Polynomial.monomial k (Q.coeff k / Polynomial.X ^ d)
  have hQtilde_coeff : ∀ k : ℕ, Qtilde.coeff k = Q.coeff k / Polynomial.X ^ d := by
    intro k
    simp only [Qtilde, coeff_finset_sum, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k ∈ Q.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; exact ite_eq_right_iff.mpr fun hbk ↦ False.elim (hb hbk.symm)
      · intro hnk; exact False.elim (hnk hk)
    · have h0 : Q.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0, EuclideanDomain.zero_div]
      refine Finset.sum_eq_zero fun b hb_mem ↦ ite_eq_right_iff.mpr fun hb ↦ False.elim (hk ?_)
      rw [hb]; exact hb_mem
  have hQ_fac : Polynomial.C ((Polynomial.X : Polynomial K) ^ d) * Qtilde = Q := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [Polynomial.coeff_C_mul, hQtilde_coeff k]
    exact EuclideanDomain.mul_div_cancel' (pow_ne_zero d Polynomial.X_ne_zero) (hd_dvd k)
  let R : Polynomial K := Qtilde.map (Polynomial.evalRingHom 0)
  have hR_ne : R ≠ 0 := by
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
      Finset.exists_mem_eq_inf' hQ_supp fun k ↦ (Q.coeff k).rootMultiplicity 0
    have hcoeff_ne : Q.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀_mem
    intro hR0
    have hcoeff0 : R.coeff k₀ = 0 := by simp [hR0]
    simp only [R, Polynomial.coeff_map, Polynomial.coe_evalRingHom] at hcoeff0
    have hXdvd : Polynomial.X ∣ Qtilde.coeff k₀ :=
      Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hcoeff0)
    have hXsucc : Polynomial.X ^ (d + 1) ∣ Q.coeff k₀ := by
      have hmul := congr_arg (fun f ↦ f.coeff k₀) hQ_fac
      rw [Polynomial.coeff_C_mul] at hmul
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left _ hXdvd
    have hle : d + 1 ≤ (Q.coeff k₀).rootMultiplicity 0 :=
      (Polynomial.le_rootMultiplicity_iff hcoeff_ne).mpr (by simpa using hXsucc)
    change d = (Q.coeff k₀).rootMultiplicity 0 at hk₀_eq
    omega
  refine ⟨R, hR_ne, fun z hz ↦ ?_⟩
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ (Qtilde.map (Polynomial.aeval (R := K) p.1).toRingHom).eval p.2) :=
    continuous_bivariate_eval Qtilde
  have hvanish : ∀ p ∈ S,
      (Qtilde.map (Polynomial.aeval (R := K) p.1).toRingHom).eval p.2 = 0 := by
    rintro ⟨lam, w⟩ hp
    obtain ⟨hlam_ne, i, hi_ne, hi⟩ := hS (lam, w) hp
    dsimp only at hlam_ne hi
    have hQ_eval : (Q.map (Polynomial.aeval (R := K) lam).toRingHom).eval w = 0 := by
      change ((Polynomial.mapRingHom (Polynomial.aeval (R := K) lam).toRingHom) Q).eval w = 0
      rw [map_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi_ne⟩ : F)) hi
    have hmap := congr_arg (Polynomial.map (Polynomial.aeval (R := K) lam).toRingHom) hQ_fac
    rw [← hmap, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C] at hQ_eval
    change Polynomial.aeval (R := K) lam ((Polynomial.X : Polynomial K) ^ d) *
      (Qtilde.map (Polynomial.aeval (R := K) lam).toRingHom).eval w = 0 at hQ_eval
    rw [map_pow, Polynomial.aeval_X] at hQ_eval
    exact (mul_eq_zero.mp hQ_eval).resolve_left (pow_ne_zero d hlam_ne)
  have hzero_cl :
      (Qtilde.map (Polynomial.aeval (R := K) (0 : ℝ)).toRingHom).eval z = 0 :=
    closure_minimal (fun p hp ↦ hvanish p hp) (isClosed_eq hcont continuous_const) hz
  have h0_eq :
      (Qtilde.map (Polynomial.aeval (R := K) (0 : ℝ)).toRingHom).eval z =
        Polynomial.aeval z R := by
    have hmap : Qtilde.map (Polynomial.aeval (R := K) (0 : ℝ)).toRingHom =
        R.map (algebraMap K ℝ) := by
      ext k
      simp only [R, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      change Polynomial.aeval (R := K) (0 : ℝ) (Qtilde.coeff k) = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [hmap, Polynomial.aeval_def, Polynomial.eval_map]
  rwa [← h0_eq]

private lemma exists_nonzero_rat_poly_cluster {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (g q w : Matrix I J ℚ)
    (G : AbsorbingGame I J)
    (hg : ∀ i j, (g i j : ℝ) = G.g i j)
    (hq : ∀ i j, (q i j : ℝ) = G.q i j)
    (hw : ∀ i j, (w i j : ℝ) = G.w i j) :
    ∃ R : Polynomial ℚ, R ≠ 0 ∧
      ∀ z : ℝ, (0, z) ∈ closure { p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 1 ∧ p.2 = G.discountedValue p.1 } →
        Polynomial.aeval z R = 0 := by
  let m : ℕ := min (Fintype.card I) (Fintype.card J)
  let Idx := Σ r : Fin (m + 1), (Fin r ↪ I) × (Fin r ↪ J)
  let P : Idx → Polynomial (Polynomial ℚ) := fun α ↦
    minorBivariatePoly g q w α.1.val α.2.1 α.2.2
  have hmapR : ∀ (α : Idx) (lam : ℝ),
      ((P α).map (Polynomial.aeval (R := ℚ) lam).toRingHom) =
        (Matrix.of fun (a b : Fin α.1.val) ↦
          Polynomial.C
            (lam * G.g (α.2.1 a) (α.2.2 b) +
              (1 - lam) * G.q (α.2.1 a) (α.2.2 b) * G.w (α.2.1 a) (α.2.2 b)) -
          Polynomial.C
            (lam + (1 - lam) * G.q (α.2.1 a) (α.2.2 b)) * Polynomial.X).det := by
    intro α lam
    have h1 : (P α).map (Polynomial.aeval (R := ℚ) lam).toRingHom =
        ((P α).map (Polynomial.mapRingHom (algebraMap ℚ ℝ))).map (Polynomial.evalRingHom lam) := by
      ext k
      simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
      change Polynomial.aeval (R := ℚ) lam ((P α).coeff k) = _
      rw [Polynomial.aeval_def, Polynomial.eval_map]
    rw [h1, minorBivariatePoly_map_map, minorBivariatePoly_map_eval]
    congr 1
    ext a b
    simp only [Matrix.of_apply, Matrix.map_apply, eq_ratCast, hg, hq, hw]
  have hstep : ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      ∃ α : Idx, P α ≠ 0 ∧
        ((P α).map (Polynomial.aeval (R := ℚ) lam).toRingHom).eval
          (G.discountedValue lam) = 0 := by
    intro lam hlam
    obtain ⟨_, _, r, eI, eJ, _, _, hr_le, _, _, hPeval, _, hPne0⟩ :=
      G.exists_shapleySnow_auxMatrix_submatrix hlam
    let α : Idx := ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, eI, eJ⟩
    have hPα_ne : P α ≠ 0 := by
      intro h0
      apply hPne0
      have hm := hmapR α lam
      rw [h0, Polynomial.map_zero] at hm
      exact hm.symm
    have hPα_eval :
        ((P α).map (Polynomial.aeval (R := ℚ) lam).toRingHom).eval
          (G.discountedValue lam) = 0 := by
      rw [hmapR α lam]
      exact hPeval
    exact ⟨α, hPα_ne, hPα_eval⟩
  obtain ⟨α₁, hα₁_ne, _⟩ := hstep 1 ⟨zero_lt_one, le_rfl⟩
  exact exists_nonzero_poly_vanishing_on_cluster P ⟨α₁, hα₁_ne⟩
    { p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 1 ∧ p.2 = G.discountedValue p.1 }
    fun p hp ↦ ⟨hp.1.1.ne', by
      obtain ⟨α, hne, heval⟩ := hstep p.1 hp.1
      exact ⟨α, hne, hp.2 ▸ heval⟩⟩

private lemma exists_nonzero_real_poly_cluster {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (G : AbsorbingGame I J) :
    ∃ R : Polynomial ℝ, R ≠ 0 ∧
      ∀ z : ℝ, (0, z) ∈ closure { p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 1 ∧ p.2 = G.discountedValue p.1 } →
        R.eval z = 0 := by
  let m : ℕ := min (Fintype.card I) (Fintype.card J)
  let Idx := Σ r : Fin (m + 1), (Fin r ↪ I) × (Fin r ↪ J)
  let P : Idx → Polynomial (Polynomial ℝ) := fun α ↦
    minorBivariatePoly G.g G.q G.w α.1.val α.2.1 α.2.2
  have hstep : ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      ∃ α : Idx, P α ≠ 0 ∧
        ((P α).map (Polynomial.aeval (R := ℝ) lam).toRingHom).eval
          (G.discountedValue lam) = 0 := by
    intro lam hlam
    obtain ⟨_, _, r, eI, eJ, _, _, hr_le, _, _, hPeval, _, hPne0⟩ :=
      G.exists_shapleySnow_auxMatrix_submatrix hlam
    let α : Idx := ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, eI, eJ⟩
    have haeval : (Polynomial.aeval (R := ℝ) lam).toRingHom = Polynomial.evalRingHom lam := rfl
    have hPα_ne : P α ≠ 0 := by
      intro h0
      apply hPne0
      have hm := minorBivariatePoly_map_eval G.g G.q G.w r eI eJ lam
      change (P α).map (Polynomial.evalRingHom lam) = _ at hm
      rw [h0, Polynomial.map_zero] at hm
      exact hm.symm
    have hPα_eval :
        ((P α).map (Polynomial.aeval (R := ℝ) lam).toRingHom).eval
          (G.discountedValue lam) = 0 := by
      rw [haeval]
      exact (congr_arg (Polynomial.eval (G.discountedValue lam))
        (minorBivariatePoly_map_eval G.g G.q G.w r eI eJ lam)).trans hPeval
    exact ⟨α, hPα_ne, hPα_eval⟩
  obtain ⟨α₁, hα₁_ne, _⟩ := hstep 1 ⟨zero_lt_one, le_rfl⟩
  obtain ⟨R, hR_ne, hR_van⟩ := exists_nonzero_poly_vanishing_on_cluster P ⟨α₁, hα₁_ne⟩
    { p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 1 ∧ p.2 = G.discountedValue p.1 }
    fun p hp ↦ ⟨hp.1.1.ne', by
      obtain ⟨α, hne, heval⟩ := hstep p.1 hp.1
      exact ⟨α, hne, hp.2 ▸ heval⟩⟩
  exact ⟨R, hR_ne, fun z hz ↦ by simpa using hR_van z hz⟩

end BivariateElimination

/-! ### 2. Limit value definition, Kohlberg's existence theorem, and structural laws -/

section LimitValue

/-- Asymptotic (limit) value $v(G) = \lim_{\lambda \to 0^+} v_\lambda(G)$ of a finite absorbing
game. -/
@[expose] noncomputable def limitValue {I J : Type*} [Fintype I] [Fintype J]
    (G : AbsorbingGame I J) : ℝ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) G.discountedValue

lemma limitValue_def {I J : Type*} [Fintype I] [Fintype J] (G : AbsorbingGame I J) :
    G.limitValue = Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) G.discountedValue := rfl

private lemma mem_closure_graph_of_mem_iInter_closure {I J : Type*} [Fintype I] [Fintype J]
    (G : AbsorbingGame I J) {z : ℝ}
    (hz : z ∈ ⋂ δ : Set.Ioc (0 : ℝ) 1, closure (G.discountedValue '' Set.Ioc 0 δ.val)) :
    (0, z) ∈ closure { p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 1 ∧ p.2 = G.discountedValue p.1 } := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) 1
  have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hε) zero_lt_one, min_le_right _ _⟩
  have hz_cl : z ∈ closure (G.discountedValue '' Set.Ioc 0 δ) := Set.mem_iInter.mp hz ⟨δ, hδ_mem⟩
  obtain ⟨y, ⟨lam, hlam, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
  refine ⟨(lam, G.discountedValue lam), ⟨⟨hlam.1, hlam.2.trans hδ_mem.2⟩, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨?_, hy_dist⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hlam.1]
  linarith [hlam.2, min_le_left (ε / 2) 1]

/-- **Kohlberg's Existence Theorem**: for every finite nonempty absorbing game $G$, the
discounted value $v_\lambda(G)$ converges as $\lambda \to 0^+$ to `G.limitValue`. -/
theorem tendsto_discountedValue_limitValue {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (G : AbsorbingGame I J) :
    Filter.Tendsto G.discountedValue (nhdsWithin 0 (Set.Ioi 0)) (nhds G.limitValue) := by
  let C : ℝ := ∑ i : I, ∑ j : J, (|G.g i j| + |G.w i j|)
  have hC_bnd : ∀ i j, |G.g i j| ≤ C ∧ |G.w i j| ≤ C := fun i j ↦ by
    have hij : |G.g i j| + |G.w i j| ≤ C :=
      (Finset.single_le_sum (f := fun j' ↦ |G.g i j'| + |G.w i j'|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j', (|G.g i' j'| + |G.w i' j'|))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i))
    exact ⟨by linarith [abs_nonneg (G.w i j)], by linarith [abs_nonneg (G.g i j)]⟩
  let K : Set.Ioc (0 : ℝ) 1 → Set ℝ := fun δ ↦ closure (G.discountedValue '' Set.Ioc 0 δ.val)
  have hK_sub_Icc : ∀ δ : Set.Ioc (0 : ℝ) 1, K δ ⊆ Set.Icc (-C) C := by
    intro δ
    refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨lam, hlam, rfl⟩
    exact abs_le.mp (G.abs_discountedValue_le ⟨hlam.1, hlam.2.trans δ.property.2⟩ hC_bnd)
  have hK_conn : ∀ δ : Set.Ioc (0 : ℝ) 1, IsConnected (K δ) := by
    intro δ
    have hconn : IsConnected (G.discountedValue '' Set.Ioc 0 δ.val) :=
      (isConnected_Ioc δ.property.1).image G.discountedValue
        (G.continuousOn_discountedValue.mono (Set.Ioc_subset_Ioc_right δ.property.2))
    exact hconn.closure
  have hK_compact : ∀ δ : Set.Ioc (0 : ℝ) 1, IsCompact (K δ) := fun δ ↦
    IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure (hK_sub_Icc δ)
  have hK_dir : Directed (· ⊇ ·) K := by
    intro δ₁ δ₂
    let δ₀ : ℝ := min δ₁.val δ₂.val
    have hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_min δ₁.property.1 δ₂.property.1, (min_le_left _ _).trans δ₁.property.2⟩
    refine ⟨⟨δ₀, hδ₀⟩, ?_, ?_⟩
    · exact closure_mono (Set.image_mono (Set.Ioc_subset_Ioc_right (min_le_left _ _)))
    · exact closure_mono (Set.image_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _)))
  have : Nonempty (Set.Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
  let L : Set ℝ := ⋂ δ : Set.Ioc (0 : ℝ) 1, K δ
  obtain ⟨v₀, hv₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_dir (fun δ ↦ (hK_conn δ).nonempty) hK_compact (fun _ ↦ isClosed_closure)
  obtain ⟨R, hR_ne, hR_van⟩ := exists_nonzero_real_poly_cluster G
  have hL_sub_roots : L ⊆ (R.roots.toFinset : Set ℝ) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]
    exact hR_van z (mem_closure_graph_of_mem_iInter_closure G hz)
  have hL_subsingleton : ∀ z ∈ L, z = v₀ := by
    intro z hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hIcc : Set.Icc z v₀ ⊆ L := fun x hx ↦ Set.mem_iInter.mpr fun δ ↦
        (hK_conn δ).isPreconnected.ordConnected.out
          (Set.mem_iInter.mp hz δ) (Set.mem_iInter.mp hv₀ δ) hx
      exact (Set.Icc_infinite hlt)
        ((R.roots.toFinset.finite_toSet).subset (hIcc.trans hL_sub_roots))
    · have hIcc : Set.Icc v₀ z ⊆ L := fun x hx ↦ Set.mem_iInter.mpr fun δ ↦
        (hK_conn δ).isPreconnected.ordConnected.out
          (Set.mem_iInter.mp hv₀ δ) (Set.mem_iInter.mp hz δ) hx
      exact (Set.Icc_infinite hgt)
        ((R.roots.toFinset.finite_toSet).subset (hIcc.trans hL_sub_roots))
  have htendsto : Filter.Tendsto G.discountedValue (nhdsWithin 0 (Set.Ioi 0)) (nhds v₀) := by
    rw [tendsto_nhds]
    intro U hU hv₀U
    let K' : Set.Ioc (0 : ℝ) 1 → Set ℝ := fun δ ↦ K δ \ U
    have hK'_closed : ∀ δ : Set.Ioc (0 : ℝ) 1, IsClosed (K' δ) := fun δ ↦
      isClosed_closure.sdiff hU
    have hK'_compact : ∀ δ : Set.Ioc (0 : ℝ) 1, IsCompact (K' δ) := fun δ ↦
      IsCompact.of_isClosed_subset isCompact_Icc (hK'_closed δ)
        (Set.sdiff_subset.trans (hK_sub_Icc δ))
    have hK'_dir : Directed (· ⊇ ·) K' := by
      intro δ₁ δ₂
      obtain ⟨δ₀, h₁, h₂⟩ := hK_dir δ₁ δ₂
      exact ⟨δ₀, Set.sdiff_subset_sdiff_left h₁, Set.sdiff_subset_sdiff_left h₂⟩
    have hemp : (⋂ δ : Set.Ioc (0 : ℝ) 1, K' δ) = ∅ := by
      ext z
      simp only [Set.mem_iInter, Set.mem_sdiff, K', Set.mem_empty_iff_false, iff_false]
      intro hall
      have hzL : z ∈ L := Set.mem_iInter.mpr fun δ ↦ (hall δ).1
      exact (hall ⟨1, zero_lt_one, le_rfl⟩).2 (hL_subsingleton z hzL ▸ hv₀U)
    have hnot_all : ¬ ∀ δ : Set.Ioc (0 : ℝ) 1, (K' δ).Nonempty := by
      intro hall
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        K' hK'_dir hall hK'_compact hK'_closed
      rw [hemp] at hz
      exact hz
    push Not at hnot_all
    obtain ⟨δ, hδ_emp⟩ := hnot_all
    have hK_sub_U : K δ ⊆ U := Set.sdiff_eq_empty.mp hδ_emp
    refine Filter.mem_of_superset (Ioc_mem_nhdsGT δ.property.1) fun lam hlam ↦ ?_
    exact hK_sub_U (subset_closure ⟨lam, hlam, rfl⟩)
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  rwa [limitValue_def, htendsto.limUnder_eq]

/-- Uniform bound $|v(G)| \le C$ whenever $|g_{ij}| \le C$ and $|w_{ij}| \le C$. -/
theorem abs_limitValue_le {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (G : AbsorbingGame I J) {C : ℝ} (hbound : ∀ i j, |G.g i j| ≤ C ∧ |G.w i j| ≤ C) :
    |G.limitValue| ≤ C := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  refine le_of_tendsto G.tendsto_discountedValue_limitValue.abs ?_
  refine Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun lam hlam ↦ ?_
  exact G.abs_discountedValue_le hlam hbound

/-- Affine scaling law $v(G_{a, b}) = a\,v(G) + b$ for $a \ge 0$ and $b \in \mathbb{R}$. -/
theorem limitValue_affineScale_of_nonneg {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (G : AbsorbingGame I J) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (G.affineScale a b).limitValue = a * G.limitValue + b := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have h1 := (G.affineScale a b).tendsto_discountedValue_limitValue
  have h2 := (G.tendsto_discountedValue_limitValue.const_mul a).add_const b
  have heq : (G.affineScale a b).discountedValue =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun lam ↦ a * G.discountedValue lam + b :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun lam hlam ↦
      G.discountedValue_affineScale_of_nonneg hlam ha b
  exact tendsto_nhds_unique (h1.congr' heq) h2

/-- Transpose-negation limit value law $v(G^\sharp) = -v(G)$. -/
theorem limitValue_transposeNeg {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (G : AbsorbingGame I J) : G.transposeNeg.limitValue = -G.limitValue := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have h1 := G.transposeNeg.tendsto_discountedValue_limitValue
  have h2 := G.tendsto_discountedValue_limitValue.neg
  have heq : G.transposeNeg.discountedValue =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun lam ↦ -G.discountedValue lam :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun lam hlam ↦
      G.discountedValue_transposeNeg hlam
  exact tendsto_nhds_unique (h1.congr' heq) h2

/-- Full affine scaling law $v(G_{a, b}) = a\,v(G) + b$ for all $a, b \in \mathbb{R}$ when $G$
is symmetric. -/
theorem IsSymmetric.limitValue_affineScale {I : Type*} [Fintype I] [Nonempty I]
    {G : AbsorbingGame I I} (hG : G.IsSymmetric) (a b : ℝ) :
    (G.affineScale a b).limitValue = a * G.limitValue + b := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have h1 := (G.affineScale a b).tendsto_discountedValue_limitValue
  have h2 := (G.tendsto_discountedValue_limitValue.const_mul a).add_const b
  have heq : (G.affineScale a b).discountedValue =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun lam ↦ a * G.discountedValue lam + b :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun lam hlam ↦
      hG.discountedValue_affineScale hlam a b
  exact tendsto_nhds_unique (h1.congr' heq) h2

end LimitValue

/-! ### 3. Pointwise stationary limit payoff, security bounds, and equalizer criterion -/

section LimitPayoff

/-- Pointwise vanishing-discount stationary payoff $\gamma_0(x, y) = \lim_{\lambda \to 0^+}
\gamma_\lambda(x, y)$: the absorption-conditional expected payoff when $\sum_{i, j} x_i q_{ij} y_j
> 0$, and the active-stage expected payoff $\sum_{i, j} x_i g_{ij} y_j$ when $\sum_{i, j}
x_i q_{ij} y_j = 0$. -/
@[expose] noncomputable def limitPayoff {I J : Type*} [Fintype I] [Fintype J]
    (G : AbsorbingGame I J) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) : ℝ :=
  if 0 < ∑ i, ∑ j, x.weights i * G.q i j * y.weights j then
    (∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) /
      (∑ i, ∑ j, x.weights i * G.q i j * y.weights j)
  else
    ∑ i, ∑ j, x.weights i * G.g i j * y.weights j

lemma limitPayoff_def {I J : Type*} [Fintype I] [Fintype J] (G : AbsorbingGame I J)
    (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    G.limitPayoff x y =
      if 0 < ∑ i, ∑ j, x.weights i * G.q i j * y.weights j then
        (∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) /
          (∑ i, ∑ j, x.weights i * G.q i j * y.weights j)
      else
        ∑ i, ∑ j, x.weights i * G.g i j * y.weights j := rfl

@[simp, grind =]
theorem limitPayoff_of_pos {I J : Type*} [Fintype I] [Fintype J] (G : AbsorbingGame I J)
    {x : StdSimplex ℝ I} {y : StdSimplex ℝ J}
    (hq : 0 < ∑ i, ∑ j, x.weights i * G.q i j * y.weights j) :
    G.limitPayoff x y =
      (∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j) /
        (∑ i, ∑ j, x.weights i * G.q i j * y.weights j) := by
  rw [limitPayoff_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hq)

@[simp, grind =]
theorem limitPayoff_of_eq_zero {I J : Type*} [Fintype I] [Fintype J] (G : AbsorbingGame I J)
    {x : StdSimplex ℝ I} {y : StdSimplex ℝ J}
    (hq : ∑ i, ∑ j, x.weights i * G.q i j * y.weights j = 0) :
    G.limitPayoff x y = ∑ i, ∑ j, x.weights i * G.g i j * y.weights j := by
  rw [limitPayoff_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hq (ne_of_gt h)

/-- For every fixed stationary pair $(x, y) \in \Delta_I \times \Delta_J$,
$\gamma_\lambda(x, y) \to \gamma_0(x, y)$ as $\lambda \to 0^+$. -/
theorem tendsto_discountedPayoff_limitPayoff {I J : Type*} [Fintype I] [Fintype J]
    (G : AbsorbingGame I J) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    Filter.Tendsto (fun lam ↦ G.discountedPayoff lam x y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G.limitPayoff x y)) := by
  let A : ℝ := ∑ i, ∑ j, x.weights i * G.g i j * y.weights j
  let B : ℝ := ∑ i, ∑ j, x.weights i * (G.q i j * G.w i j) * y.weights j
  let Q : ℝ := ∑ i, ∑ j, x.weights i * G.q i j * y.weights j
  have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (x.weights_nonneg i) (G.q_nonneg i j)) (y.weights_nonneg j)
  rcases lt_or_eq_of_le hQ_nonneg with hQ_pos | hQ_zero
  · rw [G.limitPayoff_of_pos hQ_pos]
    have hnum : Filter.Tendsto (fun lam : ℝ ↦ lam * A + (1 - lam) * B)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds B) := by
      have h0 : Filter.Tendsto (fun lam : ℝ ↦ lam * A + (1 - lam) * B)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * A + (1 - 0) * B)) :=
        ((continuous_id.mul continuous_const).add
          ((continuous_const.sub continuous_id).mul continuous_const)).continuousWithinAt
      simpa using h0
    have hden : Filter.Tendsto (fun lam : ℝ ↦ lam + (1 - lam) * Q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Q) := by
      have h0 : Filter.Tendsto (fun lam : ℝ ↦ lam + (1 - lam) * Q)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 + (1 - 0) * Q)) :=
        (continuous_id.add
          ((continuous_const.sub continuous_id).mul continuous_const)).continuousWithinAt
      simpa using h0
    exact (hnum.div hden hQ_pos.ne').congr fun lam ↦ (G.discountedPayoff_def lam x y).symm
  · have hQ_zero' : Q = 0 := hQ_zero.symm
    rw [G.limitPayoff_of_eq_zero hQ_zero']
    have hterm0 : ∀ (i : I) (j : J), x.weights i * G.q i j * y.weights j = 0 := by
      intro i j
      have hi : (∑ j' : J, x.weights i * G.q i j' * y.weights j') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
          mul_nonneg (mul_nonneg (x.weights_nonneg i') (G.q_nonneg i' j'))
            (y.weights_nonneg j')).mp hQ_zero' i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (x.weights_nonneg i) (G.q_nonneg i j'))
          (y.weights_nonneg j')).mp hi j (Finset.mem_univ j)
    have hB0 : B = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hrew : x.weights i * (G.q i j * G.w i j) * y.weights j =
          (x.weights i * G.q i j * y.weights j) * G.w i j := by ring
      rw [hrew, hterm0 i j, zero_mul]
    have hev : (fun lam ↦ G.discountedPayoff lam x y) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ A := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ ?_
      change G.discountedPayoff lam x y = A
      rw [discountedPayoff_def]
      change (lam * A + (1 - lam) * B) / (lam + (1 - lam) * Q) = A
      rw [hB0, hQ_zero', mul_zero, add_zero, add_zero, mul_div_cancel_left₀ _ hlam.ne']
    exact tendsto_const_nhds.congr' hev.symm

private lemma tendsto_finset_inf' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ → ℝ} {L : α → ℝ} {l : Filter ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (L a))) :
    Filter.Tendsto (fun lam ↦ s.inf' hs (fun a ↦ f a lam)) l (nhds (s.inf' hs L)) := by
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa only [Finset.cons_empty, Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
    · have hfun : (fun lam ↦ (Finset.cons a s ha).inf' hs (fun b ↦ f b lam)) =
          fun lam ↦ min (f a lam) (s.inf' hs' (fun b ↦ f b lam)) := by
        ext lam; exact Finset.inf'_cons (α := ℝ) (H := hs') (fun b ↦ f b lam)
      rw [hfun, Finset.inf'_cons (α := ℝ) (H := hs')]
      exact (hf a (Finset.mem_cons_self a s)).min
        (ih hs' fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma tendsto_finset_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ → ℝ} {L : α → ℝ} {l : Filter ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (L a))) :
    Filter.Tendsto (fun lam ↦ s.sup' hs (fun a ↦ f a lam)) l (nhds (s.sup' hs L)) := by
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa only [Finset.cons_empty, Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
    · have hfun : (fun lam ↦ (Finset.cons a s ha).sup' hs (fun b ↦ f b lam)) =
          fun lam ↦ max (f a lam) (s.sup' hs' (fun b ↦ f b lam)) := by
        ext lam; exact Finset.sup'_cons (α := ℝ) (H := hs') (fun b ↦ f b lam)
      rw [hfun, Finset.sup'_cons (α := ℝ) (H := hs')]
      exact (hf a (Finset.mem_cons_self a s)).max
        (ih hs' fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- **Player $1$ Stationary Security Bound**: for every stationary strategy $x \in \Delta_I$,
$\min_{j \in J} \gamma_0(x, e_j) \le v(G)$. -/
theorem inf'_limitPayoff_le_limitValue {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (G : AbsorbingGame I J) (x : StdSimplex ℝ I) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ G.limitPayoff x (StdSimplex.single j)) ≤
      G.limitValue := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have h1 := tendsto_finset_inf' Finset.univ_nonempty fun j _ ↦
    G.tendsto_discountedPayoff_limitPayoff x (StdSimplex.single j)
  have h2 := G.tendsto_discountedValue_limitValue
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  refine Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun lam hlam ↦ ?_
  change Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ G.discountedPayoff lam x (StdSimplex.single j)) ≤ G.discountedValue lam
  obtain ⟨x_lam, y_lam, hopt⟩ := G.exists_isOptimalStationary hlam
  have hval := (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hopt).1
  have hcont_y : Continuous (fun y : StdSimplex ℝ J ↦ G.discountedPayoff lam x y) := by
    simp_rw [discountedPayoff_def]
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun y ↦ (G.discountedPayoff_denom_pos hlam x y).ne'
  rw [← G.sInf_discountedPayoff_eq_inf' hlam x]
  exact (csInf_le (isCompact_univ.image hcont_y).bddBelow
      (Set.mem_image_of_mem _ (Set.mem_univ y_lam))).trans
    ((isOptimalStationary_iff.mp hopt x y_lam).trans_eq hval)

/-- **Player $2$ Stationary Security Bound**: for every stationary strategy $y \in \Delta_J$,
$v(G) \le \max_{i \in I} \gamma_0(e_i, y)$. -/
theorem limitValue_le_sup'_limitPayoff {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (G : AbsorbingGame I J) (y : StdSimplex ℝ J) :
    G.limitValue ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G.limitPayoff (StdSimplex.single i) y) := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have h1 := G.tendsto_discountedValue_limitValue
  have h2 := tendsto_finset_sup' Finset.univ_nonempty fun i _ ↦
    G.tendsto_discountedPayoff_limitPayoff (StdSimplex.single i) y
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  refine Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun lam hlam ↦ ?_
  change G.discountedValue lam ≤
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G.discountedPayoff lam (StdSimplex.single i) y)
  obtain ⟨x_lam, y_lam, hopt⟩ := G.exists_isOptimalStationary hlam
  have hval := (G.discountedPayoff_eq_discountedValue_of_isOptimalStationary hlam hopt).1
  have hcont_x : Continuous (fun x : StdSimplex ℝ I ↦ G.discountedPayoff lam x y) := by
    simp_rw [discountedPayoff_def]
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun x ↦ (G.discountedPayoff_denom_pos hlam x y).ne'
  rw [← G.sSup_discountedPayoff_eq_sup' hlam y]
  exact (hval.symm.trans_le (isOptimalStationary_iff.mp hopt x_lam y)).trans
    (le_csSup (isCompact_univ.image hcont_x).bddAbove
      (Set.mem_image_of_mem _ (Set.mem_univ x_lam)))

/-- **Stationary Equalizer Criterion**: if stationary strategies $x \in \Delta_I$ and
$y \in \Delta_J$ satisfy $\gamma_0(x, e_j) \ge c$ for all $j \in J$ and $\gamma_0(e_i, y) \le c$
for all $i \in I$, then $v(G) = c$. -/
theorem limitValue_eq_of_equalizer {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (G : AbsorbingGame I J) {c : ℝ}
    {x : StdSimplex ℝ I} {y : StdSimplex ℝ J}
    (hx : ∀ j : J, c ≤ G.limitPayoff x (StdSimplex.single j))
    (hy : ∀ i : I, G.limitPayoff (StdSimplex.single i) y ≤ c) :
    G.limitValue = c :=
  le_antisymm
    ((G.limitValue_le_sup'_limitPayoff y).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hy i))
    ((Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ hx j).trans
      (G.inf'_limitPayoff_le_limitValue x))

end LimitPayoff

/-! ### 4. Everett's Big Match and the stationary guarantee gap -/

section BigMatch

/-- **Everett's Big Match**: the $2 \times 2$ starred absorbing game with stage and absorbing
payoffs $g = w = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ and absorption probabilities
$q = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$. -/
@[expose] def bigMatch : AbsorbingGame (Fin 2) (Fin 2) :=
  ofStarred (Matrix.of fun i j ↦ if i = j then 1 else 0) (Matrix.of fun i _ ↦ i == 0)

lemma bigMatch_def :
    bigMatch =
      ofStarred (Matrix.of fun i j ↦ if i = j then 1 else 0) (Matrix.of fun i _ ↦ i == 0) :=
  rfl

private lemma bigMatch_saddle {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) :
    ∃ x : StdSimplex ℝ (Fin 2),
      x.weights 0 = lam / (1 + lam) ∧ x.weights 1 = 1 / (1 + lam) ∧
      IsMatrixGameSaddle (bigMatch.auxMatrix lam (1 / 2)) x StdSimplex.barycenter ∧
      matrixRowMaxVal (bigMatch.auxMatrix lam (1 / 2)) = 0 := by
  have hden : 0 < 1 + lam := by linarith [hlam.1]
  let x_lam : StdSimplex ℝ (Fin 2) :=
    ⟨Finsupp.equivFunOnFinite.symm
        (fun i : Fin 2 ↦ if i = 0 then lam / (1 + lam) else 1 / (1 + lam)),
      fun i ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        split_ifs
        · exact div_nonneg hlam.1.le hden.le
        · exact div_nonneg zero_le_one hden.le,
      by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fin.isValue, ↓reduceIte,
          one_ne_zero]
        field_simp
        ring⟩
  have hpure : IsMatrixGameSaddle (bigMatch.auxMatrix lam (1 / 2)) x_lam StdSimplex.barycenter ∧
      matrixRowMaxVal (bigMatch.auxMatrix lam (1 / 2)) = 0 := by
    rw [isMatrixGameSaddle_and_val_eq_iff_pure]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;>
        (rw [Fin.sum_univ_two]
         simp only [x_lam, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.isValue, Fin.zero_eta,
           Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one, bigMatch, auxMatrix_apply,
           ofStarred_g, ofStarred_q, ofStarred_w, Matrix.of_apply, beq_iff_eq]
         field_simp
         ring_nf
         exact le_rfl)
    · fin_cases i <;>
        (rw [Fin.sum_univ_two]
         simp only [bigMatch, auxMatrix_apply, ofStarred_g, ofStarred_q, ofStarred_w,
           Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
           zero_ne_one, beq_iff_eq, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
           Nat.cast_ofNat]
         linarith)
  exact ⟨x_lam, by simp [x_lam], by simp [x_lam], hpure.1, hpure.2⟩

/-- For every $\lambda \in (0, 1]$, the $\lambda$-discounted value of Everett's Big Match is
$1/2$, attained by $x_\lambda = (\tfrac{\lambda}{1+\lambda}, \tfrac{1}{1+\lambda})$ and
$y^* = (\tfrac{1}{2}, \tfrac{1}{2})$. -/
theorem bigMatch_discountedValue {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) :
    bigMatch.discountedValue lam = 1 / 2 := by
  obtain ⟨_, _, _, _, hval⟩ := bigMatch_saddle hlam
  exact ((bigMatch.matrixRowMaxVal_auxMatrix_eq_zero_iff hlam).mp hval).symm

/-- For every $\lambda \in (0, 1]$, the stationary strategy pair
$x_\lambda = (\tfrac{\lambda}{1+\lambda}, \tfrac{1}{1+\lambda})$ and
$y^* = (\tfrac{1}{2}, \tfrac{1}{2})$ (`StdSimplex.barycenter`) is optimal in Everett's Big
Match. -/
theorem bigMatch_isOptimalStationary {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) :
    ∃ x : StdSimplex ℝ (Fin 2),
      x.weights 0 = lam / (1 + lam) ∧ x.weights 1 = 1 / (1 + lam) ∧
      bigMatch.IsOptimalStationary lam x StdSimplex.barycenter := by
  obtain ⟨x_lam, hx0, hx1, hsad, _⟩ := bigMatch_saddle hlam
  refine ⟨x_lam, hx0, hx1, ?_⟩
  rw [bigMatch.isOptimalStationary_iff_isMatrixGameSaddle_auxMatrix hlam,
    bigMatch_discountedValue hlam]
  exact hsad

/-- The limit value of Everett's Big Match is $v(\mathrm{BigMatch}) = 1/2$. -/
theorem bigMatch_limitValue : bigMatch.limitValue = 1 / 2 := by
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hev : bigMatch.discountedValue =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (1 / 2 : ℝ) :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ hlam ↦
      bigMatch_discountedValue hlam
  rw [limitValue_def, (tendsto_const_nhds.congr' hev.symm).limUnder_eq]

/-- Every stationary strategy $x \in \Delta_2$ in Everett's Big Match guarantees at most $0$ in
the vanishing-discount limit, strictly below $v(\mathrm{BigMatch}) = 1/2$. -/
theorem bigMatch_inf'_limitPayoff_eq_zero (x : StdSimplex ℝ (Fin 2)) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ bigMatch.limitPayoff x (StdSimplex.single j)) = 0 ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ bigMatch.limitPayoff x (StdSimplex.single j)) < bigMatch.limitValue := by
  have hmin : Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ bigMatch.limitPayoff x (StdSimplex.single j)) =
      min (bigMatch.limitPayoff x (StdSimplex.single 0))
        (bigMatch.limitPayoff x (StdSimplex.single 1)) := by
    refine le_antisymm
      (le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1)))
      (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ bigMatch.limitPayoff x (StdSimplex.single j)) = 0 := by
    rw [hmin]
    have hp0 : 0 ≤ x.weights 0 := x.weights_nonneg 0
    have htot : x.weights 0 + x.weights 1 = 1 := x.total_fin_two
    have hq0 : (∑ i : Fin 2, ∑ k : Fin 2,
        x.weights i * bigMatch.q i k * (StdSimplex.single (0 : Fin 2)).weights k) =
        x.weights 0 := by
      simp [bigMatch, StdSimplex.weights_single]
    have hq1 : (∑ i : Fin 2, ∑ k : Fin 2,
        x.weights i * bigMatch.q i k * (StdSimplex.single (1 : Fin 2)).weights k) =
        x.weights 0 := by
      simp [bigMatch, StdSimplex.weights_single]
    rcases lt_or_eq_of_le hp0 with hp_pos | hp_zero
    · have h0 : bigMatch.limitPayoff x (StdSimplex.single 0) = 1 := by
        rw [bigMatch.limitPayoff_of_pos (hq0.symm ▸ hp_pos), hq0]
        have hnum : (∑ i : Fin 2, ∑ k : Fin 2,
            x.weights i * (bigMatch.q i k * bigMatch.w i k) *
              (StdSimplex.single (0 : Fin 2)).weights k) = x.weights 0 := by
          simp [bigMatch, StdSimplex.weights_single]
        rw [hnum, div_self hp_pos.ne']
      have h1 : bigMatch.limitPayoff x (StdSimplex.single 1) = 0 := by
        rw [bigMatch.limitPayoff_of_pos (hq1.symm ▸ hp_pos), hq1]
        have hnum : (∑ i : Fin 2, ∑ k : Fin 2,
            x.weights i * (bigMatch.q i k * bigMatch.w i k) *
              (StdSimplex.single (1 : Fin 2)).weights k) = 0 := by
          simp [bigMatch, StdSimplex.weights_single]
        rw [hnum, zero_div]
      rw [h0, h1]; norm_num
    · have hx1 : x.weights 1 = 1 := by linarith
      have h0 : bigMatch.limitPayoff x (StdSimplex.single 0) = 0 := by
        rw [bigMatch.limitPayoff_of_eq_zero (hq0.trans hp_zero.symm)]
        simp [Fin.sum_univ_two, bigMatch, StdSimplex.weights_single, ← hp_zero]
      have h1 : bigMatch.limitPayoff x (StdSimplex.single 1) = 1 := by
        rw [bigMatch.limitPayoff_of_eq_zero (hq1.trans hp_zero.symm)]
        simp [Fin.sum_univ_two, bigMatch, StdSimplex.weights_single, ← hp_zero, hx1]
      rw [h0, h1]; norm_num
  exact ⟨hinf, by rw [hinf, bigMatch_limitValue]; norm_num⟩

end BigMatch

/-! ### 5. Algebraicity over $\mathbb{Q}$ and canonical open conjectures -/

section AlgebraicityAndConjectures

/-- **Rational Absorbing Game Annihilating Polynomial Theorem**: if all payoff and absorption
entries of a finite nonempty absorbing game $G$ are rational, there exists a nonzero polynomial
$R \in \mathbb{Q}[X]$ vanishing at `G.limitValue`. -/
theorem IsRational.exists_poly_aeval_limitValue_eq_zero {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {G : AbsorbingGame I J} (hG : G.IsRational) :
    ∃ R : Polynomial ℚ, R ≠ 0 ∧ Polynomial.aeval G.limitValue R = 0 := by
  rw [isRational_iff] at hG
  choose gq hgq using fun p : I × J ↦ (hG p.1 p.2).1
  choose qq hqq using fun p : I × J ↦ (hG p.1 p.2).2.1
  choose wq hwq using fun p : I × J ↦ (hG p.1 p.2).2.2
  let gM : Matrix I J ℚ := Matrix.of fun i j ↦ gq (i, j)
  let qM : Matrix I J ℚ := Matrix.of fun i j ↦ qq (i, j)
  let wM : Matrix I J ℚ := Matrix.of fun i j ↦ wq (i, j)
  obtain ⟨R, hR_ne, hR_van⟩ := exists_nonzero_rat_poly_cluster gM qM wM G
    (fun i j ↦ hgq (i, j)) (fun i j ↦ hqq (i, j)) (fun i j ↦ hwq (i, j))
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hcl : (0, G.limitValue) ∈
      closure { p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 1 ∧ p.2 = G.discountedValue p.1 } := by
    refine mem_closure_graph_of_mem_iInter_closure G (Set.mem_iInter.mpr fun δ ↦ ?_)
    exact mem_closure_of_tendsto G.tendsto_discountedValue_limitValue
      (Filter.mem_of_superset (Ioc_mem_nhdsGT δ.property.1) fun lam hlam ↦ ⟨lam, hlam, rfl⟩)
  exact ⟨R, hR_ne, hR_van G.limitValue hcl⟩

/-- **Algebraicity of Limit Values of Rational Absorbing Games** (Kohlberg 1974): for every
finite nonempty rational absorbing game $G$, `G.limitValue` is algebraic over $\mathbb{Q}$. -/
theorem IsRational.isAlgebraic_limitValue {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {G : AbsorbingGame I J} (hG : G.IsRational) :
    IsAlgebraic ℚ G.limitValue :=
  hG.exists_poly_aeval_limitValue_eq_zero

/-- **Tight Algebraic Degree Conjecture for Absorbing Games** (Kohlberg 1974 / Attia--Oliu-Barton):
for every integer $m \ge 1$, there exists a rational $m \times m$ absorbing game whose limit
value has algebraic degree $m$ over $\mathbb{Q}$. -/
@[expose] def TightAlgebraicDegreeConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ G : AbsorbingGame (Fin m) (Fin m),
    G.IsRational ∧ IsAlgebraic ℚ G.limitValue ∧ (minpoly ℚ G.limitValue).natDegree = m

lemma tightAlgebraicDegreeConjecture_def :
    TightAlgebraicDegreeConjecture =
      ∀ m : ℕ, 1 ≤ m → ∃ G : AbsorbingGame (Fin m) (Fin m),
        G.IsRational ∧ IsAlgebraic ℚ G.limitValue ∧ (minpoly ℚ G.limitValue).natDegree = m := rfl

/-- **Algebraic Limit Value Universality Conjecture**: every real algebraic number $\alpha \in
\overline{\mathbb{Q}} \cap \mathbb{R}$ is attained as the limit value $v(G)$ of some finite
nonempty rational absorbing game $G$. -/
@[expose] def AlgebraicLimitValueUniversalityConjecture : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n)
    (G : AbsorbingGame (Fin m) (Fin n)), G.IsRational ∧ G.limitValue = α

lemma algebraicLimitValueUniversalityConjecture_def :
    AlgebraicLimitValueUniversalityConjecture =
      ∀ α : ℝ, IsAlgebraic ℚ α → ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n)
        (G : AbsorbingGame (Fin m) (Fin n)), G.IsRational ∧ G.limitValue = α := rfl

end AlgebraicityAndConjectures

end AbsorbingGame

end PaperLib.ProbabilityTheory

end
