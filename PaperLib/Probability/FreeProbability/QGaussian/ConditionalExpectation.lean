module

public import PaperLib.Probability.FreeProbability.QGaussian.Measure
public import PaperLib.Probability.FreeProbability.QGaussian.Wick
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.Polynomial

/-!
# Traciality, $q$-Hermite Wick Identification, and BKS97 Conditional Expectations

This module develops the noncommutative probabilistic structure of the $q$-Gaussian $C^*$-algebra
$\Gamma_q(\mathcal{H})$ for $-1 \le q < 1$ in `namespace PaperLib.ProbabilityTheory`, following
Bożejko–Kümmerer–Speicher (1997):

1. **Traciality of the vacuum state**: `qVacuumExpectation_star`,
   `qVacuumExpectation_real_of_isSelfAdjoint`, and `qVacuumExpectation_comm` proving
   $\mathbb{E}(A B) = \mathbb{E}(B A)$ for all $A, B \in \Gamma_q(\mathcal{H})$.
2. **$q$-Hermite Wick identification and moments**: `qWick_replicate`
   ($\Psi(f^{\otimes n}) = H_n(X_f \mid q)$ for $\|f\| = 1$),
   `qVacuumExpectation_aeval_qHermite_mul`
   ($\mathbb{E}(H_n(X_f \mid q)\, H_m(X_g \mid q)) = \delta_{n, m} \langle f, g \rangle^n [n]_q!$),
   `qVacuumExpectation_aeval_eq_integral` identifying the vacuum distribution of $X_f$ with the
   univariate $q$-Gaussian measure $\nu_q$, and `qVacuumExpectation_aeval_mul_aeval_eq_integral`
   identifying the joint moments of $(X_f, X_g)$ with $\mu_{q, \langle f, g\rangle}$.
3. **BKS97 Theorem 2.13 noncommutative conditional expectation**: `qGaussianSubalgPre`,
   `qGaussianSubCStarAlg`, `IsQNoncommCondExp`, uniqueness `IsQNoncommCondExp.unique`, and the
   explicit Wick projection formula `isQNoncommCondExp_qWick`:
   $\mathbb{E}(\Psi(g_1 \otimes \cdots \otimes g_m) \mid \mathcal{A}_K) =
   \Psi(P_K g_1 \otimes \cdots \otimes P_K g_m)$.

## Main declarations

* `PaperLib.ProbabilityTheory.qVacuumExpectation_star`,
  `PaperLib.ProbabilityTheory.qVacuumExpectation_real_of_isSelfAdjoint`,
  `PaperLib.ProbabilityTheory.qVacuumExpectation_comm`.
* `PaperLib.ProbabilityTheory.aeval_ring_qHermite_add_two`,
  `PaperLib.ProbabilityTheory.isSelfAdjoint_aeval_map_ofReal`,
  `PaperLib.ProbabilityTheory.aeval_map_ofReal_mem_starSubalgebra`,
  `PaperLib.ProbabilityTheory.qWick_replicate`,
  `PaperLib.ProbabilityTheory.qVacuumExpectation_aeval_qHermite_mul`,
  `PaperLib.ProbabilityTheory.qVacuumExpectation_aeval_qHermite_sq`,
  `PaperLib.ProbabilityTheory.integrable_of_continuous_qGaussianMeasure`,
  `PaperLib.ProbabilityTheory.integrable_of_continuous_qBivariateMeasure`,
  `PaperLib.ProbabilityTheory.qVacuumExpectation_aeval_eq_integral`,
  `PaperLib.ProbabilityTheory.qVacuumExpectation_aeval_mul_aeval_eq_integral`.
* `PaperLib.ProbabilityTheory.qGaussianSubalgPre`,
  `PaperLib.ProbabilityTheory.qGaussianSubCStarAlg`,
  `PaperLib.ProbabilityTheory.hasOrthogonalProjection_span_range`,
  `PaperLib.ProbabilityTheory.IsQNoncommCondExp`,
  `PaperLib.ProbabilityTheory.IsQNoncommCondExp.unique`,
  `PaperLib.ProbabilityTheory.isQNoncommCondExp_qWick`,
  `PaperLib.ProbabilityTheory.eq_qWick_map_starProjection_of_isQNoncommCondExp`.

## References

* Bożejko–Kümmerer–Speicher (1997), *$q$-Gaussian processes: non-commutative and classical
  aspects*, Comm. Math. Phys. 185, Section 2 (Proposition 2.9, Theorem 2.10, Theorem 2.13).
* arXiv:math_0009023 (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Polynomial
open scoped InnerProductSpace Polynomial

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Traciality and Star Properties of `qVacuumExpectation` -/

section Traciality
universe u

variable {q : ℝ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Star compatibility of the vacuum expectation state:
$\mathbb{E}(T^*) = \overline{\mathbb{E}(T)}$. -/
theorem qVacuumExpectation_star (T : QFockSpace q H →L[ℂ] QFockSpace q H) :
    qVacuumExpectation q H (star T) = star (qVacuumExpectation q H T) := by
  rw [qVacuumExpectation_apply, qVacuumExpectation_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪T (qVacuum q H), qVacuum q H⟫_ℂ = (starRingEnd ℂ) ⟪qVacuum q H, T (qVacuum q H)⟫_ℂ
  rw [inner_conj_symm]

/-- Self-adjoint operators have real vacuum expectation: `IsSelfAdjoint T → (𝔼(T)).im = 0`. -/
theorem qVacuumExpectation_real_of_isSelfAdjoint {T : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hT : IsSelfAdjoint T) : (qVacuumExpectation q H T).im = 0 := by
  have hst := qVacuumExpectation_star (q := q) (H := H) T
  rw [hT.star_eq] at hst
  exact Complex.conj_eq_iff_im.mp hst.symm

private lemma qField_qVacuum_eq_qRightField_qVacuum (hq1 : -1 ≤ q) (hq2 : q < 1) (f : H) :
    qField q f (qVacuum q H) = qRightField q f (qVacuum q H) := by
  rw [← qWick_singleton q f, qWick_qVacuum hq1 hq2, qRightField_qVacuum hq1 hq2]

private lemma qVacuumExpectation_qField_mul_comm (hq1 : -1 ≤ q) (hq2 : q < 1) (f : H)
    {T : QFockSpace q H →L[ℂ] QFockSpace q H} (hT : T ∈ qGaussianCStarAlg q H) :
    qVacuumExpectation q H (qField q f * T) = qVacuumExpectation q H (T * qField q f) := by
  have hcomm : T * qRightField q f = qRightField q f * T :=
    qGaussianCStarAlg_comm_qRightAlgPre hq1 hq2 hT
      (StarAlgebra.subset_adjoin ℂ _ ⟨f, rfl⟩)
  rw [qVacuumExpectation_apply, qVacuumExpectation_apply]
  change ⟪qVacuum q H, qField q f (T (qVacuum q H))⟫_ℂ =
    ⟪qVacuum q H, T (qField q f (qVacuum q H))⟫_ℂ
  rw [qField_qVacuum_eq_qRightField_qVacuum hq1 hq2 f]
  have hcomm_apply : T (qRightField q f (qVacuum q H)) = qRightField q f (T (qVacuum q H)) :=
    congrArg (fun S ↦ S (qVacuum q H)) hcomm
  rw [hcomm_apply, ← inner_qRightField_left hq1 hq2 f,
    ← qField_qVacuum_eq_qRightField_qVacuum hq1 hq2 f, inner_qField_left f]

private lemma continuous_qVacuumExpectation (q : ℝ) :
    Continuous (qVacuumExpectation q H) := by
  have heq : (qVacuumExpectation q H : (QFockSpace q H →L[ℂ] QFockSpace q H) → ℂ) =
      fun T ↦ ⟪qVacuum q H, T (qVacuum q H)⟫_ℂ := funext (qVacuumExpectation_apply q)
  rw [heq]
  exact continuous_const.inner
    (ContinuousLinearMap.apply ℂ (QFockSpace q H) (qVacuum q H)).continuous

/-- **Traciality of the vacuum expectation state** on the $q$-Gaussian $C^*$-algebra
$\Gamma_q(\mathcal{H})$ for $-1 \le q < 1$: $\mathbb{E}(A B) = \mathbb{E}(B A)$. -/
theorem qVacuumExpectation_comm (hq1 : -1 ≤ q) (hq2 : q < 1)
    {A B : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hA : A ∈ qGaussianCStarAlg q H) (hB : B ∈ qGaussianCStarAlg q H) :
    qVacuumExpectation q H (A * B) = qVacuumExpectation q H (B * A) := by
  let _ : IsTopologicalRing (QFockSpace q H →L[ℂ] QFockSpace q H) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing _
      (by infer_instance : NonUnitalSeminormedRing (QFockSpace q H →L[ℂ] QFockSpace q H))
  let _ : ContinuousStar (QFockSpace q H →L[ℂ] QFockSpace q H) :=
    ⟨by
      have h : (star : (QFockSpace q H →L[ℂ] QFockSpace q H) → _) =
          ContinuousLinearMap.adjoint := by
        funext x; exact ContinuousLinearMap.star_eq_adjoint x
      rw [h]; exact ContinuousLinearMap.adjoint.continuous⟩
  have hAlg : ∀ S ∈ qGaussianAlgPre q H, ∀ T ∈ qGaussianCStarAlg q H,
      qVacuumExpectation q H (S * T) = qVacuumExpectation q H (T * S) := by
    intro S hS
    induction hS using StarAlgebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩
      exact fun T hT ↦ qVacuumExpectation_qField_mul_comm hq1 hq2 f hT
    | algebraMap c =>
      intro T _
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    | add x y _ _ hx hy =>
      intro T hT
      rw [add_mul, mul_add, map_add, map_add, hx T hT, hy T hT]
    | mul x y hx_mem hy_mem hx hy =>
      intro T hT
      have hy_cs : y ∈ qGaussianCStarAlg q H := subset_closure hy_mem
      have hx_cs : x ∈ qGaussianCStarAlg q H := subset_closure hx_mem
      calc
        qVacuumExpectation q H ((x * y) * T)
          = qVacuumExpectation q H (x * (y * T)) := by rw [mul_assoc]
        _ = qVacuumExpectation q H ((y * T) * x) := hx (y * T) (mul_mem hy_cs hT)
        _ = qVacuumExpectation q H (y * (T * x)) := by rw [mul_assoc]
        _ = qVacuumExpectation q H ((T * x) * y) := hy (T * x) (mul_mem hT hx_cs)
        _ = qVacuumExpectation q H (T * (x * y)) := by rw [mul_assoc]
    | star x _ hx =>
      intro T hT
      have h1 := congrArg star (hx (star T) (star_mem hT))
      rw [← qVacuumExpectation_star, ← qVacuumExpectation_star, star_mul, star_mul] at h1
      have h2 : qVacuumExpectation q H (star (star T) * star x) =
          qVacuumExpectation q H (star x * star (star T)) := h1
      simpa using h2.symm
  have hEvCont : Continuous (qVacuumExpectation q H) := continuous_qVacuumExpectation q
  have hclosed : IsClosed {S : QFockSpace q H →L[ℂ] QFockSpace q H |
      qVacuumExpectation q H (S * B) = qVacuumExpectation q H (B * S)} :=
    isClosed_eq (hEvCont.comp (continuous_mul_const B)) (hEvCont.comp (continuous_const_mul B))
  exact hclosed.closure_subset_iff.mpr (fun S hS ↦ hAlg S hS B hB) hA

end Traciality

/-! ### Part 2: $q$-Hermite Wick Identification and Vacuum Moments -/

section QHermiteWick
universe u

/-- Non-commutative algebra evaluation recurrence for `qHermite q (n + 2)` in an arbitrary
(possibly non-commutative) `R`-algebra `A`. -/
theorem aeval_ring_qHermite_add_two {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (q : R) (x : A) (n : ℕ) :
    Polynomial.aeval x (qHermite q (n + 2)) =
      x * Polynomial.aeval x (qHermite q (n + 1)) -
        algebraMap R A (QAnalogue.qInt q (n + 1)) * Polynomial.aeval x (qHermite q n) := by
  rw [qHermite_add_two, map_sub, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]

/-- Evaluating any real polynomial `P : ℝ[X]` at a self-adjoint bounded operator yields a
self-adjoint operator. -/
theorem isSelfAdjoint_aeval_map_ofReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (P : ℝ[X]) :
    IsSelfAdjoint (Polynomial.aeval T (P.map (algebraMap ℝ ℂ))) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.map_add, map_add, IsSelfAdjoint, star_add, hP.star_eq, hQ.star_eq]
  | monomial n r =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
      Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, IsSelfAdjoint, star_smul, star_pow, hT.star_eq]
    have hconj : star (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r := by
      rw [Complex.star_def, Complex.coe_algebraMap, Complex.conj_ofReal]
    rw [hconj]

/-- Evaluating any real polynomial `P : ℝ[X]` at an element of a complex $*$-subalgebra keeps it
in that $*$-subalgebra. -/
lemma aeval_map_ofReal_mem_starSubalgebra {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : StarSubalgebra ℂ (E →L[ℂ] E))
    {T : E →L[ℂ] E} (hT : T ∈ S) (P : ℝ[X]) :
    Polynomial.aeval T (P.map (algebraMap ℝ ℂ)) ∈ S := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i _ ↦ StarSubalgebra.smul_mem S (pow_mem hT i) _

private lemma eraseIdx_replicate {α : Type*} (n : ℕ) (a : α) (j : Fin (n + 1)) :
    (List.replicate (n + 1) a).eraseIdx j = List.replicate n a := by
  apply List.ext_getElem
  · have hj : (j : ℕ) < (List.replicate (n + 1) a).length := by
      rw [List.length_replicate]; exact j.isLt
    rw [List.length_eraseIdx_of_lt hj, List.length_replicate, List.length_replicate]
    simp
  · intro i hi₁ hi₂
    rw [List.getElem_replicate]
    by_cases hlt : i < j
    · rw [List.getElem_eraseIdx_of_lt hi₁ hlt, List.getElem_replicate]
    · rw [List.getElem_eraseIdx_of_ge hi₁ (not_lt.mp hlt), List.getElem_replicate]

/-- Wick–$q$-Hermite identification: for a unit vector $f \in H$ ($\|f\| = 1$),
$\Psi(f^{\otimes n}) = H_n(X_f \mid q)$. -/
theorem qWick_replicate (q : ℝ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H} (hf : ‖f‖ = 1) :
    ∀ n : ℕ,
      qWick q (List.replicate n f) =
        Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ))
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have hff : ⟪f, f⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hf, one_pow]
    have hrep : List.replicate (n + 2) f = f :: List.replicate (n + 1) f := rfl
    rw [hrep, qWick_cons, qWick_replicate q hf (n + 1)]
    have hsum :
        (∑ j : Fin (List.replicate (n + 1) f).length,
          ((q : ℂ) ^ (j : ℕ) * (⟪f, (List.replicate (n + 1) f)[j]⟫_ℝ : ℂ)) •
            qWick q ((List.replicate (n + 1) f).eraseIdx j)) =
        algebraMap ℂ (QFockSpace q H →L[ℂ] QFockSpace q H) (QAnalogue.qInt (q : ℂ) (n + 1)) *
          Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) := by
      have hterm : ∀ j : Fin (List.replicate (n + 1) f).length,
          ((q : ℂ) ^ (j : ℕ) * (⟪f, (List.replicate (n + 1) f)[j]⟫_ℝ : ℂ)) •
            qWick q ((List.replicate (n + 1) f).eraseIdx j) =
          (q : ℂ) ^ (j : ℕ) •
            Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) := fun j ↦ by
        have hj_lt : (j : ℕ) < n + 1 := by simpa using j.isLt
        have hget : (List.replicate (n + 1) f)[j] = f := by simp
        rw [hget, hff, Complex.ofReal_one, mul_one]
        have herase : (List.replicate (n + 1) f).eraseIdx j = List.replicate n f := by
          simpa using eraseIdx_replicate n f ⟨j, hj_lt⟩
        rw [herase, qWick_replicate q hf n]
      simp_rw [hterm, ← Finset.sum_smul]
      have hlen : (List.replicate (n + 1) f).length = n + 1 := List.length_replicate
      have hqint : (∑ j : Fin (List.replicate (n + 1) f).length, (q : ℂ) ^ (j : ℕ)) =
          QAnalogue.qInt (q : ℂ) (n + 1) := by
        rw [Fin.sum_univ_eq_sum_range, hlen, QAnalogue.qInt_def]
      rw [hqint, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsum, map_qHermite (algebraMap ℝ ℂ) q (n + 2),
      map_qHermite (algebraMap ℝ ℂ) q (n + 1), map_qHermite (algebraMap ℝ ℂ) q n]
    exact (aeval_ring_qHermite_add_two (algebraMap ℝ ℂ q) (qField q f) n).symm

/-- **Mixed $q$-Hermite vacuum moments** for unit vectors $f, g \in H$ ($\|f\| = \|g\| = 1$)
when $-1 \le q < 1$:
$$\mathbb{E}\bigl(H_n(X_f \mid q)\, H_m(X_g \mid q)\bigr) =
\delta_{n, m}\, \langle f, g \rangle^n [n]_q!.$$ -/
theorem qVacuumExpectation_aeval_qHermite_mul {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (n m : ℕ) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
          Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ))) =
      if n = m then ((⟪f, g⟫_ℝ ^ n * QAnalogue.qFactorial q n : ℝ) : ℂ) else 0 := by
  have hsa :
      IsSelfAdjoint (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ))) :=
    isSelfAdjoint_aeval_map_ofReal (isSelfAdjoint_qField f) (qHermite q n)
  rw [qVacuumExpectation_apply]
  change ⟪qVacuum q H,
      (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)))
        ((Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ))) (qVacuum q H))⟫_ℂ = _
  have hsymm := hsa.isSymmetric (qVacuum q H)
    ((Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ))) (qVacuum q H))
  have hsymm' : ⟪qVacuum q H,
      (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)))
        ((Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ))) (qVacuum q H))⟫_ℂ =
      ⟪(Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ))) (qVacuum q H),
        (Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ))) (qVacuum q H)⟫_ℂ :=
    hsymm.symm
  rw [hsymm', ← qWick_replicate q hf n, ← qWick_replicate q hg m,
    qWick_qVacuum hq1 hq2, qWick_qVacuum hq1 hq2, inner_qPureTensor hq1 hq2.le]
  split_ifs with hlen hnm hnm
  · subst hnm
    have hsum_eq :
        (∑ σ : Equiv.Perm (Fin (List.replicate n f).length),
          (q : ℂ) ^ PaperLib.Equiv.Perm.invCount σ *
            ∏ j : Fin (List.replicate n f).length, (⟪(List.replicate n f)[j],
              (List.replicate n g)[(σ j : ℕ)]'(hlen ▸ (σ j).isLt)⟫_ℝ : ℂ)) =
        (∑ σ : Equiv.Perm (Fin (List.replicate n f).length),
          (q : ℂ) ^ PaperLib.Equiv.Perm.invCount σ) *
          (⟪f, g⟫_ℝ : ℂ) ^ (List.replicate n f).length := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      have hterm : ∀ j : Fin (List.replicate n f).length,
          (⟪(List.replicate n f)[j],
            (List.replicate n g)[(σ j : ℕ)]'(hlen ▸ (σ j).isLt)⟫_ℝ : ℂ) =
            (⟪f, g⟫_ℝ : ℂ) := fun j ↦ by
        simp [Fin.getElem_fin]
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hqf : QAnalogue.qFactorial (q : ℂ) n = ((QAnalogue.qFactorial q n : ℝ) : ℂ) :=
      (QAnalogue.map_qFactorial (algebraMap ℝ ℂ) q n).symm
    rw [hsum_eq,
      PaperLib.Equiv.Perm.sum_pow_invCount_eq_qFactorial (q : ℂ) (List.replicate n f).length,
      List.length_replicate, hqf, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  · exfalso; exact hnm (by simpa [List.length_replicate] using hlen)
  · exfalso; exact hlen (by subst hnm; simp)
  · rfl

/-- Squared $q$-Hermite vacuum moment for a unit vector $f \in H$ ($\|f\| = 1$):
$\mathbb{E}(H_n(X_f \mid q)^2) = [n]_q!$. -/
theorem qVacuumExpectation_aeval_qHermite_sq {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H} (hf : ‖f‖ = 1) (n : ℕ) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) ^ 2) =
      ((QAnalogue.qFactorial q n : ℝ) : ℂ) := by
  rw [sq, qVacuumExpectation_aeval_qHermite_mul hq1 hq2 hf hf n n, real_inner_self_eq_norm_sq, hf]
  simp

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous fun x : ℝ ↦ P.eval x :=
  P.continuous

/-- Every continuous function `g : ℝ → ℝ` is integrable under `qGaussianMeasure q` for
`|q| < 1`. -/
theorem integrable_of_continuous_qGaussianMeasure {q : ℝ} (hq : |q| < 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (qGaussianMeasure q) := by
  have _ : IsProbabilityMeasure (qGaussianMeasure q) := isProbabilityMeasure_qGaussianMeasure hq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable M ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (qGaussianMeasure_compl_Icc_eq_zero hq)
  simp only [Set.mem_ofPred_eq, not_le] at hx
  simp only [Set.mem_compl_iff]
  exact fun hxI ↦ not_lt_of_ge (hM x hxI) hx

/-- Every continuous function `g : ℝ × ℝ → ℝ` is integrable under `qBivariateMeasure q ρ` for
`|q| < 1` and `|ρ| < 1`. -/
theorem integrable_of_continuous_qBivariateMeasure {q ρ : ℝ} (hq : |q| < 1) (hρ : |ρ| < 1)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Integrable g (qBivariateMeasure q ρ) := by
  have _ : IsProbabilityMeasure (qBivariateMeasure q ρ) :=
    isProbabilityMeasure_qBivariateMeasure hq hρ
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable M ?_
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) (qBivariateMeasure_compl_box_eq_zero hq)
  simp only [Set.mem_ofPred_eq, not_le] at hp
  simp only [Set.mem_compl_iff]
  exact fun hpI ↦ not_lt_of_ge (hM p hpI) hp

private lemma integral_finset_sum_of_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b u hb iht =>
      intro hfu
      simp_rw [Finset.sum_insert hb]
      exact (hfu b (Finset.mem_insert_self b u)).add
        (iht fun i hi ↦ hfu i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a (hsum_int s hf_s), ih hf_s]

private lemma eval_finset_sum_poly {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, eval_add, ih]

/-- **Distribution of $X_f$ under the vacuum state** for $|q| < 1$ and $\|f\| = 1$:
for every real polynomial $P \in \mathbb{R}[X]$,
$\mathbb{E}(P(X_f)) = \int_{\mathbb{R}} P(x) \, d\nu_q(x)$. -/
theorem qVacuumExpectation_aeval_eq_integral {q : ℝ} (hq : |q| < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H} (hf : ‖f‖ = 1) (P : ℝ[X]) :
    qVacuumExpectation q H (Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ))) =
      ((∫ x, P.eval x ∂(qGaussianMeasure q) : ℝ) : ℂ) := by
  have hq1 : -1 ≤ q := (abs_lt.mp hq).1.le
  have hq2 : q < 1 := (abs_lt.mp hq).2
  obtain ⟨c, hc⟩ := exists_eq_sum_qHermite q P
  have hbasis : ∀ k : ℕ,
      qVacuumExpectation q H (Polynomial.aeval (qField q f) ((qHermite q k).map (algebraMap ℝ ℂ))) =
        ((∫ x, (qHermite q k).eval x ∂(qGaussianMeasure q) : ℝ) : ℂ) := fun k ↦ by
    have hmul : Polynomial.aeval (qField q f) ((qHermite q k).map (algebraMap ℝ ℂ)) =
        Polynomial.aeval (qField q f) ((qHermite q k).map (algebraMap ℝ ℂ)) *
          Polynomial.aeval (qField q f) ((qHermite q 0).map (algebraMap ℝ ℂ)) := by
      simp
    have hint_mul : (∫ x, (qHermite q k).eval x ∂(qGaussianMeasure q)) =
        ∫ x, (qHermite q k).eval x * (qHermite q 0).eval x ∂(qGaussianMeasure q) := by
      simp
    rw [hmul, hint_mul, qVacuumExpectation_aeval_qHermite_mul hq1 hq2 hf hf k 0,
      integral_qHermite_mul_qHermite_qGaussianMeasure hq k 0]
    split_ifs with hk0
    · subst hk0; simp
    · simp
  have hint_sum : (∫ x, (∑ i ∈ Finset.range (P.natDegree + 1), C (c i) * qHermite q i).eval x
        ∂(qGaussianMeasure q)) =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        c i * ∫ x, (qHermite q i).eval x ∂(qGaussianMeasure q) := by
    have heval : (fun x ↦ (∑ i ∈ Finset.range (P.natDegree + 1), C (c i) * qHermite q i).eval x) =
        fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1), c i * (qHermite q i).eval x := by
      ext x; rw [eval_finset_sum_poly]; simp
    rw [heval, integral_finset_sum_of_integrable]
    · exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    · intro i _
      exact integrable_of_continuous_qGaussianMeasure hq
        (continuous_const.mul (continuous_poly_eval (qHermite q i)))
  conv_lhs => rw [hc]
  conv_rhs => rw [hc, hint_sum]
  rw [Polynomial.map_sum, map_sum, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hC_map : (C (c i) * qHermite q i).map (algebraMap ℝ ℂ) =
      (c i : ℂ) • (qHermite q i).map (algebraMap ℝ ℂ) := by
    ext k; simp
  rw [hC_map, map_smul, map_smul, hbasis i, Complex.ofReal_mul, smul_eq_mul]

/-- **Joint bivariate polynomial moments** of $(X_f, X_g)$ under the vacuum state for $|q| < 1$,
$\|f\| = \|g\| = 1$, and $|\langle f, g\rangle| < 1$:
$$\mathbb{E}(P(X_f)\, Q(X_g)) =
\int_{\mathbb{R}^2} P(x)\, Q(z)\, d\mu_{q, \langle f, g\rangle}(x, z).$$ -/
theorem qVacuumExpectation_aeval_mul_aeval_eq_integral {q : ℝ} (hq : |q| < 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : |⟪f, g⟫_ℝ| < 1) (P Q : ℝ[X]) :
    qVacuumExpectation q H
        (Polynomial.aeval (qField q f) (P.map (algebraMap ℝ ℂ)) *
          Polynomial.aeval (qField q g) (Q.map (algebraMap ℝ ℂ))) =
      ((∫ xz : ℝ × ℝ, P.eval xz.1 * Q.eval xz.2 ∂(qBivariateMeasure q ⟪f, g⟫_ℝ) : ℝ) : ℂ) := by
  have hq1 : -1 ≤ q := (abs_lt.mp hq).1.le
  have hq2 : q < 1 := (abs_lt.mp hq).2
  obtain ⟨cP, hcP⟩ := exists_eq_sum_qHermite q P
  obtain ⟨cQ, hcQ⟩ := exists_eq_sum_qHermite q Q
  have hbasis : ∀ n m : ℕ,
      qVacuumExpectation q H
          (Polynomial.aeval (qField q f) ((qHermite q n).map (algebraMap ℝ ℂ)) *
            Polynomial.aeval (qField q g) ((qHermite q m).map (algebraMap ℝ ℂ))) =
        ((∫ xz : ℝ × ℝ, (qHermite q n).eval xz.1 * (qHermite q m).eval xz.2
            ∂(qBivariateMeasure q ⟪f, g⟫_ℝ) : ℝ) : ℂ) := fun n m ↦ by
    rw [qVacuumExpectation_aeval_qHermite_mul hq1 hq2 hf hg n m,
      integral_qHermite_mul_qHermite_qBivariateMeasure hq hfg n m]
    split_ifs <;> simp
  have hC_map : ∀ (r : ℝ) (R : ℝ[X]),
      (C r * R).map (algebraMap ℝ ℂ) = (r : ℂ) • R.map (algebraMap ℝ ℂ) := fun r R ↦ by
    ext k; simp
  have hint_Q : ∀ n : ℕ,
      (∫ xz : ℝ × ℝ, (qHermite q n).eval xz.1 * Q.eval xz.2 ∂(qBivariateMeasure q ⟪f, g⟫_ℝ)) =
        ∑ j ∈ Finset.range (Q.natDegree + 1),
          cQ j * ∫ xz : ℝ × ℝ, (qHermite q n).eval xz.1 * (qHermite q j).eval xz.2
            ∂(qBivariateMeasure q ⟪f, g⟫_ℝ) := fun n ↦ by
    conv_lhs => rw [hcQ]
    have heval : (fun xz : ℝ × ℝ ↦ (qHermite q n).eval xz.1 *
          (∑ j ∈ Finset.range (Q.natDegree + 1), C (cQ j) * qHermite q j).eval xz.2) =
        fun xz : ℝ × ℝ ↦ ∑ j ∈ Finset.range (Q.natDegree + 1),
          cQ j * ((qHermite q n).eval xz.1 * (qHermite q j).eval xz.2) := by
      ext xz
      rw [eval_finset_sum_poly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [eval_mul, eval_C]; ring
    rw [heval, integral_finset_sum_of_integrable]
    · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    · intro j _
      exact integrable_of_continuous_qBivariateMeasure hq hfg
        (continuous_const.mul
          (((continuous_poly_eval (qHermite q n)).comp continuous_fst).mul
            ((continuous_poly_eval (qHermite q j)).comp continuous_snd)))
  have hint_PQ :
      (∫ xz : ℝ × ℝ, P.eval xz.1 * Q.eval xz.2 ∂(qBivariateMeasure q ⟪f, g⟫_ℝ)) =
        ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
          (cP i * cQ j) * ∫ xz : ℝ × ℝ, (qHermite q i).eval xz.1 * (qHermite q j).eval xz.2
            ∂(qBivariateMeasure q ⟪f, g⟫_ℝ) := by
    conv_lhs => rw [hcP]
    have heval : (fun xz : ℝ × ℝ ↦
          (∑ i ∈ Finset.range (P.natDegree + 1), C (cP i) * qHermite q i).eval xz.1 * Q.eval xz.2) =
        fun xz : ℝ × ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
          cP i * ((qHermite q i).eval xz.1 * Q.eval xz.2) := by
      ext xz
      rw [eval_finset_sum_poly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [eval_mul, eval_C]; ring
    rw [heval, integral_finset_sum_of_integrable]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, hint_Q i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · intro i _
      exact integrable_of_continuous_qBivariateMeasure hq hfg
        (continuous_const.mul
          (((continuous_poly_eval (qHermite q i)).comp continuous_fst).mul
            ((continuous_poly_eval Q).comp continuous_snd)))
  conv_lhs => rw [hcP, hcQ]
  rw [Polynomial.map_sum, Polynomial.map_sum, map_sum, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  rw [hint_PQ, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hC_map, hC_map, map_smul, map_smul, smul_mul_smul_comm, map_smul, hbasis i j,
    Complex.ofReal_mul, smul_eq_mul, Complex.ofReal_mul]

end QHermiteWick

/-! ### Part 3: BKS97 Theorem 2.13 Noncommutative Conditional Expectation -/

section NoncommCondExp
universe u

variable {q : ℝ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Algebraic $*$-subalgebra of $\mathcal{B}(\Gamma_q(\mathcal{H}))$ generated by
$\{X_f \mid f \in K\}$ for a real subspace $K \subseteq H$. -/
@[expose] def qGaussianSubalgPre (q : ℝ) (K : Submodule ℝ H) :
    StarSubalgebra ℂ (QFockSpace q H →L[ℂ] QFockSpace q H) :=
  StarAlgebra.adjoin ℂ ((fun f : K ↦ qField q (f : H)) '' Set.univ)

/-- The $q$-Gaussian $C^*$-subalgebra $\mathcal{A}_K \subseteq \mathcal{B}(\Gamma_q(\mathcal{H}))$
generated by $\{X_f \mid f \in K\}$. -/
@[expose] def qGaussianSubCStarAlg (q : ℝ) (K : Submodule ℝ H) :
    StarSubalgebra ℂ (QFockSpace q H →L[ℂ] QFockSpace q H) :=
  let _ : IsTopologicalRing (QFockSpace q H →L[ℂ] QFockSpace q H) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing _
      (by infer_instance : NonUnitalSeminormedRing (QFockSpace q H →L[ℂ] QFockSpace q H))
  let _ : ContinuousStar (QFockSpace q H →L[ℂ] QFockSpace q H) :=
    ⟨by
      have h : (star : (QFockSpace q H →L[ℂ] QFockSpace q H) → _) =
          ContinuousLinearMap.adjoint := by
        funext x; exact ContinuousLinearMap.star_eq_adjoint x
      rw [h]; exact ContinuousLinearMap.adjoint.continuous⟩
  (qGaussianSubalgPre q K).topologicalClosure

lemma qField_mem_qGaussianSubalgPre (q : ℝ) {K : Submodule ℝ H} {f : H} (hf : f ∈ K) :
    qField q f ∈ qGaussianSubalgPre q K :=
  StarAlgebra.subset_adjoin ℂ _ ⟨⟨f, hf⟩, Set.mem_univ _, rfl⟩

lemma qField_mem_qGaussianSubCStarAlg (q : ℝ) {K : Submodule ℝ H} {f : H} (hf : f ∈ K) :
    qField q f ∈ qGaussianSubCStarAlg q K :=
  subset_closure (qField_mem_qGaussianSubalgPre q hf)

lemma qGaussianSubalgPre_le_qGaussianSubCStarAlg (q : ℝ) (K : Submodule ℝ H) :
    qGaussianSubalgPre q K ≤ qGaussianSubCStarAlg q K :=
  fun _ hx ↦ subset_closure hx

lemma qGaussianSubalgPre_le (q : ℝ) (K : Submodule ℝ H) :
    qGaussianSubalgPre q K ≤ qGaussianAlgPre q H := by
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨f, _, rfl⟩
  exact qField_mem_qGaussianAlgPre q (f : H)

@[simp]
theorem qGaussianSubalgPre_top (q : ℝ) :
    qGaussianSubalgPre (H := H) q ⊤ = qGaussianAlgPre q H := by
  refine le_antisymm (qGaussianSubalgPre_le q ⊤) (StarAlgebra.adjoin_le ?_)
  rintro _ ⟨f, rfl⟩
  exact qField_mem_qGaussianSubalgPre q Submodule.mem_top

@[simp]
theorem qGaussianSubCStarAlg_top (q : ℝ) :
    qGaussianSubCStarAlg (H := H) q ⊤ = qGaussianCStarAlg q H := by
  simp only [qGaussianSubCStarAlg, qGaussianSubalgPre_top]
  rfl

lemma qGaussianSubCStarAlg_le (q : ℝ) (K : Submodule ℝ H) :
    qGaussianSubCStarAlg q K ≤ qGaussianCStarAlg q H :=
  closure_mono (qGaussianSubalgPre_le q K)

lemma qGaussianSubalgPre_mono (q : ℝ) {K₁ K₂ : Submodule ℝ H} (hK : K₁ ≤ K₂) :
    qGaussianSubalgPre q K₁ ≤ qGaussianSubalgPre q K₂ := by
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨f, _, rfl⟩
  exact qField_mem_qGaussianSubalgPre q (hK f.property)

lemma qGaussianSubCStarAlg_mono (q : ℝ) {K₁ K₂ : Submodule ℝ H} (hK : K₁ ≤ K₂) :
    qGaussianSubCStarAlg q K₁ ≤ qGaussianSubCStarAlg q K₂ :=
  closure_mono (qGaussianSubalgPre_mono q hK)

/-- Every Wick operator $\Psi(g_1 \otimes \cdots \otimes g_m)$ with $g_i \in K$ lies in
`qGaussianSubalgPre q K`. -/
theorem qWick_mem_qGaussianSubalgPre (q : ℝ) {K : Submodule ℝ H} :
    ∀ gs : List H, (∀ g ∈ gs, g ∈ K) → qWick q gs ∈ qGaussianSubalgPre q K
  | [], _ => by rw [qWick_nil]; exact one_mem _
  | g :: gs, hgs => by
    rw [qWick_cons]
    refine sub_mem
      (mul_mem (qField_mem_qGaussianSubalgPre q (hgs g List.mem_cons_self))
        (qWick_mem_qGaussianSubalgPre q gs fun u hu ↦ hgs u (List.mem_cons_of_mem g hu))) ?_
    refine sum_mem fun j _ ↦ StarSubalgebra.smul_mem _ ?_ _
    exact qWick_mem_qGaussianSubalgPre q (gs.eraseIdx j)
      fun u hu ↦ hgs u (List.mem_cons_of_mem g (List.mem_of_mem_eraseIdx hu))
termination_by gs => gs.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    try rw [List.length_eraseIdx_of_lt (Fin.isLt _)]
    omega

/-- Every Wick operator $\Psi(g_1 \otimes \cdots \otimes g_m)$ with $g_i \in K$ lies in
`qGaussianSubCStarAlg q K`. -/
theorem qWick_mem_qGaussianSubCStarAlg (q : ℝ) {K : Submodule ℝ H} (gs : List H)
    (hgs : ∀ g ∈ gs, g ∈ K) :
    qWick q gs ∈ qGaussianSubCStarAlg q K :=
  subset_closure (qWick_mem_qGaussianSubalgPre q gs hgs)

/-- Any finite-dimensional span `Submodule.span ℝ (Set.range fs)` admits an orthogonal projection,
even when the ambient inner product space `H` is not assumed complete. -/
lemma hasOrthogonalProjection_span_range {ι : Type*} [Finite ι] (fs : ι → H) :
    (Submodule.span ℝ (Set.range fs)).HasOrthogonalProjection := by
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fs)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range fs)
  have _ : CompleteSpace (Submodule.span ℝ (Set.range fs)) := FiniteDimensional.completeSpace ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- **Noncommutative conditional expectation** on $(\Gamma_q(\mathcal{H}), \mathbb{E})$ with
respect to the subalgebra $\mathcal{A}_K$: $S \in \mathcal{A}_K$ satisfies
$\mathbb{E}(Y_1 T Y_2) = \mathbb{E}(Y_1 S Y_2)$ for all $Y_1, Y_2 \in \mathcal{A}_K$. -/
@[expose] def IsQNoncommCondExp (q : ℝ) (K : Submodule ℝ H)
    (T S : QFockSpace q H →L[ℂ] QFockSpace q H) : Prop :=
  S ∈ qGaussianSubCStarAlg q K ∧
    ∀ Y₁ ∈ qGaussianSubCStarAlg q K, ∀ Y₂ ∈ qGaussianSubCStarAlg q K,
      qVacuumExpectation q H (Y₁ * T * Y₂) = qVacuumExpectation q H (Y₁ * S * Y₂)

/-- **Uniqueness of the noncommutative conditional expectation** onto $\mathcal{A}_K$ for
$-1 \le q < 1$. -/
theorem IsQNoncommCondExp.unique {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {K : Submodule ℝ H} {T S₁ S₂ : QFockSpace q H →L[ℂ] QFockSpace q H}
    (h₁ : IsQNoncommCondExp q K T S₁) (h₂ : IsQNoncommCondExp q K T S₂) :
    S₁ = S₂ := by
  let D : QFockSpace q H →L[ℂ] QFockSpace q H := S₁ - S₂
  have hD_sub : D ∈ qGaussianSubCStarAlg q K := sub_mem h₁.1 h₂.1
  have hstar_sub : star D ∈ qGaussianSubCStarAlg q K := star_mem hD_sub
  have heq1 := h₁.2 (star D) hstar_sub 1 (one_mem _)
  have heq2 := h₂.2 (star D) hstar_sub 1 (one_mem _)
  simp only [mul_one] at heq1 heq2
  have h0 : qVacuumExpectation q H (star D * D) = 0 := by
    have hdiff : qVacuumExpectation q H (star D * S₁) - qVacuumExpectation q H (star D * S₂) = 0 :=
      sub_eq_zero.mpr (heq1.symm.trans heq2)
    rw [← map_sub, ← mul_sub] at hdiff
    exact hdiff
  rw [qVacuumExpectation_apply] at h0
  change ⟪qVacuum q H, (star D) (D (qVacuum q H))⟫_ℂ = 0 at h0
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h0
  have hDΦ : D (qVacuum q H) = 0 := inner_self_eq_zero.mp h0
  have hD_cs : D ∈ qGaussianCStarAlg q H := qGaussianSubCStarAlg_le q K hD_sub
  exact sub_eq_zero.mp (qGaussianCStarAlg_separating hq1 hq2 hD_cs hDΦ)

/-- Tracial characterization of `IsQNoncommCondExp`: for $T \in \Gamma_q(\mathcal{H})$ and
$-1 \le q < 1$, it suffices to check $S \in \mathcal{A}_K$ and
$\mathbb{E}(A T) = \mathbb{E}(A S)$ for all $A \in \mathcal{A}_K$. -/
theorem isQNoncommCondExp_of_forall_mul_left {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {K : Submodule ℝ H} {T S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hT : T ∈ qGaussianCStarAlg q H) (hS : S ∈ qGaussianSubCStarAlg q K)
    (hleft : ∀ A ∈ qGaussianSubCStarAlg q K,
      qVacuumExpectation q H (A * T) = qVacuumExpectation q H (A * S)) :
    IsQNoncommCondExp q K T S := by
  refine ⟨hS, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  have hY₂_cs : Y₂ ∈ qGaussianCStarAlg q H := qGaussianSubCStarAlg_le q K hY₂
  have hY₁T : Y₁ * T ∈ qGaussianCStarAlg q H := mul_mem (qGaussianSubCStarAlg_le q K hY₁) hT
  have hY₁S : Y₁ * S ∈ qGaussianCStarAlg q H :=
    mul_mem (qGaussianSubCStarAlg_le q K hY₁) (qGaussianSubCStarAlg_le q K hS)
  calc
    qVacuumExpectation q H (Y₁ * T * Y₂)
      = qVacuumExpectation q H (Y₂ * (Y₁ * T)) := qVacuumExpectation_comm hq1 hq2 hY₁T hY₂_cs
    _ = qVacuumExpectation q H ((Y₂ * Y₁) * T) := by rw [mul_assoc]
    _ = qVacuumExpectation q H ((Y₂ * Y₁) * S) := hleft (Y₂ * Y₁) (mul_mem hY₂ hY₁)
    _ = qVacuumExpectation q H (Y₂ * (Y₁ * S)) := by rw [mul_assoc]
    _ = qVacuumExpectation q H (Y₁ * S * Y₂) :=
        (qVacuumExpectation_comm hq1 hq2 hY₁S hY₂_cs).symm

private lemma inner_qPureTensor_map_starProjection {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {K : Submodule ℝ H} [K.HasOrthogonalProjection] (us : List H) (hus : ∀ u ∈ us, u ∈ K)
    (gs : List H) :
    ⟪qPureTensor q us, qPureTensor q gs⟫_ℂ =
      ⟪qPureTensor q us, qPureTensor q (gs.map K.starProjection)⟫_ℂ := by
  rw [inner_qPureTensor hq1 hq2.le, inner_qPureTensor hq1 hq2.le]
  split_ifs with hlen hlen' hlen'
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [List.getElem_map]
    congr 1
    have hu : us[j] ∈ K := hus us[j] (List.getElem_mem j.isLt)
    have hidx : (σ j : ℕ) < gs.length := by omega
    have horth : ⟪gs[(σ j : ℕ)]'hidx -
        (K.starProjection (gs[(σ j : ℕ)]'hidx) : H), us[j]⟫_ℝ = 0 :=
      K.starProjection_inner_eq_zero _ _ hu
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at horth
    exact horth
  · exfalso; exact hlen' (by simpa [List.length_map] using hlen)
  · exfalso; exact hlen (by simpa [List.length_map] using hlen')
  · rfl

private lemma qGaussianSubalgPre_maps_span_K {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    (K : Submodule ℝ H) :
    let MK : Submodule ℂ (QFockSpace q H) :=
      Submodule.span ℂ {z | ∃ us : List H, (∀ u ∈ us, u ∈ K) ∧ z = qPureTensor q us}
    ∀ A ∈ qGaussianSubalgPre q K, (∀ z ∈ MK, A z ∈ MK) ∧ (∀ z ∈ MK, (star A) z ∈ MK) := by
  intro MK A hA
  have hfield : ∀ f ∈ K, ∀ z ∈ MK, qField q f z ∈ MK := fun f hf z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨us, hus, rfl⟩
      rw [qField_def, add_apply, qAnnih_qPureTensor hq1 hq2 f us,
        qCreate_qPureTensor hq1 hq2 f us]
      refine add_mem (sum_mem fun j _ ↦ Submodule.smul_mem MK _ ?_) ?_
      · exact Submodule.subset_span ⟨us.eraseIdx j,
          fun u hu ↦ hus u (List.mem_of_mem_eraseIdx hu), rfl⟩
      · exact Submodule.subset_span ⟨f :: us,
          fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hf
            · exact hus u hu', rfl⟩
    | zero => rw [map_zero]; exact zero_mem MK
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem MK c hx
  induction hA using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, _, rfl⟩
    refine ⟨hfield f.val f.property, ?_⟩
    rw [(isSelfAdjoint_qField f.val).star_eq]
    exact hfield f.val f.property
  | algebraMap c =>
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
      exact Submodule.smul_mem MK c hz
    · rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_apply, one_apply_eq_self]
      exact Submodule.smul_mem MK _ hz
  | add x y _ _ hx hy =>
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [add_apply]; exact add_mem (hx.1 z hz) (hy.1 z hz)
    · rw [star_add, add_apply]; exact add_mem (hx.2 z hz) (hy.2 z hz)
  | mul x y _ _ hx hy =>
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · exact hx.1 (y z) (hy.1 z hz)
    · rw [star_mul]; exact hy.2 ((star x) z) (hx.2 z hz)
  | star x _ hx =>
    refine ⟨hx.2, fun z hz ↦ ?_⟩
    rw [star_star]; exact hx.1 z hz

/-- Bożejko–Kümmerer–Speicher conditional expectation formula: for $-1 \le q < 1$, any subspace
$K \subseteq H$ admitting an orthogonal projection $P_K$, and any $g_1, \dots, g_m \in H$, the
Wick product $\Psi(P_K g_1 \otimes \cdots \otimes P_K g_m)$ is the noncommutative conditional
expectation of $\Psi(g_1 \otimes \cdots \otimes g_m)$ onto $\mathcal{A}_K$. -/
theorem isQNoncommCondExp_qWick {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {K : Submodule ℝ H} [K.HasOrthogonalProjection] (gs : List H) :
    IsQNoncommCondExp q K (qWick q gs) (qWick q (gs.map K.starProjection)) := by
  let S : QFockSpace q H →L[ℂ] QFockSpace q H := qWick q (gs.map K.starProjection)
  have hS_sub : S ∈ qGaussianSubCStarAlg q K :=
    qWick_mem_qGaussianSubCStarAlg q (gs.map K.starProjection) fun u hu ↦ by
      rcases List.mem_map.mp hu with ⟨g, _, rfl⟩
      exact K.starProjection_apply_mem g
  let MK : Submodule ℂ (QFockSpace q H) :=
    Submodule.span ℂ {z | ∃ us : List H, (∀ u ∈ us, u ∈ K) ∧ z = qPureTensor q us}
  have hMK_inner : ∀ y ∈ MK, ⟪y, qPureTensor q gs⟫_ℂ =
      ⟪y, qPureTensor q (gs.map K.starProjection)⟫_ℂ := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨us, hus, rfl⟩
      exact inner_qPureTensor_map_starProjection hq1 hq2 us hus gs
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, inner_add_left, hu, hv]
    | smul c u _ hu => rw [inner_smul_left, inner_smul_left, hu]
  have hvac_MK : qVacuum q H ∈ MK :=
    Submodule.subset_span ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
  have hAlg : ∀ A ∈ qGaussianSubalgPre q K,
      qVacuumExpectation q H (A * qWick q gs) = qVacuumExpectation q H (A * S) := fun A hA ↦ by
    have hstarA : (star A) (qVacuum q H) ∈ MK :=
      (qGaussianSubalgPre_maps_span_K hq1 hq2 K A hA).2 (qVacuum q H) hvac_MK
    rw [qVacuumExpectation_apply, qVacuumExpectation_apply]
    change ⟪qVacuum q H, A (qWick q gs (qVacuum q H))⟫_ℂ =
      ⟪qVacuum q H, A (S (qVacuum q H))⟫_ℂ
    have hadj : ∀ v : QFockSpace q H, ⟪qVacuum q H, A v⟫_ℂ = ⟪(star A) (qVacuum q H), v⟫_ℂ :=
      fun v ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [hadj, hadj, qWick_qVacuum hq1 hq2, qWick_qVacuum hq1 hq2]
    exact hMK_inner _ hstarA
  have hcont_mul : ∀ T : QFockSpace q H →L[ℂ] QFockSpace q H,
      Continuous (fun A : QFockSpace q H →L[ℂ] QFockSpace q H ↦
        qVacuumExpectation q H (A * T)) := fun T ↦ by
    have heq : (fun A : QFockSpace q H →L[ℂ] QFockSpace q H ↦ qVacuumExpectation q H (A * T)) =
        fun A ↦ ⟪qVacuum q H, A (T (qVacuum q H))⟫_ℂ := funext fun A ↦ by
      rw [qVacuumExpectation_apply]; rfl
    rw [heq]
    exact continuous_const.inner
      (ContinuousLinearMap.apply ℂ (QFockSpace q H) (T (qVacuum q H))).continuous
  have hclosed : IsClosed {A : QFockSpace q H →L[ℂ] QFockSpace q H |
      qVacuumExpectation q H (A * qWick q gs) = qVacuumExpectation q H (A * S)} :=
    isClosed_eq (hcont_mul (qWick q gs)) (hcont_mul S)
  refine isQNoncommCondExp_of_forall_mul_left hq1 hq2 (qWick_mem_qGaussianCStarAlg q gs) hS_sub ?_
  exact fun A hA ↦ hclosed.closure_subset_iff.mpr hAlg hA

/-- Any operator $S \in \mathcal{A}_K$ satisfying the noncommutative conditional expectation
identity for $\Psi(g_1 \otimes \cdots \otimes g_m)$ equals
$\Psi(P_K g_1 \otimes \cdots \otimes P_K g_m)$. -/
theorem eq_qWick_map_starProjection_of_isQNoncommCondExp {q : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1)
    {K : Submodule ℝ H} [K.HasOrthogonalProjection] (gs : List H)
    {S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hS : IsQNoncommCondExp q K (qWick q gs) S) :
    S = qWick q (gs.map K.starProjection) :=
  hS.unique hq1 hq2 (isQNoncommCondExp_qWick hq1 hq2 gs)

theorem isQNoncommCondExp_self {K : Submodule ℝ H} {S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (hS : S ∈ qGaussianSubCStarAlg q K) : IsQNoncommCondExp q K S S :=
  ⟨hS, fun _ _ _ _ ↦ rfl⟩

@[simp]
theorem isQNoncommCondExp_one (q : ℝ) (K : Submodule ℝ H) :
    IsQNoncommCondExp q K (1 : QFockSpace q H →L[ℂ] QFockSpace q H) 1 :=
  isQNoncommCondExp_self (one_mem _)

theorem IsQNoncommCondExp.add {K : Submodule ℝ H}
    {T₁ T₂ S₁ S₂ : QFockSpace q H →L[ℂ] QFockSpace q H}
    (h₁ : IsQNoncommCondExp q K T₁ S₁) (h₂ : IsQNoncommCondExp q K T₂ S₂) :
    IsQNoncommCondExp q K (T₁ + T₂) (S₁ + S₂) := by
  refine ⟨add_mem h₁.1 h₂.1, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  have hmul1 : Y₁ * (T₁ + T₂) * Y₂ = Y₁ * T₁ * Y₂ + Y₁ * T₂ * Y₂ := by noncomm_ring
  have hmul2 : Y₁ * (S₁ + S₂) * Y₂ = Y₁ * S₁ * Y₂ + Y₁ * S₂ * Y₂ := by noncomm_ring
  rw [hmul1, hmul2, map_add, map_add, h₁.2 Y₁ hY₁ Y₂ hY₂, h₂.2 Y₁ hY₁ Y₂ hY₂]

theorem IsQNoncommCondExp.sub {K : Submodule ℝ H}
    {T₁ T₂ S₁ S₂ : QFockSpace q H →L[ℂ] QFockSpace q H}
    (h₁ : IsQNoncommCondExp q K T₁ S₁) (h₂ : IsQNoncommCondExp q K T₂ S₂) :
    IsQNoncommCondExp q K (T₁ - T₂) (S₁ - S₂) := by
  refine ⟨sub_mem h₁.1 h₂.1, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  have hmul1 : Y₁ * (T₁ - T₂) * Y₂ = Y₁ * T₁ * Y₂ - Y₁ * T₂ * Y₂ := by noncomm_ring
  have hmul2 : Y₁ * (S₁ - S₂) * Y₂ = Y₁ * S₁ * Y₂ - Y₁ * S₂ * Y₂ := by noncomm_ring
  rw [hmul1, hmul2, map_sub, map_sub, h₁.2 Y₁ hY₁ Y₂ hY₂, h₂.2 Y₁ hY₁ Y₂ hY₂]

theorem IsQNoncommCondExp.smul {K : Submodule ℝ H} (c : ℂ)
    {T S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (h : IsQNoncommCondExp q K T S) :
    IsQNoncommCondExp q K (c • T) (c • S) := by
  refine ⟨StarSubalgebra.smul_mem _ h.1 c, fun Y₁ hY₁ Y₂ hY₂ ↦ ?_⟩
  have hmul1 : Y₁ * (c • T) * Y₂ = c • (Y₁ * T * Y₂) := by
    rw [mul_smul_comm, smul_mul_assoc]
  have hmul2 : Y₁ * (c • S) * Y₂ = c • (Y₁ * S * Y₂) := by
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hmul1, hmul2, map_smul, map_smul, h.2 Y₁ hY₁ Y₂ hY₂]

theorem IsQNoncommCondExp.expectation_eq {K : Submodule ℝ H}
    {T S : QFockSpace q H →L[ℂ] QFockSpace q H}
    (h : IsQNoncommCondExp q K T S) :
    qVacuumExpectation q H T = qVacuumExpectation q H S := by
  have heq := h.2 1 (one_mem _) 1 (one_mem _)
  simpa using heq

end NoncommCondExp

end PaperLib.ProbabilityTheory
