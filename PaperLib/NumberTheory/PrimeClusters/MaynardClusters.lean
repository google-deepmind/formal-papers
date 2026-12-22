module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.PrimeClusters.AdmissibleForms
public import PaperLib.NumberTheory.PrimeClusters.WellDistributed

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Maynard's Dense Prime Clusters Megatheorem and Removal of Admissibility

This module registers James Maynard's sieve theorem for dense prime clusters in well-distributed
subsets (J. Maynard, *Dense clusters of primes in subsets*, Compos. Math. 152 (2016), 1517–1554,
Theorem 3.1) as the canonical missing-pillar megatheorem `Int.maynard_dense_clusters`, alongside:

1. **Unmarked base cases and hypothesis-sharpness counterexamples under standard Lean axioms**
   (zero `.megatheoremAx` dependencies):
   * the unconditional empty-set base case `Int.maynard_dense_clusters_empty_set` showing that the
     cluster lower bound holds unconditionally for $\mathcal{A} = \emptyset$ and any $C, c > 0$;
   * sharpness of admissibility `Int.not_maynard_dense_clusters_of_zero_one_shifts` showing that
     dropping `Int.IsAdmissibleLinearForms` refutes the positive cluster lower bound on
     $\mathcal{A} = \mathbb{Z}$ for the consecutive shift family $(n, n + 1)$ whenever $x \ge 3$
     and the threshold exceeds $1$ (or equals $2$);
   * sharpness of injectivity `Int.not_maynard_dense_clusters_of_const_form` showing that dropping
     `Function.Injective` refutes the positive cluster lower bound on $\mathcal{A} = \mathbb{Z}$
     for a repeated constant linear form $L_i(n) = u_0 n + v_0$ whenever $C^{-1} \delta \log k > 1$.
2. **Canonical megatheorem pillar**: `Int.maynard_dense_clusters`.
3. **Standard corollaries** (all tagged `@[megatheorem_corollary]`):
   * `Int.maynard_dense_clusters_int`: integer-endpoint specialization of
     `Int.maynard_dense_clusters` for $x \in \mathbb{Z}$ with $2 \le x$;
   * `Int.maynard_dense_clusters_of_coprime`: removal of admissibility for pairwise distinct
     coprime linear forms via `Int.exists_admissible_subfamily_of_coprime`, delivering both the
     explicit $(\log x)^k e^{C_1 k}$ denominator bound and the $\exp(C_1 (\log x)^\alpha)$
     denominator bound;
   * `Int.maynard_dense_clusters_of_coprime_int`: integer-endpoint specialization of
     `Int.maynard_dense_clusters_of_coprime` for $x \in \mathbb{Z}$ with $2 \le x$.

## Main declarations

* `Int.maynard_dense_clusters_empty_set`,
  `Int.not_maynard_dense_clusters_of_zero_one_shifts`,
  `Int.not_maynard_dense_clusters_of_const_form`
* `Int.maynard_dense_clusters`
* `Int.maynard_dense_clusters_int`,
  `Int.maynard_dense_clusters_of_coprime`,
  `Int.maynard_dense_clusters_of_coprime_int`

## References

* Yong-Gao Chen, Yuchen Ding, *Quantitative results of the Romanov type representation
  functions*, arXiv:2204.12287 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Int

/-! ### 1. Base Cases and Hypothesis-Sharpness Counterexamples under Standard Lean Axioms -/

section StandardAxiomWitnesses

/-- Unconditional base case for $\mathcal{A} = \emptyset$: the cluster lower-bound inequality of
Maynard's dense prime clusters theorem holds unconditionally under standard Lean axioms for all
positive constants $C, c > 0$ and all parameter choices. -/
theorem maynard_dense_clusters_empty_set
    {C c x δ : ℝ} {k : ℕ} {P : Set ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ} :
    c * ((Int.dyadicCount ∅ x : ℝ) / ((Real.log x) ^ k * Real.exp (C * (k : ℝ)))) ≤
      (Int.primeClusterCount ∅ P k u v x (C⁻¹ * δ * Real.log (k : ℝ)) : ℝ) := by
  simp

/-- Sharpness of admissibility: dropping `Int.IsAdmissibleLinearForms` refutes any positive
prime-cluster lower bound on $\mathcal{A} = \mathbb{Z}$ for the consecutive shift family
$L_0(n) = n$, $L_1(n) = n + 1$ (`u = ![1, 1]`, `v = ![0, 1]`) whenever $x \ge 3$ and the
multiplicity threshold satisfies $C^{-1} \delta \log 2 \ge 2$. -/
theorem not_maynard_dense_clusters_of_zero_one_shifts
    {C c x δ : ℝ} (hc : 0 < c) (hx : 3 ≤ x) (hm : 2 ≤ C⁻¹ * δ * Real.log (2 : ℝ)) :
    ¬ (c * ((Int.dyadicCount Set.univ x : ℝ) /
        ((Real.log x) ^ (2 : ℕ) * Real.exp (C * (2 : ℝ)))) ≤
      (Int.primeClusterCount Set.univ {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] x
        (C⁻¹ * δ * Real.log (2 : ℝ)) : ℝ)) := by
  have hzero :
      Int.primeClusterCount Set.univ {p : ℕ | p.Prime} 2 ![1, 1] ![0, 1] x
        (C⁻¹ * δ * Real.log (2 : ℝ)) = 0 := by
    have hle := Int.primeClusterCount_anti_threshold
      (A := Set.univ) (P := {p : ℕ | p.Prime}) (k := 2) (u := ![1, 1]) (v := ![0, 1])
      (x := x) hm
    rw [Int.primeClusterCount_zero_one_shifts_eq_zero Set.univ hx] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hdyad_pos : (0 : ℝ) < (Int.dyadicCount Set.univ x : ℝ) := by
    have hhalf := Int.div_two_le_dyadicCount_univ (by linarith : 2 ≤ x)
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hden_pos : 0 < (Real.log x) ^ (2 : ℕ) * Real.exp (C * (2 : ℝ)) := by positivity
  have hlhs_pos : 0 < c * ((Int.dyadicCount Set.univ x : ℝ) /
      ((Real.log x) ^ (2 : ℕ) * Real.exp (C * (2 : ℝ)))) :=
    mul_pos hc (div_pos hdyad_pos hden_pos)
  rw [hzero, Nat.cast_zero]
  exact not_le_of_gt hlhs_pos

/-- Sharpness of injectivity: dropping `Function.Injective (fun i ↦ (u i, v i))` refutes any
positive prime-cluster lower bound on $\mathcal{A} = \mathbb{Z}$ for a constant repeated linear
form $L_i(n) = u_0 n + v_0$ whenever $x \ge 2$ and $C^{-1} \delta \log k > 1$. -/
theorem not_maynard_dense_clusters_of_const_form
    {C c x δ : ℝ} {k : ℕ} {P : Set ℕ} {u₀ : ℕ} {v₀ : ℤ}
    (hc : 0 < c) (hx : 2 ≤ x) (hm : 1 < C⁻¹ * δ * Real.log (k : ℝ)) :
    ¬ (c * ((Int.dyadicCount Set.univ x : ℝ) /
        ((Real.log x) ^ k * Real.exp (C * (k : ℝ)))) ≤
      (Int.primeClusterCount Set.univ P k (fun _ ↦ u₀) (fun _ ↦ v₀) x
        (C⁻¹ * δ * Real.log (k : ℝ)) : ℝ)) := by
  have hzero :
      Int.primeClusterCount Set.univ P k (fun _ ↦ u₀) (fun _ ↦ v₀) x
        (C⁻¹ * δ * Real.log (k : ℝ)) = 0 :=
    Int.primeClusterCount_const_form_eq_zero Set.univ P k u₀ v₀ x hm
  have hdyad_pos : (0 : ℝ) < (Int.dyadicCount Set.univ x : ℝ) := by
    have hhalf := Int.div_two_le_dyadicCount_univ hx
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hden_pos : 0 < (Real.log x) ^ k * Real.exp (C * (k : ℝ)) := by positivity
  have hlhs_pos : 0 < c * ((Int.dyadicCount Set.univ x : ℝ) /
      ((Real.log x) ^ k * Real.exp (C * (k : ℝ)))) :=
    mul_pos hc (div_pos hdyad_pos hden_pos)
  rw [hzero, Nat.cast_zero]
  exact not_le_of_gt hlhs_pos

end StandardAxiomWitnesses

/-! ### 2. Canonical Megatheorem Pillar -/

section MaynardMegatheorem

/-- **Maynard's dense prime clusters theorem** (J. Maynard, *Dense clusters of primes in subsets*,
Compos. Math. 152 (2016), 1517–1554, Theorem 3.1): for $\alpha > 0$, $\theta \in (0, 1)$, and
$C_H \ge 0$, there exist constants $C, c > 0$ depending only on $\alpha, \theta, C_H$ such that
for any real $x \ge 2$, integer $1 \le B \le x^\alpha$, subset $A \subseteq \mathbb{Z}$, set of
primes $P \subseteq \mathbb{P}$, and pairwise distinct admissible family of $k$ linear forms
$L_i(n) = u_i n + v_i$ with $C \le k \le (\log x)^\alpha$, $1 \le u_i \le x^\alpha$, and
$0 \le v_i \le x^\alpha$ satisfying `Int.IsMaynardWellDistributed C_H A P k u v B x θ`, whenever
$\delta > (\log k)^{-1}$ bounds the average weighted prime density below, at least
$c \mathcal{A}[x] / ((\log x)^k e^{C k})$ elements $n \in A \cap [x, 2x)$ attain at least
$C^{-1} \delta \log k$ distinct values in $P$. -/
megatheorem maynard_dense_clusters :
    ∀ {alpha theta C_H : ℝ}, 0 < alpha → 0 < theta → theta < 1 → 0 ≤ C_H →
      ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
        ∀ {x : ℝ} {B k : ℕ} {A : Set ℤ} {P : Set ℕ}
          {u : Fin k → ℕ} {v : Fin k → ℤ},
          2 ≤ x →
          1 ≤ B → (B : ℝ) ≤ x ^ alpha →
          C ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log x) ^ alpha →
          (∀ p ∈ P, p.Prime) →
          (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ x ^ alpha ∧
            0 ≤ v i ∧ (v i : ℝ) ≤ x ^ alpha) →
          Function.Injective (fun i : Fin k ↦ (u i, v i)) →
          Int.IsAdmissibleLinearForms k (fun i ↦ (u i : ℤ)) v →
          Int.IsMaynardWellDistributed C_H A P k u v B x theta →
          ∀ {delta : ℝ}, (Real.log (k : ℝ))⁻¹ < delta →
            delta * ((Int.dyadicCount A x : ℝ) / Real.log x) ≤
              (1 / (k : ℝ)) * ((B.totient : ℝ) / (B : ℝ)) *
                ∑ i : Fin k, (((u i).totient : ℝ) / (u i : ℝ)) *
                  (Int.linearFormPrimeCount P (u i) (v i) A x : ℝ) →
            c * ((Int.dyadicCount A x : ℝ) /
                ((Real.log x) ^ k * Real.exp (C * (k : ℝ)))) ≤
              (Int.primeClusterCount A P k u v x (C⁻¹ * delta * Real.log (k : ℝ)) : ℝ)

end MaynardMegatheorem

/-! ### 3. Analytic Helpers and Standard Corollaries -/

section MaynardCorollaries

/-- Monotonicity of $t \mapsto t / \log t$ on $[e, \infty)$. -/
private lemma div_log_le_div_log {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have hf : MonotoneOn (fun t : ℝ ↦ t / Real.log t) (Set.Ici (Real.exp 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) ?_ ?_ ?_
    · refine ContinuousOn.div continuousOn_id ?_ fun t ht ↦ ?_
      · exact Real.continuousOn_log.mono fun t ht ↦
          ne_of_gt ((Real.exp_pos 1).trans_le ht)
      · have h1 : (1 : ℝ) ≤ Real.log t := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) ht
        linarith
    · intro t ht
      have ht_gt : Real.exp 1 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt
      have hlog_pos : 0 < Real.log t :=
        lt_trans zero_lt_one (by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) ht_gt)
      exact (differentiableAt_id.div (Real.differentiableAt_log ht_pos.ne')
        hlog_pos.ne').differentiableWithinAt
    · intro t ht
      have ht_gt : Real.exp 1 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_gt
      have hlog_ge : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) ht_gt.le
      have hlog_pos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlog_ge
      have hderiv : HasDerivAt (fun s : ℝ ↦ s / Real.log s)
          ((1 * Real.log t - t * t⁻¹) / (Real.log t) ^ 2) t :=
        (hasDerivAt_id t).div (Real.hasDerivAt_log ht_pos.ne') hlog_pos.ne'
      rw [hderiv.deriv, one_mul, mul_inv_cancel₀ ht_pos.ne']
      exact div_nonneg (by linarith) (sq_nonneg _)
  exact hf ha (ha.trans hab) hab

/-- Elementary square-root upper bound $\log t \le 4 t^{1 / 4}$ for $t > 0$. -/
private lemma log_le_four_mul_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1 / 4 : ℝ))
  rw [Real.log_rpow ht] at h
  linarith

/-- Elementary growth lemma: given $c' > 0$ and $C \in \mathbb{R}$, for all sufficiently large $t$
one has $C \le c' t / \log t$ and $\frac{1}{2} \log t < \log (c' t / \log t)$. -/
private lemma exists_large_threshold_div_log {c' : ℝ} (hc' : 0 < c') (C : ℝ) :
    ∃ k₀ : ℝ, max 5 (Real.exp 2) ≤ k₀ ∧
      ∀ t : ℝ, k₀ ≤ t →
        C ≤ c' * (t / Real.log t) ∧
          (1 / 2 : ℝ) * Real.log t < Real.log (c' * (t / Real.log t)) := by
  set M : ℝ := max (max 1 (4 * C / c')) (8 / c')
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left _ _))
  set k₀ : ℝ := max (max 5 (Real.exp 2)) (M ^ (4 : ℕ))
  refine ⟨k₀, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht5 : 5 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hM_le_t4 : M ≤ t ^ (1 / 4 : ℝ) := by
    have hpow : M ^ (4 : ℕ) ≤ t := (le_max_right _ _).trans ht
    have h := Real.rpow_le_rpow (pow_nonneg hM_pos.le 4) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast M 4, ← Real.rpow_mul hM_pos.le,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hlogt_le : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := log_le_four_mul_rpow_quarter ht_pos
  have ht_split : t = t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
    norm_num
  have ht4_pos : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ht2_pos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ht4_ge1 : 1 ≤ t ^ (1 / 4 : ℝ) :=
    ((le_max_left 1 _).trans (le_max_left _ _)).trans hM_le_t4
  have ht2_ge1 : 1 ≤ t ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hdiv_ge : (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) ≤ t / Real.log t := by
    rw [le_div_iff₀ hlogt_pos]
    calc
      (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) * Real.log t
        ≤ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) * (4 * t ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogt_le (by positivity)
      _ = t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) := by ring
      _ = t := ht_split.symm
  constructor
  · have hC_le : 4 * C / c' ≤ t ^ (1 / 4 : ℝ) :=
      ((le_max_right 1 _).trans (le_max_left _ _)).trans hM_le_t4
    have hC_mul : 4 * C ≤ c' * t ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hC_le hc'.le
      rwa [mul_div_cancel₀ _ hc'.ne'] at this
    calc
      C = (1 / 4 : ℝ) * (4 * C) * 1 := by ring
      _ ≤ (1 / 4 : ℝ) * (c' * t ^ (1 / 4 : ℝ)) * t ^ (1 / 2 : ℝ) := by
          refine mul_le_mul ?_ ht2_ge1 zero_le_one (by positivity)
          exact mul_le_mul_of_nonneg_left hC_mul (by norm_num)
      _ = c' * ((1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) := by ring
      _ ≤ c' * (t / Real.log t) := mul_le_mul_of_nonneg_left hdiv_ge hc'.le
  · have h8_le : 8 / c' ≤ t ^ (1 / 4 : ℝ) := (le_max_right _ _).trans hM_le_t4
    have h8_mul : 8 ≤ c' * t ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h8_le hc'.le
      rwa [mul_div_cancel₀ _ hc'.ne'] at this
    have hgt : t ^ (1 / 2 : ℝ) < c' * (t / Real.log t) := by
      have h2t : 2 * t ^ (1 / 2 : ℝ) ≤ c' * (t / Real.log t) := by
        calc
          2 * t ^ (1 / 2 : ℝ)
            = (1 / 4 : ℝ) * 8 * t ^ (1 / 2 : ℝ) := by ring
          _ ≤ (1 / 4 : ℝ) * (c' * t ^ (1 / 4 : ℝ)) * t ^ (1 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ ht2_pos.le
              exact mul_le_mul_of_nonneg_left h8_mul (by norm_num)
          _ = c' * ((1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) := by ring
          _ ≤ c' * (t / Real.log t) := mul_le_mul_of_nonneg_left hdiv_ge hc'.le
      linarith
    have hlog_lt := Real.log_lt_log ht2_pos hgt
    rwa [Real.log_rpow ht_pos] at hlog_lt

/-- Integer-endpoint specialization of `Int.maynard_dense_clusters` for $x \in \mathbb{Z}$ with
$2 \le x$. -/
@[megatheorem_corollary]
theorem maynard_dense_clusters_int
    {α θ C_H : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCH : 0 ≤ C_H) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {x : ℤ} {B k : ℕ} {A : Set ℤ} {P : Set ℕ}
        {u : Fin k → ℕ} {v : Fin k → ℤ},
        2 ≤ x →
        1 ≤ B → (B : ℝ) ≤ (x : ℝ) ^ α →
        C ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log (x : ℝ)) ^ α →
        (∀ p ∈ P, p.Prime) →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ (x : ℝ) ^ α ∧
          0 ≤ v i ∧ (v i : ℝ) ≤ (x : ℝ) ^ α) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        Int.IsAdmissibleLinearForms k (fun i ↦ (u i : ℤ)) v →
        Int.IsMaynardWellDistributed C_H A P k u v B (x : ℝ) θ →
        ∀ {δ : ℝ}, (Real.log (k : ℝ))⁻¹ < δ →
          δ * ((Int.dyadicCount A (x : ℝ) : ℝ) / Real.log (x : ℝ)) ≤
            (1 / (k : ℝ)) * ((B.totient : ℝ) / (B : ℝ)) *
              ∑ i : Fin k, (((u i).totient : ℝ) / (u i : ℝ)) *
                (Int.linearFormPrimeCount P (u i) (v i) A (x : ℝ) : ℝ) →
          c * ((Int.dyadicCount A (x : ℝ) : ℝ) /
              ((Real.log (x : ℝ)) ^ k * Real.exp (C * (k : ℝ)))) ≤
            (Int.primeClusterCount A P k u v (x : ℝ) (C⁻¹ * δ * Real.log (k : ℝ)) : ℝ) := by
  obtain ⟨C, c, hC, hc, hmain⟩ := Int.maynard_dense_clusters hα hθ0 hθ1 hCH
  exact ⟨C, c, hC, hc, fun hx ↦ hmain (by exact_mod_cast hx)⟩

/-- **Removal of admissibility for pairwise distinct coprime linear forms**: combining
`Int.maynard_dense_clusters` with greedy-Mertens admissible subfamily extraction
(`Int.exists_admissible_subfamily_of_coprime`) yields dense prime clusters for any well-distributed
family of $k$ pairwise distinct coprime linear forms $L_i(n) = u_i n + v_i$ satisfying uniform
per-form prime density lower bounds $\delta > 2 (\log k)^{-1}$, with both the explicit
$(\log x)^k e^{C_1 k}$ denominator bound and the $\exp(C_1 (\log x)^\alpha)$ denominator bound. -/
@[megatheorem_corollary]
theorem maynard_dense_clusters_of_coprime
    {α θ C_H : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCH : 0 ≤ C_H) :
    ∃ (C₁ c₁ : ℝ), 0 < C₁ ∧ 0 < c₁ ∧
      ∀ {x : ℝ} {B k : ℕ} {A : Set ℤ} {P : Set ℕ}
        {u : Fin k → ℕ} {v : Fin k → ℤ},
        2 ≤ x →
        1 ≤ B → (B : ℝ) ≤ x ^ α →
        C₁ ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log x) ^ α →
        (∀ p ∈ P, p.Prime) →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ x ^ α ∧
          0 ≤ v i ∧ (v i : ℝ) ≤ x ^ α) →
        (∀ i : Fin k, IsCoprime (u i : ℤ) (v i)) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        Int.IsMaynardWellDistributed C_H A P k u v B x θ →
        ∀ {δ : ℝ}, 2 * (Real.log (k : ℝ))⁻¹ < δ →
          (∀ i : Fin k,
            δ * ((Int.dyadicCount A x : ℝ) / Real.log x) ≤
              ((B.totient : ℝ) / (B : ℝ)) * (((u i).totient : ℝ) / (u i : ℝ)) *
                (Int.linearFormPrimeCount P (u i) (v i) A x : ℝ)) →
          c₁ * ((Int.dyadicCount A x : ℝ) /
              ((Real.log x) ^ k * Real.exp (C₁ * (k : ℝ)))) ≤
            (Int.primeClusterCount A P k u v x (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) ∧
          c₁ * ((Int.dyadicCount A x : ℝ) /
              Real.exp (C₁ * (Real.log x) ^ α)) ≤
            (Int.primeClusterCount A P k u v x (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) := by
  obtain ⟨C₀, c, hC₀_pos, hc_pos, hmaynard⟩ := Int.maynard_dense_clusters hα hθ0 hθ1 hCH
  set C : ℝ := max C₀ 1
  have hC_ge_C₀ : C₀ ≤ C := le_max_left _ _
  have hC_ge1 : 1 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  obtain ⟨c', hc'_pos, hextract⟩ := Int.exists_admissible_subfamily_of_coprime
  obtain ⟨k₀, hk₀_ge, hk₀_spec⟩ := exists_large_threshold_div_log hc'_pos C
  have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  set D : ℝ := 2 * c' * α⁻¹ * (1 + C * (α⁻¹ * Real.log 5)⁻¹)
  set C₁ : ℝ := max (max k₀ (2 * C)) D
  have hC₁_ge_k₀ : k₀ ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁_ge_2C : 2 * C ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁_ge_D : D ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := by linarith
  refine ⟨C₁, c, hC₁_pos, hc_pos, ?_⟩
  intro x B k A P u v hx2 hB1 hB_le hk_ge hk_le hP huv hcop hinj hwd δ hδ hdens
  have hk_ge_k₀ : k₀ ≤ (k : ℝ) := hC₁_ge_k₀.trans hk_ge
  have hk5_real : (5 : ℝ) ≤ (k : ℝ) := ((le_max_left _ _).trans hk₀_ge).trans hk_ge_k₀
  have hk5 : 5 ≤ k := by exact_mod_cast hk5_real
  have hk_ge_e2 : Real.exp 2 ≤ (k : ℝ) := ((le_max_right _ _).trans hk₀_ge).trans hk_ge_k₀
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ
  -- Extract an admissible subfamily and truncate it to exact size ℓ = ⌈c' * k / log k⌉.
  obtain ⟨ℓ₀, emb₀, _, hℓ₀_ge, hadm₀⟩ := hextract hk5 (fun i ↦ (u i : ℤ)) v
    (fun i ↦ by exact_mod_cast (huv i).1) hcop
    (fun i j hij ↦ by
      have h1 : (u i : ℤ) = (u j : ℤ) := congrArg Prod.fst hij
      have h2 : v i = v j := congrArg Prod.snd hij
      exact hinj (Prod.ext (by exact_mod_cast h1) h2))
  set T : ℝ := c' * ((k : ℝ) / Real.log (k : ℝ))
  have ⟨hT_ge_C, hlogT_gt⟩ := hk₀_spec (k : ℝ) hk_ge_k₀
  have hT_ge1 : 1 ≤ T := hC_ge1.trans hT_ge_C
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  set ℓ : ℕ := ⌈T⌉₊
  have hℓ_ge_T : T ≤ (ℓ : ℝ) := Nat.le_ceil T
  have hℓ_ge_C : C ≤ (ℓ : ℝ) := hT_ge_C.trans hℓ_ge_T
  have hℓ_ge_C₀ : C₀ ≤ (ℓ : ℝ) := hC_ge_C₀.trans hℓ_ge_C
  have hℓ_le_ℓ₀ : ℓ ≤ ℓ₀ := Nat.ceil_le.mpr hℓ₀_ge
  have hℓ₀_le_k : ℓ₀ ≤ k := by
    have := Fintype.card_le_of_injective emb₀ emb₀.injective
    simpa using this
  have hℓ_le_k : ℓ ≤ k := hℓ_le_ℓ₀.trans hℓ₀_le_k
  have hℓ_pos_nat : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := hT_ge1.trans hℓ_ge_T
    exact_mod_cast this
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos_nat
  have hℓ_le_2T : (ℓ : ℝ) ≤ 2 * T := by
    have hlt : (ℓ : ℝ) < T + 1 := Nat.ceil_lt_add_one hT_pos.le
    linarith
  let emb : Fin ℓ ↪ Fin k := (Fin.castLEEmb hℓ_le_ℓ₀).trans emb₀
  have hlogℓ_gt : (1 / 2 : ℝ) * Real.log (k : ℝ) < Real.log (ℓ : ℝ) :=
    lt_of_lt_of_le hlogT_gt (Real.log_le_log hT_pos hℓ_ge_T)
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := lt_trans (by positivity) hlogℓ_gt
  -- Verify log x ≥ 5^(1/α) > 1 and x ≥ e so subfamily restriction and log log x bounds apply.
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h5_rpow : (5 : ℝ) ^ (α⁻¹) ≤ Real.log x := by
    have h5_le : (5 : ℝ) ≤ (Real.log x) ^ α := hk5_real.trans hk_le
    have h := Real.rpow_le_rpow (by norm_num) h5_le (inv_nonneg.mpr hα.le)
    rwa [← Real.rpow_mul hlogx_pos.le, mul_inv_cancel₀ hα.ne', Real.rpow_one] at h
  have hloglogx_ge : α⁻¹ * Real.log 5 ≤ Real.log (Real.log x) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) α⁻¹) h5_rpow
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at h
  have hloglogx_pos : 0 < Real.log (Real.log x) :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hα) hlog5_pos) hloglogx_ge
  have hlogx_gt1 : 1 < Real.log x := by
    have h := Real.exp_lt_exp.mpr hloglogx_pos
    rwa [Real.exp_zero, Real.exp_log hlogx_pos] at h
  have hx_ge_e : Real.exp 1 ≤ x := by
    have h := Real.exp_le_exp.mpr hlogx_gt1.le
    rwa [Real.exp_log (by linarith : 0 < x)] at h
  -- Check all hypotheses of Maynard's theorem on the extracted admissible subfamily.
  have hℓ_le_logx : (ℓ : ℝ) ≤ (Real.log x) ^ α :=
    (by exact_mod_cast hℓ_le_k : (ℓ : ℝ) ≤ (k : ℝ)).trans hk_le
  have hinj_sub : Function.Injective (fun j : Fin ℓ ↦ ((u ∘ emb) j, (v ∘ emb) j)) :=
    fun j₁ j₂ h ↦ emb.injective (hinj h)
  have hadm_sub : Int.IsAdmissibleLinearForms ℓ (fun j ↦ ((u ∘ emb) j : ℤ)) (v ∘ emb) :=
    hadm₀.comp (Fin.castLEEmb hℓ_le_ℓ₀)
  have hwd_sub : Int.IsMaynardWellDistributed C_H A P ℓ (u ∘ emb) (v ∘ emb) B x θ :=
    hwd.subfamily hx_ge_e emb hℓ_le_k
  have hδ_sub : (Real.log (ℓ : ℝ))⁻¹ < δ := by
    have hinv : (Real.log (ℓ : ℝ))⁻¹ < 2 * (Real.log (k : ℝ))⁻¹ := by
      rw [inv_lt_iff_one_lt_mul₀ hlogℓ_pos]
      have hmul : 2 * (Real.log (k : ℝ))⁻¹ * ((1 / 2 : ℝ) * Real.log (k : ℝ)) = 1 := by
        field_simp [hlogk_pos.ne']
      calc
        1 = 2 * (Real.log (k : ℝ))⁻¹ * ((1 / 2 : ℝ) * Real.log (k : ℝ)) := hmul.symm
        _ < 2 * (Real.log (k : ℝ))⁻¹ * Real.log (ℓ : ℝ) :=
            mul_lt_mul_of_pos_left hlogℓ_gt (by positivity)
    exact lt_trans hinv hδ
  have hdens_sub :
      δ * ((Int.dyadicCount A x : ℝ) / Real.log x) ≤
        (1 / (ℓ : ℝ)) * ((B.totient : ℝ) / (B : ℝ)) *
          ∑ j : Fin ℓ, ((((u ∘ emb) j).totient : ℝ) / ((u ∘ emb) j : ℝ)) *
            (Int.linearFormPrimeCount P ((u ∘ emb) j) ((v ∘ emb) j) A x : ℝ) := by
    have hsum :
        (ℓ : ℝ) * (δ * ((Int.dyadicCount A x : ℝ) / Real.log x)) ≤
          ∑ j : Fin ℓ,
            ((B.totient : ℝ) / (B : ℝ)) * ((((u ∘ emb) j).totient : ℝ) / ((u ∘ emb) j : ℝ)) *
              (Int.linearFormPrimeCount P ((u ∘ emb) j) ((v ∘ emb) j) A x : ℝ) := by
      calc
        (ℓ : ℝ) * (δ * ((Int.dyadicCount A x : ℝ) / Real.log x))
          = ∑ _j : Fin ℓ, δ * ((Int.dyadicCount A x : ℝ) / Real.log x) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin ℓ,
              ((B.totient : ℝ) / (B : ℝ)) * ((((u ∘ emb) j).totient : ℝ) / ((u ∘ emb) j : ℝ)) *
                (Int.linearFormPrimeCount P ((u ∘ emb) j) ((v ∘ emb) j) A x : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hdens (emb j)
    have hfactor :
        (∑ j : Fin ℓ,
            ((B.totient : ℝ) / (B : ℝ)) * ((((u ∘ emb) j).totient : ℝ) / ((u ∘ emb) j : ℝ)) *
              (Int.linearFormPrimeCount P ((u ∘ emb) j) ((v ∘ emb) j) A x : ℝ)) =
          ((B.totient : ℝ) / (B : ℝ)) *
            ∑ j : Fin ℓ, ((((u ∘ emb) j).totient : ℝ) / ((u ∘ emb) j : ℝ)) *
              (Int.linearFormPrimeCount P ((u ∘ emb) j) ((v ∘ emb) j) A x : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor] at hsum
    have hdiv := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
    rwa [← mul_assoc, one_div_mul_cancel hℓ_pos.ne', one_mul, ← mul_assoc] at hdiv
  have hcluster_sub := hmaynard hx2 hB1 hB_le hℓ_ge_C₀ hℓ_le_logx hP
    (fun j ↦ huv (emb j)) hinj_sub hadm_sub hwd_sub hδ_sub hdens_sub
  -- Lift the cluster count from the extracted subfamily to the full family and lower threshold.
  have hthresh : C₁⁻¹ * δ * Real.log (k : ℝ) ≤ C₀⁻¹ * δ * Real.log (ℓ : ℝ) := by
    have hinv_le : C₁⁻¹ ≤ (2 * C₀)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc
      C₁⁻¹ * δ * Real.log (k : ℝ)
        ≤ (2 * C₀)⁻¹ * δ * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le hδ_pos.le) hlogk_pos.le
      _ = C₀⁻¹ * δ * ((1 / 2 : ℝ) * Real.log (k : ℝ)) := by ring
      _ ≤ C₀⁻¹ * δ * Real.log (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_left hlogℓ_gt.le (by positivity)
  have hcluster_lift :
      (Int.primeClusterCount A P ℓ (u ∘ emb) (v ∘ emb) x (C₀⁻¹ * δ * Real.log (ℓ : ℝ)) : ℝ) ≤
        (Int.primeClusterCount A P k u v x (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) := by
    exact_mod_cast (Int.primeClusterCount_comp_le A P u v emb x _).trans
      (Int.primeClusterCount_anti_threshold hthresh)
  have hbase :
      c * ((Int.dyadicCount A x : ℝ) / ((Real.log x) ^ ℓ * Real.exp (C₀ * (ℓ : ℝ)))) ≤
        (Int.primeClusterCount A P k u v x (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) :=
    hcluster_sub.trans hcluster_lift
  have hden_sub_pos : 0 < (Real.log x) ^ ℓ * Real.exp (C₀ * (ℓ : ℝ)) := by positivity
  -- Derive both denominator bounds from the extracted-subfamily denominator.
  constructor
  · have hden1 :
        (Real.log x) ^ ℓ * Real.exp (C₀ * (ℓ : ℝ)) ≤
          (Real.log x) ^ k * Real.exp (C₁ * (k : ℝ)) := by
      refine mul_le_mul (pow_le_pow_right₀ hlogx_gt1.le hℓ_le_k) ?_
        (by positivity) (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (by linarith) (by exact_mod_cast hℓ_le_k) (Nat.cast_nonneg ℓ) hC₁_pos.le
    refine le_trans ?_ hbase
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_sub_pos hden1) hc_pos.le
  · -- Monotonicity of t / log t on [e, ∞) cancels log log x against the extracted size ℓ.
    have hk_ge_e : Real.exp 1 ≤ (k : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) hk_ge_e2
    have hdiv_log :
        (k : ℝ) / Real.log (k : ℝ) ≤
          (Real.log x) ^ α / (α * Real.log (Real.log x)) := by
      have h := div_log_le_div_log hk_ge_e hk_le
      rwa [Real.log_rpow hlogx_pos] at h
    have hT_bound :
        2 * T * Real.log (Real.log x) ≤ 2 * c' * α⁻¹ * (Real.log x) ^ α := by
      have hmul := mul_le_mul_of_nonneg_left hdiv_log (by positivity : 0 ≤ 2 * c')
      have hmul2 := mul_le_mul_of_nonneg_right hmul hloglogx_pos.le
      calc
        2 * T * Real.log (Real.log x)
          = 2 * c' * ((k : ℝ) / Real.log (k : ℝ)) * Real.log (Real.log x) := by ring
        _ ≤ 2 * c' * ((Real.log x) ^ α / (α * Real.log (Real.log x))) * Real.log (Real.log x) :=
            hmul2
        _ = 2 * c' * α⁻¹ * (Real.log x) ^ α := by
            field_simp [hα.ne', hloglogx_pos.ne']
    have hT_bound2 :
        2 * C * T ≤ 2 * c' * α⁻¹ * (C * (α⁻¹ * Real.log 5)⁻¹) * (Real.log x) ^ α := by
      have hinv_loglog : (Real.log (Real.log x))⁻¹ ≤ (α⁻¹ * Real.log 5)⁻¹ :=
        inv_anti₀ (mul_pos (inv_pos.mpr hα) hlog5_pos) hloglogx_ge
      have hmul := mul_le_mul_of_nonneg_left hdiv_log (by positivity : 0 ≤ 2 * C * c')
      calc
        2 * C * T = 2 * C * c' * ((k : ℝ) / Real.log (k : ℝ)) := by ring
        _ ≤ 2 * C * c' * ((Real.log x) ^ α / (α * Real.log (Real.log x))) := hmul
        _ = 2 * c' * α⁻¹ * (C * (Real.log (Real.log x))⁻¹) * (Real.log x) ^ α := by
            field_simp [hα.ne', hloglogx_pos.ne']
        _ ≤ 2 * c' * α⁻¹ * (C * (α⁻¹ * Real.log 5)⁻¹) * (Real.log x) ^ α := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogx_pos.le α)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hinv_loglog hC_pos.le
    have hexp_bound : (ℓ : ℝ) * Real.log (Real.log x) + C₀ * (ℓ : ℝ) ≤
        C₁ * (Real.log x) ^ α := by
      calc
        (ℓ : ℝ) * Real.log (Real.log x) + C₀ * (ℓ : ℝ)
          ≤ (2 * T) * Real.log (Real.log x) + C * (2 * T) := by
              refine add_le_add (mul_le_mul_of_nonneg_right hℓ_le_2T hloglogx_pos.le) ?_
              exact mul_le_mul hC_ge_C₀ hℓ_le_2T hℓ_pos.le hC_pos.le
        _ = 2 * T * Real.log (Real.log x) + 2 * C * T := by ring
        _ ≤ 2 * c' * α⁻¹ * (Real.log x) ^ α +
              2 * c' * α⁻¹ * (C * (α⁻¹ * Real.log 5)⁻¹) * (Real.log x) ^ α :=
            add_le_add hT_bound hT_bound2
        _ = D * (Real.log x) ^ α := by ring
        _ ≤ C₁ * (Real.log x) ^ α :=
            mul_le_mul_of_nonneg_right hC₁_ge_D (Real.rpow_nonneg hlogx_pos.le α)
    have hden2 :
        (Real.log x) ^ ℓ * Real.exp (C₀ * (ℓ : ℝ)) ≤
          Real.exp (C₁ * (Real.log x) ^ α) := by
      have hrew : (Real.log x) ^ ℓ * Real.exp (C₀ * (ℓ : ℝ)) =
          Real.exp ((ℓ : ℝ) * Real.log (Real.log x) + C₀ * (ℓ : ℝ)) := by
        rw [Real.exp_add, ← Real.rpow_natCast (Real.log x) ℓ,
          Real.rpow_def_of_pos hlogx_pos, mul_comm (Real.log (Real.log x)) (ℓ : ℝ)]
      rw [hrew]
      exact Real.exp_le_exp.mpr hexp_bound
    refine le_trans ?_ hbase
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_sub_pos hden2) hc_pos.le

/-- Integer-endpoint specialization of `Int.maynard_dense_clusters_of_coprime` for
$x \in \mathbb{Z}$ with $2 \le x$. -/
@[megatheorem_corollary]
theorem maynard_dense_clusters_of_coprime_int
    {α θ C_H : ℝ} (hα : 0 < α) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCH : 0 ≤ C_H) :
    ∃ (C₁ c₁ : ℝ), 0 < C₁ ∧ 0 < c₁ ∧
      ∀ {x : ℤ} {B k : ℕ} {A : Set ℤ} {P : Set ℕ}
        {u : Fin k → ℕ} {v : Fin k → ℤ},
        2 ≤ x →
        1 ≤ B → (B : ℝ) ≤ (x : ℝ) ^ α →
        C₁ ≤ (k : ℝ) → (k : ℝ) ≤ (Real.log (x : ℝ)) ^ α →
        (∀ p ∈ P, p.Prime) →
        (∀ i : Fin k, 1 ≤ u i ∧ (u i : ℝ) ≤ (x : ℝ) ^ α ∧
          0 ≤ v i ∧ (v i : ℝ) ≤ (x : ℝ) ^ α) →
        (∀ i : Fin k, IsCoprime (u i : ℤ) (v i)) →
        Function.Injective (fun i : Fin k ↦ (u i, v i)) →
        Int.IsMaynardWellDistributed C_H A P k u v B (x : ℝ) θ →
        ∀ {δ : ℝ}, 2 * (Real.log (k : ℝ))⁻¹ < δ →
          (∀ i : Fin k,
            δ * ((Int.dyadicCount A (x : ℝ) : ℝ) / Real.log (x : ℝ)) ≤
              ((B.totient : ℝ) / (B : ℝ)) * (((u i).totient : ℝ) / (u i : ℝ)) *
                (Int.linearFormPrimeCount P (u i) (v i) A (x : ℝ) : ℝ)) →
          c₁ * ((Int.dyadicCount A (x : ℝ) : ℝ) /
              ((Real.log (x : ℝ)) ^ k * Real.exp (C₁ * (k : ℝ)))) ≤
            (Int.primeClusterCount A P k u v (x : ℝ) (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) ∧
          c₁ * ((Int.dyadicCount A (x : ℝ) : ℝ) /
              Real.exp (C₁ * (Real.log (x : ℝ)) ^ α)) ≤
            (Int.primeClusterCount A P k u v (x : ℝ) (C₁⁻¹ * δ * Real.log (k : ℝ)) : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hmain⟩ := Int.maynard_dense_clusters_of_coprime hα hθ0 hθ1 hCH
  exact ⟨C₁, c₁, hC₁, hc₁, fun hx ↦ hmain (by exact_mod_cast hx)⟩

end MaynardCorollaries

end Int
