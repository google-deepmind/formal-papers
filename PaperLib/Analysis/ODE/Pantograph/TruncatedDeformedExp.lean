module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable

import PaperLib.Analysis.Polynomial.KurtzRealRoots
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Truncated Deformed Exponential Polynomials

Formalizes the degree-$k$ Taylor truncations
$f_{p, k}(X) = \sum_{j=0}^{k} \frac{p^{\binom{j}{2}}}{j!} X^j \in \mathbb{R}[X]$
of Mahler's deformed exponential function, proves via Kurtz's real-root criterion that $f_{p, k}$
splits into $k$ simple negative real roots for $0 < p \le 1 / 4$ with reciprocal-root bound
$c_0 \ge 1 - p \ge 3 / 4$, and establishes the failure of real-rootedness (existence of non-real
complex roots) whenever $k \ge 2$ and $p > 1 / 2$.

## Main declarations

- `Pantograph.truncDeformedExp`, `Pantograph.truncDeformedExp_def`,
  `Pantograph.coeff_truncDeformedExp`, `Pantograph.eval_truncDeformedExp`,
  `Pantograph.truncDeformedExp_eval_zero`, `Pantograph.truncDeformedExp_ne_zero`,
  `Pantograph.natDegree_truncDeformedExp`: definition, coefficients, evaluations, and degree of
  `f_{p, k}`.
- `Pantograph.coeff_truncDeformedExp_pos`, `Pantograph.truncDeformedExp_kurtz_ineq`,
  `Pantograph.splits_truncDeformedExp`, `Pantograph.separable_truncDeformedExp`,
  `Pantograph.nodup_roots_truncDeformedExp`, `Pantograph.card_roots_truncDeformedExp`,
  `Pantograph.root_lt_zero_truncDeformedExp`: real splitting and simplicity of negative roots for
  `0 < p ≤ 1 / 4`.
- `Pantograph.exists_truncDeformedExp_reciprocals`, `Pantograph.truncDeformedExpReciprocals`,
  `Pantograph.strictAnti_truncDeformedExpReciprocals`,
  `Pantograph.truncDeformedExpReciprocals_pos`,
  `Pantograph.strictAnti_neg_inv_truncDeformedExpReciprocals`,
  `Pantograph.eval_truncDeformedExp_eq_zero_iff`,
  `Pantograph.truncDeformedExp_eq_prod_reciprocals`,
  `Pantograph.sum_powersetCard_truncDeformedExpReciprocals`,
  `Pantograph.sum_truncDeformedExpReciprocals`,
  `Pantograph.one_sub_le_truncDeformedExpReciprocals_zero`,
  `Pantograph.three_quarters_le_truncDeformedExpReciprocals_zero`: reciprocal-root factorization,
  Vieta elementary symmetric sums, and `1 - p ≤ c₀`.
- `Pantograph.truncDeformedExp_two_eval_pos_of_half_lt`,
  `Pantograph.iterate_derivative_sub_two_truncDeformedExp`,
  `Pantograph.not_splits_truncDeformedExp_of_half_lt`,
  `Pantograph.exists_complex_root_im_ne_zero_truncDeformedExp_of_half_lt`: non-real roots for
  `k ≥ 2` and `p > 1 / 2`.

## References

* Asaf Shapira, Mykhaylo Tyomkyn, *Quasirandom Graphs and the Pantograph Equation*,
  arXiv:2101.08173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Pantograph

/-- For `p : ℝ` and `k : ℕ`, `truncDeformedExp p k` is the degree-`k` Taylor truncation
$\sum_{j=0}^{k} \frac{p^{\binom{j}{2}}}{j!} X^j \in \mathbb{R}[X]$ of Mahler's deformed
exponential function. -/
noncomputable def truncDeformedExp (p : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), C (p ^ j.choose 2 / (j.factorial : ℝ)) * X ^ j

/-- Definitional expansion of `truncDeformedExp p k` as a finite polynomial sum. -/
theorem truncDeformedExp_def (p : ℝ) (k : ℕ) :
    truncDeformedExp p k =
      ∑ j ∈ Finset.range (k + 1), C (p ^ j.choose 2 / (j.factorial : ℝ)) * X ^ j := by rfl

/-- Degree-`j` coefficient of `truncDeformedExp p k`. -/
@[simp, grind =]
theorem coeff_truncDeformedExp (p : ℝ) (k j : ℕ) :
    (truncDeformedExp p k).coeff j =
      if j ≤ k then p ^ j.choose 2 / (j.factorial : ℝ) else 0 :=
  coeff_sum_range_C_mul_X_pow (fun i ↦ p ^ i.choose 2 / (i.factorial : ℝ)) j

/-- Evaluation of `truncDeformedExp p k` at a real argument `x`. -/
@[simp]
theorem eval_truncDeformedExp (p : ℝ) (k : ℕ) (x : ℝ) :
    (truncDeformedExp p k).eval x =
      ∑ j ∈ Finset.range (k + 1), p ^ j.choose 2 / (j.factorial : ℝ) * x ^ j := by
  rw [truncDeformedExp_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Every truncated deformed exponential evaluates to `1` at `0`. -/
theorem truncDeformedExp_eval_zero (p : ℝ) (k : ℕ) : (truncDeformedExp p k).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_truncDeformedExp]; simp

/-- Every truncated deformed exponential polynomial is nonzero. -/
theorem truncDeformedExp_ne_zero (p : ℝ) (k : ℕ) : truncDeformedExp p k ≠ 0 := fun h0 ↦ by
  have h1 := truncDeformedExp_eval_zero p k; rw [h0, eval_zero] at h1; exact zero_ne_one h1

/-- For `p ≠ 0`, `truncDeformedExp p k` has exact `natDegree` equal to `k`. -/
theorem natDegree_truncDeformedExp {p : ℝ} (hp : p ≠ 0) (k : ℕ) :
    (truncDeformedExp p k).natDegree = k :=
  natDegree_sum_C_mul_X_pow_of_ne_zero
    (div_ne_zero (pow_ne_zero _ hp) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

/-- For `0 < p` and `j ≤ k`, the `j`-th coefficient of `truncDeformedExp p k` is strictly
positive. -/
theorem coeff_truncDeformedExp_pos {p : ℝ} {k j : ℕ} (hp0 : 0 < p) (hj : j ≤ k) :
    0 < (truncDeformedExp p k).coeff j := by
  rw [coeff_truncDeformedExp]; simp only [hj, ↓reduceIte]
  exact div_pos (pow_pos hp0 _) (Nat.cast_pos.mpr (Nat.factorial_pos j))

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  have h : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
  rw [Nat.choose_one_right] at h; omega

private lemma choose_two_prev_add_succ {j : ℕ} (hj1 : 1 ≤ j) :
    (j - 1).choose 2 + (j + 1).choose 2 = 2 * j.choose 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  have h1 := choose_two_succ m
  have h2 := choose_two_succ (m + 1)
  simp only [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 by omega] at h1 h2 ⊢; omega

/-- For `0 < p ≤ 1 / 4`, `truncDeformedExp p k` satisfies Kurtz's strict $4$-log-concavity
inequality at every interior index `1 ≤ j` with `j + 1 ≤ k`. -/
theorem truncDeformedExp_kurtz_ineq {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j + 1 ≤ k) :
    4 * (truncDeformedExp p k).coeff (j - 1) * (truncDeformedExp p k).coeff (j + 1) <
      (truncDeformedExp p k).coeff j ^ 2 := by
  have hj_sub_le : j - 1 ≤ k := by omega
  have hj_le : j ≤ k := by omega
  rw [coeff_truncDeformedExp, coeff_truncDeformedExp, coeff_truncDeformedExp]
  simp only [hj_sub_le, hjk, hj_le, ↓reduceIte]
  have hexp : p ^ (j - 1).choose 2 * p ^ (j + 1).choose 2 = p * (p ^ j.choose 2) ^ 2 := by
    rw [← pow_add, choose_two_prev_add_succ hj1, pow_succ', sq, ← pow_add, two_mul]
  have hf_prev : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    have hnat : j.factorial = j * (j - 1).factorial := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
      rw [show j - 1 + 1 = j by omega]
    exact_mod_cast hnat
  have hf_succ : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf1_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfj_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp_sq_pos : 0 < (p ^ j.choose 2) ^ 2 := sq_pos_of_pos (pow_pos hp0 _)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mul_assoc, div_mul_div_comm, hexp, mul_div_assoc', div_pow,
    div_lt_div_iff₀ (mul_pos hf1_pos hf2_pos) (sq_pos_of_pos hfj_pos)]
  have hfj_sq : (j.factorial : ℝ) ^ 2 =
      (j : ℝ) * ((j - 1).factorial : ℝ) * (j.factorial : ℝ) := by
    calc (j.factorial : ℝ) ^ 2 = (j.factorial : ℝ) * (j.factorial : ℝ) := sq _
      _ = (j : ℝ) * ((j - 1).factorial : ℝ) * (j.factorial : ℝ) := by
          conv_lhs => lhs; rw [hf_prev]
  rw [show 4 * (p * (p ^ j.choose 2) ^ 2) * (j.factorial : ℝ) ^ 2 =
      (4 * p * (j : ℝ)) * ((p ^ j.choose 2) ^ 2 * ((j - 1).factorial : ℝ) * (j.factorial : ℝ)) by
        rw [hfj_sq]; ring,
    show (p ^ j.choose 2) ^ 2 * (((j - 1).factorial : ℝ) * ((j + 1).factorial : ℝ)) =
      ((j : ℝ) + 1) * ((p ^ j.choose 2) ^ 2 * ((j - 1).factorial : ℝ) * (j.factorial : ℝ)) by
        rw [hf_succ]; ring]
  have h4pj : 4 * p * (j : ℝ) < (j : ℝ) + 1 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 4 * p ≤ 1) hj_pos.le]
  exact mul_lt_mul_of_pos_right h4pj (mul_pos (mul_pos hp_sq_pos hf1_pos) hfj_pos)

/-- For `0 < p ≤ 1 / 4`, `truncDeformedExp p k` splits completely over `ℝ`. -/
theorem splits_truncDeformedExp {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    (truncDeformedExp p k).Splits :=
  kurtz_splits (natDegree_truncDeformedExp hp0.ne' k)
    (fun j hj ↦ coeff_truncDeformedExp_pos (j := j) hp0 hj)
    (fun j hj1 hjk ↦ truncDeformedExp_kurtz_ineq (j := j) hp0 hp4 hj1 hjk)

/-- For `0 < p ≤ 1 / 4`, `truncDeformedExp p k` is separable. -/
theorem separable_truncDeformedExp {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    (truncDeformedExp p k).Separable :=
  kurtz_separable (natDegree_truncDeformedExp hp0.ne' k)
    (fun j hj ↦ coeff_truncDeformedExp_pos (j := j) hp0 hj)
    (fun j hj1 hjk ↦ truncDeformedExp_kurtz_ineq (j := j) hp0 hp4 hj1 hjk)

/-- For `0 < p ≤ 1 / 4`, `(truncDeformedExp p k).roots` has no repeated elements. -/
theorem nodup_roots_truncDeformedExp {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    (truncDeformedExp p k).roots.Nodup :=
  kurtz_nodup_roots (natDegree_truncDeformedExp hp0.ne' k)
    (fun j hj ↦ coeff_truncDeformedExp_pos (j := j) hp0 hj)
    (fun j hj1 hjk ↦ truncDeformedExp_kurtz_ineq (j := j) hp0 hp4 hj1 hjk)

/-- For `0 < p ≤ 1 / 4`, `truncDeformedExp p k` has `k` real roots. -/
theorem card_roots_truncDeformedExp {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    (truncDeformedExp p k).roots.card = k :=
  kurtz_card_roots (natDegree_truncDeformedExp hp0.ne' k)
    (fun j hj ↦ coeff_truncDeformedExp_pos (j := j) hp0 hj)
    (fun j hj1 hjk ↦ truncDeformedExp_kurtz_ineq (j := j) hp0 hp4 hj1 hjk)

/-- For `0 < p ≤ 1 / 4`, every root of `truncDeformedExp p k` is strictly negative. -/
theorem root_lt_zero_truncDeformedExp {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    ∀ r ∈ (truncDeformedExp p k).roots, r < 0 :=
  kurtz_root_lt_zero (natDegree_truncDeformedExp hp0.ne' k)
    (fun j hj ↦ coeff_truncDeformedExp_pos (j := j) hp0 hj)
    (fun j hj1 hjk ↦ truncDeformedExp_kurtz_ineq (j := j) hp0 hp4 hj1 hjk)

private lemma sq_sum_eq_sum_sq_add_two_powersetCard_two {α : Type*} (s : Finset α) (c : α → ℝ) :
    (∑ i ∈ s, c i) ^ 2 = (∑ i ∈ s, c i ^ 2) + 2 * ∑ A ∈ s.powersetCard 2, ∏ i ∈ A, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (∅ : Finset α).powersetCard 2 = ∅ := by simp
    simp [hemp]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.powersetCard_succ_insert hx 1,
      Finset.sum_union (Finset.disjoint_left.mpr fun A hA1 hA2 ↦ by
        rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
        exact hx ((Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self x B))),
      Finset.sum_image (fun B₁ hB₁ B₂ hB₂ heq ↦ by
        have hx₁ : x ∉ B₁ := fun h ↦ hx ((Finset.mem_powersetCard.mp hB₁).1 h)
        have hx₂ : x ∉ B₂ := fun h ↦ hx ((Finset.mem_powersetCard.mp hB₂).1 h)
        simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using
          congrArg (fun A : Finset α ↦ A.erase x) heq)]
    have hpair : (∑ B ∈ t.powersetCard 1, ∏ i ∈ insert x B, c i) = c x * ∑ y ∈ t, c y := by
      rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hxy : x ∉ ({y} : Finset α) := by
        rw [Finset.mem_singleton]; exact fun h ↦ hx (h ▸ hy)
      simp [Finset.prod_insert hxy]
    calc (c x + ∑ i ∈ t, c i) ^ 2
        = c x ^ 2 + (∑ i ∈ t, c i) ^ 2 + 2 * (c x * ∑ i ∈ t, c i) := by ring
      _ = (c x ^ 2 + ∑ i ∈ t, c i ^ 2) +
            2 * ((∑ A ∈ t.powersetCard 2, ∏ i ∈ A, c i) +
              ∑ B ∈ t.powersetCard 1, ∏ i ∈ insert x B, c i) := by
          rw [ih, hpair]; ring

/-- Existence of strictly decreasing positive reciprocal roots `c : Fin k → ℝ` of
`truncDeformedExp p k` (`k ≥ 2`, `0 < p ≤ 1 / 4`) satisfying product factorization, Vieta sums,
and `1 - p ≤ c₀`. -/
theorem exists_truncDeformedExp_reciprocals {p : ℝ} {k : ℕ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) :
    ∃ c : Fin k → ℝ,
      StrictAnti c ∧
      (∀ i : Fin k, 0 < c i) ∧
      StrictAnti (fun i : Fin k ↦ -(1 / c i)) ∧
      (∀ x : ℝ, (truncDeformedExp p k).eval x = 0 ↔ ∃ i : Fin k, x = -(1 / c i)) ∧
      truncDeformedExp p k = ∏ i : Fin k, (1 + C (c i) * X) ∧
      (∀ j ≤ k, (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ A, c i) =
        p ^ j.choose 2 / (j.factorial : ℝ)) ∧
      ∑ i : Fin k, c i = 1 ∧
      1 - p ≤ c ⟨0, by omega⟩ := by
  obtain ⟨c, hc_anti, hc_pos, ha_anti, _, heval, hfac_c, _, hsymm⟩ :=
    exists_kurtz_reciprocal_roots (natDegree_truncDeformedExp hp0.ne' k)
      (fun j hj ↦ coeff_truncDeformedExp_pos (j := j) hp0 hj)
      (fun j hj1 hjk ↦ truncDeformedExp_kurtz_ineq (j := j) hp0 hp4 hj1 hjk)
  have hc0 : (truncDeformedExp p k).coeff 0 = 1 := by simp
  have hfac : truncDeformedExp p k = ∏ i : Fin k, (1 + C (c i) * X) := by
    rwa [hc0, map_one, one_mul] at hfac_c
  have hsymm_k : ∀ j ≤ k, (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ A, c i) =
      p ^ j.choose 2 / (j.factorial : ℝ) := fun j hj ↦ by
    rw [hsymm j hj, hc0, div_one, coeff_truncDeformedExp]; simp [hj]
  have hsum1 : ∑ i : Fin k, c i = 1 := by
    have h1 := hsymm_k 1 (by omega)
    rw [Finset.powersetCard_one, Finset.sum_map] at h1; simpa using h1
  have hsum2 : (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ i ∈ A, c i) = p / 2 := by
    have h2 := hsymm_k 2 hk
    have hch : (2 : ℕ).choose 2 = 1 := by decide
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rwa [hch, pow_one, hfac2] at h2
  have hsq_id := sq_sum_eq_sum_sq_add_two_powersetCard_two (Finset.univ : Finset (Fin k)) c
  rw [hsum1, hsum2] at hsq_id
  have hle_c0 : ∑ i : Fin k, c i ^ 2 ≤ c ⟨0, by omega⟩ := by
    calc ∑ i : Fin k, c i ^ 2 = ∑ i : Fin k, c i * c i := by simp_rw [sq]
      _ ≤ ∑ i : Fin k, c ⟨0, by omega⟩ * c i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hc_anti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))
            (hc_pos i).le
      _ = c ⟨0, by omega⟩ * ∑ i : Fin k, c i := (Finset.mul_sum _ _ _).symm
      _ = c ⟨0, by omega⟩ := by rw [hsum1, mul_one]
  exact ⟨c, hc_anti, hc_pos, ha_anti, heval, hfac, hsymm_k, hsum1, by linarith⟩

/-- The strictly decreasing tuple `c : Fin k → ℝ` of positive reciprocal roots (`c_i = -1 / a_i`)
of `truncDeformedExp p k` in the Kurtz regime `k ≥ 2` and `0 < p ≤ 1 / 4`. -/
noncomputable def truncDeformedExpReciprocals (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) : Fin k → ℝ :=
  Classical.choose (exists_truncDeformedExp_reciprocals hk hp0 hp4)

/-- `truncDeformedExpReciprocals` is strictly decreasing. -/
theorem strictAnti_truncDeformedExpReciprocals (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) : StrictAnti (truncDeformedExpReciprocals p k hk hp0 hp4) :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).1

/-- Every entry of `truncDeformedExpReciprocals` is strictly positive. -/
theorem truncDeformedExpReciprocals_pos (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (i : Fin k) : 0 < truncDeformedExpReciprocals p k hk hp0 hp4 i :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).2.1 i

/-- The negative roots `a i = -(1 / c i)` associated to `truncDeformedExpReciprocals` are strictly
decreasing. -/
theorem strictAnti_neg_inv_truncDeformedExpReciprocals (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) :
    StrictAnti (fun i : Fin k ↦ -(1 / truncDeformedExpReciprocals p k hk hp0 hp4 i)) :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).2.2.1

/-- Real zeros of `truncDeformedExp p k` are precisely the negative reciprocals
`-(1 / truncDeformedExpReciprocals p k hk hp0 hp4 i)`. -/
theorem eval_truncDeformedExp_eq_zero_iff (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (x : ℝ) :
    (truncDeformedExp p k).eval x = 0 ↔
      ∃ i : Fin k, x = -(1 / truncDeformedExpReciprocals p k hk hp0 hp4 i) :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).2.2.2.1 x

/-- Product factorization `f_{p, k}(X) = ∏_{i=0}^{k-1} (1 + c_i X)` for `0 < p ≤ 1 / 4` and
`2 ≤ k`. -/
theorem truncDeformedExp_eq_prod_reciprocals (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) :
    truncDeformedExp p k =
      ∏ i : Fin k, (1 + C (truncDeformedExpReciprocals p k hk hp0 hp4 i) * X) :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).2.2.2.2.1

/-- Elementary symmetric sums of `truncDeformedExpReciprocals` equal the Taylor coefficients
`p ^ j.choose 2 / j!` for all `j ≤ k`. -/
theorem sum_powersetCard_truncDeformedExpReciprocals (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) {j : ℕ} (hj : j ≤ k) :
    (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        ∏ i ∈ A, truncDeformedExpReciprocals p k hk hp0 hp4 i) =
      p ^ j.choose 2 / (j.factorial : ℝ) :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).2.2.2.2.2.1 j hj

/-- The reciprocal roots of `truncDeformedExp p k` sum to `1`. -/
theorem sum_truncDeformedExpReciprocals (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) : ∑ i : Fin k, truncDeformedExpReciprocals p k hk hp0 hp4 i = 1 :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).2.2.2.2.2.2.1

/-- The largest reciprocal root `c₀` of `truncDeformedExp p k` satisfies `1 - p ≤ c₀`. -/
theorem one_sub_le_truncDeformedExpReciprocals_zero (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) :
    1 - p ≤ truncDeformedExpReciprocals p k hk hp0 hp4 ⟨0, by omega⟩ :=
  (Classical.choose_spec (exists_truncDeformedExp_reciprocals hk hp0 hp4)).2.2.2.2.2.2.2

/-- The largest reciprocal root `c₀` of `truncDeformedExp p k` satisfies `3 / 4 ≤ c₀`. -/
theorem three_quarters_le_truncDeformedExpReciprocals_zero (p : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    3 / 4 ≤ truncDeformedExpReciprocals p k hk hp0 hp4 ⟨0, by omega⟩ := by
  linarith [one_sub_le_truncDeformedExpReciprocals_zero p k hk hp0 hp4]

/-- For `p > 1 / 2`, the quadratic truncation `truncDeformedExp p 2 = 1 + X + (p / 2) X^2` is
strictly positive everywhere on `ℝ`. -/
theorem truncDeformedExp_two_eval_pos_of_half_lt {p : ℝ} (hp : 1 / 2 < p) (x : ℝ) :
    0 < (truncDeformedExp p 2).eval x := by
  rw [eval_truncDeformedExp]
  have hc02 : Nat.choose 0 2 = 0 := by decide
  have hc12 : Nat.choose 1 2 = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc02, hc12,
    Nat.choose_self, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one]
  have hsq : 2 * p * (1 + 1 * x + p / 2 * x ^ 2) = (p * x + 1) ^ 2 + (2 * p - 1) := by ring
  nlinarith [sq_nonneg (p * x + 1)]

/-- Differentiating `truncDeformedExp p k` (`k ≥ 2`) `(k - 2)` times yields the quadratic
$p^{\binom{k-2}{2}} + p^{\binom{k-1}{2}} X + \frac{p^{\binom{k}{2}}}{2} X^2$. -/
theorem iterate_derivative_sub_two_truncDeformedExp (p : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.derivative^[k - 2] (truncDeformedExp p k) =
      C (p ^ (k - 2).choose 2) + C (p ^ (k - 1).choose 2) * X +
        C (p ^ k.choose 2 / 2) * X ^ 2 := by
  ext i
  rw [coeff_iterate_derivative, coeff_truncDeformedExp, nsmul_eq_mul,
    coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X_pow]
  rcases i with _ | _ | _ | m
  · have hle : k - 2 ≤ k := by omega
    simp only [zero_add, hle, ↓reduceIte, Nat.descFactorial_self]
    have hf_ne : ((k - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    norm_num [mul_div_cancel₀ _ hf_ne]
  · have hle : 1 + (k - 2) ≤ k := by omega
    have hdesc : (k - 1).descFactorial (k - 2) = (k - 1).factorial := by
      have h := Nat.factorial_mul_descFactorial (n := k - 1) (k := k - 2) (by omega)
      rwa [show k - 1 - (k - 2) = 1 by omega, Nat.factorial_one, one_mul] at h
    simp only [hle, ↓reduceIte]
    rw [show 1 + (k - 2) = k - 1 by omega, hdesc]
    have hf_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    norm_num [mul_div_cancel₀ _ hf_ne]
  · have hle : 2 + (k - 2) ≤ k := by omega
    have hdesc : 2 * k.descFactorial (k - 2) = k.factorial := by
      have h := Nat.factorial_mul_descFactorial (n := k) (k := k - 2) (by omega)
      rwa [show k - (k - 2) = 2 by omega, Nat.factorial_two] at h
    simp only [hle, ↓reduceIte]
    rw [show 2 + (k - 2) = k by omega]
    have hcast : (k.descFactorial (k - 2) : ℝ) * (p ^ k.choose 2 / (k.factorial : ℝ)) =
        p ^ k.choose 2 / 2 := by
      have hf_eq : (k.factorial : ℝ) = 2 * (k.descFactorial (k - 2) : ℝ) := by
        exact_mod_cast hdesc.symm
      have hd_ne : (k.descFactorial (k - 2) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((Nat.descFactorial_pos.mpr (by omega)).ne')
      rw [hf_eq]; field_simp
    rw [hcast]; norm_num
  · have hnot : ¬ (m + 3 + (k - 2) ≤ k) := by omega
    have hm2 : m + 3 ≠ 2 := by omega
    change ((m + 3 + (k - 2)).descFactorial (k - 2) : ℝ) *
        (if m + 3 + (k - 2) ≤ k then
          p ^ (m + 3 + (k - 2)).choose 2 / ((m + 3 + (k - 2)).factorial : ℝ) else 0) =
      (if m + 3 = 0 then p ^ (k - 2).choose 2 else 0) +
        p ^ (k - 1).choose 2 * (if 1 = m + 3 then 1 else 0) +
        p ^ k.choose 2 / 2 * (if m + 3 = 2 then 1 else 0)
    simp [hnot, hm2]

private lemma card_roots_le_iterate_derivative (P : ℝ[X]) (m : ℕ) :
    P.roots.card ≤ (Polynomial.derivative^[m] P).roots.card + m := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 := card_roots_le_derivative P
    have h2 := ih P.derivative
    omega

/-- For `k ≥ 2` and `p > 1 / 2`, `truncDeformedExp p k` does not split over `ℝ`. -/
theorem not_splits_truncDeformedExp_of_half_lt {p : ℝ} {k : ℕ} (hk : 2 ≤ k) (hp : 1 / 2 < p) :
    ¬ (truncDeformedExp p k).Splits := fun hsp ↦ by
  have hp0 : 0 < p := by linarith
  set q : ℝ[X] := Polynomial.derivative^[k - 2] (truncDeformedExp p k)
  have hq_eval_pos : ∀ x : ℝ, 0 < q.eval x := fun x ↦ by
    have hq_eq := iterate_derivative_sub_two_truncDeformedExp p hk
    have hc1 : (k - 1).choose 2 = (k - 2).choose 2 + (k - 2) := by
      have h := choose_two_succ (k - 2); rwa [show k - 2 + 1 = k - 1 by omega] at h
    have hc2 : k.choose 2 = (k - 2).choose 2 + 2 * (k - 2) + 1 := by
      have h := choose_two_succ (k - 1)
      rw [show k - 1 + 1 = k by omega, hc1] at h; omega
    have hc02 : Nat.choose 0 2 = 0 := by decide
    have hc12 : Nat.choose 1 2 = 0 := by decide
    have hev : q.eval x =
        p ^ (k - 2).choose 2 * (truncDeformedExp p 2).eval (p ^ (k - 2) * x) := by
      dsimp [q]
      rw [hq_eq, eval_truncDeformedExp]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc02, hc12,
        Nat.choose_self, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, hc1, hc2, pow_add]
      ring
    rw [hev]
    exact mul_pos (pow_pos hp0 _) (truncDeformedExp_two_eval_pos_of_half_lt hp _)
  have hq_ne : q ≠ 0 := fun h0 ↦ by have := hq_eval_pos 0; rw [h0, eval_zero] at this; linarith
  have hq_roots : q.roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ by
    have hroot : q.eval r = 0 := (mem_roots hq_ne).mp hr; linarith [hq_eval_pos r]
  have hcard_f : (truncDeformedExp p k).roots.card = k := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_truncDeformedExp hp0.ne' k]
  have hle := card_roots_le_iterate_derivative (truncDeformedExp p k) (k - 2)
  change (truncDeformedExp p k).roots.card ≤ q.roots.card + (k - 2) at hle
  rw [hcard_f, hq_roots, Multiset.card_zero, zero_add] at hle
  omega

private lemma map_prod_X_sub_C_re (m : Multiset ℂ) (hm : ∀ z ∈ m, z.im = 0) :
    ((m.map Complex.re).map fun r : ℝ ↦ X - C r).prod.map (algebraMap ℝ ℂ) =
      (m.map fun z : ℂ ↦ X - C z).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z t ih =>
    have hz : (algebraMap ℝ ℂ) z.re = z :=
      Complex.ext rfl (by simp [hm z (Multiset.mem_cons_self z t)])
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, map_C, hz,
      ih (fun w hw ↦ hm w (Multiset.mem_cons_of_mem hw)), Multiset.map_cons, Multiset.prod_cons]

/-- For `k ≥ 2` and `p > 1 / 2`, `truncDeformedExp p k` possesses at least one complex root with
nonzero imaginary part. -/
theorem exists_complex_root_im_ne_zero_truncDeformedExp_of_half_lt {p : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hp : 1 / 2 < p) :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z (truncDeformedExp p k) = 0 := by
  by_contra hno
  push Not at hno
  set P : ℝ[X] := truncDeformedExp p k
  have hP_ne : P ≠ 0 := truncDeformedExp_ne_zero p k
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hQ_ne : Q ≠ 0 := Polynomial.map_ne_zero hP_ne
  have hQ_sp : Q.Splits := IsAlgClosed.splits Q
  have hm_im : ∀ z ∈ Q.roots, z.im = 0 := fun z hz ↦ by
    by_contra hzim
    refine hno z hzim ?_
    rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hQ_ne).mp hz
  let s : Multiset ℝ := Q.roots.map Complex.re
  set R : ℝ[X] := C P.leadingCoeff * (s.map fun r : ℝ ↦ X - C r).prod
  have hR_sp : R.Splits := by
    refine (Splits.C P.leadingCoeff).mul ?_
    induction s using Multiset.induction_on with
    | empty => simp [Splits.one]
    | cons a t ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact (Splits.X_sub_C a).mul ih
  have hmap_eq : R.map (algebraMap ℝ ℂ) = Q := by
    dsimp [R, s]
    rw [Polynomial.map_mul, map_C, map_prod_X_sub_C_re Q.roots hm_im,
      ← leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℝ ℂ)) P]
    exact hQ_sp.eq_prod_roots.symm
  have hRP : R = truncDeformedExp p k :=
    Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ)) hmap_eq
  rw [hRP] at hR_sp
  exact not_splits_truncDeformedExp_of_half_lt hk hp hR_sp

end Pantograph
