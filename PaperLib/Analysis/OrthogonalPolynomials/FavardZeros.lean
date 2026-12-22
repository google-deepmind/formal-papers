module

public import PaperLib.Analysis.OrthogonalPolynomials.Favard
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.FieldTheory.Separable

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real Simple Roots and Zero Enumeration for Favard Orthogonal Polynomials

This module establishes the classical root theory for monic real three-term orthogonal
polynomials `PaperLib.Polynomial.monicThreeTerm α β n` with strictly positive off-diagonal
recurrence
coefficients `β (k + 1) > 0` for all `k : ℕ`:

1. **Strict positivity of the Favard functional on nonzero squares**: using the monic three-term
   basis expansion and strict positivity of `Polynomial.favardNormSq`, every nonzero polynomial
   `p : ℝ[X]` satisfies `0 < Polynomial.favardFunctional α β (p ^ 2)`.
2. **Real simple splitting and complex root exclusion**: combining `Polynomial.favard_theorem`
   with an odd-multiplicity polynomial perturbation `Q = ∏ r ∈ S, (X - C r)`, we prove that
   `monicThreeTerm α β n` has `n` distinct simple real roots, splits completely over `ℝ`, is
   separable, and has no non-real roots in `ℂ`.
3. **Ordered zero enumeration and scaled transfer**: we define the canonical ascending zero
   enumeration `Polynomial.favardZero α β n : Fin n → ℝ`, establish strict monotonicity and root
   completeness, and transfer splitting, simplicity, separability, root count, and real-root
   localization to arbitrary nonzero scalar multiples `C c * monicThreeTerm α β n`.
4. **Non-vacuity and sharpness witnesses**: concrete degree-two evaluations at `α ≡ 0`, `β ≡ 1`
   (roots `-1, 1`) and `α ≡ 0`, `β ≡ -1` (`X ^ 2 + 1`, no real roots and non-splitting over `ℝ`).

## Main declarations

* `Polynomial.favardFunctional_sq_pos`,
  `Polynomial.favardFunctional_monicThreeTerm_mul_eq_zero_of_degree_lt`: strict square positivity
  and lower-degree orthogonality of `Polynomial.favardFunctional`.
* `Polynomial.favard_odd_roots_card_ge`, `Polynomial.card_roots_monicThreeTerm`,
  `Polynomial.card_roots_toFinset_monicThreeTerm`, `Polynomial.splits_monicThreeTerm`,
  `Polynomial.nodup_roots_monicThreeTerm`, `Polynomial.separable_monicThreeTerm`: complete real
  splitting and root simplicity of `monicThreeTerm α β n`.
* `Polynomial.im_eq_zero_of_eval_map_monicThreeTerm_eq_zero`,
  `Polynomial.card_roots_map_complex_monicThreeTerm`,
  `Polynomial.nodup_roots_map_complex_monicThreeTerm`: complex root exclusion and complex root
  multiplicity/simplicity over `ℂ`.
* `Polynomial.favardZero`, `Polynomial.favardZero_def`, `Polynomial.favardZero_apply`,
  `Polynomial.strictMono_favardZero`, `Polynomial.favardZero_mem_roots`,
  `Polynomial.eval_favardZero`, `Polynomial.mem_roots_monicThreeTerm_iff_exists_favardZero`:
  canonical ascending real zero enumeration.
* `Polynomial.splits_of_eq_C_mul_monicThreeTerm`,
  `Polynomial.nodup_roots_of_eq_C_mul_monicThreeTerm`,
  `Polynomial.separable_of_eq_C_mul_monicThreeTerm`,
  `Polynomial.card_roots_of_eq_C_mul_monicThreeTerm`,
  `Polynomial.im_eq_zero_of_eval_map_eq_C_mul_monicThreeTerm`: transfer of real simple roots and
  complex root exclusion to nonzero scalar multiples `C c * monicThreeTerm α β n`.
* `Polynomial.monicThreeTerm_const_zero_one_two_witness`,
  `Polynomial.roots_monicThreeTerm_zero_neg_one_two`,
  `Polynomial.not_splits_monicThreeTerm_zero_neg_one_two`: non-vacuity and sharpness witnesses.

## References

* Luc Vinet, Alexei Zhedanov, *Morse momentum wavefunctions and rational functions*,
  arXiv:2606.24401 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory

namespace Polynomial

/-! ### Square positivity and lower-degree orthogonality -/

/-- Strict positivity of `favardFunctional α β (p ^ 2)` for nonzero `p : ℝ[X]` whenever
`β (k + 1) > 0` for all `k`. -/
theorem favardFunctional_sq_pos {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) {p : ℝ[X]}
    (hp : p ≠ 0) : 0 < favardFunctional α β (p ^ 2) := by
  obtain ⟨c, hc⟩ := exists_eq_sum_monicThreeTerm α β p
  have hsq : p ^ 2 = ∑ i ∈ Finset.range (p.natDegree + 1),
      ∑ j ∈ Finset.range (p.natDegree + 1),
        (c i * c j) • (monicThreeTerm α β i * monicThreeTerm α β j) := by
    conv_lhs => rw [sq, hc]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_C_mul, C.map_mul]
    ring
  have hsum : favardFunctional α β (p ^ 2) =
      ∑ i ∈ Finset.range (p.natDegree + 1), c i ^ 2 * favardNormSq β i := by
    rw [hsq, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul, favardFunctional_monicThreeTerm_mul, ite_eq_left rfl, sq]
    · intro j _ hji
      rw [map_smul, smul_eq_mul, favardFunctional_monicThreeTerm_mul,
        ite_eq_right hji.symm, mul_zero]
    · intro hi_not
      exact absurd hi hi_not
  have hne : ∃ i₀ ∈ Finset.range (p.natDegree + 1), c i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp
    rw [hc, Finset.sum_eq_zero]
    intro k hk
    rw [hall k hk, C_0, zero_mul]
  obtain ⟨i₀, hi₀, hci₀⟩ := hne
  have hnonneg : ∀ i ∈ Finset.range (p.natDegree + 1), 0 ≤ c i ^ 2 * favardNormSq β i :=
    fun i _ ↦ mul_nonneg (sq_nonneg (c i)) (favardNormSq_pos hβ i).le
  have hpos : 0 < c i₀ ^ 2 * favardNormSq β i₀ :=
    mul_pos (sq_pos_of_ne_zero hci₀) (favardNormSq_pos hβ i₀)
  rw [hsum]
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg hi₀)

/-- Over any nontrivial commutative ring, `favardFunctional α β (monicThreeTerm α β n * q) = 0`
whenever `q.degree < n`. -/
theorem favardFunctional_monicThreeTerm_mul_eq_zero_of_degree_lt {R : Type*} [CommRing R]
    [Nontrivial R] (α β : ℕ → R) {n : ℕ} {q : R[X]} (hq : q.degree < n) :
    favardFunctional α β (monicThreeTerm α β n * q) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hqnd : q.natDegree < n := by
      rwa [degree_eq_natDegree hq0, Nat.cast_lt] at hq
    obtain ⟨c, hc⟩ := exists_eq_sum_monicThreeTerm α β q
    rw [hc, Finset.mul_sum, map_sum, Finset.sum_eq_zero]
    intro k hk
    have hk_ne : n ≠ k := by
      rw [Finset.mem_range] at hk
      omega
    rw [← mul_assoc, mul_comm (monicThreeTerm α β n) (C (c k)), mul_assoc, ← smul_eq_C_mul,
      map_smul, favardFunctional_monicThreeTerm_mul, ite_eq_right hk_ne, smul_zero]

/-! ### Real simple roots and complex root exclusion -/

private lemma integrable_eval_of_integrable_pow {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) μ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [eval_add, Pi.add_def] using ihp.add ihq
  | monomial n c =>
    have hpow : (fun x : ℝ ↦ (monomial n c).eval x) = fun x : ℝ ↦ c * x ^ n := by
      ext x
      simp [eval_monomial]
    rw [hpow]
    exact (hmom n).const_mul c

private lemma integral_eval_eq_favardFunctional_of_ortho {α β : ℕ → ℝ} {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hortho : ∀ m n : ℕ,
      ∫ x : ℝ, (monicThreeTerm α β m).eval x * (monicThreeTerm α β n).eval x ∂μ =
        if m = n then favardNormSq β n else 0)
    (p : ℝ[X]) :
    ∫ x : ℝ, p.eval x ∂μ = favardFunctional α β p := by
  obtain ⟨c, hc⟩ := exists_eq_sum_monicThreeTerm α β p
  have hfun : (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        c k * ((monicThreeTerm α β 0).eval x * (monicThreeTerm α β k).eval x) := by
    ext x
    conv_lhs => rw [hc]
    simp only [eval_finsetSum, eval_mul, eval_C, monicThreeTerm_zero, eval_one, one_mul]
  rw [hfun, integral_finsetSum]
  · calc ∑ k ∈ Finset.range (p.natDegree + 1),
          ∫ x : ℝ, c k * ((monicThreeTerm α β 0).eval x * (monicThreeTerm α β k).eval x) ∂μ
        = ∑ k ∈ Finset.range (p.natDegree + 1),
            c k * ∫ x : ℝ, (monicThreeTerm α β 0).eval x * (monicThreeTerm α β k).eval x ∂μ := by
          refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ = ∑ k ∈ Finset.range (p.natDegree + 1),
            c k * (if 0 = k then favardNormSq β k else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hortho 0 k]
      _ = ∑ k ∈ Finset.range (p.natDegree + 1),
            c k * (if k = 0 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right (Ne.symm hk0), ite_eq_right hk0]
      _ = favardFunctional α β p := by
          conv_rhs => rw [hc, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_eq_C_mul, map_smul, smul_eq_mul, favardFunctional_monicThreeTerm]
  · intro k _
    have hint := integrable_eval_of_integrable_pow hmom
      (C (c k) * (monicThreeTerm α β 0 * monicThreeTerm α β k))
    simpa [eval_mul, eval_C, mul_assoc] using hint

private lemma eval_constant_sign_on_univ {q : ℝ[X]} (hq : ∀ x : ℝ, q.eval x ≠ 0) :
    (∀ x : ℝ, 0 < q.eval x) ∨ (∀ x : ℝ, q.eval x < 0) := by
  have h0 : q.eval 0 ≠ 0 := hq 0
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · right
    intro x
    by_contra hge
    push Not at hge
    have hlt : 0 < q.eval x := lt_of_le_of_ne hge (hq x).symm
    rcases le_total x 0 with hx0 | hx0
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc' hx0 q.continuous.continuousOn
        ⟨hneg.le, hlt.le⟩
      exact hq c hce
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc hx0 q.continuous.continuousOn
        ⟨hneg.le, hlt.le⟩
      exact hq c hce
  · left
    intro x
    by_contra hle
    push Not at hle
    have hlt : q.eval x < 0 := lt_of_le_of_ne hle (hq x)
    rcases le_total x 0 with hx0 | hx0
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc hx0 q.continuous.continuousOn
        ⟨hlt.le, hpos.le⟩
      exact hq c hce
    · obtain ⟨c, _, hce⟩ := intermediate_value_Icc' hx0 q.continuous.continuousOn
        ⟨hlt.le, hpos.le⟩
      exact hq c hce

/-- The number of distinct real roots of odd multiplicity of `monicThreeTerm α β n` is at least
`n` whenever `β (k + 1) > 0` for all `k`. -/
theorem favard_odd_roots_card_ge {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    n ≤ ((monicThreeTerm α β n).roots.toFinset.filter
      fun r ↦ Odd ((monicThreeTerm α β n).rootMultiplicity r)).card := by
  classical
  set P := monicThreeTerm α β n
  have hPne : P ≠ 0 := (monic_monicThreeTerm α β n).ne_zero
  set S : Finset ℝ := P.roots.toFinset.filter fun r ↦ Odd (P.rootMultiplicity r)
  by_contra hlt
  push Not at hlt
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQmon : Q.Monic := monic_prod_X_sub_C id S
  have hQdeg : Q.degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree hQmon.ne_zero,
      natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
    simpa using WithBot.coe_lt_coe.mpr hlt
  have horth_fun : favardFunctional α β (P * Q) = 0 :=
    favardFunctional_monicThreeTerm_mul_eq_zero_of_degree_lt α β hQdeg
  obtain ⟨μ, _, hmom, hortho⟩ := favard_theorem hβ
  have horth : ∫ x : ℝ, (P * Q).eval x ∂μ = 0 := by
    rw [integral_eval_eq_favardFunctional_of_ortho hmom hortho, horth_fun]
  have hPQne : P * Q ≠ 0 := mul_ne_zero hPne hQmon.ne_zero
  have hsq_pos : 0 < ∫ x : ℝ, ((P * Q).eval x) ^ 2 ∂μ := by
    have hfun : (fun x : ℝ ↦ ((P * Q).eval x) ^ 2) = fun x : ℝ ↦ ((P * Q) ^ 2).eval x := by
      ext x
      simp [eval_pow]
    rw [hfun, integral_eval_eq_favardFunctional_of_ortho hmom hortho]
    exact favardFunctional_sq_pos hβ hPQne
  obtain ⟨q, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hPfac : P = (∏ r ∈ P.roots.toFinset, (X - C r) ^ P.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hPne (by rw [hPfac, hq0, mul_zero])
  have hqno : ∀ x : ℝ, q.eval x ≠ 0 := by
    intro x hqx
    have hmem : x ∈ q.roots := (mem_roots hqne).mpr hqx
    rw [hqroots] at hmem
    exact Multiset.notMem_zero x hmem
  have hSsub : S ⊆ P.roots.toFinset := Finset.filter_subset _ _
  have hPQeval : ∀ x : ℝ, (P * Q).eval x =
      (∏ r ∈ P.roots.toFinset,
        (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) * q.eval x := by
    intro x
    have hPev : P.eval x =
        (∏ r ∈ P.roots.toFinset, (x - r) ^ P.rootMultiplicity r) * q.eval x := by
      conv_lhs => rw [hPfac]
      simp only [eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hQev : Q.eval x = ∏ r ∈ P.roots.toFinset, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSsub fun r _ hrS ↦ by simp [hrS]]
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      refine Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [eval_mul, hPev, hQev, mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add]
  have heven_exp : ∀ r ∈ P.roots.toFinset,
      Even (P.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    intro r hr
    by_cases hodd : Odd (P.rootMultiplicity r)
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr, hodd⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrS h]
      exact hodd.add_odd odd_one
    · have hrS : r ∉ S := fun h ↦ hodd (Finset.mem_filter.mp h).2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS, add_zero]
      exact Nat.not_odd_iff_even.mp hodd
  have hprod_nonneg : ∀ x : ℝ,
      0 ≤ ∏ r ∈ P.roots.toFinset,
        (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven_exp r hr).pow_nonneg (x - r)
  have hae : (fun x : ℝ ↦ (P * Q).eval x) =ᵐ[μ] 0 := by
    have hint : Integrable (fun x : ℝ ↦ (P * Q).eval x) μ :=
      integrable_eval_of_integrable_pow hmom (P * Q)
    rcases eval_constant_sign_on_univ hqno with hqpos | hqneg
    · have hnonneg : (0 : ℝ → ℝ) ≤ fun x : ℝ ↦ (P * Q).eval x := fun x ↦ by
        dsimp only
        rw [hPQeval x]
        exact mul_nonneg (hprod_nonneg x) (hqpos x).le
      exact (integral_eq_zero_iff_of_nonneg hnonneg hint).mp horth
    · have hnonneg : (0 : ℝ → ℝ) ≤ fun x : ℝ ↦ -((P * Q).eval x) := fun x ↦ by
        dsimp only
        rw [hPQeval x]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hprod_nonneg x) (hqneg x).le)
      have hneg_int : ∫ x : ℝ, -((P * Q).eval x) ∂μ = 0 := by
        rw [integral_neg, horth, neg_zero]
      have hae_neg := (integral_eq_zero_iff_of_nonneg hnonneg hint.neg).mp hneg_int
      filter_upwards [hae_neg] with x hx
      simpa using neg_eq_zero.mp hx
  have hsq_ae : (fun x : ℝ ↦ ((P * Q).eval x) ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, zero_pow two_ne_zero]
  have hsq_zero : ∫ x : ℝ, ((P * Q).eval x) ^ 2 ∂μ = 0 := by
    rw [integral_congr_ae hsq_ae]
    simp
  linarith

/-- For `β (k + 1) > 0`, `monicThreeTerm α β n` has exactly `n` real roots counted with
multiplicity. -/
theorem card_roots_monicThreeTerm {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (monicThreeTerm α β n).roots.card = n := by
  classical
  have hodd := favard_odd_roots_card_ge (α := α) hβ n
  have h1 := Finset.card_filter_le (monicThreeTerm α β n).roots.toFinset
    fun r ↦ Odd ((monicThreeTerm α β n).rootMultiplicity r)
  have h2 : (monicThreeTerm α β n).roots.toFinset.card ≤ (monicThreeTerm α β n).roots.card :=
    Multiset.toFinset_card_le _
  have h3 : (monicThreeTerm α β n).roots.card ≤ n := by
    simpa [natDegree_monicThreeTerm] using card_roots' (monicThreeTerm α β n)
  omega

/-- For `β (k + 1) > 0`, `monicThreeTerm α β n` has `n` distinct real roots. -/
theorem card_roots_toFinset_monicThreeTerm {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (monicThreeTerm α β n).roots.toFinset.card = n := by
  classical
  have hodd := favard_odd_roots_card_ge (α := α) hβ n
  have h1 := Finset.card_filter_le (monicThreeTerm α β n).roots.toFinset
    fun r ↦ Odd ((monicThreeTerm α β n).rootMultiplicity r)
  have h2 : (monicThreeTerm α β n).roots.toFinset.card ≤ (monicThreeTerm α β n).roots.card :=
    Multiset.toFinset_card_le _
  rw [card_roots_monicThreeTerm hβ n] at h2
  omega

/-- For `β (k + 1) > 0`, `monicThreeTerm α β n` splits completely over `ℝ`. -/
theorem splits_monicThreeTerm {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (monicThreeTerm α β n).Splits := by
  rw [splits_iff_card_roots, card_roots_monicThreeTerm hβ n, natDegree_monicThreeTerm]

/-- For `β (k + 1) > 0`, all real roots of `monicThreeTerm α β n` are simple (no duplicates). -/
theorem nodup_roots_monicThreeTerm {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (monicThreeTerm α β n).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup,
    card_roots_toFinset_monicThreeTerm hβ n, card_roots_monicThreeTerm hβ n]

/-- For `β (k + 1) > 0`, `monicThreeTerm α β n` is separable over `ℝ`. -/
theorem separable_monicThreeTerm {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    (monicThreeTerm α β n).Separable :=
  (nodup_roots_iff_of_splits (monic_monicThreeTerm α β n).ne_zero
    (splits_monicThreeTerm hβ n)).mp (nodup_roots_monicThreeTerm hβ n)

/-- Every complex root of `monicThreeTerm α β n` is purely real (`z.im = 0`) whenever
`β (k + 1) > 0` for all `k`. -/
theorem im_eq_zero_of_eval_map_monicThreeTerm_eq_zero {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) {z : ℂ}
    (hz : ((monicThreeTerm α β n).map (algebraMap ℝ ℂ)).eval z = 0) :
    z.im = 0 := by
  have hne : (monicThreeTerm α β n).map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (monic_monicThreeTerm α β n).ne_zero
  have hmem : z ∈ ((monicThreeTerm α β n).map (algebraMap ℝ ℂ)).roots :=
    (mem_roots hne).mpr hz
  rw [(splits_monicThreeTerm hβ n).roots_map (algebraMap ℝ ℂ), Multiset.mem_map] at hmem
  rcases hmem with ⟨r, _, rfl⟩
  rw [Complex.coe_algebraMap, Complex.ofReal_im]

/-- Over `ℂ`, `monicThreeTerm α β n` has `n` roots counted with multiplicity when
`β (k + 1) > 0` for all `k`. -/
theorem card_roots_map_complex_monicThreeTerm {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    ((monicThreeTerm α β n).map (algebraMap ℝ ℂ)).roots.card = n := by
  rw [(splits_monicThreeTerm hβ n).roots_map (algebraMap ℝ ℂ), Multiset.card_map,
    card_roots_monicThreeTerm hβ n]

/-- Over `ℂ`, all roots of `monicThreeTerm α β n` are simple (`Nodup`) when `β (k + 1) > 0`
for all `k`. -/
theorem nodup_roots_map_complex_monicThreeTerm {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1))
    (n : ℕ) :
    ((monicThreeTerm α β n).map (algebraMap ℝ ℂ)).roots.Nodup := by
  rw [(splits_monicThreeTerm hβ n).roots_map (algebraMap ℝ ℂ), Complex.coe_algebraMap]
  exact (nodup_roots_monicThreeTerm hβ n).map Complex.ofReal_injective

/-! ### Ascending zero enumeration and scalar-multiple transfer -/

/-- The `k`-th smallest real zero of `monicThreeTerm α β n` for `k : Fin n` (defaulting to `0`
when the distinct real root set does not have cardinality `n`). -/
def favardZero (α β : ℕ → ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  if h : (monicThreeTerm α β n).roots.toFinset.card = n then
    (monicThreeTerm α β n).roots.toFinset.orderEmbOfFin h k
  else 0

/-- Definitional characterization of `Polynomial.favardZero` as a function on `Fin n`. -/
theorem favardZero_def (α β : ℕ → ℝ) (n : ℕ) :
    favardZero α β n = fun k : Fin n ↦
      if h : (monicThreeTerm α β n).roots.toFinset.card = n then
        (monicThreeTerm α β n).roots.toFinset.orderEmbOfFin h k
      else 0 := by
  rfl

/-- Pointwise evaluation characterization of `Polynomial.favardZero`. -/
theorem favardZero_apply (α β : ℕ → ℝ) (n : ℕ) (k : Fin n) :
    favardZero α β n k =
      if h : (monicThreeTerm α β n).roots.toFinset.card = n then
        (monicThreeTerm α β n).roots.toFinset.orderEmbOfFin h k
      else 0 := by
  rfl

private lemma favardZero_eq_orderEmbOfFin {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ)
    (k : Fin n) :
    favardZero α β n k =
      (monicThreeTerm α β n).roots.toFinset.orderEmbOfFin
        (card_roots_toFinset_monicThreeTerm hβ n) k := by
  simp only [favardZero_apply, card_roots_toFinset_monicThreeTerm hβ n, ↓reduceDIte]

/-- For `β (k + 1) > 0`, the zeros `favardZero α β n` are strictly increasing in `k : Fin n`. -/
theorem strictMono_favardZero {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) :
    StrictMono (favardZero α β n) := by
  intro i j hij
  rw [favardZero_eq_orderEmbOfFin hβ n i, favardZero_eq_orderEmbOfFin hβ n j]
  exact ((monicThreeTerm α β n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_monicThreeTerm hβ n)).strictMono hij

/-- For `β (k + 1) > 0`, every ordered zero `favardZero α β n k` lies in
`(monicThreeTerm α β n).roots`. -/
theorem favardZero_mem_roots {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) (k : Fin n) :
    favardZero α β n k ∈ (monicThreeTerm α β n).roots := by
  rw [favardZero_eq_orderEmbOfFin hβ n k]
  exact Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ k)

/-- For `β (k + 1) > 0`, `monicThreeTerm α β n` vanishes at `favardZero α β n k`. -/
@[simp]
theorem eval_favardZero {α β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) (k : Fin n) :
    (monicThreeTerm α β n).eval (favardZero α β n k) = 0 :=
  ((mem_roots (monic_monicThreeTerm α β n).ne_zero).mp
    (favardZero_mem_roots hβ n k)).eq_zero

/-- For `β (k + 1) > 0`, membership in `(monicThreeTerm α β n).roots` is equivalent to being
`favardZero α β n k` for some `k : Fin n`. -/
theorem mem_roots_monicThreeTerm_iff_exists_favardZero {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) {x : ℝ} :
    x ∈ (monicThreeTerm α β n).roots ↔ ∃ k : Fin n, favardZero α β n k = x := by
  constructor
  · intro hx
    have hx' : x ∈ ((monicThreeTerm α β n).roots.toFinset : Set ℝ) :=
      Multiset.mem_toFinset.mpr hx
    rw [← Finset.range_orderEmbOfFin _ (card_roots_toFinset_monicThreeTerm hβ n)] at hx'
    rcases hx' with ⟨k, rfl⟩
    exact ⟨k, favardZero_eq_orderEmbOfFin hβ n k⟩
  · rintro ⟨k, rfl⟩
    exact favardZero_mem_roots hβ n k

/-- Any nonzero scalar multiple `P = C c * monicThreeTerm α β n` splits over `ℝ` when
`β (k + 1) > 0` for all `k`. -/
theorem splits_of_eq_C_mul_monicThreeTerm {P : ℝ[X]} {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hP : P = C c * monicThreeTerm α β n) : P.Splits := by
  rw [splits_iff_card_roots, hP, roots_C_mul _ hc, card_roots_monicThreeTerm hβ n,
    natDegree_C_mul hc, natDegree_monicThreeTerm]

/-- Any nonzero scalar multiple `P = C c * monicThreeTerm α β n` has simple real roots (`Nodup`)
when `β (k + 1) > 0` for all `k`. -/
theorem nodup_roots_of_eq_C_mul_monicThreeTerm {P : ℝ[X]} {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hP : P = C c * monicThreeTerm α β n) : P.roots.Nodup := by
  rw [hP, roots_C_mul _ hc]
  exact nodup_roots_monicThreeTerm hβ n

/-- Any nonzero scalar multiple `P = C c * monicThreeTerm α β n` is separable over `ℝ` when
`β (k + 1) > 0` for all `k`. -/
theorem separable_of_eq_C_mul_monicThreeTerm {P : ℝ[X]} {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hP : P = C c * monicThreeTerm α β n) : P.Separable := by
  have hPne : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (C_ne_zero.mpr hc) (monic_monicThreeTerm α β n).ne_zero
  exact (nodup_roots_iff_of_splits hPne
    (splits_of_eq_C_mul_monicThreeTerm hβ hc hP)).mp
    (nodup_roots_of_eq_C_mul_monicThreeTerm hβ hc hP)

/-- Any nonzero scalar multiple `P = C c * monicThreeTerm α β n` has `n` real roots counted with
multiplicity when `β (k + 1) > 0` for all `k`. -/
theorem card_roots_of_eq_C_mul_monicThreeTerm {P : ℝ[X]} {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hP : P = C c * monicThreeTerm α β n) : P.roots.card = n := by
  rw [hP, roots_C_mul _ hc, card_roots_monicThreeTerm hβ n]

/-- Every complex root of a nonzero scalar multiple `P = C c * monicThreeTerm α β n` has zero
imaginary part when `β (k + 1) > 0` for all `k`. -/
theorem im_eq_zero_of_eval_map_eq_C_mul_monicThreeTerm {P : ℝ[X]} {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 < β (k + 1)) {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (hP : P = C c * monicThreeTerm α β n) {z : ℂ}
    (hz : (P.map (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0 := by
  rw [hP, Polynomial.map_mul, map_C, eval_mul, eval_C] at hz
  have hz' : ((monicThreeTerm α β n).map (algebraMap ℝ ℂ)).eval z = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by simp [hc])
  exact im_eq_zero_of_eval_map_monicThreeTerm_eq_zero hβ n hz'

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness: for `α ≡ 0`, `β ≡ 1`, and `n = 2`, `monicThreeTerm α β 2` is
`X ^ 2 - 1`, splits and is separable over `ℝ`, and has ordered zeros `-1 < 1`. -/
theorem monicThreeTerm_const_zero_one_two_witness :
    (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 2).Splits ∧
      (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 2).Separable ∧
      favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨0, by decide⟩ = -1 ∧
      favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨1, by decide⟩ = 1 := by
  have hβ : ∀ k : ℕ, (0 : ℝ) < (fun _ : ℕ ↦ (1 : ℝ)) (k + 1) := fun _ ↦ zero_lt_one
  refine ⟨splits_monicThreeTerm hβ 2, separable_monicThreeTerm hβ 2, ?_⟩
  have hpoly : monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 2 = X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, monicThreeTerm_add_two,
      show (0 + 1 : ℕ) = 1 from rfl, monicThreeTerm_one, monicThreeTerm_zero]
    simp only [map_zero, sub_zero, map_one, one_mul]
    ring
  let f : Fin 2 → ℝ := fun k ↦ if k = 0 then -1 else 1
  have hf_mem : ∀ k : Fin 2,
      f k ∈ (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) 2).roots.toFinset := by
    intro k
    rw [Multiset.mem_toFinset, mem_roots (monic_monicThreeTerm _ _ 2).ne_zero, IsRoot.def, hpoly]
    fin_cases k <;> simp [f]
  have hf_mono : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have huniq := Finset.orderEmbOfFin_unique
    (card_roots_toFinset_monicThreeTerm (α := fun _ ↦ 0) hβ 2) hf_mem hf_mono
  have h0 : favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨0, by decide⟩ = -1 := by
    rw [favardZero_eq_orderEmbOfFin hβ 2]
    simpa [f] using (congrFun huniq ⟨0, by decide⟩).symm
  have h1 : favardZero (fun _ ↦ 0) (fun _ ↦ 1) 2 ⟨1, by decide⟩ = 1 := by
    rw [favardZero_eq_orderEmbOfFin hβ 2]
    simpa [f] using (congrFun huniq ⟨1, by decide⟩).symm
  exact ⟨h0, h1⟩

/-- Sharpness witness: when `β ≡ -1 < 0`, `monicThreeTerm (fun _ ↦ 0) (fun _ ↦ -1) 2 = X ^ 2 + 1`
has no real roots. -/
theorem roots_monicThreeTerm_zero_neg_one_two :
    (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) 2).roots = 0 := by
  have hpoly : monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) 2 = X ^ 2 + 1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, monicThreeTerm_add_two,
      show (0 + 1 : ℕ) = 1 from rfl, monicThreeTerm_one, monicThreeTerm_zero]
    simp only [map_zero, sub_zero, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
    ring
  rw [hpoly, Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hne : (X ^ 2 + 1 : ℝ[X]) ≠ 0 := ne_of_apply_ne (eval 0) (by simp)
  have hx' : (X ^ 2 + 1 : ℝ[X]).eval x = 0 := by
    simpa [IsRoot.def] using (mem_roots hne).mp hx
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx'
  nlinarith [sq_nonneg x]

/-- Sharpness witness: when `β ≡ -1 < 0`, `monicThreeTerm (fun _ ↦ 0) (fun _ ↦ -1) 2` does not
split over `ℝ`. -/
theorem not_splits_monicThreeTerm_zero_neg_one_two :
    ¬ (monicThreeTerm (fun _ ↦ (0 : ℝ)) (fun _ ↦ -1) 2).Splits := by
  intro hsp
  rw [splits_iff_card_roots, roots_monicThreeTerm_zero_neg_one_two,
    natDegree_monicThreeTerm] at hsp
  norm_num at hsp

end Polynomial

end
