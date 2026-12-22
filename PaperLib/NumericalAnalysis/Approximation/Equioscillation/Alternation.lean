module

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev Alternation, Uniqueness, and Monic Chebyshev Minimax

This module proves Chebyshev's alternation theorem characterizing degree-`n` best uniform
polynomial approximants on nondegenerate compact real intervals `Set.Icc a b` (`a < b`) by
`Polynomial.IsEquioscillatingOn`, deduces global uniqueness of best uniform approximants, and
establishes the minimax optimality and uniqueness of the monic Chebyshev polynomial
`2^{-(n-1)} T_n` on `Set.Icc (-1 : ℝ) 1`.

## Main declarations

* `Polynomial.bestUniformError_eq_norm_iff_isEquioscillatingOn`: Chebyshev's alternation theorem
  characterizing best uniform polynomial approximants by `Polynomial.IsEquioscillatingOn`.
* `Polynomial.existsUnique_bestUniformApproximant` and
  `Polynomial.eq_of_norm_sub_eq_bestUniformError`: global uniqueness of the degree-`n` best
  uniform polynomial approximant on `Set.Icc a b` (`a < b`).
* `Polynomial.monicChebyshevT`, `Polynomial.norm_monicChebyshevT_le_of_monic`, and
  `Polynomial.norm_eq_norm_monicChebyshevT_iff`: the monic Chebyshev polynomial `2^{-(n-1)} T_n`
  and its unique minimax optimality among monic degree-`n` real polynomials on `[-1, 1]`.

## References

* Nathan A. Judd, Amedeo Roberto Esposito, *On the Impossibility of Estimating the Average
  Mixing Time*, arXiv:2610.10860 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Chebyshev Alternation and Uniqueness Theorem -/

private lemma abs_sign_mul_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    (σ * (-1) ^ k) ^ 2 = 1 := by
  rw [← sq_abs, abs_sign_mul_negOnePow hσ k, one_pow]

private lemma sign_mul_negOnePow_cases {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k = 1 ∨ σ * (-1) ^ k = -1 := by
  rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

private lemma sign_mul_negOnePow_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k ≠ 0 := by
  rcases sign_mul_negOnePow_cases hσ k with h | h <;> rw [h] <;> norm_num

private lemma opp_of_sign_ne {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) (hne : s ≠ u) :
    s = -u := by
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

private lemma sign_negOnePow_mul_eq_abs {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hpos : 0 < σ * (-1) ^ k * y) :
    σ * (-1) ^ k * y = |y| := by
  rw [← abs_of_pos hpos, abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]

private lemma signed_res_le_norm {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (f : C(Set.Icc a b, ℝ)) (q : ℝ[X]) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    σ * (-1) ^ k * (f ⟨x, hx⟩ - q.eval x) ≤ ‖f - q.toContinuousMapOn (Set.Icc a b)‖ :=
  (le_abs_self _).trans (by
    rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (f - q.toContinuousMapOn (Set.Icc a b)) ⟨x, hx⟩)

private lemma degree_lt_card_fin_of_mem_degreeLE {n m : ℕ} (hnm : n < m) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    p.degree < (Finset.univ : Finset (Fin m)).card := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact (Polynomial.mem_degreeLE.mp hp).trans_lt (by norm_cast)

private lemma exists_subinterval_mem {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ j < N, x ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hxb : x = b
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
    · rw [hxb]
      have hle : ((N - 1 : ℕ) : ℝ) / N ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast Nat.sub_le N 1)
      nlinarith
    · rw [hxb, show N - 1 + 1 = N by omega, div_self hN_pos.ne']; linarith
  · set t : ℝ := (x - a) / (b - a) * N
    have ht_nonneg : 0 ≤ t := by have := sub_nonneg.mpr hx.1; positivity
    let j : ℕ := ⌊t⌋₊
    have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have ht_lt : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht_lt_N : t < N := by
      simpa using mul_lt_mul_of_pos_right
        ((div_lt_one hba).mpr (by linarith [lt_of_le_of_ne hx.2 hxb])) hN_pos
    refine ⟨j, by exact_mod_cast hj_le.trans_lt ht_lt_N, ?_, ?_⟩
    · linarith [(le_div_iff₀ hba).mp ((div_le_iff₀ hN_pos).mpr hj_le)]
    · have h2 : (x - a) / (b - a) ≤ ((j + 1 : ℕ) : ℝ) / N := by
        rw [le_div_iff₀ hN_pos]; push_cast; exact ht_lt.le
      linarith [(div_le_iff₀ hba).mp h2]

private lemma subinterval_subset_Icc {a b : ℝ} (hab : a ≤ b) {N j : ℕ} (hj : j < N) :
    Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) ⊆ Set.Icc a b := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  intro x hx
  refine ⟨?_, ?_⟩
  · have : 0 ≤ (j : ℝ) / N * (b - a) := by positivity
    linarith [hx.1]
  · have hle1 : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast hj
    nlinarith [hx.2]

private lemma exists_alternating_blocks_of_no_adj_opp :
    ∀ (N : ℕ) (τ : ℕ → ℝ),
      (∀ j < N, τ j = 0 ∨ τ j = 1 ∨ τ j = -1) →
      (∃ j < N, τ j ≠ 0) →
      (∀ j, j + 1 < N → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1)) →
      ∃ (m : ℕ) (σ : ℝ) (rep : Fin (m + 1) → ℕ) (sep : Fin m → ℕ),
        (σ = 1 ∨ σ = -1) ∧
        StrictMono rep ∧
        (∀ q : Fin (m + 1), rep q < N ∧ τ (rep q) = σ * (-1) ^ (q : ℕ)) ∧
        (∀ q : Fin m, sep q + 1 < N ∧ τ (sep q + 1) = 0) ∧
        (∀ j < N, τ j ≠ 0 →
          ∃ k : Fin (m + 1),
            τ j = σ * (-1) ^ (k : ℕ) ∧
            (∀ q : Fin m, (q : ℕ) < (k : ℕ) → sep q + 1 < j) ∧
            (∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → j ≤ sep q)) := by
  intro N
  induction N with
  | zero => rintro τ - ⟨j, hj, -⟩ -; exact absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
    intro τ hτ hne hadj
    by_cases hprev : ∃ j < N, τ j ≠ 0
    · obtain ⟨m, σ, rep, sep, hσ, hrep_mono, hrep, hsep, hcov⟩ :=
        ih τ (fun j hj ↦ hτ j (Nat.lt_succ_of_lt hj)) hprev
          (fun j hj ↦ hadj j (Nat.lt_succ_of_lt hj))
      by_cases hkeep : τ N = 0 ∨ τ N = σ * (-1) ^ m
      · refine ⟨m, σ, rep, sep, hσ, hrep_mono,
          fun q ↦ ⟨Nat.lt_succ_of_lt (hrep q).1, (hrep q).2⟩,
          fun q ↦ ⟨Nat.lt_succ_of_lt (hsep q).1, (hsep q).2⟩, fun j hj hτj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact hcov j hjN hτj
        · exact ⟨Fin.last m, by simpa using hkeep.resolve_left hτj, fun q _ ↦ (hsep q).1,
            fun q hle ↦ absurd (lt_of_lt_of_le q.isLt (by simpa using hle)) (lt_irrefl _)⟩
      · push Not at hkeep
        rcases hkeep with ⟨hlast, hsame⟩
        have hN_pos : 0 < N := by rcases hprev with ⟨j, hj, _⟩; exact Nat.zero_lt_of_lt hj
        have hprev_zero : τ (N - 1) = 0 := by
          by_contra hprev_ne
          obtain ⟨k, hk_sign, _, hk_le⟩ :=
            hcov (N - 1) (Nat.sub_lt hN_pos zero_lt_one) hprev_ne
          have hk_last : k = Fin.last m := by
            by_contra hk_ne
            have hk_lt : (k : ℕ) < m := lt_of_le_of_ne (Fin.is_le k) fun h ↦ hk_ne (Fin.ext h)
            have hle1 := hk_le ⟨k, hk_lt⟩ le_rfl
            have hlt1 := (hsep ⟨k, hk_lt⟩).1
            omega
          have hlast' : τ (N - 1 + 1) ≠ 0 := by rwa [Nat.sub_add_cancel hN_pos]
          have heq_adj : τ (N - 1) = τ N := by
            simpa [Nat.sub_add_cancel hN_pos] using hadj (N - 1) (by omega) hprev_ne hlast'
          rw [heq_adj, hk_last] at hk_sign
          exact hsame (by simpa using hk_sign)
        have hN_opp : τ N = σ * (-1) ^ (m + 1) := by
          have hopp := opp_of_sign_ne ((hτ N (Nat.lt_succ_self N)).resolve_left hlast)
            (sign_mul_negOnePow_cases hσ m) hsame
          rw [pow_succ, hopp]; ring
        have hN_ge2 : 2 ≤ N := by
          rcases hprev with ⟨j, hj, hτj⟩
          by_contra hlt2; exact hτj (by rwa [show j = N - 1 by omega])
        let rep' : Fin (m + 2) → ℕ := Fin.snoc rep N
        let sep' : Fin (m + 1) → ℕ := Fin.snoc sep (N - 2)
        refine ⟨m + 1, σ, rep', sep', hσ, ?_, ?_, ?_, fun j hj hτj ↦ ?_⟩
        · intro a b hab
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · simpa [rep'] using hrep_mono (Fin.castSucc_lt_castSucc_iff.mp hab)
            · simpa [rep'] using (hrep a').1
          · exact absurd hab (not_lt_of_ge (Fin.le_last b))
        · intro q; rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
          · simpa [rep', Fin.val_castSucc] using
              And.intro (Nat.lt_succ_of_lt (hrep q').1) (hrep q').2
          · simpa [rep'] using And.intro (Nat.lt_succ_self N) hN_opp
        · intro q; rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
          · simpa [sep'] using And.intro (Nat.lt_succ_of_lt (hsep q').1) (hsep q').2
          · simp only [sep', Fin.snoc_last]
            exact ⟨by omega, by rwa [show N - 2 + 1 = N - 1 by omega]⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
          · have hj_lt_N1 : j < N - 1 := by
              by_contra hge; exact hτj (by rwa [show j = N - 1 by omega])
            obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hjN hτj
            refine ⟨k.castSucc, by simpa [Fin.val_castSucc] using hk_sign,
              fun q hq ↦ ?_, fun q hq ↦ ?_⟩
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa [sep'] using hk_gt q' (by simpa [Fin.val_castSucc] using hq)
              · simp only [Fin.val_last, Fin.val_castSucc] at hq
                exact absurd (lt_of_le_of_lt (Fin.is_le k) hq) (lt_irrefl _)
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa [sep'] using hk_le q' (by simpa [Fin.val_castSucc] using hq)
              · simp only [sep', Fin.snoc_last]; omega
          · refine ⟨Fin.last (m + 1), by simpa using hN_opp, fun q _ ↦ ?_, fun q hq ↦ ?_⟩
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa [sep'] using (hsep q').1
              · simp only [sep', Fin.snoc_last]; omega
            · simp only [Fin.val_last] at hq
              exact absurd (lt_of_lt_of_le q.isLt hq) (lt_irrefl _)
    · push Not at hprev
      have hlast_ne : τ N ≠ 0 := by
        rcases hne with ⟨j, hj, hτj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact absurd (hprev j hjN) hτj
        · exact hτj
      have hσ : τ N = 1 ∨ τ N = -1 := (hτ N (Nat.lt_succ_self N)).resolve_left hlast_ne
      refine ⟨0, τ N, fun _ ↦ N, Fin.elim0, hσ, fun a b hab ↦ by omega,
        fun q ↦ by rw [show (q : ℕ) = 0 by omega]; simp,
        fun q ↦ q.elim0, fun j hj hτj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
      · exact absurd (hprev j hjN) hτj
      · exact ⟨0, by simp, fun q ↦ q.elim0, fun q ↦ q.elim0⟩

private lemma card_filter_lt_eq {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < k).card = k := by
  have heq : (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hq ↦ ⟨⟨q.val, hq⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sign_and_bound_prod_sep {m : ℕ} {σ δ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    {z : Fin m → ℝ} {k : Fin (m + 1)}
    (hlt : ∀ q : Fin m, (q : ℕ) < (k : ℕ) → δ ≤ x - z q)
    (hgt : ∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → δ ≤ z q - x) :
    0 < σ * (-1) ^ (k : ℕ) * (σ * ∏ q : Fin m, (z q - x)) ∧
      δ ^ m ≤ |σ * ∏ q : Fin m, (z q - x)| := by
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hbound : δ ^ m ≤ |σ * ∏ q : Fin m, (z q - x)| := by
    rw [abs_mul, habs_σ, one_mul, Finset.abs_prod]
    calc δ ^ m
        = ∏ _q : Fin m, δ := by simp
      _ ≤ ∏ q : Fin m, |z q - x| := by
          gcongr with q
          by_cases hqk : (q : ℕ) < (k : ℕ)
          · rw [abs_sub_comm]; exact (hlt q hqk).trans (le_abs_self _)
          · exact (hgt q (Nat.le_of_not_lt hqk)).trans (le_abs_self _)
  refine ⟨?_, hbound⟩
  let S₁ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < (k : ℕ)
  let S₂ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ ¬ ((q : ℕ) < (k : ℕ))
  have hunion : S₁ ∪ S₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter_filter_not _ _ _
  have hcard : S₁.card = (k : ℕ) := card_filter_lt_eq k (Fin.is_le k)
  have hprod1 : 0 < ∏ q ∈ S₁, -(z q - x) :=
    Finset.prod_pos fun q hq ↦ by linarith [hlt q (Finset.mem_filter.mp hq).2]
  have hprod2 : 0 < ∏ q ∈ S₂, (z q - x) :=
    Finset.prod_pos fun q hq ↦ by linarith [hgt q (Nat.le_of_not_lt (Finset.mem_filter.mp hq).2)]
  have hprod_split : (∏ q : Fin m, (z q - x)) =
      (-1) ^ (k : ℕ) * ((∏ q ∈ S₁, -(z q - x)) * ∏ q ∈ S₂, (z q - x)) := by
    rw [← hunion, Finset.prod_union hdisj]
    have hS1_eq : (∏ q ∈ S₁, (z q - x)) = (-1) ^ (k : ℕ) * ∏ q ∈ S₁, -(z q - x) := by
      have htmp : (∏ q ∈ S₁, (z q - x)) = ∏ q ∈ S₁, (-1 : ℝ) * -(z q - x) :=
        Finset.prod_congr rfl fun q _ ↦ by ring
      rw [htmp, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hS1_eq, mul_assoc]
  rw [show σ * (-1) ^ (k : ℕ) * (σ * ∏ q : Fin m, (z q - x)) =
      (σ * (-1) ^ (k : ℕ)) ^ 2 *
        ((∏ q ∈ S₁, -(z q - x)) * ∏ q ∈ S₂, (z q - x)) by rw [hprod_split]; ring,
    sign_mul_negOnePow_sq hσ k, one_mul]
  exact mul_pos hprod1 hprod2

private lemma not_bestUniformError_of_sep_polynomial {a b : ℝ} {n m : ℕ} (hmn : m ≤ n)
    (f : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n)
    (hE_pos : 0 < ‖f - p.toContinuousMapOn (Set.Icc a b)‖)
    {σ δ M₀ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (hM₀_nonneg : 0 ≤ M₀)
    (hM₀_lt : M₀ < ‖f - p.toContinuousMapOn (Set.Icc a b)‖) (z : Fin m → ℝ)
    (hcover : ∀ t : Set.Icc a b,
      |(f - p.toContinuousMapOn (Set.Icc a b)) t| ≤ M₀ ∨
        (‖f - p.toContinuousMapOn (Set.Icc a b)‖ / 2 <
            |(f - p.toContinuousMapOn (Set.Icc a b)) t| ∧
          ∃ k : Fin (m + 1),
            0 < σ * (-1) ^ (k : ℕ) * (f - p.toContinuousMapOn (Set.Icc a b)) t ∧
            (∀ q : Fin m, (q : ℕ) < (k : ℕ) → δ ≤ t.val - z q) ∧
            (∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → δ ≤ z q - t.val))) :
    ‖f - p.toContinuousMapOn (Set.Icc a b)‖ ≠ bestUniformError a b n f := by
  set r : C(Set.Icc a b, ℝ) := f - p.toContinuousMapOn (Set.Icc a b)
  set E : ℝ := ‖r‖
  let s : ℝ[X] := Polynomial.C σ * ∏ q : Fin m, (Polynomial.C (z q) - Polynomial.X)
  have hs_eval : ∀ x : ℝ, s.eval x = σ * ∏ q : Fin m, (z q - x) := fun x ↦ by
    simp [s, Polynomial.eval_prod]
  have hs_deg : s ∈ Polynomial.degreeLE ℝ n := by
    refine Polynomial.degreeLE_mono (Nat.cast_le.mpr hmn) ?_
    have hprod_mem : (∏ q : Fin m, (Polynomial.C (z q) - Polynomial.X)) ∈
        Polynomial.degreeLE ℝ m := by
      rw [Polynomial.mem_degreeLE]
      calc (∏ q : Fin m, (Polynomial.C (z q) - Polynomial.X)).degree
          ≤ ∑ _q : Fin m, (1 : WithBot ℕ) := by
              refine (Polynomial.degree_prod_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
              have hsub : Polynomial.C (z q) - (Polynomial.X : ℝ[X]) =
                  -(Polynomial.X - Polynomial.C (z q)) := by ring
              rw [hsub, Polynomial.degree_neg, Polynomial.degree_X_sub_C]
        _ = (m : WithBot ℕ) := by simp
    have hsmul := Submodule.smul_mem _ σ hprod_mem
    rwa [Polynomial.smul_eq_C_mul] at hsmul
  let S_map : C(Set.Icc a b, ℝ) := s.toContinuousMapOn (Set.Icc a b)
  let ε : ℝ := min (E / 4) ((E - M₀) / 4) / (‖S_map‖ + 1)
  have hS_pos : 0 < ‖S_map‖ + 1 := by positivity
  have hε_pos : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) hS_pos
  have hε_mul : ε * (‖S_map‖ + 1) = min (E / 4) ((E - M₀) / 4) := div_mul_cancel₀ _ hS_pos.ne'
  have hε_lt1 : ε * ‖S_map‖ < E / 4 := by
    nlinarith [min_le_left (E / 4) ((E - M₀) / 4), norm_nonneg S_map]
  have hε_lt2 : ε * ‖S_map‖ < (E - M₀) / 4 := by
    nlinarith [min_le_right (E / 4) ((E - M₀) / 4), norm_nonneg S_map]
  let c₀ : ℝ := δ ^ m
  let B : ℝ := max ((E + M₀) / 2) (E - ε * c₀)
  have hB_lt_E : B < E := max_lt (by linarith) (by nlinarith [pow_pos hδ m])
  have hB_nonneg : 0 ≤ B := le_trans (by linarith) (le_max_left _ _)
  let p_new : ℝ[X] := p + ε • s
  have hp_new_deg : p_new ∈ Polynomial.degreeLE ℝ n :=
    add_mem hp (Submodule.smul_mem _ ε hs_deg)
  have hp_new_map : p_new.toContinuousMapOn (Set.Icc a b) =
      p.toContinuousMapOn (Set.Icc a b) + ε • S_map := by
    change Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) (p + ε • s) = _
    rw [map_add, map_smul]; rfl
  have hp_new_norm : ‖f - p_new.toContinuousMapOn (Set.Icc a b)‖ ≤ B := by
    refine (ContinuousMap.norm_le _ hB_nonneg).mpr fun t ↦ ?_
    have ht_eq : (f - p_new.toContinuousMapOn (Set.Icc a b)) t = r t - ε * s.eval t.val := by
      have hs_t : S_map t = s.eval t.val := by simp [S_map]
      rw [hp_new_map]
      simp only [r, sub_apply, add_apply, smul_apply,
        smul_eq_mul, hs_t]; ring
    rw [ht_eq, Real.norm_eq_abs]
    have hs_le_norm : |s.eval t.val| ≤ ‖S_map‖ := by
      simpa [S_map, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm S_map t
    have hεs_le : ε * |s.eval t.val| ≤ ε * ‖S_map‖ := mul_le_mul_of_nonneg_left hs_le_norm hε_pos.le
    rcases hcover t with hlow | ⟨hhigh, k, hr_sign, hlt, hgt⟩
    · have htri : |r t - ε * s.eval t.val| ≤ |r t| + ε * |s.eval t.val| := by
        simpa [abs_mul, abs_of_pos hε_pos] using abs_sub (r t) (ε * s.eval t.val)
      exact (by linarith : |r t - ε * s.eval t.val| ≤ (E + M₀) / 2).trans (le_max_left _ _)
    · obtain ⟨hs_sign, hs_low⟩ := sign_and_bound_prod_sep hσ hδ hlt hgt
      rw [← hs_eval t.val] at hs_sign hs_low
      have hr_abs := sign_negOnePow_mul_eq_abs hσ k hr_sign
      have hs_abs := sign_negOnePow_mul_eq_abs hσ k hs_sign
      have hdiff_sign : σ * (-1) ^ (k : ℕ) * (r t - ε * s.eval t.val) =
          |r t| - ε * |s.eval t.val| := by
        calc σ * (-1) ^ (k : ℕ) * (r t - ε * s.eval t.val)
            = σ * (-1) ^ (k : ℕ) * r t - ε * (σ * (-1) ^ (k : ℕ) * s.eval t.val) := by ring
          _ = |r t| - ε * |s.eval t.val| := by rw [hr_abs, hs_abs]
      have habs_eq : |r t - ε * s.eval t.val| = |r t| - ε * |s.eval t.val| :=
        (sign_negOnePow_mul_eq_abs hσ k (by linarith)).symm.trans hdiff_sign
      have hr_le_E : |r t| ≤ E := by
        simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r t
      have hεc_le : ε * c₀ ≤ ε * |s.eval t.val| := mul_le_mul_of_nonneg_left hs_low hε_pos.le
      exact (by linarith : |r t - ε * s.eval t.val| ≤ E - ε * c₀).trans (le_max_right _ _)
  intro hopt
  linarith [bestUniformError_le_of_mem_degreeLE f hp_new_deg]

private lemma exists_uniform_mesh_osc {a b : ℝ} (hab : a < b) (r : C(Set.Icc a b, ℝ))
    (hE_pos : 0 < ‖r‖) :
    ∃ N : ℕ, 0 < N ∧ ∀ {j : ℕ} {u v : Set.Icc a b},
      u.val ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) →
      v.val ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) →
      |r u - r v| < ‖r‖ / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous r.continuous) (‖r‖ / 2) (half_pos hE_pos)
  let N : ℕ := ⌊(b - a) / δ₀⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hmesh_lt : (b - a) / N < δ₀ := by
    have hgt : (b - a) / δ₀ < N := by simpa [N] using Nat.lt_floor_add_one ((b - a) / δ₀)
    exact (div_lt_iff₀ hN_real_pos).mpr ((div_lt_iff₀ hδ₀_pos).mp hgt |>.trans_eq (mul_comm _ _))
  refine ⟨N, hN_pos, fun {j u v} hu hv ↦ ?_⟩
  have hdist : dist u v < δ₀ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hlen : (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) - (a + (j : ℝ) / N * (b - a)) =
        (b - a) / N := by simp only [Nat.cast_add, Nat.cast_one]; ring
    exact (abs_sub_le_iff.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2],
      by linarith [hu.1, hu.2, hv.1, hv.2]⟩).trans_lt (hlen ▸ hmesh_lt)
  simpa [Real.dist_eq] using hδ₀ hdist

private lemma strictMono_uniform_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    StrictMono (fun j : ℕ ↦ a + (j : ℝ) / N * (b - a)) := fun i j hij ↦ by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN_pos
  nlinarith

private lemma isEquioscillatingOn_of_norm_eq_bestUniformError_pos {a b : ℝ} (hab : a < b)
    (n : ℕ) (f : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n)
    (hopt : ‖f - p.toContinuousMapOn (Set.Icc a b)‖ = bestUniformError a b n f)
    (hE_pos : 0 < ‖f - p.toContinuousMapOn (Set.Icc a b)‖) :
    IsEquioscillatingOn a b n f p := by
  classical
  set r : C(Set.Icc a b, ℝ) := f - p.toContinuousMapOn (Set.Icc a b)
  set E : ℝ := ‖r‖
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N, hN_pos, hI_osc⟩ := exists_uniform_mesh_osc hab r hE_pos
  let y : ℕ → ℝ := fun j ↦ a + (j : ℝ) / N * (b - a)
  let I_set : ℕ → Set ℝ := fun j ↦ Set.Icc (y j) (y (j + 1))
  have hy_mono : StrictMono y := strictMono_uniform_grid hab hN_pos
  let posAtt : ℕ → Prop := fun j ↦ j < N ∧ ∃ u : Set.Icc a b, u.val ∈ I_set j ∧ r u = E
  let negAtt : ℕ → Prop := fun j ↦ j < N ∧ ∃ u : Set.Icc a b, u.val ∈ I_set j ∧ r u = -E
  have hnot_both : ∀ j, ¬ (posAtt j ∧ negAtt j) := by
    rintro j ⟨⟨_, u, hu, hru⟩, ⟨_, v, hv, hrv⟩⟩
    have hosc := hI_osc hu hv
    rw [hru, hrv, show E - -E = 2 * E by ring, abs_of_pos (by linarith)] at hosc; linarith
  let τ : ℕ → ℝ := fun j ↦ if posAtt j then 1 else if negAtt j then -1 else 0
  have hτ_ne : ∃ j < N, τ j ≠ 0 := by
    obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn
      ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, trivial⟩ (continuous_abs.comp r.continuous).continuousOn
    have ht₀_abs : |r t₀| = E := le_antisymm
      (by simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r t₀)
      ((ContinuousMap.norm_le r (abs_nonneg (r t₀))).mpr fun t ↦ by
        simpa [Real.norm_eq_abs] using ht₀_max (Set.mem_univ t))
    obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hab hN_pos t₀.property
    refine ⟨j, hj, ?_⟩
    rcases abs_eq hE_pos.le |>.mp ht₀_abs with hpos | hneg
    · simp [τ, show posAtt j from ⟨hj, t₀, hj_mem, hpos⟩]
    · have hnj : negAtt j := ⟨hj, t₀, hj_mem, hneg⟩
      simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj]
  have hτ_adj : ∀ j, j + 1 < N → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1) := by
    intro j hj1 hne1 hne2
    have hj : j < N := Nat.lt_of_succ_lt hj1
    let mid : Set.Icc a b :=
      ⟨y (j + 1), subinterval_subset_Icc hab.le hj ⟨(hy_mono (Nat.lt_succ_self j)).le, le_rfl⟩⟩
    have hmid_L : mid.val ∈ I_set j := ⟨(hy_mono (Nat.lt_succ_self j)).le, le_rfl⟩
    have hmid_R : mid.val ∈ I_set (j + 1) := ⟨le_rfl, (hy_mono (Nat.lt_succ_self (j + 1))).le⟩
    have hpm : ∀ {i}, mid.val ∈ I_set i → posAtt i → 0 < r mid := fun hmid ⟨_, u, hu, hru⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [hru] at hosc; linarith [(abs_lt.mp hosc).2]
    have hnm : ∀ {i}, mid.val ∈ I_set i → negAtt i → r mid < 0 := fun hmid ⟨_, u, hu, hru⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [hru] at hosc; linarith [(abs_lt.mp hosc).1]
    by_cases hp1 : posAtt j
    · by_cases hp2 : posAtt (j + 1); · simp [τ, hp1, hp2]
      by_cases hn2 : negAtt (j + 1); · linarith [hpm hmid_L hp1, hnm hmid_R hn2]
      exact absurd (by simp [τ, hp2, hn2]) hne2
    · by_cases hn1 : negAtt j
      · by_cases hp2 : posAtt (j + 1); · linarith [hnm hmid_L hn1, hpm hmid_R hp2]
        by_cases hn2 : negAtt (j + 1); · simp [τ, hp1, hn1, hp2, hn2]
        exact absurd (by simp [τ, hp2, hn2]) hne2
      · exact absurd (by simp [τ, hp1, hn1]) hne1
  obtain ⟨m, σ, rep, sep, hσ, hrep_mono, hrep, _, hcov⟩ := exists_alternating_blocks_of_no_adj_opp N
    τ (fun j _ ↦ by simp only [τ]; split_ifs <;> simp) hτ_ne hτ_adj
  by_cases hmn : n + 1 ≤ m
  · have hex_pt : ∀ k : Fin (n + 2),
        ∃ u : Set.Icc a b, u.val ∈ I_set (rep ⟨k.val, k.isLt.trans_le (Nat.succ_le_succ hmn)⟩) ∧
          r u = σ * (-1) ^ (k : ℕ) * E := fun k ↦ by
      let k' : Fin (m + 1) := ⟨k.val, k.isLt.trans_le (Nat.succ_le_succ hmn)⟩
      have hτk := (hrep k').2
      rcases sign_mul_negOnePow_cases hσ k with h1 | hm1
      · have hτ1 : τ (rep k') = 1 := by simpa [k', h1] using hτk
        have hpj : posAtt (rep k') := by
          by_contra hnp; simp only [τ, hnp, ↓reduceIte] at hτ1; split_ifs at hτ1 <;> norm_num at hτ1
        obtain ⟨_, u, hu, hru⟩ := hpj; exact ⟨u, hu, by rw [hru, h1, one_mul]⟩
      · have hτm1 : τ (rep k') = -1 := by simpa [k', hm1] using hτk
        have hnj : negAtt (rep k') := by
          by_contra hnn; simp only [τ, hnn, ↓reduceIte] at hτm1
          split_ifs at hτm1 <;> norm_num at hτm1
        obtain ⟨_, u, hu, hru⟩ := hnj; exact ⟨u, hu, by rw [hru, hm1, neg_one_mul]⟩
    choose u hu_mem hu_val using hex_pt
    refine isEquioscillatingOn_iff.mpr ⟨hp, fun k ↦ (u k).val, fun k ↦ (u k).property, σ,
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_, hσ, fun k ↦ hu_val k⟩
    let k0 : Fin (m + 1) := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_succ_of_le hmn)⟩
    let k1 : Fin (m + 1) := ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt hmn)⟩
    have hlt_rep : rep k0 < rep k1 := hrep_mono (Fin.lt_def.mpr (Nat.lt_succ_self k.val))
    have hne_succ : rep k0 + 1 ≠ rep k1 := fun heq ↦ by
      have heq_τ := hτ_adj (rep k0) (heq ▸ (hrep k1).1)
        ((hrep k0).2 ▸ sign_mul_negOnePow_ne_zero hσ k0)
        (heq ▸ (hrep k1).2 ▸ sign_mul_negOnePow_ne_zero hσ k1)
      rw [heq, (hrep k0).2, (hrep k1).2] at heq_τ
      change σ * (-1) ^ k.val = σ * (-1) ^ (k.val + 1) at heq_τ
      rw [pow_succ] at heq_τ; exact sign_mul_negOnePow_ne_zero hσ k.val (by linarith)
    exact ((hu_mem k.castSucc).2.trans_lt (hy_mono (lt_of_le_of_ne hlt_rep hne_succ))).trans_le
      (hu_mem k.succ).1
  · push Not at hmn
    let z : Fin m → ℝ := fun q ↦ (y (sep q + 1) + y (sep q + 2)) / 2
    let δ : ℝ := (b - a) / (2 * N)
    let K₀ : Set (Set.Icc a b) :=
      ⋃ j ∈ Finset.filter (fun j ↦ τ j = 0) (Finset.range N), {t : Set.Icc a b | t.val ∈ I_set j}
    have hK₀_closed : IsClosed K₀ :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc.preimage continuous_subtypeVal
    have hK₀_lt_E : ∀ t ∈ K₀, |r t| < E := by
      intro t ht; simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨j, ⟨hj, hτ0⟩, ht_mem⟩
      refine lt_of_le_of_ne
        (by simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r t) fun heq ↦ ?_
      rcases abs_eq hE_pos.le |>.mp heq with hpos | hneg
      · simp [τ, show posAtt j from ⟨hj, t, ht_mem, hpos⟩] at hτ0
      · have hnj : negAtt j := ⟨hj, t, ht_mem, hneg⟩
        simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj] at hτ0
    obtain ⟨M₀, hM₀_nonneg, hM₀_lt, hM₀_bound⟩ :
        ∃ M₀ : ℝ, 0 ≤ M₀ ∧ M₀ < E ∧ ∀ t ∈ K₀, |r t| ≤ M₀ := by
      by_cases hK₀_ne : K₀.Nonempty
      · obtain ⟨t_max, ht_max_mem, ht_max⟩ := hK₀_closed.isCompact.exists_isMaxOn hK₀_ne
          (continuous_abs.comp r.continuous).continuousOn
        exact ⟨|r t_max|, abs_nonneg _, hK₀_lt_E t_max ht_max_mem, fun t ht ↦ ht_max ht⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hK₀_ne
        exact ⟨0, le_rfl, hE_pos, fun t ht ↦ False.elim (by simp [hK₀_ne] at ht)⟩
    refine False.elim (not_bestUniformError_of_sep_polynomial (Nat.lt_succ_iff.mp hmn) f hp hE_pos
      hσ (by positivity : 0 < δ) hM₀_nonneg hM₀_lt z (fun t ↦ ?_) hopt)
    obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hab hN_pos t.property
    by_cases hτj : τ j = 0
    · left; apply hM₀_bound
      simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨j, ⟨hj, hτj⟩, hj_mem⟩
    · right
      obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hj hτj
      have hr_bounds : E / 2 < |r t| ∧ 0 < σ * (-1) ^ (k : ℕ) * r t := by
        by_cases hpj : posAtt j
        · simp only [τ, hpj, ↓reduceIte] at hk_sign; obtain ⟨_, u, hu, hru⟩ := hpj
          have hosc := hI_osc hu hj_mem; rw [hru] at hosc
          exact ⟨(by linarith [(abs_lt.mp hosc).2] : E / 2 < r t).trans_le (le_abs_self _),
            by rw [← hk_sign, one_mul]; linarith [(abs_lt.mp hosc).2]⟩
        · have hnj : negAtt j := by by_contra hnn; simp [τ, hpj, hnn] at hτj
          simp only [τ, hpj, hnj, ↓reduceIte] at hk_sign; obtain ⟨_, u, hu, hru⟩ := hnj
          have hosc := hI_osc hu hj_mem; rw [hru] at hosc
          have hrt : r t < -(E / 2) := by linarith [(abs_lt.mp hosc).1]
          exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
            by rw [← hk_sign, neg_one_mul]; linarith⟩
      refine ⟨hr_bounds.1, k, hr_bounds.2, fun q hqk ↦ ?_, fun q hkq ↦ ?_⟩
      · have hy_le : y (sep q + 2) ≤ t.val := (hy_mono.monotone (hk_gt q hqk)).trans hj_mem.1
        have hz_diff : y (sep q + 2) - z q = δ := by
          simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
        linarith
      · have hy_ge : t.val ≤ y (sep q + 1) :=
          hj_mem.2.trans (hy_mono.monotone (Nat.succ_le_succ (hk_le q hkq)))
        have hz_diff : z q - y (sep q + 1) = δ := by
          simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
        linarith

/-- **Chebyshev's alternation theorem**: on a nondegenerate compact interval `Set.Icc a b`
(`a < b`), a polynomial `p ∈ Polynomial.degreeLE ℝ n` attains
`Polynomial.bestUniformError a b n f` if and only if `p` equioscillates for `f` on `Set.Icc a b`. -/
theorem bestUniformError_eq_norm_iff_isEquioscillatingOn {a b : ℝ} (hab : a < b) (n : ℕ)
    (f : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) :
    ‖f - p.toContinuousMapOn (Set.Icc a b)‖ = bestUniformError a b n f ↔
      IsEquioscillatingOn a b n f p := by
  constructor
  · intro hopt
    rcases eq_or_lt_of_le (norm_nonneg (f - p.toContinuousMapOn (Set.Icc a b))) with hE0 | hE_pos
    · have hsub0 : f - p.toContinuousMapOn (Set.Icc a b) = 0 := norm_eq_zero.mp hE0.symm
      let x : Fin (n + 2) → ℝ := fun k ↦ a + (k : ℝ) / (n + 1 : ℝ) * (b - a)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hba : 0 < b - a := sub_pos.mpr hab
      have hx_mem : ∀ k : Fin (n + 2), x k ∈ Set.Icc a b := fun k ↦ by
        refine ⟨?_, ?_⟩
        · have : 0 ≤ (k : ℝ) / (n + 1 : ℝ) * (b - a) := by positivity
          dsimp only [x]; linarith
        · have : (k : ℝ) / (n + 1 : ℝ) ≤ 1 :=
            (div_le_one hn1_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
          dsimp only [x]; nlinarith
      have hx_mono : StrictMono x := fun i j hij ↦ by
        dsimp only [x]; have := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn1_pos; nlinarith
      refine isEquioscillatingOn_iff.mpr ⟨hp, x, hx_mem, 1, hx_mono, Or.inl rfl, fun k ↦ ?_⟩
      have hval : (f - p.toContinuousMapOn (Set.Icc a b)) ⟨x k, hx_mem k⟩ = 0 := by
        rw [hsub0]; rfl
      rw [← hE0, mul_zero]; exact hval
    · exact isEquioscillatingOn_of_norm_eq_bestUniformError_pos hab n f hp hopt hE_pos
  · intro hequiosc
    obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ := isEquioscillatingOn_iff.mp hequiosc
    set E := ‖f - p.toContinuousMapOn (Set.Icc a b)‖
    refine le_antisymm ?_ (bestUniformError_le_of_mem_degreeLE f hp)
    refine le_bestUniformError_of_forall_le_alternating f hp hx_mono hx hσ fun k ↦ ?_
    rw [halt k]
    have heq_E : E = σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * E) := by
      calc E = (σ * (-1) ^ (k : ℕ)) ^ 2 * E := by rw [sign_mul_negOnePow_sq hσ k, one_mul]
        _ = σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * E) := by ring
    exact heq_E.le

/-- Unbundled global uniqueness of the degree-`n` best uniform polynomial approximant on
`Set.Icc a b` (`a < b`). -/
theorem eq_of_norm_sub_eq_bestUniformError {a b : ℝ} (hab : a < b) {n : ℕ}
    {f : C(Set.Icc a b, ℝ)} {p₁ p₂ : ℝ[X]}
    (hp₁ : p₁ ∈ Polynomial.degreeLE ℝ n) (hp₂ : p₂ ∈ Polynomial.degreeLE ℝ n)
    (h₁ : ‖f - p₁.toContinuousMapOn (Set.Icc a b)‖ = bestUniformError a b n f)
    (h₂ : ‖f - p₂.toContinuousMapOn (Set.Icc a b)‖ = bestUniformError a b n f) :
    p₁ = p₂ := by
  set E := bestUniformError a b n f
  let p_mid : ℝ[X] := (2⁻¹ : ℝ) • (p₁ + p₂)
  have hp_mid : p_mid ∈ Polynomial.degreeLE ℝ n :=
    Submodule.smul_mem _ (2⁻¹ : ℝ) (add_mem hp₁ hp₂)
  have hmid_eq : f - p_mid.toContinuousMapOn (Set.Icc a b) =
      (2⁻¹ : ℝ) • ((f - p₁.toContinuousMapOn (Set.Icc a b)) +
        (f - p₂.toContinuousMapOn (Set.Icc a b))) := by
    have hp_mid_map : p_mid.toContinuousMapOn (Set.Icc a b) =
        (2⁻¹ : ℝ) • (p₁.toContinuousMapOn (Set.Icc a b) + p₂.toContinuousMapOn (Set.Icc a b)) := by
      change Polynomial.toContinuousMapOnAlgHom (Set.Icc a b) ((2⁻¹ : ℝ) • (p₁ + p₂)) = _
      rw [map_smul, map_add]; rfl
    ext t; rw [hp_mid_map]
    simp only [sub_apply, smul_apply, add_apply,
      smul_eq_mul]; ring
  have hmid_norm : ‖f - p_mid.toContinuousMapOn (Set.Icc a b)‖ = E := by
    refine le_antisymm ?_ (bestUniformError_le_of_mem_degreeLE f hp_mid)
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have htri := norm_add_le (f - p₁.toContinuousMapOn (Set.Icc a b))
      (f - p₂.toContinuousMapOn (Set.Icc a b))
    rw [h₁, h₂] at htri; linarith
  obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ := isEquioscillatingOn_iff.mp
    ((bestUniformError_eq_norm_iff_isEquioscillatingOn hab n f hp_mid).mp hmid_norm)
  rw [hmid_norm] at halt
  have heq_nodes : ∀ k : Fin (n + 2), p₁.eval (x k) = p₂.eval (x k) := by
    intro k
    have hk := halt k
    have hp_mid_eval : p_mid.eval (x k) = 2⁻¹ * (p₁.eval (x k) + p₂.eval (x k)) := by
      rw [Polynomial.eval_smul, Polynomial.eval_add, smul_eq_mul]
    rw [hp_mid_eval] at hk
    have hle1 : σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p₁.eval (x k)) ≤ E :=
      h₁ ▸ signed_res_le_norm hσ k f p₁ (x k) (hx k)
    have hle2 : σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p₂.eval (x k)) ≤ E :=
      h₂ ▸ signed_res_le_norm hσ k f p₂ (x k) (hx k)
    have hsum_res : (f ⟨x k, hx k⟩ - p₁.eval (x k)) + (f ⟨x k, hx k⟩ - p₂.eval (x k)) =
        2 * (σ * (-1) ^ (k : ℕ) * E) := by linarith
    have hsum_signed : σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p₁.eval (x k)) +
        σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p₂.eval (x k)) = 2 * E := by
      calc _ = σ * (-1) ^ (k : ℕ) * (2 * (σ * (-1) ^ (k : ℕ) * E)) := by rw [← mul_add, hsum_res]
        _ = 2 * ((σ * (-1) ^ (k : ℕ)) ^ 2 * E) := by ring
        _ = 2 * E := by rw [sign_mul_negOnePow_sq hσ k, one_mul]
    have hdiff0 : σ * (-1) ^ (k : ℕ) * (p₂.eval (x k) - p₁.eval (x k)) = 0 := by
      have hid : σ * (-1) ^ (k : ℕ) * (p₂.eval (x k) - p₁.eval (x k)) =
          σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p₁.eval (x k)) -
            σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - p₂.eval (x k)) := by ring
      linarith
    linarith [(mul_eq_zero.mp hdiff0).resolve_left (sign_mul_negOnePow_ne_zero hσ k)]
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hx_mono.injective.injOn
    (degree_lt_card_fin_of_mem_degreeLE (by omega) hp₁)
    (degree_lt_card_fin_of_mem_degreeLE (by omega) hp₂) fun k _ ↦ heq_nodes k

/-- **Existence and uniqueness of the best uniform polynomial approximant**: on `Set.Icc a b`
(`a < b`), there exists a unique polynomial in `Polynomial.degreeLE ℝ n` attaining
`Polynomial.bestUniformError a b n f`. -/
theorem existsUnique_bestUniformApproximant {a b : ℝ} (hab : a < b) (n : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    ∃! p : Polynomial.degreeLE ℝ n,
      ‖f - p.val.toContinuousMapOn (Set.Icc a b)‖ = bestUniformError a b n f := by
  obtain ⟨p, hp, hopt⟩ := exists_bestUniformApproximant a b n f
  exact ⟨⟨p, hp⟩, hopt, fun ⟨q, hq⟩ hq_opt ↦
    Subtype.ext (eq_of_norm_sub_eq_bestUniformError hab hq hp hq_opt hopt)⟩

/-! ### Monic Chebyshev Minimax Property -/

/-- The degree-`n` monic Chebyshev polynomial `2^{-(n-1)} T_n` of the first kind (with
`monicChebyshevT 0 = 1` via `ℕ` subtraction `0 - 1 = 0`). -/
noncomputable def monicChebyshevT (n : ℕ) : ℝ[X] :=
  Polynomial.C ((2 : ℝ)⁻¹ ^ (n - 1)) * Polynomial.Chebyshev.T ℝ n

/-- Definitional unfolding of `Polynomial.monicChebyshevT`. -/
theorem monicChebyshevT_def (n : ℕ) :
    monicChebyshevT n = Polynomial.C ((2 : ℝ)⁻¹ ^ (n - 1)) * Polynomial.Chebyshev.T ℝ n := by rfl

/-- Pointwise evaluation of `Polynomial.monicChebyshevT n` as `2^{-(n-1)} * T_n(x)`. -/
@[simp, grind =]
theorem eval_monicChebyshevT (n : ℕ) (x : ℝ) :
    (monicChebyshevT n).eval x = (2 : ℝ)⁻¹ ^ (n - 1) * (Polynomial.Chebyshev.T ℝ n).eval x := by
  simp [monicChebyshevT_def]

/-- `Polynomial.monicChebyshevT n` is monic for every `n : ℕ`. -/
@[simp]
theorem monic_monicChebyshevT (n : ℕ) : (monicChebyshevT n).Monic := by
  rw [Polynomial.Monic, monicChebyshevT_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, ← mul_pow]
  norm_num

/-- `Polynomial.monicChebyshevT n` has `natDegree` equal to `n` for every `n : ℕ`. -/
@[simp, grind =]
theorem natDegree_monicChebyshevT (n : ℕ) : (monicChebyshevT n).natDegree = n := by
  have hne : ((2 : ℝ)⁻¹ ^ (n - 1) : ℝ) ≠ 0 := by positivity
  rw [monicChebyshevT_def, Polynomial.natDegree_C_mul hne, Polynomial.Chebyshev.natDegree_T,
    Int.natAbs_natCast]

/-- The uniform norm of `Polynomial.monicChebyshevT n` on `Set.Icc (-1 : ℝ) 1` equals
`2^{-(n-1)}`. -/
@[simp, grind =]
theorem norm_monicChebyshevT_Icc (n : ℕ) :
    ‖(monicChebyshevT n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = (2 : ℝ)⁻¹ ^ (n - 1) := by
  have hc_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n - 1) := by positivity
  refine le_antisymm ((ContinuousMap.norm_le _ hc_pos.le).mpr fun t ↦ ?_) ?_
  · have heval : ((monicChebyshevT n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
        (monicChebyshevT n).eval t.val := rfl
    rw [heval, eval_monicChebyshevT, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
    exact mul_le_of_le_one_right hc_pos.le
      (Polynomial.Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr t.property))
  · have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hle := ContinuousMap.norm_coe_le_norm
      ((monicChebyshevT n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, h1⟩
    have heval1 : ((monicChebyshevT n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, h1⟩ =
        (2 : ℝ)⁻¹ ^ (n - 1) := by change (monicChebyshevT n).eval 1 = _; simp
    rwa [heval1, Real.norm_eq_abs, abs_of_pos hc_pos] at hle

private lemma mem_degreeLE_pred_of_monic_sub {n : ℕ} {q : ℝ[X]}
    (hq_monic : q.Monic) (hq_deg : q.natDegree = n) :
    Polynomial.X ^ n - q ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.mem_degreeLE]
  by_cases hsub : Polynomial.X ^ n - q = 0
  · rw [hsub, Polynomial.degree_zero]; exact bot_le
  · have hxn_monic : (Polynomial.X ^ n : ℝ[X]).Monic := Polynomial.monic_X_pow n
    have hxn_deg : (Polynomial.X ^ n : ℝ[X]).degree = (n : WithBot ℕ) := by simp
    have hq_degree : q.degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_deg]
    have hdeg_lt : (Polynomial.X ^ n - q).degree < (n : WithBot ℕ) := by
      rw [← hxn_deg]
      exact Polynomial.degree_sub_lt_left (hxn_deg.trans hq_degree.symm) hxn_monic.ne_zero
        (hxn_monic.leadingCoeff.trans hq_monic.leadingCoeff.symm)
    rw [Polynomial.degree_eq_natDegree hsub] at hdeg_lt ⊢
    exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Nat.cast_lt.mp hdeg_lt))

private lemma toContinuousMapOn_X_pow_sub_sub (n : ℕ) (q : ℝ[X]) :
    (Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
        (Polynomial.X ^ n - q).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  change Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1) (Polynomial.X ^ n) -
      Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1) (Polynomial.X ^ n - q) = _
  rw [← map_sub, sub_sub_cancel]; rfl

private lemma isEquioscillatingOn_X_pow_sub_monicChebyshevT {n : ℕ} (hn : 1 ≤ n) :
    IsEquioscillatingOn (-1) 1 (n - 1)
      ((Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
      (Polynomial.X ^ n - monicChebyshevT n) := by
  have hp_deg :=
    mem_degreeLE_pred_of_monic_sub (monic_monicChebyshevT n) (natDegree_monicChebyshevT n)
  have hres_eq := toContinuousMapOn_X_pow_sub_sub n (monicChebyshevT n)
  let x : Fin (n - 1 + 2) → ℝ := fun k ↦ Polynomial.Chebyshev.node n (n - k.val)
  have hx_mem : ∀ k : Fin (n - 1 + 2), x k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦
    Polynomial.Chebyshev.node_mem_Icc
  have hx_mono : StrictMono x := fun i j hij ↦
    Polynomial.Chebyshev.node_lt (Nat.sub_le n i.val) (by omega)
  refine isEquioscillatingOn_iff.mpr
    ⟨hp_deg, x, hx_mem, (-1 : ℝ) ^ n, hx_mono, neg_one_pow_eq_or ℝ n, fun k ↦ ?_⟩
  rw [hres_eq, norm_monicChebyshevT_Icc]
  have heval_T := Polynomial.Chebyshev.eval_T_real_node
    (Finset.mem_Iic.mpr (Nat.sub_le n k.val) : n - k.val ∈ Finset.Iic n)
  have hpow_eq : (-1 : ℝ) ^ (n - k.val) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ (k : ℕ) := by
    rw [← pow_add, show n + (k : ℕ) = 2 * (k : ℕ) + (n - k.val) by omega, pow_add, pow_mul]
    norm_num
  have hlhs : ((Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨x k, hx_mem k⟩ -
      (Polynomial.X ^ n - monicChebyshevT n).eval (x k) = (monicChebyshevT n).eval (x k) := by
    change (Polynomial.X ^ n : ℝ[X]).eval (x k) - _ = _
    rw [Polynomial.eval_sub, sub_sub_cancel]
  rw [hlhs, eval_monicChebyshevT, heval_T, hpow_eq]; ring

/-- **Monic Chebyshev minimax inequality**: for `1 ≤ n`, every monic polynomial `q : ℝ[X]` of
degree `n` has uniform norm on `[-1, 1]` at least that of `Polynomial.monicChebyshevT n`. -/
theorem norm_monicChebyshevT_le_of_monic {n : ℕ} (hn : 1 ≤ n) {q : ℝ[X]}
    (hq_monic : q.Monic) (hq_deg : q.natDegree = n) :
    ‖(monicChebyshevT n).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤
      ‖q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
  let f := (Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hequiosc := isEquioscillatingOn_X_pow_sub_monicChebyshevT hn
  have hpStar_opt := (bestUniformError_eq_norm_iff_isEquioscillatingOn hab (n - 1) f
    (isEquioscillatingOn_iff.mp hequiosc).1).mpr hequiosc
  rw [← toContinuousMapOn_X_pow_sub_sub n (monicChebyshevT n), hpStar_opt,
    ← toContinuousMapOn_X_pow_sub_sub n q]
  exact bestUniformError_le_of_mem_degreeLE f (mem_degreeLE_pred_of_monic_sub hq_monic hq_deg)

/-- **Monic Chebyshev minimax uniqueness**: for `1 ≤ n`, a monic degree-`n` polynomial `q : ℝ[X]`
attains uniform norm `2^{-(n-1)}` on `[-1, 1]` if and only if `q = Polynomial.monicChebyshevT n`. -/
theorem norm_eq_norm_monicChebyshevT_iff {n : ℕ} (hn : 1 ≤ n) {q : ℝ[X]}
    (hq_monic : q.Monic) (hq_deg : q.natDegree = n) :
    ‖q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = (2 : ℝ)⁻¹ ^ (n - 1) ↔
      q = monicChebyshevT n := by
  refine ⟨fun hnorm ↦ ?_, fun hq ↦ by rw [hq, norm_monicChebyshevT_Icc]⟩
  let f := (Polynomial.X ^ n : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hequiosc := isEquioscillatingOn_X_pow_sub_monicChebyshevT hn
  have hdegStar := (isEquioscillatingOn_iff.mp hequiosc).1
  have hpStar_opt :=
    (bestUniformError_eq_norm_iff_isEquioscillatingOn hab (n - 1) f hdegStar).mpr hequiosc
  have hp_deg := mem_degreeLE_pred_of_monic_sub hq_monic hq_deg
  have hp_opt : ‖f - (Polynomial.X ^ n - q).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ =
      bestUniformError (-1) 1 (n - 1) f := by
    rw [toContinuousMapOn_X_pow_sub_sub n q, hnorm, ← norm_monicChebyshevT_Icc n,
      ← toContinuousMapOn_X_pow_sub_sub n (monicChebyshevT n), hpStar_opt]
  exact sub_right_inj.mp (eq_of_norm_sub_eq_bestUniformError hab hp_deg hdegStar hp_opt hpStar_opt)

end Polynomial
end
