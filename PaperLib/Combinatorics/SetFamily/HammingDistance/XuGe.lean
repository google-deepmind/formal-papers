module

public import PaperLib.Combinatorics.SetFamily.HammingDistance.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Combinatorics.SetFamily.HammingDistance.DistanceSetBound
import PaperLib.Combinatorics.SetFamily.HammingDistance.TernaryForbiddenDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Xu--Ge Hamming Distance Set Theorem, Corollaries, and Sharpness Witnesses

This module proves the Xu--Ge exponential-density Hamming distance lower bound
(Xu and Ge 2020, *SIAM J. Discrete Math.* 34(4), 2208--2220) unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), derives interfaces for fixed field/length
parameters, arbitrary finite coordinate types `[Fintype ι]`, and nonzero distance sets
`PaperLib.Finset.hammingPosDistSet`, and proves base cases and binary sharpness witnesses.

All public declarations live in `namespace PaperLib.Finset`.

1. **Xu--Ge Hamming distance set theorem (`PaperLib.Finset.xu_ge_hammingDistSet`)**:
   for every `α ∈ (0, 1)`, there exists `β ∈ (0, 1)` such that for every finite field `F` with
   `4 ≤ Fintype.card F`, every length `n : ℕ`, and every subset `S : Finset (Fin n → F)` with
   `(Fintype.card F : ℝ) ^ (β * n) ≤ S.card`, one has
   `α * n ≤ #(PaperLib.Finset.hammingDistSet S)`.
   The proof combines the large-alphabet polynomial distance-set bound
   (`PaperLib.Finset.card_hammingDistSet_ge_of_large_alphabet`) with the finite-alphabet
   forbidden-distance exponential bound (`PaperLib.Finset.exists_exp_bound_of_forbid_dist`) and the
   dense-tail bound for small block lengths.
2. **Corollaries and coordinate transport**:
   - `PaperLib.Finset.xu_ge_hammingDistSet_fintype`: coordinate-type transport to any
     `[Fintype ι]`.
   - `PaperLib.Finset.xu_ge_hammingPosDistSet`: nonemptiness and nonzero-distance bound
     `S.Nonempty ∧ α * n - 1 ≤ #(PaperLib.Finset.hammingPosDistSet S)`.
3. **Base cases and binary sharpness counterexample**:
   - `PaperLib.Finset.xu_ge_hammingDistSet_length_one`: unconditional `n = 1` base case for all
     finite alphabets with `2 ≤ Fintype.card F`.
   - `PaperLib.Finset.xu_ge_hammingDistSet_of_dense_tail`: unconditional dense-tail base case
     showing `hammingDistSet S = Finset.Icc 0 n` and `n + 1 = #(hammingDistSet S)` whenever
     `1 ≤ n`, `4 ≤ Fintype.card F`, and `Fintype.card F ^ n - 2 ≤ S.card`.
   - `PaperLib.Finset.exists_evenWeightCode_lt_three_fourths` and
     `PaperLib.Finset.not_xu_ge_hammingDistSet_zmod_two`: binary `q = 2` sharpness counterexample
     using `PaperLib.Finset.evenWeightCode` at `α = 3 / 4`, showing `4 ≤ Fintype.card F` cannot be
     weakened to `q = 2`.

## Main results

* `PaperLib.Finset.xu_ge_hammingDistSet`: unconditional proof of the Xu--Ge (2020) theorem.
* `PaperLib.Finset.xu_ge_hammingDistSet_fintype`, `PaperLib.Finset.xu_ge_hammingPosDistSet`:
  coordinate-transport and positive-distance corollaries.
* `PaperLib.Finset.xu_ge_hammingDistSet_length_one`,
  `PaperLib.Finset.xu_ge_hammingDistSet_of_dense_tail`,
  `PaperLib.Finset.exists_evenWeightCode_lt_three_fourths`,
  `PaperLib.Finset.not_xu_ge_hammingDistSet_zmod_two`: base cases and binary sharpness
  counterexample.

## References

* F. J. MacWilliams and N. J. A. Sloane (1977), *The Theory of Error-Correcting Codes*,
  North-Holland, `doi:10.1016/s0924-6509(08)x7030-8`.
* P. Frankl and V. Rödl (1987), *Forbidden Intersections*, Transactions of the American
  Mathematical Society **300**, 259–286, `doi:10.1090/s0002-9947-1987-0871675-6`.
* N. Alon and J. H. Spencer (2000), *The Probabilistic Method*, John Wiley & Sons,
  `doi:10.1002/0471722154`.
* Z. Xu and G. Ge (2020), *Erdős–Falconer Distance Problem under Hamming Metric in Vector Spaces
  over Finite Fields*, SIAM Journal on Discrete Mathematics **34**(4), 2208–2220,
  `doi:10.1137/20m1318225`.
* P. Keevash, N. Lifshitz, E. Long, and D. Minzer (2023), *Forbidden intersections for codes*,
  Journal of the London Mathematical Society, `doi:10.1112/jlms.12801`.
* Nataly Brukhim, Ariel Bruner, Orit E. Raz, *A note on the distinct distances problem over
  finite fields*, arXiv:2510.10869 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, Hamming distance, Xu--Ge theorem
-/

public section

open _root_.Finset

namespace PaperLib.Finset

universe u v

/-! ### Base cases and binary sharpness counterexample -/

/-- Unconditional length-`1` base case (proved under standard Lean axioms): for any finite
alphabet `F` with `2 ≤ Fintype.card F` (in particular, any finite field), any `α < 1`, and any
`β > 0`, a code `S ⊆ Fin 1 → F` with `(Fintype.card F : ℝ) ^ (β * 1) ≤ S.card` satisfies
`α * 1 ≤ #(hammingDistSet S)`. -/
theorem xu_ge_hammingDistSet_length_one (F : Type*) [Fintype F] [DecidableEq F]
    (hq : 2 ≤ Fintype.card F) {α β : ℝ} (hα1 : α < 1) (hβ0 : 0 < β)
    (S : Finset (Fin 1 → F))
    (hS : (Fintype.card F : ℝ) ^ (β * 1) ≤ (S.card : ℝ)) :
    α * 1 ≤ ((hammingDistSet S).card : ℝ) := by
  have hq_gt : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (by omega : 1 < Fintype.card F)
  have hpow_gt : (1 : ℝ) < (Fintype.card F : ℝ) ^ (β * 1) := by
    rw [mul_one]
    exact Real.one_lt_rpow hq_gt hβ0
  have hcard_gt : (1 : ℝ) < (S.card : ℝ) := hpow_gt.trans_le hS
  have hcard_nat : 1 < S.card := by exact_mod_cast hcard_gt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hcard_nat
  have h0 : 0 ∈ hammingDistSet S := zero_mem_hammingDistSet ⟨x, hx⟩
  have hd_pos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
  have hd_le : hammingDist x y ≤ 1 := by
    simpa using (hammingDist_le_card_fintype (x := x) (y := y))
  have hd_eq : hammingDist x y = 1 := by omega
  have h1 : 1 ∈ hammingDistSet S := mem_hammingDistSet.mpr ⟨x, hx, y, hy, hd_eq⟩
  have hsub : ({0, 1} : Finset ℕ) ⊆ hammingDistSet S :=
    insert_subset_iff.mpr ⟨h0, singleton_subset_iff.mpr h1⟩
  have htwo : 2 ≤ (hammingDistSet S).card := by
    simpa using card_le_card hsub
  have htwoR : (2 : ℝ) ≤ ((hammingDistSet S).card : ℝ) := by exact_mod_cast htwo
  linarith

/-- Unconditional dense-tail base case (proved under standard Lean axioms): whenever `1 ≤ n`,
`4 ≤ Fintype.card F`, and `S ⊆ Fin n → F` misses at most `2` vectors of `Fin n → F`, every
distance `0 ≤ d ≤ n` is realized, so `hammingDistSet S = Finset.Icc 0 n` and
`n + 1 = #(hammingDistSet S)`. -/
theorem xu_ge_hammingDistSet_of_dense_tail (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : 4 ≤ Fintype.card F) {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → F))
    (hS : Fintype.card F ^ n - 2 ≤ S.card) :
    hammingDistSet S = Icc 0 n ∧ n + 1 = (hammingDistSet S).card := by
  have hpow4 : 4 ≤ Fintype.card F ^ n := by
    calc
      4 ≤ Fintype.card F := hq
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) hn
  have hSne : S.Nonempty := card_pos.mp (by omega)
  have hcompl : Sᶜ.card ≤ 2 := by
    have hsum : S.card + Sᶜ.card = Fintype.card F ^ n := by
      simp
    omega
  have heq : hammingDistSet S = Icc 0 n := by
    apply Subset.antisymm (by simpa using hammingDistSet_subset_Icc S)
    intro d hd
    rw [mem_Icc] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact zero_mem_hammingDistSet hSne
    · obtain ⟨x, hx⟩ := hSne
      let y : F → (Fin n → F) := fun c i ↦ if i.val < d then x i + c else x i
      have hy_inj : ∀ c₁ c₂ : F, y c₁ = y c₂ → c₁ = c₂ := by
        intro c₁ c₂ hc
        have h0 := congrFun hc ⟨0, hn⟩
        simp only [y, hd_pos, ↓reduceIte] at h0
        exact add_left_cancel h0
      let nz : Finset F := univ.erase 0
      let T : Finset (Fin n → F) := nz.image y
      have hT_card : 3 ≤ T.card := by
        rw [card_image_of_injective _ hy_inj]
        have hnz : nz.card = Fintype.card F - 1 := by
          simp [nz, card_erase_of_mem (mem_univ (0 : F))]
        omega
      have hnot : ¬ T ⊆ Sᶜ := fun hsub ↦ by
        have := (hT_card.trans (card_le_card hsub)).trans hcompl
        omega
      rw [not_subset] at hnot
      obtain ⟨w, hwT, hwSc⟩ := hnot
      rw [mem_compl, not_not] at hwSc
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hwT
      have hc0 : c ≠ 0 := (mem_erase.mp hc).1
      have hdist : hammingDist x (y c) = d := by
        rw [hammingDist]
        have hfilter : (univ.filter fun i : Fin n ↦ x i ≠ y c i) =
            univ.filter fun i : Fin n ↦ i.val < d := by
          ext i
          simp only [mem_filter, mem_univ, true_and, y]
          by_cases hi : i.val < d
          · simp [hi, hc0]
          · simp [hi]
        rw [hfilter]
        refine card_bij (fun i _ ↦ i.val) ?_ ?_ ?_ |>.trans (card_range d)
        · intro i hi
          rw [mem_filter] at hi
          exact mem_range.mpr hi.2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [mem_range] at hk
          exact ⟨⟨k, lt_of_lt_of_le hk hd.2⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
      exact mem_hammingDistSet.mpr ⟨x, hx, y c, hwSc, hdist⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  simp [Nat.card_Icc]

/-- Binary even-weight code sharpness witness (proved under standard Lean axioms): for every
`β < 1`, there exist `n ≥ 1` and `S : Finset (Fin n → ZMod 2)` (namely `evenWeightCode n`) with
`(Fintype.card (ZMod 2) : ℝ) ^ (β * n) ≤ S.card` and `#(hammingDistSet S) < (3 / 4 : ℝ) * n`. -/
theorem exists_evenWeightCode_lt_three_fourths {β : ℝ} (hβ1 : β < 1) :
    ∃ (n : ℕ) (S : Finset (Fin n → ZMod 2)),
      1 ≤ n ∧
      (Fintype.card (ZMod 2) : ℝ) ^ (β * n) ≤ (S.card : ℝ) ∧
      ((hammingDistSet S).card : ℝ) < (3 / 4 : ℝ) * n := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 (1 / (1 - β)))
  have hn4 : (4 : ℝ) < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn_div : 1 / (1 - β) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn1 : 1 ≤ n := by
    have hnat : 4 < n := by exact_mod_cast hn4
    omega
  have hmul : 1 < (1 - β) * (n : ℝ) := (div_lt_iff₀' h1β).mp hn_div
  have hexp : β * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
    linarith
  have hcard_le : (Fintype.card (ZMod 2) : ℝ) ^ (β * (n : ℝ)) ≤
      ((evenWeightCode n).card : ℝ) := by
    rw [ZMod.card, card_evenWeightCode hn1]
    push_cast
    calc
      (2 : ℝ) ^ (β * (n : ℝ)) ≤ (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (n - 1) := Real.rpow_natCast 2 (n - 1)
  have hdist_lt : ((hammingDistSet (evenWeightCode n)).card : ℝ) < (3 / 4 : ℝ) * (n : ℝ) := by
    have hnat_le : (hammingDistSet (evenWeightCode n)).card ≤ n / 2 + 1 :=
      card_hammingDistSet_evenWeightCode_le n
    have hreal_le : ((hammingDistSet (evenWeightCode n)).card : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_le
    have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have hdiv : (n / 2 : ℕ) * 2 ≤ n := Nat.div_mul_le_self n 2
      have hdivR : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast hdiv
      linarith
    push_cast at hreal_le
    linarith
  exact ⟨n, evenWeightCode n, hn1, hcard_le, hdist_lt⟩

/-- Hypothesis-sharpness counterexample (proved under standard Lean axioms):
`PaperLib.Finset.evenWeightCode` refutes the conclusion of `PaperLib.Finset.xu_ge_hammingDistSet`
at `q = 2` (`ZMod 2`) and `α = 3 / 4`, demonstrating that `4 ≤ Fintype.card F` cannot be weakened
to include `F = ZMod 2`. -/
theorem not_xu_ge_hammingDistSet_zmod_two :
    ¬ ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (n : ℕ) (S : Finset (Fin n → ZMod 2)),
        (Fintype.card (ZMod 2) : ℝ) ^ (β * n) ≤ (S.card : ℝ) →
          (3 / 4 : ℝ) * n ≤ ((hammingDistSet S).card : ℝ) := by
  rintro ⟨β, _, hβ1, h⟩
  obtain ⟨n, S, _, hcard, hlt⟩ := exists_evenWeightCode_lt_three_fourths hβ1
  exact not_le_of_gt hlt (h n S hcard)

/-! ### Auxiliary lemmas for the Xu--Ge theorem -/

private lemma exists_beta_for_bounded_q (Q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (F : Type u) [Fintype F] [DecidableEq F], 4 ≤ Fintype.card F → Fintype.card F < Q →
        ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ),
          δ * (n : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (1 - δ) * (n : ℝ) →
            ∀ S : Finset (Fin n → F),
              (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≠ d) →
                (S.card : ℝ) < (Fintype.card F : ℝ) ^ (β * n) := by
  induction Q with
  | zero =>
    exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | succ Q ih =>
    obtain ⟨β₁, hβ₁0, hβ₁1, h₁⟩ := ih
    by_cases hQ4 : 4 ≤ Q
    · obtain ⟨ε, hε0, hεQ, hforb⟩ := exists_exp_bound_of_forbid_dist (by omega : 3 ≤ Q) hδ0 hδ
      have hQ1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
      have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
      have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos hQ1
      have hsub_pos : 0 < (Q : ℝ) - ε := sub_pos.mpr hεQ
      have hlog_lt : Real.log ((Q : ℝ) - ε) < Real.log (Q : ℝ) :=
        Real.log_lt_log hsub_pos (by linarith)
      have hratio_lt : Real.log ((Q : ℝ) - ε) / Real.log (Q : ℝ) < 1 :=
        (div_lt_one hlogQ_pos).mpr hlog_lt
      let βQ : ℝ := max (1 / 2) ((1 + Real.log ((Q : ℝ) - ε) / Real.log (Q : ℝ)) / 2)
      have hβQ1 : βQ < 1 := max_lt (by norm_num) (by linarith)
      have hratio_lt_βQ : Real.log ((Q : ℝ) - ε) / Real.log (Q : ℝ) < βQ :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hsub_lt_rpow : (Q : ℝ) - ε < (Q : ℝ) ^ βQ := by
        have hlog_step : Real.log ((Q : ℝ) - ε) < βQ * Real.log (Q : ℝ) :=
          (div_lt_iff₀ hlogQ_pos).mp hratio_lt_βQ
        rw [Real.rpow_def_of_pos hQpos]
        calc
          (Q : ℝ) - ε = Real.exp (Real.log ((Q : ℝ) - ε)) := (Real.exp_log hsub_pos).symm
          _ < Real.exp (Real.log (Q : ℝ) * βQ) := Real.exp_lt_exp.mpr (by linarith)
      refine ⟨max β₁ βQ, lt_of_lt_of_le hβ₁0 (le_max_left _ _), max_lt hβ₁1 hβQ1, ?_⟩
      intro F _ _ hF4 hFlt n hn d hd_lo hd_hi S hS
      have hFq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card F)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hFlt with hlt | heq
      · refine (h₁ F hF4 hlt n hn d hd_lo hd_hi S hS).trans_le ?_
        exact Real.rpow_le_rpow_of_exponent_le hFq1
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
      · have hbound : (S.card : ℝ) ≤ ((Q : ℝ) - ε) ^ n :=
          hforb F heq n hn d hd_lo hd_hi S hS
        have hpow_lt : ((Q : ℝ) - ε) ^ n < ((Q : ℝ) ^ βQ) ^ n :=
          pow_lt_pow_left₀ hsub_lt_rpow hsub_pos.le (by omega)
        have hrpow_eq : ((Q : ℝ) ^ βQ) ^ n = (Q : ℝ) ^ (βQ * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
        rw [heq]
        refine (hbound.trans_lt (hrpow_eq ▸ hpow_lt)).trans_le ?_
        exact Real.rpow_le_rpow_of_exponent_le (by linarith)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))
    · refine ⟨β₁, hβ₁0, hβ₁1, fun F _ _ hF4 hFlt ↦ ?_⟩
      omega

private lemma exists_beta_small_n {Q₀ N₁ : ℕ} (hQ₀ : 4 ≤ Q₀) (hN₁ : 1 ≤ N₁) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (q n : ℕ), 4 ≤ q → q < Q₀ → 1 ≤ n → n < N₁ →
        ((q : ℝ) ^ n - 1) < (q : ℝ) ^ (β * (n : ℝ)) := by
  have hQ0_gt1 : (1 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 1 < Q₀)
  have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hlogQ_pos : 0 < Real.log (Q₀ : ℝ) := Real.log_pos hQ0_gt1
  have hinv_pos : (0 : ℝ) < 1 / (Q₀ : ℝ) ^ N₁ := by positivity
  have hlog1_pos : 0 < Real.log (1 + 1 / (Q₀ : ℝ) ^ N₁) := Real.log_pos (by linarith)
  let δ₀ : ℝ := Real.log (1 + 1 / (Q₀ : ℝ) ^ N₁) / ((N₁ : ℝ) * Real.log (Q₀ : ℝ))
  have hδ₀_pos : 0 < δ₀ := div_pos hlog1_pos (mul_pos hN1_pos hlogQ_pos)
  let β : ℝ := max (1 / 2) (1 - δ₀)
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hβ1 : β < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨β, hβ0, hβ1, fun q n hq4 hqQ hn1 hnN ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_le : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hqQ.le
  have hn_le : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hnN.le
  have hqn_gt1 : (1 : ℝ) < (q : ℝ) ^ n := one_lt_pow₀ hq_gt1 (by omega)
  have hqn_sub_pos : 0 < (q : ℝ) ^ n - 1 := sub_pos.mpr hqn_gt1
  have h1mβ_le : 1 - β ≤ δ₀ := by
    have : 1 - δ₀ ≤ β := le_max_right _ _
    linarith
  have h1mβ_nonneg : 0 ≤ 1 - β := by linarith
  have hpow_le_Q : (q : ℝ) ^ n ≤ (Q₀ : ℝ) ^ N₁ := by
    calc
      (q : ℝ) ^ n ≤ (Q₀ : ℝ) ^ n := pow_le_pow_left₀ hq_pos.le hq_le n
      _ ≤ (Q₀ : ℝ) ^ N₁ := pow_le_pow_right₀ hQ0_gt1.le hnN.le
  have hrpow_le : (q : ℝ) ^ ((1 - β) * (n : ℝ)) ≤ 1 + 1 / (Q₀ : ℝ) ^ N₁ := by
    calc
      (q : ℝ) ^ ((1 - β) * (n : ℝ))
          ≤ (Q₀ : ℝ) ^ ((1 - β) * (n : ℝ)) :=
            Real.rpow_le_rpow hq_pos.le hq_le (mul_nonneg h1mβ_nonneg (Nat.cast_nonneg n))
      _ ≤ (Q₀ : ℝ) ^ (δ₀ * (N₁ : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hQ0_gt1.le ?_
            exact mul_le_mul h1mβ_le hn_le (Nat.cast_nonneg n) hδ₀_pos.le
      _ = 1 + 1 / (Q₀ : ℝ) ^ N₁ := by
            rw [Real.rpow_def_of_pos hQ0_pos]
            have hexp : Real.log (Q₀ : ℝ) * (δ₀ * (N₁ : ℝ)) =
                Real.log (1 + 1 / (Q₀ : ℝ) ^ N₁) := by
              dsimp only [δ₀]
              field_simp [hN1_pos.ne', hlogQ_pos.ne']
            rw [hexp, Real.exp_log (by linarith)]
  have hfrac_lt : 1 + 1 / (Q₀ : ℝ) ^ N₁ < (q : ℝ) ^ n / ((q : ℝ) ^ n - 1) := by
    have hdiv : 1 / (Q₀ : ℝ) ^ N₁ < 1 / ((q : ℝ) ^ n - 1) :=
      one_div_lt_one_div_of_lt hqn_sub_pos (by linarith)
    have hident : (q : ℝ) ^ n / ((q : ℝ) ^ n - 1) = 1 + 1 / ((q : ℝ) ^ n - 1) := by
      field_simp [hqn_sub_pos.ne']
      ring
    linarith
  have hlt : (q : ℝ) ^ ((1 - β) * (n : ℝ)) < (q : ℝ) ^ n / ((q : ℝ) ^ n - 1) :=
    hrpow_le.trans_lt hfrac_lt
  have hmul_lt : ((q : ℝ) ^ n - 1) * (q : ℝ) ^ ((1 - β) * (n : ℝ)) < (q : ℝ) ^ n :=
    (lt_div_iff₀' hqn_sub_pos).mp hlt
  have hsplit : (q : ℝ) ^ n = (q : ℝ) ^ (β * (n : ℝ)) * (q : ℝ) ^ ((1 - β) * (n : ℝ)) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast]
    congr 1
    ring
  have hmul_lt' : ((q : ℝ) ^ n - 1) * (q : ℝ) ^ ((1 - β) * (n : ℝ)) <
      (q : ℝ) ^ (β * (n : ℝ)) * (q : ℝ) ^ ((1 - β) * (n : ℝ)) :=
    hmul_lt.trans_eq hsplit
  exact lt_of_mul_lt_mul_right hmul_lt' (Real.rpow_pos_of_pos hq_pos _).le

/-! ### Xu--Ge Hamming distance set theorem -/

/-- **Xu--Ge Hamming distance set theorem** (Xu and Ge 2020, *SIAM J. Discrete Math.* 34(4),
2208--2220), proved unconditionally under standard Lean axioms: for every `α ∈ (0, 1)`, there
exists `β ∈ (0, 1)` such that for every finite field `F` with `4 ≤ Fintype.card F`, every length
`n : ℕ`, and every code `S ⊆ Fin n → F` of cardinality at least
`(Fintype.card F : ℝ) ^ (β * n)`, the Hamming distance set `PaperLib.Finset.hammingDistSet S`
has cardinality at least `α * n`. -/
theorem xu_ge_hammingDistSet {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], 4 ≤ Fintype.card F →
        ∀ (n : ℕ) (S : Finset (Fin n → F)),
          (Fintype.card F : ℝ) ^ (β * n) ≤ (S.card : ℝ) →
            α * n ≤ ((hammingDistSet S).card : ℝ) := by
  let β_large : ℝ := (1 + α) / 2
  have hα_lt_βl : α < β_large := by dsimp [β_large]; linarith
  have hβl_lt1 : β_large < 1 := by dsimp [β_large]; linarith
  have hβl0 : 0 < β_large := hα0.trans hα_lt_βl
  obtain ⟨Q₀, hQ₀4, hlarge⟩ :=
    card_hammingDistSet_ge_of_large_alphabet hα_lt_βl
  let δ : ℝ := (1 - α) / 4
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ_half : δ < 1 / 2 := by dsimp [δ]; linarith
  obtain ⟨β_forb, _, hβf1, hforb⟩ := exists_beta_for_bounded_q.{u} Q₀ hδ0 hδ_half
  let N₁ : ℕ := ⌈4 / (1 - α)⌉₊ + 1
  have hN₁1 : 1 ≤ N₁ := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨β_small, _, hβs1, hsmall⟩ := exists_beta_small_n hQ₀4 hN₁1
  let β : ℝ := max β_large (max β_forb β_small)
  have hβ0 : 0 < β := lt_of_lt_of_le hβl0 (le_max_left _ _)
  have hβ1 : β < 1 := max_lt hβl_lt1 (max_lt hβf1 hβs1)
  refine ⟨β, hβ0, hβ1, fun F _ _ _ hq n S hS ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card F)
  by_cases hQ : Q₀ ≤ Fintype.card F
  · have hS' : (Fintype.card F : ℝ) ^ (β_large * (n : ℝ)) ≤ (S.card : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hq1
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))).trans hS
    exact hlarge F hQ n S hS'
  · have hq_lt : Fintype.card F < Q₀ := not_le.mp hQ
    by_cases hn_big : N₁ ≤ n
    · by_contra hlt
      push Not at hlt
      let a : ℕ := ⌈δ * (n : ℝ)⌉₊
      let b : ℕ := ⌊(1 - δ) * (n : ℝ)⌋₊
      have ha_ge : δ * (n : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
      have ha_lt : (a : ℝ) < δ * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hδ0.le (Nat.cast_nonneg n))
      have hb_le : (b : ℝ) ≤ (1 - δ) * (n : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      have hb_gt : (1 - δ) * (n : ℝ) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
      have hn_real : 4 / (1 - α) < (n : ℝ) := by
        have hceil : 4 / (1 - α) ≤ (⌈4 / (1 - α)⌉₊ : ℝ) := Nat.le_ceil _
        have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
        dsimp only [N₁] at hN1_le
        push_cast at hN1_le
        linarith
      have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα1
      have h4_lt : 4 < (1 - α) * (n : ℝ) := (div_lt_iff₀' h1mα_pos).mp hn_real
      have hgap : α * (n : ℝ) < (b : ℝ) + 1 - (a : ℝ) := by
        dsimp only [δ] at ha_lt hb_gt
        linarith
      have hab : a ≤ b := by
        have hba : (a : ℝ) < (b : ℝ) + 1 := by
          have : 0 < α * (n : ℝ) := mul_pos hα0 (Nat.cast_pos.mpr hn_pos)
          linarith
        have hnat : a < b + 1 := by exact_mod_cast hba
        omega
      have hcard_Icc : ((Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one]
      have hcard_lt : (hammingDistSet S).card < (Icc a b).card := by
        exact_mod_cast (hlt.trans (hcard_Icc ▸ hgap))
      have hnot_sub : ¬ Icc a b ⊆ hammingDistSet S := fun hsub ↦
        not_le_of_gt hcard_lt (card_le_card hsub)
      rw [not_subset] at hnot_sub
      obtain ⟨d, hd_Icc, hd_not⟩ := hnot_sub
      rw [mem_Icc] at hd_Icc
      have hd_lo : δ * (n : ℝ) ≤ (d : ℝ) := ha_ge.trans (by exact_mod_cast hd_Icc.1)
      have hd_hi : (d : ℝ) ≤ (1 - δ) * (n : ℝ) :=
        (by exact_mod_cast hd_Icc.2 : (d : ℝ) ≤ (b : ℝ)).trans hb_le
      have havoid : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≠ d := fun x hx y hy heq ↦
        hd_not (mem_hammingDistSet.mpr ⟨x, hx, y, hy, heq⟩)
      have hcard_forb : (S.card : ℝ) < (Fintype.card F : ℝ) ^ (β_forb * (n : ℝ)) :=
        hforb F hq hq_lt n hn_pos d hd_lo hd_hi S havoid
      have hβf_le : β_forb ≤ β := (le_max_left _ _).trans (le_max_right _ _)
      have hpow_le : (Fintype.card F : ℝ) ^ (β_forb * (n : ℝ)) ≤
          (Fintype.card F : ℝ) ^ (β * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1
          (mul_le_mul_of_nonneg_right hβf_le (Nat.cast_nonneg n))
      exact not_lt_of_ge hS (hcard_forb.trans_le hpow_le)
    · have hn_lt : n < N₁ := not_le.mp hn_big
      have hβs_le : β_small ≤ β := (le_max_right _ _).trans (le_max_right _ _)
      have hlt_S : ((Fintype.card F : ℝ) ^ n - 1) < (S.card : ℝ) := by
        calc
          (Fintype.card F : ℝ) ^ n - 1
              < (Fintype.card F : ℝ) ^ (β_small * (n : ℝ)) :=
                hsmall (Fintype.card F) n hq hq_lt hn_pos hn_lt
          _ ≤ (Fintype.card F : ℝ) ^ (β * (n : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hq1
                  (mul_le_mul_of_nonneg_right hβs_le (Nat.cast_nonneg n))
          _ ≤ (S.card : ℝ) := hS
      have hS_ge : Fintype.card F ^ n ≤ S.card := by
        have hlt_nat : Fintype.card F ^ n - 1 < S.card := by
          have h1 : 1 ≤ Fintype.card F ^ n := one_le_pow₀ (by omega)
          have hcast : ((Fintype.card F ^ n - 1 : ℕ) : ℝ) < (S.card : ℝ) := by
            rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
            exact hlt_S
          exact_mod_cast hcast
        omega
      have hdense := xu_ge_hammingDistSet_of_dense_tail F hq hn_pos S
        (Nat.sub_le_of_le_add (hS_ge.trans (Nat.le_add_right _ _)))
      have hcard_eq : ((hammingDistSet S).card : ℝ) = (n : ℝ) + 1 := by
        exact_mod_cast hdense.2.symm
      rw [hcard_eq]
      nlinarith

/-! ### Corollaries and coordinate transport -/

/-- Transport of `PaperLib.Finset.xu_ge_hammingDistSet` from `Fin n` to an arbitrary finite
coordinate index type `[Fintype ι]`. -/
theorem xu_ge_hammingDistSet_fintype {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], 4 ≤ Fintype.card F →
        ∀ {ι : Type v} [Fintype ι] (S : Finset (ι → F)),
          (Fintype.card F : ℝ) ^ (β * Fintype.card ι) ≤ (S.card : ℝ) →
            α * Fintype.card ι ≤ ((hammingDistSet S).card : ℝ) := by
  obtain ⟨β, hβ0, hβ1, h⟩ := xu_ge_hammingDistSet hα0 hα1
  refine ⟨β, hβ0, hβ1, fun F _ _ _ hq ι _ S hS ↦ ?_⟩
  let n : ℕ := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let S' : Finset (Fin n → F) := S.image fun x j ↦ x (e j)
  have hcard : S'.card = S.card :=
    card_image_of_injective S fun x y hxy ↦ funext fun i ↦ by
      have hi := congrFun hxy (e.symm i)
      simpa only [Equiv.apply_symm_apply] using hi
  have hdist : hammingDistSet S' = hammingDistSet S := hammingDistSet_image_equiv S e
  rw [← hdist]
  rw [← hcard] at hS
  exact h F hq n S' hS

/-- Nonzero-distance corollary of `PaperLib.Finset.xu_ge_hammingDistSet`: since
`4 ≤ Fintype.card F` forces `0 < S.card` (hence `S.Nonempty`),
`PaperLib.Finset.hammingPosDistSet S` contains at least `α * n - 1` distinct positive
distances. -/
theorem xu_ge_hammingPosDistSet {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], 4 ≤ Fintype.card F →
        ∀ (n : ℕ) (S : Finset (Fin n → F)),
          (Fintype.card F : ℝ) ^ (β * n) ≤ (S.card : ℝ) →
            S.Nonempty ∧ α * n - 1 ≤ ((hammingPosDistSet S).card : ℝ) := by
  obtain ⟨β, hβ0, hβ1, h⟩ := xu_ge_hammingDistSet hα0 hα1
  refine ⟨β, hβ0, hβ1, fun F _ _ _ hq n S hS ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card F)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    (Real.rpow_pos_of_pos hq_pos (β * n)).trans_le hS
  have hSne : S.Nonempty := card_pos.mp (by exact_mod_cast hS_pos)
  have hmain := h F hq n S hS
  rw [card_hammingDistSet_eq_card_hammingPosDistSet_add_one hSne, Nat.cast_add, Nat.cast_one]
    at hmain
  exact ⟨hSne, by linarith⟩

end PaperLib.Finset
