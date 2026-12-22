/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.HypergraphPolynomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.Concentration.HypergraphPolynomial.Moments
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Uniform Subset Comparison, Hypergraph Upper Tails, and Sharpness Witnesses

This module compares monotone nonnegative set observables on uniform fixed-size subsets against
independent Bernoulli product expectations
(`ProbabilityTheory.uniformSubset_expectation_le_two_mul_bernoulli`) with sharp comparison
constant `2`, derives the `(log n) ^ k` uniform `t`-subset hypergraph polynomial upper-tail bounds
(`ProbabilityTheory.uniformSubset_hypergraphPoly_tail` and
`ProbabilityTheory.uniformSubset_hypergraphPoly_tail_of_pos`), and provides concrete non-vacuity
and sharpness witnesses (`ProbabilityTheory.exists_hypergraphPoly_kimVu_witness`,
`ProbabilityTheory.not_kimVu_rpow_half_of_pos`, `ProbabilityTheory.not_setBern_half_const`),
all proved unconditionally under standard Lean axioms.

## Main results

- `ProbabilityTheory.uniformSubset_expectation_le_two_mul_bernoulli`: comparison between uniform
  `t`-subset average and `2 * E_{Ber(p)}[f]` for `p > 16 / n` and `t ≤ p * n / 2`.
- `ProbabilityTheory.uniformSubset_hypergraphPoly_tail`,
  `ProbabilityTheory.uniformSubset_hypergraphPoly_tail_of_pos`: uniform `t`-subset hypergraph
  polynomial upper-tail bounds with `(log n) ^ k`.
- `ProbabilityTheory.exists_hypergraphPoly_kimVu_witness`: concrete non-degenerate `Fin 3`
  triangle witness.
- `ProbabilityTheory.not_kimVu_rpow_half_of_pos`, `ProbabilityTheory.not_setBern_half_const`:
  sharpness counterexamples refuting `lam ^ (k / 2)` and constants `c ≤ 1`.

## References

- J. H. Kim and V. H. Vu, *Concentration of multivariate polynomials and its applications*,
  Combinatorica (2000).
- W. Schudy and M. Sviridenko, *Concentration and moment inequalities for polynomials of
  independent random variables*, Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on
  Discrete Algorithms (SODA, 2012).
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), ISBN 978-0-19-953525-5,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* Jop Briët, Davi Castro-Silva, *On the threshold for Szemer\'edi's theorem with random
  differences*, arXiv:2304.03234 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 4. Uniform Subset Comparison and Hypergraph Tail Bounds -/

section UniformSubsetComparison

private lemma integral_set_bernoulli_eq_sum {V : Type*} [Fintype V]
    (f : Finset V → ℝ) (p : unitInterval) :
    ∫ x : V → ℕ, f (Finset.univ.filter fun v ↦ x v = 1)
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (Fintype.card V - i) *
          ∑ S ∈ (Finset.univ : Finset V).powersetCard i, f S := by
  classical
  let P := Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))
  let Φ : (V → ℕ) → Finset V := fun x ↦ Finset.univ.filter fun v ↦ x v = 1
  let ind (S : Finset V) (v : V) (y : ℕ) : ℝ :=
    if v ∈ S then (if y = 1 then 1 else 0) else (if y = 0 then 1 else 0)
  have hpt : ∀ᵐ x ∂P,
      f (Φ x) = ∑ S : Finset V, (∏ v : V, ind S v (x v)) * f S := by
    filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
    have hind : ∀ S : Finset V, (∏ v : V, ind S v (x v)) = if Φ x = S then 1 else 0 := fun S ↦ by
      by_cases hS : Φ x = S
      · rw [ite_eq_left hS]
        refine Finset.prod_eq_one fun v _ ↦ ?_
        have hmem : v ∈ S ↔ x v = 1 := by rw [← hS]; simp [Φ]
        dsimp [ind]
        split_ifs with hv h1 h0
        · rfl
        · exact absurd (hmem.mp hv) h1
        · rfl
        · rcases hx v with h | h
          · exact absurd h h0
          · exact absurd (hmem.mpr h) hv
      · rw [ite_eq_right hS]
        have hne : ∃ v : V, (v ∈ S ↔ x v ≠ 1) := by
          by_contra hall; push Not at hall; apply hS
          ext v; simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]; have := hall v; tauto
        obtain ⟨v₀, hv₀⟩ := hne
        refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
        dsimp [ind]
        by_cases hmem : v₀ ∈ S
        · rw [ite_eq_left hmem, ite_eq_right (hv₀.mp hmem)]
        · have h1 : x v₀ = 1 := by by_contra hne1; exact hmem (hv₀.mpr hne1)
          rw [ite_eq_right hmem, ite_eq_right (by omega : x v₀ ≠ 0)]
    simp only [hind, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hint : ∀ S ∈ (Finset.univ : Finset (Finset V)),
      Integrable (fun x : V → ℕ ↦ (∏ v : V, ind S v (x v)) * f S) P := fun S _ ↦ by
    refine Integrable.mul_const (Integrable.of_bound ?_ 1 ?_) _
    · exact (Finset.measurable_prod _ fun v _ ↦
        (Measurable.of_discrete (f := ind S v)).comp (measurable_pi_apply v)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun v _ ↦ by
        rw [abs_le]; dsimp [ind]; split_ifs <;> norm_num
  rw [integral_congr_ae hpt, integral_finsetSum _ hint]
  have hterm : ∀ S : Finset V,
      ∫ x : V → ℕ, (∏ v : V, ind S v (x v)) * f S ∂P =
        (p : ℝ) ^ #S * (1 - (p : ℝ)) ^ (Fintype.card V - #S) * f S := fun S ↦ by
    rw [integral_mul_const, integral_fintype_prod_eq_prod (ind S)]
    have hcoord : ∀ v : V, ∫ y : ℕ, ind S v y ∂Ber((1 : ℕ), 0, p) =
        if v ∈ S then (p : ℝ) else 1 - (p : ℝ) := fun v ↦ by
      rw [integral_bernoulliMeasure]
      by_cases hv : v ∈ S <;> simp [ind, hv]
    simp_rw [hcoord, Finset.prod_ite, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    congr 2
    rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
  simp_rw [hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset V))) (t := Finset.range (Fintype.card V + 1))
    (g := Finset.card) (f := fun S ↦ (p : ℝ) ^ #S * (1 - (p : ℝ)) ^ (Fintype.card V - #S) * f S)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ : Finset (Finset V)).filter (fun S ↦ #S = i) =
      (Finset.univ : Finset V).powersetCard i := by ext S; simp
  rw [hfilt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

private lemma powersetCard_avg_mono {V : Type*} [Fintype V]
    {f : Finset V → ℝ} (hf : Monotone f) {t i : ℕ} (hti : t ≤ i) (hi : i ≤ Fintype.card V) :
    (Nat.choose (Fintype.card V) t : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard t, f S ≤
      (Nat.choose (Fintype.card V) i : ℝ)⁻¹ *
        ∑ T ∈ (Finset.univ : Finset V).powersetCard i, f T := by
  classical
  let U : Finset V := Finset.univ
  have hU : #U = Fintype.card V := Finset.card_univ
  have hcnt1 : ∀ S ∈ U.powersetCard t,
      #((U.powersetCard i).filter (fun T ↦ S ⊆ T)) = (Fintype.card V - t).choose (i - t) :=
    fun S hS ↦ by
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hSc⟩
    have hcard_sdiff : #(U \ S) = Fintype.card V - t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), hU, hSc]
    rw [← hcard_sdiff, ← Finset.card_powersetCard (i - t) (U \ S)]
    refine Finset.card_bij (fun T _ ↦ T \ S) ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTi, hST⟩
      rcases Finset.mem_powersetCard.mp hTi with ⟨hTU, hTc⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hTU le_rfl, by
        rw [Finset.card_sdiff_of_subset hST, hTc, hSc]⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h1 := (Finset.mem_filter.mp hT₁).2
      have h2 := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
    · intro R hR
      rcases Finset.mem_powersetCard.mp hR with ⟨hRU, hRc⟩
      have hdisj : Disjoint S R :=
        Finset.disjoint_left.mpr fun x hxS hxR ↦ (Finset.mem_sdiff.mp (hRU hxR)).2 hxS
      refine ⟨S ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (Finset.subset_univ S) (hRU.trans Finset.sdiff_subset), by
          rw [Finset.card_union_of_disjoint hdisj, hSc, hRc]; omega⟩,
        Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩
  have hcnt2 : ∀ T ∈ U.powersetCard i,
      #((U.powersetCard t).filter (fun S ↦ S ⊆ T)) = i.choose t := fun T hT ↦ by
    rcases Finset.mem_powersetCard.mp hT with ⟨_, hTc⟩
    have hfilt : (U.powersetCard t).filter (fun S ↦ S ⊆ T) = T.powersetCard t := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hSc⟩, hST⟩ ↦ ⟨hST, hSc⟩,
        fun ⟨hST, hSc⟩ ↦ ⟨⟨Finset.subset_univ S, hSc⟩, hST⟩⟩
    rw [hfilt, Finset.card_powersetCard, hTc]
  have hdbl :
      ((Fintype.card V - t).choose (i - t) : ℝ) * ∑ S ∈ U.powersetCard t, f S ≤
        (i.choose t : ℝ) * ∑ T ∈ U.powersetCard i, f T := by
    have hlhs : ((Fintype.card V - t).choose (i - t) : ℝ) * ∑ S ∈ U.powersetCard t, f S =
        ∑ S ∈ U.powersetCard t, ∑ _T ∈ (U.powersetCard i).filter (fun T ↦ S ⊆ T), f S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS ↦ by rw [Finset.sum_const, nsmul_eq_mul, hcnt1 S hS]
    have hle : ∑ S ∈ U.powersetCard t, ∑ _T ∈ (U.powersetCard i).filter (fun T ↦ S ⊆ T), f S ≤
        ∑ S ∈ U.powersetCard t, ∑ T ∈ (U.powersetCard i).filter (fun T ↦ S ⊆ T), f T :=
      Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T hT ↦ hf (Finset.mem_filter.mp hT).2
    have hswap :
        ∑ S ∈ U.powersetCard t, ∑ T ∈ (U.powersetCard i).filter (fun T ↦ S ⊆ T), f T =
          ∑ T ∈ U.powersetCard i, ∑ _S ∈ (U.powersetCard t).filter (fun S ↦ S ⊆ T), f T := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have hrhs : ∑ T ∈ U.powersetCard i, ∑ _S ∈ (U.powersetCard t).filter (fun S ↦ S ⊆ T), f T =
        (i.choose t : ℝ) * ∑ T ∈ U.powersetCard i, f T := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T hT ↦ by rw [Finset.sum_const, nsmul_eq_mul, hcnt2 T hT]
    linarith
  have hbinom_r : ((Fintype.card V).choose i : ℝ) * (i.choose t : ℝ) =
      ((Fintype.card V).choose t : ℝ) * ((Fintype.card V - t).choose (i - t) : ℝ) := by
    exact_mod_cast Nat.choose_mul hti
  have hpos_t : (0 : ℝ) < (Fintype.card V).choose t :=
    Nat.cast_pos.mpr (Nat.choose_pos (hti.trans hi))
  have hpos_i : (0 : ℝ) < (Fintype.card V).choose i := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hpos_diff : (0 : ℝ) < (Fintype.card V - t).choose (i - t) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hi t))
  rw [inv_mul_le_iff₀ hpos_t]
  have hmul : ((Fintype.card V - t).choose (i - t) : ℝ) * ∑ S ∈ U.powersetCard t, f S ≤
      ((Fintype.card V - t).choose (i - t) : ℝ) *
        (((Fintype.card V).choose t : ℝ) *
          (((Fintype.card V).choose i : ℝ)⁻¹ * ∑ T ∈ U.powersetCard i, f T)) := by
    calc ((Fintype.card V - t).choose (i - t) : ℝ) * ∑ S ∈ U.powersetCard t, f S
        ≤ (i.choose t : ℝ) * ∑ T ∈ U.powersetCard i, f T := hdbl
      _ = (((Fintype.card V).choose i : ℝ) * (i.choose t : ℝ)) *
            (((Fintype.card V).choose i : ℝ)⁻¹ * ∑ T ∈ U.powersetCard i, f T) := by
          field_simp [hpos_i.ne']
      _ = ((Fintype.card V - t).choose (i - t) : ℝ) *
            (((Fintype.card V).choose t : ℝ) *
              (((Fintype.card V).choose i : ℝ)⁻¹ * ∑ T ∈ U.powersetCard i, f T)) := by
          rw [hbinom_r]; ring
  exact le_of_mul_le_mul_left hmul hpos_diff

/-- **Uniform subset expectation vs. Bernoulli product expectation**: for any monotone nonnegative
observable `f : Finset V → ℝ`, `16 / n < p`, and `t ≤ p * n / 2` (`t ≤ n`), the uniform
`t`-subset average of `f` is at most `2` times the `Ber(p)^V` product expectation. -/
theorem uniformSubset_expectation_le_two_mul_bernoulli {V : Type*} [Fintype V]
    {f : Finset V → ℝ} (hf0 : ∀ S, 0 ≤ f S) (hf_mono : Monotone f) (p : unitInterval)
    (hp_low : 16 / (Fintype.card V : ℝ) < (p : ℝ))
    {t : ℕ} (ht : (t : ℝ) ≤ (p : ℝ) * (Fintype.card V : ℝ) / 2) (htn : t ≤ Fintype.card V) :
    ((Nat.choose (Fintype.card V) t : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard t, f S) ≤
      2 * ∫ x : V → ℕ, f (Finset.univ.filter fun v ↦ x v = 1)
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) := by
  let n : ℕ := Fintype.card V
  let avg (i : ℕ) : ℝ := (n.choose i : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset V).powersetCard i, f S
  have havg_nn : ∀ i, 0 ≤ avg i := fun i ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun S _ ↦ hf0 S)
  have hint := integral_set_bernoulli_eq_sum f p
  have hrewrite :
      ∑ i ∈ Finset.range (n + 1),
          (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i) *
            ∑ S ∈ (Finset.univ : Finset V).powersetCard i, f S =
        ∑ i ∈ Finset.range (n + 1),
          ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) * avg i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (n.choose i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hin)).ne'
    dsimp [avg]; field_simp [hch]
  rw [hrewrite] at hint
  have htail_ge :
      (∑ i ∈ Finset.Icc t n,
          (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) * avg t ≤
        ∫ x : V → ℕ, f (Finset.univ.filter fun v ↦ x v = 1)
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) := by
    rw [hint]
    have hIcc_sub : Finset.Icc t n ⊆ Finset.range (n + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
    have hterm_nn : ∀ i ∈ Finset.range (n + 1),
        0 ≤ ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) * avg i := fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) _))
        (pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) _)) (havg_nn i)
    calc (∑ i ∈ Finset.Icc t n,
            (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) * avg t
        = ∑ i ∈ Finset.Icc t n,
            ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) * avg t :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ Finset.Icc t n,
            ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) * avg i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rcases Finset.mem_Icc.mp hi with ⟨hti, hin⟩
          exact mul_le_mul_of_nonneg_left (powersetCard_avg_mono hf_mono hti hin)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) _))
              (pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) _))
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)) * avg i :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun i hi _ ↦ hterm_nn i hi
  have hsum_univ :
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i) = 1 := by
    calc ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i)
        = ∑ i ∈ Finset.range (n + 1),
            (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i) * (n.choose i : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((p : ℝ) + (1 - (p : ℝ))) ^ n := (add_pow (p : ℝ) (1 - (p : ℝ)) n).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hprob_ge : (1 / 2 : ℝ) ≤
      ∑ i ∈ Finset.Icc t n, (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hIcc_eq : Finset.Icc 0 n = Finset.range (n + 1) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]; omega
      rw [hIcc_eq, hsum_univ]; norm_num
    · have hn_pos : 0 < n := lt_of_lt_of_le ht_pos htn
      have hp_mul : 16 < (p : ℝ) * n := (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hp_low
      have hsplit : Finset.range (n + 1) = Finset.range t ∪ Finset.Icc t n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range t) (Finset.Icc t n) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
          rw [Finset.mem_range] at hi1; rw [Finset.mem_Icc] at hi2; omega
      have hsum_split := Finset.sum_union hdisj (f := fun i ↦
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i))
      rw [← hsplit, hsum_univ] at hsum_split
      have hlow_eq :
          ∑ i ∈ Finset.range t, (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i) =
            Bin(n, p).real (Set.Iic (t - 1)) := by
        have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel ht_pos
        rw [binomial_real_Iic_eq_sum n (t - 1) p, ht1]
      have hset_sub : Set.Iic (t - 1) ⊆ {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * n)} :=
        fun k hk ↦ by
        have hk_le : k ≤ t - 1 := hk
        have hk_lt : (k : ℝ) ≤ t := by exact_mod_cast hk_le.trans (Nat.sub_le t 1)
        have h1 : (t : ℝ) ≤ (1 - 1 / 2 : ℝ) * ((p : ℝ) * n) := by
          change (t : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * (Fintype.card V : ℝ)); linarith
        exact hk_lt.trans h1
      have hchern := binomial_real_le_one_sub_mul_le_exp n p (δ := 1 / 2) (by norm_num)
      have hexp_lt : Real.exp (-((p : ℝ) * n) * (1 / 2) ^ 2 / 2) < 1 / 2 := by
        have hlt2 : -((p : ℝ) * n) * (1 / 2) ^ 2 / 2 < -2 := by linarith
        have h4 : (4 : ℝ) < Real.exp 2 := by
          have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h1.le h1 (by norm_num) (Real.exp_pos 1)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have hinv : Real.exp (-2) < 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_lt_inv₀ (Real.exp_pos 2) two_pos |>.mpr (by linarith)
        exact (Real.exp_lt_exp.mpr hlt2).trans hinv
      have hlow_le : Bin(n, p).real (Set.Iic (t - 1)) ≤ 1 / 2 :=
        ((measureReal_mono hset_sub).trans hchern).trans hexp_lt.le
      linarith
  have hhalf : (1 / 2 : ℝ) * avg t ≤
      ∫ x : V → ℕ, f (Finset.univ.filter fun v ↦ x v = 1)
        ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) :=
    (mul_le_mul_of_nonneg_right hprob_ge (havg_nn t)).trans htail_ge
  change avg t ≤ _
  linarith

/-- **Uniform `t`-subset hypergraph polynomial upper-tail bound** (strict threshold): for every
`k : ℕ`, there exist `C, C' > 0` depending only on `k` such that for any multi-hypergraph `H` on
`V` (`#V ≥ 2`, `H.verts = Finset.univ`) of edge size at most `k` with nonnegative edge weights `w`,
`p ∈ (16 / #V, 1)`, and `t ≤ p * #V / 2`, the uniform `t`-subset fraction with
`f(S) > C * (log #V) ^ k * maxPolyExp H w p` is at most `C' / (#V) ^ 4`. -/
theorem uniformSubset_hypergraphPoly_tail :
    ∀ k : ℕ, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ {V E : Type*} [Fintype V] [DecidableEq V]
        (H : MultiHypergraph V E) (w : E → ℝ),
        (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ k) →
        H.verts = Finset.univ → 2 ≤ Fintype.card V →
        ∀ (p : unitInterval), 16 / (Fintype.card V : ℝ) < (p : ℝ) → (p : ℝ) < 1 →
        ∀ {t : ℕ}, (t : ℝ) ≤ (p : ℝ) * (Fintype.card V : ℝ) / 2 →
        ((Nat.choose (Fintype.card V) t : ℝ)⁻¹ *
          ((Finset.univ.powersetCard t).filter fun S ↦
            C * (Real.log (Fintype.card V)) ^ k * maxPolyExp H w p <
              hypergraphPoly H w (fun v ↦ if v ∈ S then 1 else 0)).card : ℝ) ≤
          C' / (Fintype.card V : ℝ) ^ 4 := by
  intro k
  obtain ⟨Ckv, Ckv', hCkv, hCkv', hkv⟩ := hypergraphPoly_kimVu_concentration k
  let C : ℝ := 1 + (Real.log 2) ^ (-((k : ℤ))) + Ckv * (3 + (k : ℝ)) ^ k
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < C := by positivity
  refine ⟨C, 2 * Ckv', hC, mul_pos two_pos hCkv', ?_⟩
  intro V E _ _ H w hw hk hverts hn2 p hp_low hp_high t ht
  let n : ℕ := Fintype.card V
  have htn : t ≤ n := by
    have hlt : (t : ℝ) ≤ n := by
      calc (t : ℝ) ≤ (p : ℝ) * n / 2 := ht
        _ ≤ 1 * n / 2 := by gcongr
        _ ≤ n := by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    exact_mod_cast hlt
  let μ : ℝ := maxPolyExp H w p
  let μ' : ℝ := maxDerivExp H w p
  let μ₀ : ℝ := hypergraphPolyPartialExp H w p ∅
  let f_ind : Finset V → ℝ := fun S ↦
    if C * (Real.log n) ^ k * μ < hypergraphPoly H w (fun v ↦ if v ∈ S then 1 else 0)
    then 1 else 0
  have hf0 : ∀ S, 0 ≤ f_ind S := fun S ↦ by dsimp [f_ind]; split_ifs <;> norm_num
  have hf_mono : Monotone f_ind := fun S T hST ↦ by
    dsimp [f_ind]
    split_ifs with hS hT hT
    · exact le_rfl
    · exfalso; apply hT
      refine hS.trans_le (hypergraphPoly_mono hw (fun v ↦ by split_ifs <;> norm_num) fun v ↦ ?_)
      split_ifs with hvS hvT
      · exact le_rfl
      · exact absurd (hST hvS) hvT
      · norm_num
      · exact le_rfl
    · norm_num
    · exact le_rfl
  have hLHS :
      ((n.choose t : ℝ)⁻¹ *
          ((Finset.univ.powersetCard t).filter fun S ↦
            C * (Real.log n) ^ k * μ <
              hypergraphPoly H w (fun v ↦ if v ∈ S then 1 else 0)).card : ℝ) =
        (n.choose t : ℝ)⁻¹ * ∑ S ∈ (Finset.univ : Finset V).powersetCard t, f_ind S := by
    congr 1; simp_rw [f_ind, Finset.sum_boole]
  rw [hLHS]
  refine (uniformSubset_expectation_le_two_mul_bernoulli hf0 hf_mono p hp_low ht htn).trans
    ?_
  let P := Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p))
  have hlog_n_ge : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_n_pos : 0 < Real.log n := lt_of_lt_of_le hlog2 hlog_n_ge
  let lam : ℝ := (3 + (k : ℝ)) * Real.log n
  have hlam : 1 < lam := by
    have hexp1 : Real.exp 1 < 8 := by have := Real.exp_one_lt_d9; linarith
    have hlog8 : 1 < Real.log 8 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp1
    have h3log2 : 1 < 3 * Real.log 2 := by
      have hpow : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
      linarith
    calc (1 : ℝ) < 3 * Real.log 2 := h3log2
      _ ≤ (3 + (k : ℝ)) * Real.log n := by
          gcongr
          linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hmeas_eq :
      ∫ x : V → ℕ, f_ind (Finset.univ.filter fun v ↦ x v = 1) ∂P =
        P.real {x : V → ℕ | C * (Real.log n) ^ k * μ < hypergraphPoly H w (fun v ↦ (x v : ℝ))} := by
    have hae : ∀ᵐ x ∂P, f_ind (Finset.univ.filter fun v ↦ x v = 1) =
        ({x : V → ℕ | C * (Real.log n) ^ k * μ <
          hypergraphPoly H w (fun v ↦ (x v : ℝ))} : Set (V → ℕ)).indicator (fun _ ↦ 1) x := by
      filter_upwards [ae_zero_or_one_berPi (V := V) p] with x hx
      have hvec : (fun v ↦ if v ∈ Finset.univ.filter (fun v ↦ x v = 1) then (1 : ℝ) else 0) =
          fun v ↦ (x v : ℝ) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx v with h0 | h1
        · simp [h0]
        · simp [h1]
      simp only [f_ind, Set.indicator_apply, Set.mem_ofPred_eq, hvec]
    have hm : MeasurableSet {x : V → ℕ |
        C * (Real.log n) ^ k * μ < hypergraphPoly H w (fun v ↦ (x v : ℝ))} := by
      refine measurableSet_lt measurable_const ?_
      simpa only [hypergraphPolyPartial_empty] using measurable_hypergraphPolyPartial H w ∅
    rw [integral_congr_ae hae, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def]
  rw [hmeas_eq]
  have hp_pos : 0 < (p : ℝ) := lt_trans (by positivity) hp_low
  by_cases hμ : μ = 0
  · have hw0 : ∀ e ∈ H.edges, w e = 0 := fun e he ↦ by
      have h0 : hypergraphPolyPartialExp H w p ∅ ≤ 0 := by
        simpa [μ, hμ] using hypergraphPolyPartialExp_le_maxPolyExp p ∅ hw
      have hle : w e * (p : ℝ) ^ #(H.inc e) ≤ hypergraphPolyPartialExp H w p ∅ := by
        rw [hypergraphPolyPartialExp_def,
          Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _)]
        simp_rw [Finset.sdiff_empty]
        exact Finset.single_le_sum (f := fun e' ↦ w e' * (p : ℝ) ^ #(H.inc e'))
          (fun e' he' ↦ mul_nonneg (hw e' he') (pow_nonneg hp_pos.le #(H.inc e'))) he
      have heq0 : w e * (p : ℝ) ^ #(H.inc e) = 0 :=
        le_antisymm (hle.trans h0) (mul_nonneg (hw e he) (pow_nonneg hp_pos.le #(H.inc e)))
      exact (mul_eq_zero.mp heq0).resolve_right (pow_pos hp_pos _).ne'
    have hempty : {x : V → ℕ | C * (Real.log n) ^ k * μ <
        hypergraphPoly H w (fun v ↦ (x v : ℝ))} = ∅ := by
      ext x
      have hf_zero : hypergraphPoly H w (fun v ↦ (x v : ℝ)) = 0 := by
        rw [hypergraphPoly_def]; exact Finset.sum_eq_zero fun e he ↦ by rw [hw0 e he, zero_mul]
      simp [hμ, hf_zero]
    rw [hempty, measureReal_empty, mul_zero]; positivity
  · have hμ_pos : 0 < μ := lt_of_le_of_ne (maxPolyExp_nonneg p hw) (Ne.symm hμ)
    have hμ0_le : μ₀ ≤ μ := hypergraphPolyPartialExp_le_maxPolyExp p ∅ hw
    have hsqrt_le : Real.sqrt (μ * μ') ≤ μ := by
      calc Real.sqrt (μ * μ') ≤ Real.sqrt (μ ^ 2) :=
          Real.sqrt_le_sqrt (by
            rw [sq]; exact mul_le_mul_of_nonneg_left (maxDerivExp_le_maxPolyExp p hw) hμ_pos.le)
        _ = μ := Real.sqrt_sq hμ_pos.le
    have hthr_le : μ₀ + Ckv * lam ^ k * Real.sqrt (μ * μ') ≤ C * (Real.log n) ^ k * μ := by
      have h1_le : 1 ≤ (Real.log 2) ^ (-((k : ℤ))) * (Real.log n) ^ k := by
        rw [zpow_neg, zpow_natCast, inv_mul_eq_div, one_le_div (pow_pos hlog2 k)]
        exact pow_le_pow_left₀ hlog2.le hlog_n_ge k
      have hlam_pow : lam ^ k = (3 + (k : ℝ)) ^ k * (Real.log n) ^ k := mul_pow _ _ k
      calc μ₀ + Ckv * lam ^ k * Real.sqrt (μ * μ')
          ≤ μ + Ckv * ((3 + (k : ℝ)) ^ k * (Real.log n) ^ k) * μ := by rw [hlam_pow]; gcongr
        _ = (1 + Ckv * (3 + (k : ℝ)) ^ k * (Real.log n) ^ k) * μ := by ring
        _ ≤ ((Real.log 2) ^ (-((k : ℤ))) * (Real.log n) ^ k +
              Ckv * (3 + (k : ℝ)) ^ k * (Real.log n) ^ k) * μ := by gcongr
        _ ≤ C * (Real.log n) ^ k * μ := by dsimp [C]; nlinarith [pow_pos hlog_n_pos k]
    have hsub :
        {x : V → ℕ | C * (Real.log n) ^ k * μ < hypergraphPoly H w (fun v ↦ (x v : ℝ))} ⊆
          {x : V → ℕ | Ckv * lam ^ k * Real.sqrt (μ * μ') <
            |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - μ₀|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact (by linarith : Ckv * lam ^ k * Real.sqrt (μ * μ') <
        hypergraphPoly H w (fun v ↦ (x v : ℝ)) - μ₀).trans_le (le_abs_self _)
    have htail := (measureReal_mono hsub).trans (hkv H w hw hk p hlam)
    have hexp_eq : -lam + ((k : ℝ) - 1) * Real.log #H.verts = (-4 : ℤ) * Real.log n := by
      rw [hverts, Finset.card_univ]
      dsimp [lam, n]
      push_cast; ring
    have hrpow : Real.exp ((-4 : ℤ) * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 4 := by
      rw [show (-4 : ℤ) * Real.log (n : ℝ) = -((4 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by positivity), inv_eq_one_div]
    rw [hexp_eq] at htail
    change P.real _ ≤ Ckv' * Real.exp ((-4 : ℤ) * Real.log (n : ℝ)) at htail
    rw [hrpow, mul_one_div] at htail
    calc 2 * P.real {x : V → ℕ | C * (Real.log n) ^ k * μ < hypergraphPoly H w (fun v ↦ (x v : ℝ))}
        ≤ 2 * (Ckv' / (n : ℝ) ^ 4) := mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = 2 * Ckv' / (n : ℝ) ^ 4 := by ring

/-- **Uniform `t`-subset hypergraph polynomial upper-tail bound** (non-strict threshold under
`0 < maxPolyExp H w p`). -/
theorem uniformSubset_hypergraphPoly_tail_of_pos :
    ∀ k : ℕ, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ {V E : Type*} [Fintype V] [DecidableEq V]
        (H : MultiHypergraph V E) (w : E → ℝ),
        (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ k) →
        H.verts = Finset.univ → 2 ≤ Fintype.card V →
        ∀ (p : unitInterval), 16 / (Fintype.card V : ℝ) < (p : ℝ) → (p : ℝ) < 1 →
        0 < maxPolyExp H w p →
        ∀ {t : ℕ}, (t : ℝ) ≤ (p : ℝ) * (Fintype.card V : ℝ) / 2 →
        ((Nat.choose (Fintype.card V) t : ℝ)⁻¹ *
          ((Finset.univ.powersetCard t).filter fun S ↦
            C * (Real.log (Fintype.card V)) ^ k * maxPolyExp H w p ≤
              hypergraphPoly H w (fun v ↦ if v ∈ S then 1 else 0)).card : ℝ) ≤
          C' / (Fintype.card V : ℝ) ^ 4 := by
  intro k
  obtain ⟨C, C', hC, hC', htail⟩ := uniformSubset_hypergraphPoly_tail k
  refine ⟨2 * C, C', mul_pos two_pos hC, hC',
    fun {V E} _ _ H w hw hk hv hn2 p hpl hph hμ {t} ht ↦ ?_⟩
  have hlog : 0 < Real.log (Fintype.card V) := Real.log_pos (by exact_mod_cast hn2)
  have hstrict : 0 < C * (Real.log (Fintype.card V)) ^ k * maxPolyExp H w p := by positivity
  refine le_trans ?_ (htail H w hw hk hv hn2 p hpl hph ht)
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  intro S hS
  rw [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, lt_of_lt_of_le (by linarith) hS.2⟩

end UniformSubsetComparison

/-! ### 5. Non-Vacuity Witness and Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma berPi_real_singleton_const {m : ℕ} (p : unitInterval) (c : ℕ) :
    (Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, p)).real {fun _ ↦ c} =
      (Ber((1 : ℕ), 0, p).real {c}) ^ m := by
  have hsing : ({fun _ : Fin m ↦ c} : Set (Fin m → ℕ)) =
      Set.univ.pi (fun _ ↦ ({c} : Set ℕ)) := by
    ext x; simp [Set.mem_pi, funext_iff]
  rw [hsing, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow, measureReal_def]

private def completePairHypergraph (r : ℕ) : MultiHypergraph (Fin r) (Fin r × Fin r) where
  verts := Finset.univ
  edges := Finset.univ
  inc := fun ij ↦ {ij.1, ij.2}
  inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
  inc_eq_empty_of_notMem := fun _ h ↦ absurd (Finset.mem_univ _) h

private lemma completePairHypergraph_partialExp_empty_le {r : ℕ} (hr : 0 < r) :
    let p : unitInterval := ⟨1 / (r : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg r)⟩
    hypergraphPolyPartialExp (completePairHypergraph r) (fun _ ↦ 1) p ∅ ≤ 2 := by
  intro p
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [hypergraphPolyPartialExp_def, Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _)]
  dsimp [completePairHypergraph]
  rw [Fintype.sum_prod_type]
  calc ∑ i : Fin r, ∑ j : Fin r, (1 : ℝ) * (p : ℝ) ^ #({i, j} \ ∅)
      ≤ ∑ i : Fin r, ∑ j : Fin r, ((if i = j then (p : ℝ) else 0) + (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sdiff_empty, one_mul]
        by_cases hij : i = j
        · subst hij
          simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton,
            pow_one, ↓reduceIte, le_add_iff_nonneg_right]
          positivity
        · rw [Finset.card_pair hij, ite_eq_right hij, zero_add]
    _ = (r : ℝ) * (p : ℝ) + (r : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
    _ = 2 := by
        have hp_eq : (p : ℝ) = 1 / (r : ℝ) := rfl
        rw [hp_eq]; field_simp [hr0.ne']; norm_num

private lemma completePairHypergraph_partialExp_le_three {r : ℕ} (hr : 0 < r)
    (A : Finset (Fin r)) :
    let p : unitInterval := ⟨1 / (r : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg r)⟩
    hypergraphPolyPartialExp (completePairHypergraph r) (fun _ ↦ 1) p A ≤ 3 := by
  intro p
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let H := completePairHypergraph r
  let w : Fin r × Fin r → ℝ := fun _ ↦ 1
  have hk : ∀ e ∈ H.edges, #(H.inc e) ≤ 2 := fun e _ ↦
    (Finset.card_insert_le _ _).trans (by simp)
  by_cases hA0 : A = ∅
  · subst hA0
    exact (completePairHypergraph_partialExp_empty_le hr).trans (by norm_num)
  · rw [hypergraphPolyPartialExp_def]
    have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA0
    rcases Nat.lt_trichotomy #A 2 with h1 | h2 | h3
    · have hcard1 : #A = 1 := by have := Finset.card_pos.mpr hAne; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      rw [Finset.sum_filter]
      dsimp [H, completePairHypergraph]
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin r, ∑ j : Fin r,
            (if {v} ⊆ ({i, j} : Finset (Fin r)) then
              w (i, j) * (p : ℝ) ^ #(({i, j} : Finset (Fin r)) \ {v}) else 0)
          ≤ ∑ i : Fin r, ∑ j : Fin r,
              ((if i = v ∧ j = v then (1 : ℝ) else 0) +
                (if i = v then (p : ℝ) else 0) + (if j = v then (p : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            dsimp [w]
            by_cases hiv : i = v <;> by_cases hjv : j = v
            · simp [hiv, hjv]; linarith [unitInterval.nonneg p]
            · have hs : ({v, j} : Finset (Fin r)) \ {v} = {j} := by
                ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn, fun h ↦ ⟨Or.inr h, h ▸ hjv⟩⟩
              rw [hiv, ite_eq_left (by simp), one_mul, hs, Finset.card_singleton, pow_one]
              simp [hjv]
            · have hs : ({i, v} : Finset (Fin r)) \ {v} = {i} := by
                ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun h ↦ ⟨Or.inl h, h ▸ hiv⟩⟩
              rw [hjv, ite_eq_left (by simp), one_mul, hs, Finset.card_singleton, pow_one]
              simp [hiv]
            · have hns : ¬ ({v} ⊆ ({i, j} : Finset (Fin r))) := by
                simp [Finset.singleton_subset_iff, Ne.symm hiv, Ne.symm hjv]
              rw [ite_eq_right hns]
              simp [hiv, hjv]
        _ = 1 + (r : ℝ) * (p : ℝ) + (r : ℝ) * (p : ℝ) := by
            simp_rw [Finset.sum_add_distrib]
            have hdiag : ∑ i : Fin r, ∑ j : Fin r,
                (if i = v ∧ j = v then (1 : ℝ) else 0) = 1 := by
              have h1' : ∀ i : Fin r, (∑ j : Fin r, if i = v ∧ j = v then (1 : ℝ) else 0) =
                  if i = v then 1 else 0 := fun i ↦ by by_cases hi : i = v <;> simp [hi]
              simp [h1']
            have hr2 : ∑ i : Fin r, ∑ _j : Fin r, (if i = v then (p : ℝ) else 0) =
                (r : ℝ) * (p : ℝ) := by
              have hrow : ∀ i : Fin r, ∑ _j : Fin r, (if i = v then (p : ℝ) else 0) =
                  if i = v then (r : ℝ) * (p : ℝ) else 0 := fun i ↦ by
                by_cases hi : i = v <;> simp [hi]
              simp [hrow]
            have hr3 : ∑ _i : Fin r, ∑ j : Fin r, (if j = v then (p : ℝ) else 0) =
                (r : ℝ) * (p : ℝ) := by
              simp
            rw [hdiag, hr2, hr3]
        _ ≤ 3 := by
            have hp_eq : (p : ℝ) = 1 / (r : ℝ) := rfl
            rw [hp_eq]; field_simp [hr0.ne']; norm_num
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      have hsub : H.edges.filter (fun ij ↦ ({u, v} : Finset (Fin r)) ⊆ H.inc ij) ⊆
          {(u, v), (v, u)} := fun ij hij ↦ by
        have hinc := (Finset.mem_filter.mp hij).2
        have hu := hinc (Finset.mem_insert_self u {v})
        have hv := hinc (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        simp only [H, completePairHypergraph, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl huv
      calc ∑ ij ∈ H.edges.filter (fun ij ↦ ({u, v} : Finset (Fin r)) ⊆ H.inc ij),
            w ij * (p : ℝ) ^ #(H.inc ij \ {u, v})
          ≤ ∑ _ij ∈ H.edges.filter (fun ij ↦ ({u, v} : Finset (Fin r)) ⊆ H.inc ij), (1 : ℝ) := by
            refine Finset.sum_le_sum fun _ _ ↦ ?_
            dsimp [w]; rw [one_mul]
            exact pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p)
        _ ≤ (#({(u, v), (v, u)} : Finset (Fin r × Fin r)) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ 2 := by exact_mod_cast Finset.card_insert_le _ _
        _ ≤ 3 := by norm_num
    · have hempty : H.edges.filter (fun ij ↦ A ⊆ H.inc ij) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ij hij
        have hle := Finset.card_le_card (Finset.mem_filter.mp hij).2
        have hpair : #(H.inc ij) ≤ 2 := hk ij (Finset.mem_univ ij)
        omega
      rw [hempty, Finset.sum_empty]; norm_num

/-- **Concrete non-degenerate `Fin 3` triangle witness** on `MultiHypergraph.regularCycleWitness`
with unit edge weights and `p = 1 / 2`: `maxPolyExp = 1`, `maxDerivExp = 1`, mean `3 / 4`, and
deviation probability `P(|f(X) - 3/4| > 1) = 1 / 8`. -/
theorem exists_hypergraphPoly_kimVu_witness :
    ∃ (H : MultiHypergraph (Fin 3) (Fin 3)) (w : Fin 3 → ℝ) (p : unitInterval),
      (∀ e ∈ H.edges, 0 ≤ w e) ∧ (∀ e ∈ H.edges, #(H.inc e) ≤ 2) ∧
      hypergraphPolyPartialExp H w p ∅ = 3 / 4 ∧
      maxPolyExp H w p = 1 ∧ maxDerivExp H w p = 1 ∧
      (Measure.pi fun _ : Fin 3 ↦ Ber((1 : ℕ), 0, p)).real
        {x | 1 < |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} =
        1 / 8 := by
  let H : MultiHypergraph (Fin 3) (Fin 3) := MultiHypergraph.regularCycleWitness
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hw : ∀ e ∈ H.edges, 0 ≤ w e := fun _ _ ↦ zero_le_one
  have hk : ∀ e ∈ H.edges, #(H.inc e) ≤ 2 := fun e he ↦
    (MultiHypergraph.regularCycleWitness_spec.1 e he).le
  have hmean : hypergraphPolyPartialExp H w p ∅ = 3 / 4 := by
    rcases MultiHypergraph.regularCycleWitness_def with ⟨_, he, hi0, hi1, hi2⟩
    rw [hypergraphPolyPartialExp_def, Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _)]
    simp only [H, w, p, he, Finset.sdiff_empty, one_mul, Fin.sum_univ_three, hi0, hi1, hi2]
    have h0 : #({0, 1} : Finset (Fin 3)) = 2 := by decide
    have h1 : #({1, 2} : Finset (Fin 3)) = 2 := by decide
    have h2 : #({0, 2} : Finset (Fin 3)) = 2 := by decide
    simp only [h0, h1, h2]
    norm_num
  have hsingle : ∀ v : Fin 3, hypergraphPolyPartialExp H w p {v} = 1 := fun v ↦ by
    fin_cases v
    · change hypergraphPolyPartialExp H w p {0} = 1
      rw [hypergraphPolyPartialExp_def]
      have hf : H.edges.filter (fun e ↦ ({0} : Finset (Fin 3)) ⊆ H.inc e) = {0, 2} := by decide
      have c0 : #(H.inc 0 \ {0}) = 1 := by decide
      have c2 : #(H.inc 2 \ {0}) = 1 := by decide
      rw [hf, Finset.sum_pair (by decide), c0, c2]; dsimp [w, p]; norm_num
    · change hypergraphPolyPartialExp H w p {1} = 1
      rw [hypergraphPolyPartialExp_def]
      have hf : H.edges.filter (fun e ↦ ({1} : Finset (Fin 3)) ⊆ H.inc e) = {0, 1} := by decide
      have c0 : #(H.inc 0 \ {1}) = 1 := by decide
      have c1 : #(H.inc 1 \ {1}) = 1 := by decide
      rw [hf, Finset.sum_pair (by decide), c0, c1]; dsimp [w, p]; norm_num
    · change hypergraphPolyPartialExp H w p {2} = 1
      rw [hypergraphPolyPartialExp_def]
      have hf : H.edges.filter (fun e ↦ ({2} : Finset (Fin 3)) ⊆ H.inc e) = {1, 2} := by decide
      have c1 : #(H.inc 1 \ {2}) = 1 := by decide
      have c2 : #(H.inc 2 \ {2}) = 1 := by decide
      rw [hf, Finset.sum_pair (by decide), c1, c2]; dsimp [w, p]; norm_num
  have hne_le : ∀ A : Finset (Fin 3), A.Nonempty → hypergraphPolyPartialExp H w p A ≤ 1 := by
    intro A hA
    rcases Nat.lt_trichotomy #A 1 with h0 | h1 | h2
    · exact absurd (Finset.card_pos.mpr hA) (by omega)
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact (hsingle v).le
    · rw [hypergraphPolyPartialExp_def]
      have hle1 : #(H.edges.filter fun e ↦ A ⊆ H.inc e) ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        by_contra hne
        have hsub₁ := (Finset.mem_filter.mp he₁).2
        have hsub₂ := (Finset.mem_filter.mp he₂).2
        have hinter : A ⊆ H.inc e₁ ∩ H.inc e₂ := Finset.subset_inter hsub₁ hsub₂
        have hcap : #(H.inc e₁ ∩ H.inc e₂) ≤ 1 := by
          rcases MultiHypergraph.regularCycleWitness_def with ⟨_, _, hi0, hi1, hi2⟩
          fin_cases e₁ <;> fin_cases e₂ <;>
            first
            | exact absurd rfl hne
            | (dsimp [H]; simp only [hi0, hi1, hi2]; decide)
        have := (Finset.card_le_card hinter).trans hcap
        omega
      calc ∑ e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), w e * (p : ℝ) ^ #(H.inc e \ A)
          ≤ ∑ _e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), (1 : ℝ) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            dsimp [w, p]; rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ ≤ 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hle1
  have hmax1 : maxPartialExp H w p 1 = 1 := by
    have hne : (H.verts.powersetCard 1).Nonempty := ⟨{0}, by decide⟩
    rw [maxPartialExp_def, dite_eq_left hne]
    refine le_antisymm (Finset.sup'_le _ _ fun A hA ↦ ?_) ?_
    · exact hne_le A (Finset.card_pos.mp ((Finset.mem_powersetCard.mp hA).2 ▸ Nat.one_pos))
    · exact (hsingle 0).symm.trans_le (Finset.le_sup' _ (by decide))
  have hmaxD : maxDerivExp H w p = 1 := by
    have h1 : 1 ≤ #H.verts := by decide
    rw [maxDerivExp_def, dite_eq_left h1]
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
    · rw [maxPartialExp_def]
      split_ifs with hne
      · refine Finset.sup'_le _ _ fun A hA ↦ hne_le A (Finset.card_pos.mp ?_)
        rw [(Finset.mem_powersetCard.mp hA).2]; exact (Finset.mem_Icc.mp hi).1
      · exact zero_le_one
    · exact hmax1.symm.trans_le (Finset.le_sup' _ (by decide))
  have hmaxP : maxPolyExp H w p = 1 := by
    rw [maxPolyExp_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hne : (H.verts.powersetCard 0).Nonempty := ⟨∅, by decide⟩
        rw [maxPartialExp_def, dite_eq_left hne]
        refine Finset.sup'_le _ _ fun A hA ↦ ?_
        have hAe : A = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hA).2
        rw [hAe, hmean]; norm_num
      · exact (maxPartialExp_le_maxDerivExp p hi hw).trans hmaxD.le
    · exact hmax1.symm.trans_le (Finset.le_sup' _ (by decide))
  have hprob : (Measure.pi fun _ : Fin 3 ↦ Ber((1 : ℕ), 0, p)).real
      {x | 1 < |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} =
      1 / 8 := by
    let P := Measure.pi (fun _ : Fin 3 ↦ Ber((1 : ℕ), 0, p))
    have hae_eq : ({x : Fin 3 → ℕ |
          1 < |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} :
          Set (Fin 3 → ℕ)) =ᵐ[P] ({fun _ ↦ (1 : ℕ)} : Set (Fin 3 → ℕ)) := by
      filter_upwards [ae_zero_or_one_berPi (V := Fin 3) p] with x hx
      change 1 < |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅| ↔
        x = fun _ ↦ 1
      rw [hmean]
      have hf_eq : hypergraphPoly H w (fun v ↦ (x v : ℝ)) =
          (x 0 : ℝ) * (x 1 : ℝ) + (x 1 : ℝ) * (x 2 : ℝ) + (x 0 : ℝ) * (x 2 : ℝ) := by
        rcases MultiHypergraph.regularCycleWitness_def with ⟨_, he, hi0, hi1, hi2⟩
        rw [hypergraphPoly_def]
        simp only [H, w, he, Fin.sum_univ_three, one_mul, hi0, hi1, hi2]
        have p0 : ∏ v ∈ ({0, 1} : Finset (Fin 3)), (x v : ℝ) = (x 0 : ℝ) * (x 1 : ℝ) := by
          rw [Finset.prod_pair (by decide)]
        have p1 : ∏ v ∈ ({1, 2} : Finset (Fin 3)), (x v : ℝ) = (x 1 : ℝ) * (x 2 : ℝ) := by
          rw [Finset.prod_pair (by decide)]
        have p2 : ∏ v ∈ ({0, 2} : Finset (Fin 3)), (x v : ℝ) = (x 0 : ℝ) * (x 2 : ℝ) := by
          rw [Finset.prod_pair (by decide)]
        rw [p0, p1, p2]
      rw [hf_eq]
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2
      all_goals
        simp only [h0, h1, h2, Nat.cast_zero, Nat.cast_one]
        constructor
        · intro hlt; first | (ext v; fin_cases v <;> assumption) | norm_num at hlt
        · intro heq
          solve
          | norm_num
          | (subst heq; exfalso; first
              | exact absurd h0 (by decide)
              | exact absurd h1 (by decide)
              | exact absurd h2 (by decide))
    rw [measureReal_congr hae_eq, berPi_real_singleton_const]
    have h1 : Ber((1 : ℕ), 0, p).real {1} = 1 / 2 :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)
    rw [h1]; norm_num
  exact ⟨H, w, p, hw, hk, hmean, hmaxP, hmaxD, hprob⟩

/-- **Sharpness of the `lam ^ k` exponent in Kim--Vu**: at `k = 2`, for every `C > 0` and `C' : ℝ`,
no Kim--Vu concentration bound holds with `lam ^ (k / 2) = lam ^ 1`. -/
theorem not_kimVu_rpow_half_of_pos {C C' : ℝ} (hC : 0 < C) :
    ¬ ∀ {V E : Type} [Fintype V] [DecidableEq V]
      (H : MultiHypergraph V E) (w : E → ℝ),
      (∀ e ∈ H.edges, 0 ≤ w e) → (∀ e ∈ H.edges, #(H.inc e) ≤ 2) →
      ∀ (p : unitInterval) {lam : ℝ}, 1 < lam →
      (Measure.pi fun _ : V ↦ Ber((1 : ℕ), 0, p)).real
        {x | C * lam ^ ((2 : ℝ) / 2) * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) <
          |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} ≤
        C' * Real.exp (-lam + ((2 : ℝ) - 1) * Real.log #(H.verts)) := by
  intro hbad
  -- Step 1: Choose `s` and `r = s ^ 2` large enough for the exponential separation.
  let M : ℕ := Nat.ceil (9 * C + 3 * C * Real.log (max 1 C') + 10)
  let s : ℕ := max 3 M
  let r : ℕ := s ^ 2
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast le_max_left 3 M
  have hsM : 9 * C + 3 * C * Real.log (max 1 C') + 10 ≤ s :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 M)
  have hr_eq : (r : ℝ) = (s : ℝ) ^ 2 := by push_cast [r]; rfl
  have hr4 : 4 ≤ r := by
    have : 3 ≤ s := le_max_left 3 M
    dsimp [r]; nlinarith
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlog_r : Real.log r ≤ 2 * (s : ℝ) := by
    rw [hr_eq, Real.log_pow]
    have hls : Real.log s ≤ (s : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    push_cast; linarith
  have hs3_ge27 : (27 : ℝ) ≤ (s : ℝ) ^ 3 := by nlinarith
  have h2s_le : 2 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by nlinarith
  have hr_lam : 3 * C < (r : ℝ) ^ 2 - 3 := by
    have : 9 * C < (s : ℝ) := by
      have : 0 ≤ Real.log (max 1 C') := Real.log_nonneg (le_max_left _ _)
      nlinarith
    rw [hr_eq]; nlinarith
  have hr_exp : (r : ℝ) * Real.log r + Real.log (max 1 C') + Real.log r <
      ((r : ℝ) ^ 2 - 3) / (3 * C) := by
    rw [lt_div_iff₀ (by positivity)]
    have hlog_m : 0 ≤ Real.log (max 1 C') := Real.log_nonneg (le_max_left _ _)
    have hlog_mul_r : (r : ℝ) * Real.log r ≤ 2 * (s : ℝ) ^ 3 := by
      calc (r : ℝ) * Real.log r ≤ (r : ℝ) * (2 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_r hr0.le
        _ = 2 * (s : ℝ) ^ 3 := by rw [hr_eq]; ring
    have hlog_mul : Real.log (max 1 C') ≤ Real.log (max 1 C') * (s : ℝ) ^ 3 :=
      le_mul_of_one_le_right hlog_m (by linarith)
    have hmain : 3 * C * ((r : ℝ) * Real.log r + Real.log (max 1 C') + Real.log r) + 3 <
        (r : ℝ) ^ 2 := by
      calc 3 * C * ((r : ℝ) * Real.log r + Real.log (max 1 C') + Real.log r) + 3
          ≤ 3 * C * (2 * (s : ℝ) ^ 3 + Real.log (max 1 C') + 2 * (s : ℝ)) + 3 := by gcongr
        _ < (9 * C + 3 * C * Real.log (max 1 C') + 10) * (s : ℝ) ^ 3 := by nlinarith
        _ ≤ (s : ℝ) * (s : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hsM (by positivity)
        _ = (r : ℝ) ^ 2 := by rw [hr_eq]; ring
    rw [mul_comm (3 * C)] at hmain
    linarith
  -- Step 2: Bound `μ` and `μ'` on the complete directed-pair hypergraph with `p = 1 / r`.
  let H : MultiHypergraph (Fin r) (Fin r × Fin r) := completePairHypergraph r
  let w : Fin r × Fin r → ℝ := fun _ ↦ 1
  let p : unitInterval := ⟨1 / (r : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r)) hr0.le⟩
  have hw : ∀ e ∈ H.edges, 0 ≤ w e := fun _ _ ↦ zero_le_one
  have hk : ∀ e ∈ H.edges, #(H.inc e) ≤ 2 := fun e _ ↦
    (Finset.card_insert_le _ _).trans (by simp)
  have hpart0_le : hypergraphPolyPartialExp H w p ∅ ≤ 2 :=
    completePairHypergraph_partialExp_empty_le (by omega)
  have hμ_le : maxPolyExp H w p ≤ 3 := by
    rw [maxPolyExp_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [maxPartialExp_def]; split_ifs
    · exact Finset.sup'_le _ _ fun A _ ↦ completePairHypergraph_partialExp_le_three (by omega) A
    · norm_num
  have hμ'_le : maxDerivExp H w p ≤ 3 := (maxDerivExp_le_maxPolyExp p hw).trans hμ_le
  have hsqrt_le : Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ 3 := by
    calc Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ Real.sqrt (3 * 3) :=
          Real.sqrt_le_sqrt (mul_le_mul hμ_le hμ'_le (maxDerivExp_nonneg p hw) (by norm_num))
      _ = 3 := by rw [← sq, Real.sqrt_sq (by norm_num)]
  -- Step 3: Specialize `hbad` at `lam = (r ^ 2 - 3) / (3 * C)` and trap the all-ones vector.
  let lam : ℝ := ((r : ℝ) ^ 2 - 3) / (3 * C)
  have hlam : 1 < lam := by dsimp [lam]; rw [one_lt_div (by positivity)]; exact hr_lam
  have hres := hbad H w hw hk p hlam
  have hsub : ({fun _ : Fin r ↦ (1 : ℕ)} : Set (Fin r → ℕ)) ⊆
      {x : Fin r → ℕ | C * lam ^ ((2 : ℝ) / 2) *
        Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) <
          |hypergraphPoly H w (fun v ↦ (x v : ℝ)) - hypergraphPolyPartialExp H w p ∅|} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx; subst hx
    rw [Set.mem_ofPred_eq]
    have hf1 : hypergraphPoly H w (fun _ ↦ ((1 : ℕ) : ℝ)) = (r : ℝ) ^ 2 := by
      rw [hypergraphPoly_def]; simp [H, completePairHypergraph, w, sq]
    have hthr : C * lam ^ ((2 : ℝ) / 2) *
        Real.sqrt (maxPolyExp H w p * maxDerivExp H w p) ≤ (r : ℝ) ^ 2 - 3 := by
      rw [div_self two_ne_zero, Real.rpow_one]
      calc C * lam * Real.sqrt (maxPolyExp H w p * maxDerivExp H w p)
          ≤ C * lam * 3 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (r : ℝ) ^ 2 - 3 := by dsimp [lam]; field_simp [hC.ne']
    have hgt : (r : ℝ) ^ 2 - 3 < |hypergraphPoly H w (fun _ ↦ ((1 : ℕ) : ℝ)) -
        hypergraphPolyPartialExp H w p ∅| := by
      rw [hf1]
      exact (by linarith [hpart0_le] : (r : ℝ) ^ 2 - 3 <
        (r : ℝ) ^ 2 - hypergraphPolyPartialExp H w p ∅).trans_le (le_abs_self _)
    exact lt_of_le_of_lt hthr hgt
  -- Step 4: Compare the all-ones probability `r ^ (-r)` against `C' * exp (-lam + log r)`.
  have hLHS_eq : (Measure.pi fun _ : Fin r ↦ Ber((1 : ℕ), 0, p)).real
      {fun _ : Fin r ↦ (1 : ℕ)} = Real.exp (-(r : ℝ) * Real.log r) := by
    rw [berPi_real_singleton_const]
    have h1 : Ber((1 : ℕ), 0, p).real {1} = (p : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)
    rw [h1, show (p : ℝ) = (r : ℝ)⁻¹ from one_div (r : ℝ), inv_pow,
      ← Real.rpow_natCast, Real.rpow_def_of_pos hr0, ← Real.exp_neg]
    congr 1; ring
  have hle := ((measureReal_mono hsub).trans hres)
  rw [hLHS_eq] at hle
  have hcard : #(H.verts) = r := Finset.card_fin r
  rw [hcard, show ((2 : ℝ) - 1) = 1 by norm_num, one_mul] at hle
  have hcontr : C' * Real.exp (-lam + Real.log r) < Real.exp (-(r : ℝ) * Real.log r) := by
    have hC'_le : C' ≤ Real.exp (Real.log (max 1 C')) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    calc C' * Real.exp (-lam + Real.log r)
        ≤ Real.exp (Real.log (max 1 C')) * Real.exp (-lam + Real.log r) :=
          mul_le_mul_of_nonneg_right hC'_le (Real.exp_pos _).le
      _ = Real.exp (Real.log (max 1 C') - lam + Real.log r) := by rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (-(r : ℝ) * Real.log r) :=
          Real.exp_lt_exp.mpr (by dsimp [lam] at *; linarith)
  linarith

/-- **Sharpness of the constant `2` in `uniformSubset_expectation_le_two_mul_bernoulli`**:
no constant `c ≤ 1` suffices for all monotone nonnegative set observables. -/
theorem not_setBern_half_const {c : ℝ} (hc : c ≤ 1) :
    ¬ ∀ {V : Type} [Fintype V]
      {f : Finset V → ℝ}, (∀ S, 0 ≤ f S) → Monotone f →
      ∀ (p : unitInterval), 16 / (Fintype.card V : ℝ) < (p : ℝ) → (p : ℝ) < 1 →
      ∀ {t : ℕ}, (t : ℝ) ≤ (p : ℝ) * (Fintype.card V : ℝ) / 2 → t ≤ Fintype.card V →
      ((Nat.choose (Fintype.card V) t : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset V).powersetCard t, f S) ≤
        c * ∫ x : V → ℕ, f (Finset.univ.filter fun v ↦ x v = 1)
          ∂Measure.pi (fun _ : V ↦ Ber((1 : ℕ), 0, p)) := by
  intro hbad
  let f : Finset (Fin 33) → ℝ := fun S ↦ if 1 ≤ #S then 1 else 0
  have hf0 : ∀ S, 0 ≤ f S := fun S ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_mono : Monotone f := fun S T hST ↦ by
    dsimp [f]; split_ifs with hS hT hT
    · exact le_rfl
    · exact absurd ((Finset.card_le_card hST).trans' hS) hT
    · exact zero_le_one
    · exact le_rfl
  let p : unitInterval := ⟨32 / 33, by norm_num, by norm_num⟩
  have hres := hbad (V := Fin 33) hf0 hf_mono p (by norm_num) (by norm_num) (t := 1)
    (by norm_num) (by decide)
  have hLHS : ((Nat.choose (Fintype.card (Fin 33)) 1 : ℝ)⁻¹ *
      ∑ S ∈ (Finset.univ : Finset (Fin 33)).powersetCard 1, f S) = 1 := by
    have hsum : ∑ S ∈ (Finset.univ : Finset (Fin 33)).powersetCard 1, f S = 33 := by
      calc ∑ S ∈ (Finset.univ : Finset (Fin 33)).powersetCard 1, f S
          = ∑ _S ∈ (Finset.univ : Finset (Fin 33)).powersetCard 1, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hSc := (Finset.mem_powersetCard.mp hS).2
            dsimp [f]; rw [ite_eq_left (by omega : 1 ≤ #S)]
        _ = 33 := by simp [Finset.card_powersetCard]
    rw [hsum, Fintype.card_fin, Nat.choose_one_right]; norm_num
  have hRHS : ∫ x : Fin 33 → ℕ, f (Finset.univ.filter fun v ↦ x v = 1)
      ∂Measure.pi (fun _ : Fin 33 ↦ Ber((1 : ℕ), 0, p)) = 1 - (1 / 33 : ℝ) ^ 33 := by
    let P := Measure.pi (fun _ : Fin 33 ↦ Ber((1 : ℕ), 0, p))
    have hae : ∀ᵐ x ∂P, f (Finset.univ.filter fun v ↦ x v = 1) =
        1 - ({fun _ : Fin 33 ↦ (0 : ℕ)} : Set (Fin 33 → ℕ)).indicator (fun _ ↦ 1) x := by
      filter_upwards [ae_zero_or_one_berPi (V := Fin 33) p] with x hx
      by_cases h0 : x = fun _ ↦ 0
      · subst h0; simp [f, Set.indicator]
      · have hne : ∃ v, x v = 1 := by
          by_contra hall; push Not at hall; apply h0; ext v
          exact (hx v).resolve_right (hall v)
        obtain ⟨v, hv⟩ := hne
        have hcard : 1 ≤ #(Finset.univ.filter fun u ↦ x u = 1) :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
        dsimp [f]
        rw [ite_eq_left hcard, Set.indicator_of_notMem (by simpa using h0), sub_zero]
    have hint_ind : Integrable
        (({fun _ : Fin 33 ↦ (0 : ℕ)} : Set (Fin 33 → ℕ)).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)
    rw [integral_congr_ae hae, integral_sub (integrable_const 1) hint_ind, integral_const,
      probReal_univ, one_smul, integral_indicator (measurableSet_singleton _), setIntegral_const,
      smul_eq_mul, mul_one, berPi_real_singleton_const]
    have hber0 : Ber((1 : ℕ), 0, p).real {0} = 1 / 33 := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl]
      norm_num [p]
    rw [hber0]
  rw [hLHS, hRHS] at hres
  have hlt1 : (1 - (1 / 33 : ℝ) ^ 33) < 1 := by
    have : (0 : ℝ) < (1 / 33 : ℝ) ^ 33 := by positivity
    linarith
  have hnn : 0 ≤ 1 - (1 / 33 : ℝ) ^ 33 := by
    have : (1 / 33 : ℝ) ^ 33 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  nlinarith [hlt1, hnn]

end WitnessesAndSharpness

end ProbabilityTheory
