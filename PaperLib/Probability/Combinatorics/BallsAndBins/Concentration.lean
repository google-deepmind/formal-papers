module

public import PaperLib.Probability.Combinatorics.BallsAndBins.Defs
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Balls-and-Bins Recursion, Expectation, McDiarmid Tail, and Markov Lower Bound

This module develops the non-asymptotic probabilistic bounds for the occupied-bin count
`ProbabilityTheory.occupiedBinCount` and cumulative occupancy probability
`ProbabilityTheory.ballsBinsLeProb`:

1. **Stepwise ball-addition recursion**: one-step and iterated bounds
   `ballsBinsLeProb (N - 1) M₀ K * (min K M₀ / M₀) ≤ ballsBinsLeProb N M₀ K`, specializing for
   `K ≤ M₀` and `N₀ ≤ N` to
   `ballsBinsLeProb N₀ M₀ K * (K / M₀) ^ (N - N₀) ≤ ballsBinsLeProb N M₀ K`.
2. **Bounded differences and product measure bridge**:
   `HasBoundedDifferences (fun f : Fin N → Fin M₀ ↦ (occupiedBinCount f : ℝ)) (fun _ ↦ (1 : ℝ))`,
   identification of `uniformOn (Set.univ : Set (Fin N → Fin M₀))` with the `N`-fold product
   measure `Measure.pi`, and application of McDiarmid's lower tail inequality from
   `PaperLib.Probability.Concentration.BoundedDifferences`.
3. **Exact expectation and exponential comparison**:
   `∫ f, (occupiedBinCount f : ℝ) ∂uniformOn Set.univ = M₀ * (1 - ((M₀ - 1) / M₀) ^ N)`
   together with `M₀ * (1 - exp (-N / M₀)) ≤ M₀ * (1 - ((M₀ - 1) / M₀) ^ N)`.
4. **McDiarmid concentration and Markov lower bound**:
   for `1 ≤ M₀` and `K' ≤ M₀ * (1 - exp (-N / M₀))`,
   `ballsBinsLeProb N M₀ K' ≤ exp (-2 * (M₀ * (1 - exp (-N / M₀)) - K') ^ 2 / N)`;
   conversely, when `M₀ * (1 - ((M₀ - 1) / M₀) ^ N₀) ≤ K` (in particular when `2 ≤ M₀` and
   `M₀ * (1 - exp (-N₀ / (M₀ - 1))) ≤ K`), Markov's inequality yields
   `1 / (K + 1) ≤ ballsBinsLeProb N₀ M₀ K`, combining with the recursion and McDiarmid tail to
   lower-bound `ballsBinsLeProb N M₀ K - ballsBinsLeProb N M₀ K'`.
5. **Non-vacuity witness**: concrete active witness `(N, M₀, N₀, K, K') = (10, 5, 7, 4, 0)` where
   all hypotheses hold simultaneously and the lower bound on
   `ballsBinsLeProb 10 5 4 - ballsBinsLeProb 10 5 0` is strictly positive.

## Main declarations

- `ProbabilityTheory.ballsBinsLeProb_step_min_le`, `ProbabilityTheory.ballsBinsLeProb_step_le`,
  `ProbabilityTheory.ballsBinsLeProb_iter_le`
- `ProbabilityTheory.hasBoundedDifferences_occupiedBinCount`,
  `ProbabilityTheory.uniformOn_univ_fin_fun_eq_pi`
- `ProbabilityTheory.integral_occupiedBinCount_eq`,
  `ProbabilityTheory.mul_one_sub_exp_neg_div_le`
- `ProbabilityTheory.ballsBinsLeProb_le_exp_of_le_expectation`,
  `ProbabilityTheory.ballsBinsLeProb_le_exp`
- `ProbabilityTheory.inv_add_one_le_ballsBinsLeProb`,
  `ProbabilityTheory.exp_neg_div_sub_one_le_pow`,
  `ProbabilityTheory.inv_add_one_le_ballsBinsLeProb_of_exp_le`,
  `ProbabilityTheory.sub_ballsBinsLeProb_ge`,
  `ProbabilityTheory.sub_ballsBinsLeProb_ge_of_exp_le`
- `ProbabilityTheory.exists_nontrivial_ballsBins_concentration_witness`

## References

* Yan Hao Ling, Jonathan Scarlett, *Exact Error Exponents of Concatenated Codes for DNA
  Storage*, arXiv:2409.01223 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped BigOperators Finset NNReal ENNReal

/-! ### 1. Stepwise ball-addition recursion -/

section StepRecursion

/-- One-step ball-addition recursion in unconditional form: for `1 ≤ N` and `1 ≤ M₀`,
`ballsBinsLeProb (N - 1) M₀ K * ((min K M₀ : ℝ) / M₀) ≤ ballsBinsLeProb N M₀ K`. -/
theorem ballsBinsLeProb_step_min_le {N M₀ K : ℕ} (hN : 1 ≤ N) (hM₀ : 1 ≤ M₀) :
    ballsBinsLeProb (N - 1) M₀ K * ((min K M₀ : ℝ) / M₀) ≤ ballsBinsLeProb N M₀ K := by
  classical
  cases N with
  | zero => omega
  | succ n =>
  rw [Nat.add_sub_cancel, ballsBinsLeProb_eq_card_div hM₀, ballsBinsLeProb_eq_card_div hM₀]
  let S := Finset.univ.filter fun g : Fin n → Fin M₀ ↦ occupiedBinCount g ≤ K
  let T := Finset.univ.filter fun f : Fin (n + 1) → Fin M₀ ↦ occupiedBinCount f ≤ K
  let A : (Fin n → Fin M₀) → Finset (Fin M₀) := fun g ↦
    Finset.univ.filter fun a : Fin M₀ ↦ occupiedBinCount (Fin.cons a g) ≤ K
  have hA : ∀ g ∈ S, min K M₀ ≤ (A g).card := by
    intro g hg
    have hgK : occupiedBinCount g ≤ K := (Finset.mem_filter.mp hg).2
    rcases lt_or_eq_of_le hgK with hlt | heq
    · have hAu : A g = Finset.univ := by
        ext a
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (occupiedBinCount_finCons_le a g).trans hlt
      rw [hAu, Finset.card_univ, Fintype.card_fin]
      exact min_le_right K M₀
    · have him_sub : Finset.univ.image g ⊆ A g := by
        intro a ha
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [occupiedBinCount_finCons_eq_of_mem ha]
        exact heq.le
      calc
        min K M₀ ≤ K := min_le_left K M₀
        _ = occupiedBinCount g := heq.symm
        _ = (Finset.univ.image g).card := occupiedBinCount_def g
        _ ≤ (A g).card := Finset.card_le_card him_sub
  have hcard : S.card * min K M₀ ≤ T.card := by
    calc
      S.card * min K M₀ = ∑ _g ∈ S, min K M₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ S, (A g).card := Finset.sum_le_sum hA
      _ = (S.sigma A).card := (Finset.card_sigma S A).symm
      _ ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ Fin.cons p.2 p.1) ?_ ?_
        · rintro ⟨g, a⟩ hp
          obtain ⟨_, ha⟩ := Finset.mem_sigma.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
        · rintro ⟨g₁, a₁⟩ _ ⟨g₂, a₂⟩ _ hEq
          have ha : a₁ = a₂ := by
            have h0 := congrFun hEq 0
            simpa using h0
          have hg : g₁ = g₂ := by
            funext i
            have hi := congrFun hEq i.succ
            simpa using hi
          exact Sigma.ext hg (heq_of_eq ha)
  have hM₀pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have hcardR : (S.card : ℝ) * (min K M₀ : ℝ) ≤ (T.card : ℝ) := by
    rw [← Nat.cast_min]
    exact_mod_cast hcard
  calc
    (S.card : ℝ) / (M₀ : ℝ) ^ n * ((min K M₀ : ℝ) / M₀)
      = ((S.card : ℝ) * (min K M₀ : ℝ)) / ((M₀ : ℝ) ^ n * M₀) := by ring
    _ ≤ (T.card : ℝ) / ((M₀ : ℝ) ^ n * M₀) :=
        div_le_div_of_nonneg_right hcardR (by positivity)
    _ = (T.card : ℝ) / (M₀ : ℝ) ^ (n + 1) := by rw [pow_succ]

/-- One-step ball-addition recursion for `1 ≤ N`, `1 ≤ M₀`, and `K ≤ M₀`:
`ballsBinsLeProb (N - 1) M₀ K * ((K : ℝ) / M₀) ≤ ballsBinsLeProb N M₀ K`. -/
theorem ballsBinsLeProb_step_le {N M₀ K : ℕ} (hN : 1 ≤ N) (hM₀ : 1 ≤ M₀) (hK : K ≤ M₀) :
    ballsBinsLeProb (N - 1) M₀ K * ((K : ℝ) / M₀) ≤ ballsBinsLeProb N M₀ K := by
  have hK' : (K : ℝ) ≤ (M₀ : ℝ) := Nat.cast_le.mpr hK
  simpa [min_eq_left hK'] using ballsBinsLeProb_step_min_le (K := K) hN hM₀

/-- Iterated ball-addition recursion for `N₀ ≤ N`, `1 ≤ M₀`, and `K ≤ M₀`:
`ballsBinsLeProb N₀ M₀ K * ((K : ℝ) / M₀) ^ (N - N₀) ≤ ballsBinsLeProb N M₀ K`. -/
theorem ballsBinsLeProb_iter_le {N₀ N M₀ K : ℕ} (hN : N₀ ≤ N) (hM₀ : 1 ≤ M₀) (hK : K ≤ M₀) :
    ballsBinsLeProb N₀ M₀ K * ((K : ℝ) / M₀) ^ (N - N₀) ≤ ballsBinsLeProb N M₀ K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := ballsBinsLeProb_step_le (N := N₀ + d + 1) (by omega) hM₀ hK
    rw [Nat.add_sub_cancel] at hstep
    calc
      ballsBinsLeProb N₀ M₀ K * ((K : ℝ) / M₀) ^ (d + 1)
        = (ballsBinsLeProb N₀ M₀ K * ((K : ℝ) / M₀) ^ d) * ((K : ℝ) / M₀) := by
          rw [pow_succ, mul_assoc]
      _ ≤ ballsBinsLeProb (N₀ + d) M₀ K * ((K : ℝ) / M₀) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ ballsBinsLeProb (N₀ + d + 1) M₀ K := hstep

end StepRecursion

/-! ### 2. Bounded differences, product measure bridge, and exact expectation -/

section ExpectationAndBoundedDifferences

/-- Changing a single ball's assigned bin changes the occupied-bin count by at most `1`:
`(fun f : Fin N → Fin M₀ ↦ (occupiedBinCount f : ℝ))` satisfies `HasBoundedDifferences` with
coordinate constants `fun _ ↦ 1`. -/
theorem hasBoundedDifferences_occupiedBinCount (N M₀ : ℕ) :
    HasBoundedDifferences (fun f : Fin N → Fin M₀ ↦ (occupiedBinCount f : ℝ))
      (fun _ ↦ (1 : ℝ)) := by
  classical
  rw [hasBoundedDifferences_iff]
  intro i x x' hxx'
  let S : Finset (Fin M₀) := (Finset.univ.erase i).image x
  have hS' : (Finset.univ.erase i).image x' = S :=
    Finset.image_congr fun j hj ↦ (hxx' j (Finset.mem_erase.mp hj).1).symm
  have himg (y : Fin N → Fin M₀) :
      Finset.univ.image y = insert (y i) ((Finset.univ.erase i).image y) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (congrArg y hj)
      · exact Or.inr ⟨j, ⟨hj, trivial⟩, rfl⟩
    · rintro (rfl | ⟨j, ⟨_, _⟩, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
  have hbound (y : Fin N → Fin M₀) (hy : (Finset.univ.erase i).image y = S) :
      S.card ≤ occupiedBinCount y ∧ occupiedBinCount y ≤ S.card + 1 := by
    rw [occupiedBinCount_def, himg y, hy]
    exact ⟨Finset.card_le_card (Finset.subset_insert _ _), Finset.card_insert_le _ _⟩
  obtain ⟨hx0, hx1⟩ := hbound x rfl
  obtain ⟨hx'0, hx'1⟩ := hbound x' hS'
  have hx0R : (S.card : ℝ) ≤ (occupiedBinCount x : ℝ) := by exact_mod_cast hx0
  have hx1R : (occupiedBinCount x : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hx1
  have hx'0R : (S.card : ℝ) ≤ (occupiedBinCount x' : ℝ) := by exact_mod_cast hx'0
  have hx'1R : (occupiedBinCount x' : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast hx'1
  rw [abs_le]
  constructor <;> linarith

/-- The uniform measure on `Fin N → Fin M₀` agrees with the `N`-fold product of the uniform
measure on `Fin M₀`. -/
theorem uniformOn_univ_fin_fun_eq_pi (N M₀ : ℕ) :
    uniformOn (Set.univ : Set (Fin N → Fin M₀)) =
      Measure.pi fun _ : Fin N ↦ uniformOn (Set.univ : Set (Fin M₀)) :=
  TauCeti.Probability.uniformOn_univ_pi

/-- Exact expected occupied-bin count under uniform multinomial assignment (`1 ≤ M₀`):
`∫ f, (occupiedBinCount f : ℝ) ∂uniformOn Set.univ = M₀ * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N)`. -/
theorem integral_occupiedBinCount_eq {N M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∫ f, (occupiedBinCount f : ℝ) ∂uniformOn (Set.univ : Set (Fin N → Fin M₀)) =
      (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) := by
  classical
  have : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let μ : Measure (Fin N → Fin M₀) := uniformOn (Set.univ : Set (Fin N → Fin M₀))
  have hpoint : ∀ f : Fin N → Fin M₀, (occupiedBinCount f : ℝ) =
      ∑ b : Fin M₀, (1 - if (∀ i : Fin N, f i ≠ b) then (1 : ℝ) else 0) := by
    intro f
    rw [occupiedBinCount_def]
    have hfilt : Finset.univ.image f =
        Finset.univ.filter (fun b : Fin M₀ ↦ ¬ ∀ i : Fin N, f i ≠ b) := by
      ext b
      simp
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  have hint_eq : ∫ f, (occupiedBinCount f : ℝ) ∂μ =
      ∑ b : Fin M₀, ∫ f, (1 - if (∀ i : Fin N, f i ≠ b) then (1 : ℝ) else 0) ∂μ := by
    simp_rw [hpoint]
    exact integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
  rw [hint_eq]
  have hterm : ∀ b : Fin M₀,
      ∫ f, (1 - if (∀ i : Fin N, f i ≠ b) then (1 : ℝ) else 0) ∂μ =
        1 - ((M₀ - 1 : ℝ) / M₀) ^ N := by
    intro b
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, smul_eq_mul, mul_one]
    congr 1
    rw [TauCeti.Probability.integral_uniformOn_univ]
    have hsum : (∑ f : Fin N → Fin M₀, if (∀ i : Fin N, f i ≠ b) then (1 : ℝ) else 0) =
        ((M₀ - 1 : ℝ) ^ N) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      let e : {f : Fin N → Fin M₀ // ∀ i : Fin N, f i ≠ b} ≃ (Fin N → {x : Fin M₀ // x ≠ b}) :=
        { toFun := fun f i ↦ ⟨f.val i, f.property i⟩
          invFun := fun g ↦ ⟨fun i ↦ (g i).val, fun i ↦ (g i).property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard_ne : Fintype.card {x : Fin M₀ // x ≠ b} = M₀ - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      have hcard : (Finset.univ.filter (fun f : Fin N → Fin M₀ ↦ ∀ i : Fin N, f i ≠ b)).card =
          (M₀ - 1) ^ N := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hcard_ne,
          Fintype.card_fin]
      rw [hcard, Nat.cast_pow, Nat.cast_sub hM₀, Nat.cast_one]
    rw [hsum, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      div_pow, inv_mul_eq_div]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exponential lower bound on the expected occupied-bin count (`1 ≤ M₀`):
`(M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) ≤ (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N)`. -/
theorem mul_one_sub_exp_neg_div_le {N M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    (M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) ≤
      (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) := by
  have hM₀pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀
  have h1M₀ : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  have hbase_nonneg : 0 ≤ (M₀ - 1 : ℝ) / M₀ := div_nonneg (by linarith) hM₀pos.le
  have hbase_le_exp : (M₀ - 1 : ℝ) / M₀ ≤ Real.exp (-(1 : ℝ) / M₀) := by
    have h := Real.add_one_le_exp (-(1 : ℝ) / M₀)
    have heq : -(1 : ℝ) / M₀ + 1 = (M₀ - 1 : ℝ) / M₀ := by field_simp; ring
    rwa [heq] at h
  have hpow_le : ((M₀ - 1 : ℝ) / M₀) ^ N ≤ Real.exp (-(N : ℝ) / M₀) := by
    calc
      ((M₀ - 1 : ℝ) / M₀) ^ N ≤ (Real.exp (-(1 : ℝ) / M₀)) ^ N :=
        pow_le_pow_left₀ hbase_nonneg hbase_le_exp N
      _ = Real.exp (N * (-(1 : ℝ) / M₀)) := (Real.exp_natCast_mul N _).symm
      _ = Real.exp (-(N : ℝ) / M₀) := by congr 1; ring
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hpow_le 1) hM₀pos.le

end ExpectationAndBoundedDifferences

/-! ### 3. McDiarmid tail and Markov lower bound -/

section McDiarmidAndMarkov

/-- Non-asymptotic McDiarmid lower-tail bound centered at the exact mean
`M₀ * (1 - ((M₀ - 1) / M₀) ^ N)`: for `1 ≤ M₀` and `K' ≤ M₀ * (1 - ((M₀ - 1) / M₀) ^ N)`,
`ballsBinsLeProb N M₀ K' ≤ Real.exp (-2 * (M₀ * (1 - ((M₀ - 1) / M₀) ^ N) - K') ^ 2 / N)`
(which at `N = 0` holds trivially via `exp (-2 * 0 / 0) = 1`). -/
theorem ballsBinsLeProb_le_exp_of_le_expectation {N M₀ K' : ℕ} (hM₀ : 1 ≤ M₀)
    (hK' : (K' : ℝ) ≤ (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N)) :
    ballsBinsLeProb N M₀ K' ≤
      Real.exp (-2 * ((M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) - K') ^ 2 / N) := by
  have : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let μ : Fin N → Measure (Fin M₀) := fun _ ↦ uniformOn (Set.univ : Set (Fin M₀))
  let φ : (Fin N → Fin M₀) → ℝ := fun f ↦ (occupiedBinCount f : ℝ)
  have hbd := hasBoundedDifferences_occupiedBinCount N M₀
  have hpi : uniformOn (Set.univ : Set (Fin N → Fin M₀)) = Measure.pi μ :=
    TauCeti.Probability.uniformOn_univ_pi
  have hmean : ∫ g, φ g ∂Measure.pi μ = (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) := by
    rw [← hpi]
    exact integral_occupiedBinCount_eq hM₀
  set ε : ℝ := (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) - K'
  have hε : 0 ≤ ε := sub_nonneg.mpr hK'
  have htail := hbd.measureReal_sub_integral_le_neg_le μ (Measurable.of_discrete) hε
  have hset : {f : Fin N → Fin M₀ | occupiedBinCount f ≤ K'} =
      {f : Fin N → Fin M₀ | φ f - ∫ g, φ g ∂Measure.pi μ ≤ -ε} := by
    ext f
    simp only [Set.mem_ofPred_eq, φ, hmean, ε]
    constructor
    · intro hf
      have hfR : (occupiedBinCount f : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hf
      linarith
    · intro hf
      have hfR : (occupiedBinCount f : ℝ) ≤ (K' : ℝ) := by linarith
      exact_mod_cast hfR
  have hsum : (∑ _ : Fin N, (1 : ℝ) ^ 2) = (N : ℝ) := by
    simp
  rw [ballsBinsLeProb_def, ← measureReal_def, hpi, hset]
  simpa [hsum, ε] using htail

/-- Non-asymptotic McDiarmid lower-tail bound using the exponential expectation minorant
`M₀ * (1 - Real.exp (-N / M₀))`: for `1 ≤ M₀` and `K' ≤ M₀ * (1 - Real.exp (-N / M₀))`,
`ballsBinsLeProb N M₀ K' ≤ Real.exp (-2 * (M₀ * (1 - Real.exp (-N / M₀)) - K') ^ 2 / N)`
(holding trivially at `N = 0` via `exp 0 = 1`). -/
theorem ballsBinsLeProb_le_exp {N M₀ K' : ℕ} (hM₀ : 1 ≤ M₀)
    (hK' : (K' : ℝ) ≤ (M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀))) :
    ballsBinsLeProb N M₀ K' ≤
      Real.exp (-2 * ((M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) - K') ^ 2 / N) := by
  have hmean := mul_one_sub_exp_neg_div_le (N := N) hM₀
  have hK'mean : (K' : ℝ) ≤ (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) := hK'.trans hmean
  refine (ballsBinsLeProb_le_exp_of_le_expectation hM₀ hK'mean).trans ?_
  rw [Real.exp_le_exp]
  have hε : 0 ≤ (M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) - K' := sub_nonneg.mpr hK'
  have hε_le : (M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) - K' ≤
      (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) - K' := sub_le_sub_right hmean _
  have hsq : ((M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) - K') ^ 2 ≤
      ((M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N) - K') ^ 2 :=
    pow_le_pow_left₀ hε hε_le 2
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

/-- Complementary Markov lower bound: if `1 ≤ M₀` and the expected occupancy
`M₀ * (1 - ((M₀ - 1) / M₀) ^ N₀)` is at most `K`, then
`(1 : ℝ) / (K + 1) ≤ ballsBinsLeProb N₀ M₀ K`. -/
theorem inv_add_one_le_ballsBinsLeProb {N₀ M₀ K : ℕ} (hM₀ : 1 ≤ M₀)
    (hK : (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N₀) ≤ K) :
    (1 : ℝ) / (K + 1) ≤ ballsBinsLeProb N₀ M₀ K := by
  have : Nonempty (Fin M₀) := Fin.pos_iff_nonempty.mp hM₀
  let μ : Measure (Fin N₀ → Fin M₀) := uniformOn (Set.univ : Set (Fin N₀ → Fin M₀))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun f : Fin N₀ → Fin M₀ ↦ (occupiedBinCount f : ℝ))
    (ae_of_all μ fun _ ↦ Nat.cast_nonneg _) Integrable.of_finite (K + 1 : ℝ)
  have hle_set : {f : Fin N₀ → Fin M₀ | (K + 1 : ℝ) ≤ (occupiedBinCount f : ℝ)} =
      {f : Fin N₀ → Fin M₀ | occupiedBinCount f ≤ K}ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor <;> intro hf
    · have hfN : K + 1 ≤ occupiedBinCount f := by exact_mod_cast hf
      omega
    · have hfN : K + 1 ≤ occupiedBinCount f := by omega
      exact_mod_cast hfN
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hcompl : μ.real {f : Fin N₀ → Fin M₀ | occupiedBinCount f ≤ K}ᶜ =
      1 - ballsBinsLeProb N₀ M₀ K := by
    rw [ballsBinsLeProb_def, ← measureReal_def]
    exact probReal_compl_eq_one_sub MeasurableSet.of_discrete
  rw [integral_occupiedBinCount_eq hM₀, hle_set, hcompl] at hmarkov
  have h1 : ((K : ℝ) + 1) * (1 - ballsBinsLeProb N₀ M₀ K) ≤ (K : ℝ) := hmarkov.trans hK
  have h2 : 1 - ballsBinsLeProb N₀ M₀ K ≤ (K : ℝ) / ((K : ℝ) + 1) :=
    (le_div_iff₀' hK1_pos).mpr h1
  have h3 : (1 : ℝ) / ((K : ℝ) + 1) = 1 - (K : ℝ) / ((K : ℝ) + 1) := by
    field_simp
    ring
  linarith

/-- For `2 ≤ M₀`, `Real.exp (-(N₀ : ℝ) / (M₀ - 1 : ℝ)) ≤ ((M₀ - 1 : ℝ) / M₀) ^ N₀`. -/
theorem exp_neg_div_sub_one_le_pow {N₀ M₀ : ℕ} (hM₀ : 2 ≤ M₀) :
    Real.exp (-(N₀ : ℝ) / (M₀ - 1 : ℝ)) ≤ ((M₀ - 1 : ℝ) / M₀) ^ N₀ := by
  have hM₀sub : (0 : ℝ) < (M₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
    linarith
  have hM₀pos : (0 : ℝ) < M₀ := by linarith
  have hinv : (M₀ : ℝ) / (M₀ - 1 : ℝ) ≤ Real.exp ((1 : ℝ) / (M₀ - 1 : ℝ)) := by
    have h := Real.add_one_le_exp ((1 : ℝ) / (M₀ - 1 : ℝ))
    have heq : (1 : ℝ) / (M₀ - 1 : ℝ) + 1 = (M₀ : ℝ) / (M₀ - 1 : ℝ) := by
      field_simp
      ring
    rwa [heq] at h
  have hbase : Real.exp (-(1 : ℝ) / (M₀ - 1 : ℝ)) ≤ (M₀ - 1 : ℝ) / M₀ := by
    have hneg : -(1 : ℝ) / (M₀ - 1 : ℝ) = -((1 : ℝ) / (M₀ - 1 : ℝ)) := by ring
    rw [hneg, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hM₀sub hM₀pos)]
    simpa [inv_div] using hinv
  calc
    Real.exp (-(N₀ : ℝ) / (M₀ - 1 : ℝ))
      = Real.exp ((N₀ : ℝ) * (-(1 : ℝ) / (M₀ - 1 : ℝ))) := by congr 1; ring
    _ = (Real.exp (-(1 : ℝ) / (M₀ - 1 : ℝ))) ^ N₀ := Real.exp_natCast_mul N₀ _
    _ ≤ ((M₀ - 1 : ℝ) / M₀) ^ N₀ := pow_le_pow_left₀ (Real.exp_pos _).le hbase N₀

/-- Markov lower bound via the exponential upper bound `M₀ * (1 - exp (-N₀ / (M₀ - 1))) ≤ K`
for `2 ≤ M₀`. -/
theorem inv_add_one_le_ballsBinsLeProb_of_exp_le {N₀ M₀ K : ℕ} (hM₀ : 2 ≤ M₀)
    (hK : (M₀ : ℝ) * (1 - Real.exp (-(N₀ : ℝ) / (M₀ - 1 : ℝ))) ≤ K) :
    (1 : ℝ) / (K + 1) ≤ ballsBinsLeProb N₀ M₀ K := by
  have hM₀pos : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
  have hmean : (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N₀) ≤
      (M₀ : ℝ) * (1 - Real.exp (-(N₀ : ℝ) / (M₀ - 1 : ℝ))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (exp_neg_div_sub_one_le_pow hM₀) 1) hM₀pos
  exact inv_add_one_le_ballsBinsLeProb (by omega) (hmean.trans hK)

/-- Combined non-asymptotic interval lower bound using Markov + stepwise recursion + McDiarmid:
for `1 ≤ M₀`, `N₀ ≤ N`, `K ≤ M₀`, `M₀ * (1 - ((M₀ - 1) / M₀) ^ N₀) ≤ K`, and
`K' ≤ M₀ * (1 - exp (-N / M₀))`,
`ballsBinsLeProb N M₀ K - ballsBinsLeProb N M₀ K'` is at least
`(1 / (K + 1)) * (K / M₀) ^ (N - N₀) - exp (-2 * (M₀ * (1 - exp (-N / M₀)) - K') ^ 2 / N)`. -/
theorem sub_ballsBinsLeProb_ge {N₀ N M₀ K K' : ℕ} (hM₀ : 1 ≤ M₀) (hN₀ : N₀ ≤ N)
    (hKM₀ : K ≤ M₀) (hK : (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N₀) ≤ K)
    (hK' : (K' : ℝ) ≤ (M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀))) :
    (1 : ℝ) / (K + 1) * ((K : ℝ) / M₀) ^ (N - N₀) -
        Real.exp (-2 * ((M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) - K') ^ 2 / N) ≤
      ballsBinsLeProb N M₀ K - ballsBinsLeProb N M₀ K' := by
  have hmarkov := inv_add_one_le_ballsBinsLeProb hM₀ hK
  have hiter := ballsBinsLeProb_iter_le hN₀ hM₀ hKM₀
  have hupper : (1 : ℝ) / (K + 1) * ((K : ℝ) / M₀) ^ (N - N₀) ≤ ballsBinsLeProb N M₀ K :=
    (mul_le_mul_of_nonneg_right hmarkov (pow_nonneg (by positivity) _)).trans hiter
  have hmcd := ballsBinsLeProb_le_exp hM₀ hK'
  exact sub_le_sub hupper hmcd

/-- Combined non-asymptotic interval lower bound assuming `2 ≤ M₀` and the exponential Markov
condition `M₀ * (1 - exp (-N₀ / (M₀ - 1))) ≤ K`. -/
theorem sub_ballsBinsLeProb_ge_of_exp_le {N₀ N M₀ K K' : ℕ} (hM₀ : 2 ≤ M₀) (hN₀ : N₀ ≤ N)
    (hKM₀ : K ≤ M₀)
    (hK : (M₀ : ℝ) * (1 - Real.exp (-(N₀ : ℝ) / (M₀ - 1 : ℝ))) ≤ K)
    (hK' : (K' : ℝ) ≤ (M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀))) :
    (1 : ℝ) / (K + 1) * ((K : ℝ) / M₀) ^ (N - N₀) -
        Real.exp (-2 * ((M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) - K') ^ 2 / N) ≤
      ballsBinsLeProb N M₀ K - ballsBinsLeProb N M₀ K' := by
  have hM₀pos : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
  have hmean : (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N₀) ≤
      (M₀ : ℝ) * (1 - Real.exp (-(N₀ : ℝ) / (M₀ - 1 : ℝ))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (exp_neg_div_sub_one_le_pow hM₀) 1) hM₀pos
  exact sub_ballsBinsLeProb_ge (by omega) hN₀ hKM₀ (hmean.trans hK) hK'

end McDiarmidAndMarkov

/-! ### 4. Joint non-vacuity witness -/

section Witness

private lemma exp_neg_witness_lt :
    Real.exp (-2 * ((5 : ℝ) * (1 - Real.exp (-(10 : ℝ) / 5)) - 0) ^ 2 / 10) < 1 / 19 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (7 : ℝ) < Real.exp 2 := by
    calc
      (7 : ℝ) < (2.7 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he.le 2
      _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 2 1).symm
      _ = Real.exp 2 := by norm_num
  have hexp_neg2 : Real.exp (-(10 : ℝ) / 5) < 1 / 7 := by
    have hneg : -(10 : ℝ) / 5 = -(2 : ℝ) := by norm_num
    rw [hneg, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by positivity) he2
  have hmean : (30 : ℝ) / 7 < (5 : ℝ) * (1 - Real.exp (-(10 : ℝ) / 5)) := by linarith
  have hexp_arg : -2 * ((5 : ℝ) * (1 - Real.exp (-(10 : ℝ) / 5)) - 0) ^ 2 / 10 < -3 := by
    have hsq : ((30 : ℝ) / 7) ^ 2 < ((5 : ℝ) * (1 - Real.exp (-(10 : ℝ) / 5)) - 0) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    linarith
  have he3 : (19 : ℝ) < Real.exp 3 := by
    calc
      (19 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
      _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 3 1).symm
      _ = Real.exp 3 := by norm_num
  calc
    Real.exp (-2 * ((5 : ℝ) * (1 - Real.exp (-(10 : ℝ) / 5)) - 0) ^ 2 / 10)
      < Real.exp (-3) := Real.exp_lt_exp.mpr hexp_arg
    _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
    _ < 1 / 19 := by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by positivity) he3

/-- Concrete joint non-vacuity witness for `ProbabilityTheory.sub_ballsBinsLeProb_ge`: with
`N = 10`, `M₀ = 5` (`Nontrivial (Fin 5)`), `N₀ = 7 < 10`, `K = 4 < 5`, and `K' = 0 < 4`, all
hypotheses hold simultaneously and the lower bound on
`ballsBinsLeProb 10 5 4 - ballsBinsLeProb 10 5 0` is strictly positive. -/
theorem exists_nontrivial_ballsBins_concentration_witness :
    ∃ (N₀ N M₀ K K' : ℕ),
      Nontrivial (Fin M₀) ∧ 2 ≤ M₀ ∧ N₀ < N ∧ 1 ≤ N ∧ K < M₀ ∧ K' < K ∧
        (M₀ : ℝ) * (1 - ((M₀ - 1 : ℝ) / M₀) ^ N₀) ≤ K ∧
        (K' : ℝ) ≤ (M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) ∧
        0 < (1 : ℝ) / (K + 1) * ((K : ℝ) / M₀) ^ (N - N₀) -
          Real.exp (-2 * ((M₀ : ℝ) * (1 - Real.exp (-(N : ℝ) / M₀)) - K') ^ 2 / N) ∧
        0 < ballsBinsLeProb N M₀ K - ballsBinsLeProb N M₀ K' := by
  refine ⟨7, 10, 5, 4, 0, inferInstance, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · norm_num
  · have hexp : Real.exp (-(10 : ℝ) / 5) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  · have hexp_bound := exp_neg_witness_lt
    norm_num at *
    linarith
  · have hK' : ((0 : ℕ) : ℝ) ≤ (5 : ℝ) * (1 - Real.exp (-(10 : ℝ) / 5)) := by
      have hexp : Real.exp (-(10 : ℝ) / 5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    have hsub := sub_ballsBinsLeProb_ge (N₀ := 7) (N := 10) (M₀ := 5) (K := 4) (K' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK'
    have hexp_bound := exp_neg_witness_lt
    have hpos :
        0 < (1 : ℝ) / (4 + 1) * ((4 : ℝ) / 5) ^ (10 - 7) -
          Real.exp (-2 * ((5 : ℝ) * (1 - Real.exp (-(10 : ℝ) / 5)) - 0) ^ 2 / 10) := by
      norm_num at *
      linarith
    exact hpos.trans_le (by simpa using hsub)

end Witness

end ProbabilityTheory
