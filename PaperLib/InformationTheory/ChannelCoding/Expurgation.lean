module

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.Probability.Independence.Tuplewise

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pairwise-Independent Random Codebooks and Gallager's Expurgation Method

Pairwise-independent random codebook ensembles over finite alphabets, Bhattacharyya moments and
positive-overlap mass, auxiliary and blocklength-$n$ expurgated error exponents, Gallager's
$s$-moment and Markov tail bounds, existence of finite optimal expurgation orders, Gallager's
$2M - 1 \to M$ and Scarlett–Peng–Merhav–Martinez–Guill\'en i F\`abregas's $(1 + \epsilon)M \to M$
deterministic subcode expurgation existence theorems, and concrete $\mathrm{BSC}(1/5)$ and
Bernstein parity-triple witnesses.

## Main declarations

* `InformationTheory.IsPairwiseIndepCodebook`, `InformationTheory.bhattacharyyaMoment`,
  `InformationTheory.bhattacharyyaPosMass`, `InformationTheory.expurgationAuxExponent`,
  `InformationTheory.expurgationObj`, `InformationTheory.IsOptimalExpurgationOrder`,
  `InformationTheory.expurgatedExponent`: pairwise-independent codebook ensembles and expurgation
  functionals.
* `InformationTheory.integral_bhattacharyyaCoeff_rpow_eq`,
  `InformationTheory.integral_mlErrProb_rpow_le`,
  `InformationTheory.integral_decoderErrProb_rpow_le`,
  `InformationTheory.measureReal_lt_errExponent_ge`,
  `InformationTheory.ofReal_le_measure_lt_errExponent`: Gallager's $s$-moment bound and Markov
  tail bound for per-message error exponents.
* `InformationTheory.inv_card_le_sum_sq`, `InformationTheory.sum_sq_le_bhattacharyyaMoment`,
  `InformationTheory.bhattacharyyaMoment_pos`,
  `InformationTheory.bhattacharyyaMoment_le_bhattacharyyaPosMass`,
  `InformationTheory.bhattacharyyaPosMass_pos`,
  `InformationTheory.tendsto_bhattacharyyaMoment_nhdsGT_zero`,
  `InformationTheory.continuousOn_expurgationObj`,
  `InformationTheory.tendsto_expurgationObj_atTop`,
  `InformationTheory.exists_isOptimalExpurgationOrder`: positivity, small-$s$ limit, continuity,
  coercivity, and attainment of optimal expurgation orders $\hat{\rho} \ge 1$.
* `InformationTheory.subcode_mlErrProb_le`, `InformationTheory.sum_sq_le_integral_mlErrProb_rpow`,
  `InformationTheory.integral_mlErrProb_rpow_pos`, `InformationTheory.exists_gallager_expurgation`,
  `InformationTheory.exists_gallager_expurgation_of_pairwise`,
  `InformationTheory.exists_refined_expurgation`,
  `InformationTheory.exists_refined_expurgation_of_pairwise`: deterministic subcode monotonicity,
  automatic strict moment positivity under pairwise independence, and $2M - 1 \to M$ and
  $(1 + \epsilon)M \to M$ expurgation existence theorems.
* `InformationTheory.bhattacharyyaMoment_symChannel_bool_uniform`,
  `InformationTheory.bhattacharyyaPosMass_symChannel_bool_uniform`,
  `InformationTheory.exists_isOptimalExpurgationOrder_symChannel_bool_uniform`,
  `InformationTheory.isOptimalExpurgationOrder_symChannel_bool_uniform_bounds`,
  `InformationTheory.isPairwiseIndepCodebook_xorTriple`,
  `InformationTheory.exists_gallager_expurgation_xorTriple`: $\mathrm{BSC}(1/5)$ and Bernstein
  parity-triple non-vacuity and separation witnesses.

## References

* Giuseppe Cocco, Albert Guillén i Fàbregas, Josep Font-Segura, *A Refinement of Expurgation*,
  arXiv:2307.12162 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Finset

namespace InformationTheory

/-! ### Pairwise-independent codebook ensembles and expurgation functionals -/

section PairwiseCodebook

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {M : ℕ}

/-- A family of `M` random codewords `X : Fin M → Ω → α` is a **pairwise-independent codebook
ensemble** with common marginal law `Q : PMF α` under `μ : Measure Ω` if each coordinate `X m`
is measurable with pushforward `Q.toMeasure` and any two distinct coordinates `X m, X k` (`m ≠ k`)
are independent under `μ`. -/
def IsPairwiseIndepCodebook (X : Fin M → Ω → α) (Q : PMF α) (μ : Measure Ω) : Prop :=
  (∀ m, Measurable (X m)) ∧ (∀ m, μ.map (X m) = Q.toMeasure) ∧
    Pairwise (fun m k ↦ IndepFun (X m) (X k) μ)

/-- Definitional unfolding of `IsPairwiseIndepCodebook`. -/
theorem isPairwiseIndepCodebook_def (X : Fin M → Ω → α) (Q : PMF α) (μ : Measure Ω) :
    IsPairwiseIndepCodebook X Q μ =
      ((∀ m, Measurable (X m)) ∧ (∀ m, μ.map (X m) = Q.toMeasure) ∧
        Pairwise (fun m k ↦ IndepFun (X m) (X k) μ)) :=
  rfl

/-- Characterization of `IsPairwiseIndepCodebook` in terms of measurability, common pushforward
law, and pairwise independence. -/
@[simp, grind =]
theorem isPairwiseIndepCodebook_iff {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω} :
    IsPairwiseIndepCodebook X Q μ ↔
      (∀ m, Measurable (X m)) ∧ (∀ m, μ.map (X m) = Q.toMeasure) ∧
        Pairwise (fun m k ↦ IndepFun (X m) (X k) μ) :=
  Iff.rfl

/-- Every codeword map in a pairwise-independent codebook ensemble is measurable. -/
theorem IsPairwiseIndepCodebook.measurable {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    (hX : IsPairwiseIndepCodebook X Q μ) (m : Fin M) : Measurable (X m) :=
  hX.1 m

/-- Every codeword map in a pairwise-independent codebook ensemble has pushforward law
`Q.toMeasure`. -/
theorem IsPairwiseIndepCodebook.map_eq {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    (hX : IsPairwiseIndepCodebook X Q μ) (m : Fin M) : μ.map (X m) = Q.toMeasure :=
  hX.2.1 m

/-- Distinct codeword maps in a pairwise-independent codebook ensemble are pairwise independent. -/
theorem IsPairwiseIndepCodebook.pairwise_indepFun {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    (hX : IsPairwiseIndepCodebook X Q μ) :
    Pairwise (fun m k ↦ IndepFun (X m) (X k) μ) :=
  hX.2.2

/-- Any two distinct codewords `m ≠ k` in a pairwise-independent codebook ensemble are independent
under `μ`. -/
theorem IsPairwiseIndepCodebook.indepFun {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    (hX : IsPairwiseIndepCodebook X Q μ) {m k : Fin M} (hmk : m ≠ k) :
    IndepFun (X m) (X k) μ :=
  hX.2.2 hmk

/-- On a probability space, a pairwise-independent codebook ensemble is $2$-tuplewise
independent. -/
theorem IsPairwiseIndepCodebook.isTuplewiseIndepFun_two {X : Fin M → Ω → α} {Q : PMF α}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) :
    IsTuplewiseIndepFun 2 X μ :=
  isTuplewiseIndepFun_two_iff.mpr hX.pairwise_indepFun

/-- On a probability space, `IsPairwiseIndepCodebook X Q μ` is equivalent to measurability,
common marginal law `Q.toMeasure`, and $2$-tuplewise independence `IsTuplewiseIndepFun 2 X μ`. -/
theorem isPairwiseIndepCodebook_iff_isTuplewiseIndepFun_two {X : Fin M → Ω → α} {Q : PMF α}
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsPairwiseIndepCodebook X Q μ ↔
      (∀ m, Measurable (X m)) ∧ (∀ m, μ.map (X m) = Q.toMeasure) ∧
        IsTuplewiseIndepFun 2 X μ := by
  rw [isPairwiseIndepCodebook_iff, isTuplewiseIndepFun_two_iff]

/-- Under `[MeasurableSingletonClass α]`, the single-codeword event `X m ⁻¹' {x}` has probability
`Q x`. -/
theorem IsPairwiseIndepCodebook.measure_preimage_singleton [MeasurableSingletonClass α]
    {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    (hX : IsPairwiseIndepCodebook X Q μ) (m : Fin M) (x : α) :
    μ (X m ⁻¹' {x}) = Q x := by
  rw [← Measure.map_apply (hX.measurable m) (measurableSet_singleton x), hX.map_eq m,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

/-- Under `[MeasurableSingletonClass α]`, the joint event `X m ⁻¹' {x} ∩ X k ⁻¹' {x'}` for
distinct `m ≠ k` has probability `Q x * Q x'`. -/
theorem IsPairwiseIndepCodebook.measure_inter_preimage_singleton [MeasurableSingletonClass α]
    {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    (hX : IsPairwiseIndepCodebook X Q μ) {m k : Fin M} (hmk : m ≠ k) (x x' : α) :
    μ (X m ⁻¹' {x} ∩ X k ⁻¹' {x'}) = Q x * Q x' := by
  rw [(hX.indepFun hmk).measure_inter_preimage_eq_mul {x} {x'}
    (measurableSet_singleton x) (measurableSet_singleton x'),
    hX.measure_preimage_singleton m x, hX.measure_preimage_singleton k x']

end PairwiseCodebook

section Functionals

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The **Bhattacharyya $s$-moment** $\mu_s(W, Q) = \sum_{x, x'} Q(x) Q(x') Z(W; x, x')^s$ of a
channel `W : α → PMF β` under input distribution `Q : PMF α`. -/
noncomputable def bhattacharyyaMoment (W : α → PMF β) (Q : PMF α) (s : ℝ) : ℝ :=
  ∑ x : α, ∑ x' : α, (Q x).toReal * (Q x').toReal * bhattacharyyaCoeff W x x' ^ s

/-- Definitional unfolding of `bhattacharyyaMoment`. -/
theorem bhattacharyyaMoment_def (W : α → PMF β) (Q : PMF α) (s : ℝ) :
    bhattacharyyaMoment W Q s =
      ∑ x : α, ∑ x' : α, (Q x).toReal * (Q x').toReal * bhattacharyyaCoeff W x x' ^ s :=
  rfl

/-- At order `s = 0`, the Bhattacharyya moment `bhattacharyyaMoment W Q 0` equals `1`. -/
@[simp, grind =]
theorem bhattacharyyaMoment_zero (W : α → PMF β) (Q : PMF α) :
    bhattacharyyaMoment W Q 0 = 1 := by
  simp only [bhattacharyyaMoment_def, Real.rpow_zero, mul_one, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one]

/-- Every Bhattacharyya moment `bhattacharyyaMoment W Q s` is nonnegative. -/
theorem bhattacharyyaMoment_nonneg (W : α → PMF β) (Q : PMF α) (s : ℝ) :
    0 ≤ bhattacharyyaMoment W Q s := by
  rw [bhattacharyyaMoment_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦ ?_
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W x x') s)

/-- For every `s ≥ 0`, the Bhattacharyya moment `bhattacharyyaMoment W Q s` is at most `1`. -/
theorem bhattacharyyaMoment_le_one (W : α → PMF β) (Q : PMF α) {s : ℝ} (hs : 0 ≤ s) :
    bhattacharyyaMoment W Q s ≤ 1 := by
  rw [bhattacharyyaMoment_def]
  calc
    ∑ x : α, ∑ x' : α, (Q x).toReal * (Q x').toReal * bhattacharyyaCoeff W x x' ^ s
      ≤ ∑ x : α, ∑ x' : α, (Q x).toReal * (Q x').toReal * 1 := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        exact Real.rpow_le_one (bhattacharyyaCoeff_nonneg W x x')
          (bhattacharyyaCoeff_le_one W x x') hs
    _ = 1 := by simp [← Finset.mul_sum]

/-- The **positive-overlap mass** $p_+(W, Q) = \sum_{Z(W; x, x') > 0} Q(x) Q(x')$ of a channel
`W : α → PMF β` under input distribution `Q : PMF α`. -/
noncomputable def bhattacharyyaPosMass (W : α → PMF β) (Q : PMF α) : ℝ :=
  ∑ x : α, ∑ x' : α,
    @ite ℝ (0 < bhattacharyyaCoeff W x x') (Classical.propDecidable _)
      ((Q x).toReal * (Q x').toReal) 0

/-- Definitional unfolding of `bhattacharyyaPosMass`. -/
theorem bhattacharyyaPosMass_def (W : α → PMF β) (Q : PMF α) :
    bhattacharyyaPosMass W Q =
      ∑ x : α, ∑ x' : α,
        @ite ℝ (0 < bhattacharyyaCoeff W x x') (Classical.propDecidable _)
          ((Q x).toReal * (Q x').toReal) 0 :=
  rfl

/-- Every positive-overlap mass `bhattacharyyaPosMass W Q` is nonnegative. -/
theorem bhattacharyyaPosMass_nonneg (W : α → PMF β) (Q : PMF α) :
    0 ≤ bhattacharyyaPosMass W Q := by
  classical
  rw [bhattacharyyaPosMass_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦ ?_
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

/-- Every positive-overlap mass `bhattacharyyaPosMass W Q` is at most `1`. -/
theorem bhattacharyyaPosMass_le_one (W : α → PMF β) (Q : PMF α) :
    bhattacharyyaPosMass W Q ≤ 1 := by
  classical
  rw [bhattacharyyaPosMass_def]
  calc
    ∑ x : α, ∑ x' : α,
        @ite ℝ (0 < bhattacharyyaCoeff W x x') (Classical.propDecidable _)
          ((Q x).toReal * (Q x').toReal) 0
      ≤ ∑ x : α, ∑ x' : α, (Q x).toReal * (Q x').toReal := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = 1 := by simp [← Finset.mul_sum]

/-- Cauchy–Schwarz lower bound on the collision probability $\sum_x Q(x)^2$ of a `PMF` over a
finite alphabet `α`: `(|α|)⁻¹ ≤ ∑ x, (Q x).toReal ^ 2`. -/
theorem inv_card_le_sum_sq (Q : PMF α) :
    (Fintype.card α : ℝ)⁻¹ ≤ ∑ x : α, (Q x).toReal ^ 2 := by
  have hne : Nonempty α := ⟨Q.support_nonempty.choose⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := fun x ↦ (Q x).toReal)
  rw [PMF.sum_toReal_eq_one, one_pow, Finset.card_univ] at hcs
  exact (inv_le_iff_one_le_mul₀' hcard_pos).mpr hcs

/-- The collision probability $\sum_x Q(x)^2$ of any `PMF α` is strictly positive. -/
theorem sum_sq_pos (Q : PMF α) : 0 < ∑ x : α, (Q x).toReal ^ 2 := by
  have hne : Nonempty α := ⟨Q.support_nonempty.choose⟩
  exact (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).trans_le (inv_card_le_sum_sq Q)

/-- Lower bound $\sum_x Q(x)^2 \le \mu_s(W, Q)$ from the diagonal terms `x' = x`, valid for all
real `s`. -/
theorem sum_sq_le_bhattacharyyaMoment (W : α → PMF β) (Q : PMF α) (s : ℝ) :
    ∑ x : α, (Q x).toReal ^ 2 ≤ bhattacharyyaMoment W Q s := by
  rw [bhattacharyyaMoment_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hsingle := Finset.single_le_sum
    (f := fun x' : α ↦ (Q x).toReal * (Q x').toReal * bhattacharyyaCoeff W x x' ^ s)
    (fun x' _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W x x') s))
    (Finset.mem_univ x)
  rwa [bhattacharyyaCoeff_self, Real.one_rpow, mul_one, ← sq] at hsingle

/-- Every Bhattacharyya moment `bhattacharyyaMoment W Q s` is strictly positive for all `s : ℝ`. -/
theorem bhattacharyyaMoment_pos (W : α → PMF β) (Q : PMF α) (s : ℝ) :
    0 < bhattacharyyaMoment W Q s :=
  (sum_sq_pos Q).trans_le (sum_sq_le_bhattacharyyaMoment W Q s)

/-- For every `s > 0`, `bhattacharyyaMoment W Q s ≤ bhattacharyyaPosMass W Q`. -/
theorem bhattacharyyaMoment_le_bhattacharyyaPosMass (W : α → PMF β) (Q : PMF α)
    {s : ℝ} (hs : 0 < s) :
    bhattacharyyaMoment W Q s ≤ bhattacharyyaPosMass W Q := by
  classical
  rw [bhattacharyyaMoment_def, bhattacharyyaPosMass_def]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun x' _ ↦ ?_
  split_ifs with hZ
  · have hle : bhattacharyyaCoeff W x x' ^ s ≤ 1 :=
      Real.rpow_le_one (bhattacharyyaCoeff_nonneg W x x') (bhattacharyyaCoeff_le_one W x x') hs.le
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hle (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · have hZ0 : bhattacharyyaCoeff W x x' = 0 :=
      le_antisymm (not_lt.mp hZ) (bhattacharyyaCoeff_nonneg W x x')
    rw [hZ0, Real.zero_rpow hs.ne', mul_zero]

/-- Lower bound $\sum_x Q(x)^2 \le p_+(W, Q)$ on the positive-overlap mass. -/
theorem sum_sq_le_bhattacharyyaPosMass (W : α → PMF β) (Q : PMF α) :
    ∑ x : α, (Q x).toReal ^ 2 ≤ bhattacharyyaPosMass W Q :=
  (sum_sq_le_bhattacharyyaMoment W Q 1).trans
    (bhattacharyyaMoment_le_bhattacharyyaPosMass W Q zero_lt_one)

/-- The positive-overlap mass `bhattacharyyaPosMass W Q` is strictly positive. -/
theorem bhattacharyyaPosMass_pos (W : α → PMF β) (Q : PMF α) :
    0 < bhattacharyyaPosMass W Q :=
  (sum_sq_pos Q).trans_le (sum_sq_le_bhattacharyyaPosMass W Q)

/-- The **auxiliary expurgation exponent**
$E_{\mathrm{x}}^n(\rho, Q, W) = -(\rho / n) \log_2 \mu_{1/\rho}(W, Q)$. -/
noncomputable def expurgationAuxExponent (n : ℕ) (ρ : ℝ) (Q : PMF α) (W : α → PMF β) : ℝ :=
  -(ρ / (n : ℝ)) * Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ))

/-- Definitional unfolding of `expurgationAuxExponent`. -/
theorem expurgationAuxExponent_def (n : ℕ) (ρ : ℝ) (Q : PMF α) (W : α → PMF β) :
    expurgationAuxExponent n ρ Q W =
      -(ρ / (n : ℝ)) * Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) :=
  rfl

/-- At order `ρ = 0`, `expurgationAuxExponent n 0 Q W = 0`. -/
@[simp, grind =]
theorem expurgationAuxExponent_zero (n : ℕ) (Q : PMF α) (W : α → PMF β) :
    expurgationAuxExponent n 0 Q W = 0 := by
  simp [expurgationAuxExponent_def]

/-- For every `ρ ≥ 0`, `expurgationAuxExponent n ρ Q W ≥ 0`. -/
theorem expurgationAuxExponent_nonneg (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (Q : PMF α) (W : α → PMF β) :
    0 ≤ expurgationAuxExponent n ρ Q W := by
  rw [expurgationAuxExponent_def]
  have hlog : Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) ≤ 0 :=
    Real.logb_nonpos one_lt_two (bhattacharyyaMoment_pos W Q (1 / ρ)).le
      (bhattacharyyaMoment_le_one W Q (one_div_nonneg.mpr hρ))
  exact mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (div_nonneg hρ (Nat.cast_nonneg n))) hlog

/-- The **expurgated optimization objective** $\rho \mapsto E_{\mathrm{x}}^n(\rho, Q, W) - \rho R$.
-/
noncomputable def expurgationObj (n : ℕ) (W : α → PMF β) (Q : PMF α) (R ρ : ℝ) : ℝ :=
  expurgationAuxExponent n ρ Q W - ρ * R

/-- Definitional unfolding of `expurgationObj`. -/
theorem expurgationObj_def (n : ℕ) (W : α → PMF β) (Q : PMF α) (R ρ : ℝ) :
    expurgationObj n W Q R ρ = expurgationAuxExponent n ρ Q W - ρ * R :=
  rfl

/-- At order `ρ = 0`, `expurgationObj n W Q R 0 = 0`. -/
@[simp, grind =]
theorem expurgationObj_zero (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ) :
    expurgationObj n W Q R 0 = 0 := by
  simp [expurgationObj_def]

/-- Factored form `expurgationObj n W Q R ρ = ρ * (-(log_2 μ_{1/ρ} / n) - R)`. -/
theorem expurgationObj_eq_mul (n : ℕ) (W : α → PMF β) (Q : PMF α) (R ρ : ℝ) :
    expurgationObj n W Q R ρ =
      ρ * (-(Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) / (n : ℝ)) - R) := by
  rw [expurgationObj_def, expurgationAuxExponent_def]
  ring

/-- Predicate asserting that `ρ` is an **optimal expurgation order** at `(n, W, Q, R)`:
`1 ≤ ρ` and `ρ` maximizes `expurgationObj n W Q R` over `Set.Ici 1`. -/
def IsOptimalExpurgationOrder (n : ℕ) (W : α → PMF β) (Q : PMF α) (R ρ : ℝ) : Prop :=
  1 ≤ ρ ∧ IsMaxOn (expurgationObj n W Q R) (Set.Ici 1) ρ

/-- Definitional unfolding of `IsOptimalExpurgationOrder`. -/
theorem isOptimalExpurgationOrder_def (n : ℕ) (W : α → PMF β) (Q : PMF α) (R ρ : ℝ) :
    IsOptimalExpurgationOrder n W Q R ρ =
      (1 ≤ ρ ∧ IsMaxOn (expurgationObj n W Q R) (Set.Ici 1) ρ) :=
  rfl

/-- Characterization of `IsOptimalExpurgationOrder`. -/
@[simp, grind =]
theorem isOptimalExpurgationOrder_iff {n : ℕ} {W : α → PMF β} {Q : PMF α} {R ρ : ℝ} :
    IsOptimalExpurgationOrder n W Q R ρ ↔
      1 ≤ ρ ∧ IsMaxOn (expurgationObj n W Q R) (Set.Ici 1) ρ :=
  Iff.rfl

/-- An optimal expurgation order satisfies `1 ≤ ρ`. -/
theorem IsOptimalExpurgationOrder.one_le {n : ℕ} {W : α → PMF β} {Q : PMF α} {R ρ : ℝ}
    (hρ : IsOptimalExpurgationOrder n W Q R ρ) : 1 ≤ ρ :=
  hρ.1

/-- An optimal expurgation order attains the maximum of `expurgationObj n W Q R` on `Set.Ici 1`. -/
theorem IsOptimalExpurgationOrder.isMaxOn {n : ℕ} {W : α → PMF β} {Q : PMF α} {R ρ : ℝ}
    (hρ : IsOptimalExpurgationOrder n W Q R ρ) :
    IsMaxOn (expurgationObj n W Q R) (Set.Ici 1) ρ :=
  hρ.2

/-- Optimality inequality for `IsOptimalExpurgationOrder`: every `ρ' ≥ 1` satisfies
`expurgationObj n W Q R ρ' ≤ expurgationObj n W Q R ρ`. -/
theorem IsOptimalExpurgationOrder.le {n : ℕ} {W : α → PMF β} {Q : PMF α} {R ρ : ℝ}
    (hρ : IsOptimalExpurgationOrder n W Q R ρ) {ρ' : ℝ} (hρ' : 1 ≤ ρ') :
    expurgationObj n W Q R ρ' ≤ expurgationObj n W Q R ρ :=
  hρ.2 hρ'

/-- The **blocklength-$n$ expurgated exponent** $E_{\mathrm{ex}}^n(R, Q, W) \in \mathrm{WithTop}\,
\mathbb{R}$, defined as the supremum of `expurgationObj n W Q R` over `Set.Ici 1`, returning `⊤`
when unbounded above. -/
noncomputable def expurgatedExponent (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ) : WithTop ℝ :=
  @ite (WithTop ℝ) (BddAbove (expurgationObj n W Q R '' Set.Ici 1)) (Classical.propDecidable _)
    ((sSup (expurgationObj n W Q R '' Set.Ici 1) : ℝ) : WithTop ℝ) ⊤

/-- Definitional unfolding of `expurgatedExponent`. -/
theorem expurgatedExponent_def (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ) :
    expurgatedExponent n W Q R =
      @ite (WithTop ℝ) (BddAbove (expurgationObj n W Q R '' Set.Ici 1))
        (Classical.propDecidable _)
        ((sSup (expurgationObj n W Q R '' Set.Ici 1) : ℝ) : WithTop ℝ) ⊤ :=
  rfl

/-- Every order `ρ ≥ 1` lower-bounds `expurgatedExponent n W Q R`. -/
theorem le_expurgatedExponent (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (expurgationObj n W Q R ρ : WithTop ℝ) ≤ expurgatedExponent n W Q R := by
  rw [expurgatedExponent_def]
  by_cases hbdd : BddAbove (expurgationObj n W Q R '' Set.Ici 1)
  · rw [ite_eq_left hbdd, WithTop.coe_le_coe]
    exact le_csSup hbdd ⟨ρ, hρ, rfl⟩
  · rw [ite_eq_right hbdd]
    exact le_top

/-- An optimal expurgation order attains `expurgatedExponent n W Q R`. -/
theorem IsOptimalExpurgationOrder.expurgatedExponent_eq {n : ℕ} {W : α → PMF β} {Q : PMF α}
    {R ρ : ℝ} (hρ : IsOptimalExpurgationOrder n W Q R ρ) :
    expurgatedExponent n W Q R = (expurgationObj n W Q R ρ : WithTop ℝ) := by
  have hbdd : BddAbove (expurgationObj n W Q R '' Set.Ici 1) := by
    refine ⟨expurgationObj n W Q R ρ, ?_⟩
    rintro _ ⟨ρ', hρ', rfl⟩
    exact hρ.le hρ'
  rw [expurgatedExponent_def, ite_eq_left hbdd]
  congr 1
  refine le_antisymm ?_ (le_csSup hbdd ⟨ρ, hρ.one_le, rfl⟩)
  refine csSup_le ⟨expurgationObj n W Q R ρ, ⟨ρ, hρ.one_le, rfl⟩⟩ ?_
  rintro _ ⟨ρ', hρ', rfl⟩
  exact hρ.le hρ'

/-- Finiteness characterization of `expurgatedExponent`: it is `≠ ⊤` iff the objective is bounded
above on `Set.Ici 1`. -/
theorem expurgatedExponent_ne_top_iff (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ) :
    expurgatedExponent n W Q R ≠ ⊤ ↔ BddAbove (expurgationObj n W Q R '' Set.Ici 1) := by
  rw [expurgatedExponent_def]
  by_cases hbdd : BddAbove (expurgationObj n W Q R '' Set.Ici 1)
  · simp [hbdd, WithTop.coe_ne_top]
  · simp [hbdd]

/-- Strict-finiteness characterization of `expurgatedExponent`: it is `< ⊤` iff the objective is
bounded above on `Set.Ici 1`. -/
theorem expurgatedExponent_lt_top_iff (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ) :
    expurgatedExponent n W Q R < ⊤ ↔ BddAbove (expurgationObj n W Q R '' Set.Ici 1) := by
  rw [lt_top_iff_ne_top, expurgatedExponent_ne_top_iff]

end Functionals

/-! ### Gallager's $s$-moment bound and Markov tail bound -/

section GallagerMomentAndTail

section IndicatorDecomp

variable {Ω α β : Type*} [Fintype α] [Fintype β] {M : ℕ}

private lemma bhattacharyyaCoeff_rpow_eq_sum {X : Fin M → Ω → α} (W : α → PMF β)
    (m k : Fin M) (s : ℝ) :
    (fun ω ↦ bhattacharyyaCoeff W (X m ω) (X k ω) ^ s) =
      fun ω ↦ ∑ x : α, ∑ x' : α,
        (X m ⁻¹' {x} ∩ X k ⁻¹' {x'}).indicator (fun _ ↦ bhattacharyyaCoeff W x x' ^ s) ω := by
  ext ω
  symm
  calc
    ∑ x : α, ∑ x' : α,
        (X m ⁻¹' {x} ∩ X k ⁻¹' {x'}).indicator (fun _ ↦ bhattacharyyaCoeff W x x' ^ s) ω
      = ∑ x' : α,
          (X m ⁻¹' {X m ω} ∩ X k ⁻¹' {x'}).indicator
            (fun _ ↦ bhattacharyyaCoeff W (X m ω) x' ^ s) ω := by
        refine Finset.sum_eq_single_of_mem (X m ω) (Finset.mem_univ _) fun x _ hx ↦ ?_
        refine Finset.sum_eq_zero fun x' _ ↦ ?_
        rw [Set.indicator_of_notMem]
        rintro ⟨h1, _⟩
        exact hx h1.symm
    _ = (X m ⁻¹' {X m ω} ∩ X k ⁻¹' {X k ω}).indicator
          (fun _ ↦ bhattacharyyaCoeff W (X m ω) (X k ω) ^ s) ω := by
        refine Finset.sum_eq_single_of_mem (X k ω) (Finset.mem_univ _) fun x' _ hx' ↦ ?_
        rw [Set.indicator_of_notMem]
        rintro ⟨_, h2⟩
        exact hx' h2.symm
    _ = bhattacharyyaCoeff W (X m ω) (X k ω) ^ s := by
        rw [Set.indicator_of_mem]
        exact ⟨rfl, rfl⟩

end IndicatorDecomp

section MeasurabilityAndIntegrability

variable {Ω α β : Type*} [MeasurableSpace Ω] [Finite α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}

private lemma measurable_bhattacharyyaCoeff_rpow {X : Fin M → Ω → α}
    (hX : ∀ m, Measurable (X m)) (W : α → PMF β) (m k : Fin M) (s : ℝ) :
    Measurable fun ω ↦ bhattacharyyaCoeff W (X m ω) (X k ω) ^ s := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [bhattacharyyaCoeff_rpow_eq_sum W m k s]
  refine Finset.measurable_sum Finset.univ fun x _ ↦
    Finset.measurable_sum Finset.univ fun x' _ ↦ ?_
  exact measurable_const.indicator
    ((hX m (measurableSet_singleton x)).inter (hX k (measurableSet_singleton x')))

private lemma integrable_bhattacharyyaCoeff_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Fin M → Ω → α} (hX : ∀ m, Measurable (X m)) (W : α → PMF β)
    (m k : Fin M) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ bhattacharyyaCoeff W (X m ω) (X k ω) ^ s) μ := by
  refine Integrable.of_mem_Icc 0 1 (measurable_bhattacharyyaCoeff_rpow hX W m k s).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨Real.rpow_nonneg (bhattacharyyaCoeff_nonneg _ _ _) s,
      Real.rpow_le_one (bhattacharyyaCoeff_nonneg _ _ _) (bhattacharyyaCoeff_le_one _ _ _) hs⟩)

private lemma measurable_mlErrProb {X : Fin M → Ω → α}
    (hX : ∀ m, Measurable (X m)) (W : α → PMF β) (m : Fin M) :
    Measurable fun ω ↦ mlErrProb W (fun i ↦ X i ω) m := by
  let f : (Fin M → α) → ℝ := fun c ↦ mlErrProb W c m
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp (Measurable.of_eval hX)

private lemma measurable_mlErrProb_rpow {X : Fin M → Ω → α}
    (hX : ∀ m, Measurable (X m)) (W : α → PMF β) (m : Fin M) (s : ℝ) :
    Measurable fun ω ↦ mlErrProb W (fun i ↦ X i ω) m ^ s := by
  let f : (Fin M → α) → ℝ := fun c ↦ mlErrProb W c m ^ s
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp (Measurable.of_eval hX)

private lemma integrable_mlErrProb_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Fin M → Ω → α} (hX : ∀ m, Measurable (X m)) (W : α → PMF β)
    (m : Fin M) (s : ℝ) :
    Integrable (fun ω ↦ mlErrProb W (fun i ↦ X i ω) m ^ s) μ := by
  let f : (Fin M → α) → ℝ := fun c ↦ mlErrProb W c m ^ s
  let _ : Fintype α := Fintype.ofFinite α
  obtain ⟨B, hB⟩ := Finset.exists_le (Finset.univ.image fun c : Fin M → α ↦ |f c|)
  refine Integrable.of_mem_Icc (-max B 0) (max B 0)
    (measurable_mlErrProb_rpow hX W m s).aemeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hc := hB |f (fun i ↦ X i ω)| (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [abs_le] at hc
  exact ⟨(neg_le_neg (le_max_left B 0)).trans hc.1, hc.2.trans (le_max_left B 0)⟩

private lemma measurable_decoderErrProb_rpow {X : Fin M → Ω → α}
    (hX : ∀ m, Measurable (X m)) (W : α → PMF β) {g : Ω → β → Fin M} (hg_meas : Measurable g)
    (m : Fin M) (s : ℝ) :
    Measurable fun ω ↦ decoderErrProb W (fun i ↦ X i ω) (g ω) m ^ s := by
  let f : (Fin M → α) × (β → Fin M) → ℝ := fun p ↦ decoderErrProb W p.1 p.2 m ^ s
  have hf : Measurable f := measurable_of_countable f
  exact hf.comp ((Measurable.of_eval hX).prodMk hg_meas)

private lemma integrable_decoderErrProb_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Fin M → Ω → α} (hX : ∀ m, Measurable (X m)) (W : α → PMF β)
    {g : Ω → β → Fin M} (hg_meas : Measurable g) (m : Fin M) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ decoderErrProb W (fun i ↦ X i ω) (g ω) m ^ s) μ := by
  refine Integrable.of_mem_Icc 0 1
    (measurable_decoderErrProb_rpow hX W hg_meas m s).aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨Real.rpow_nonneg (decoderErrProb_nonneg _ _ _ _) s,
      Real.rpow_le_one (decoderErrProb_nonneg _ _ _ _) (decoderErrProb_le_one _ _ _ _) hs⟩)

end MeasurabilityAndIntegrability

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}

/-- **Pairwise Bhattacharyya moment identity**: for distinct codewords `m ≠ k` in a
pairwise-independent codebook ensemble with marginal law `Q`, the expectation of
`bhattacharyyaCoeff W (X m ω) (X k ω) ^ s` equals `bhattacharyyaMoment W Q s`. -/
theorem integral_bhattacharyyaCoeff_rpow_eq {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    {m k : Fin M} (hmk : m ≠ k) (s : ℝ) :
    ∫ ω, bhattacharyyaCoeff W (X m ω) (X k ω) ^ s ∂μ = bhattacharyyaMoment W Q s := by
  have hdecomp := bhattacharyyaCoeff_rpow_eq_sum (X := X) W m k s
  have hint_term : ∀ x x' : α,
      Integrable (fun ω ↦ (X m ⁻¹' {x} ∩ X k ⁻¹' {x'}).indicator
        (fun _ ↦ bhattacharyyaCoeff W x x' ^ s) ω) μ := fun x x' ↦ by
    refine (integrable_const _).indicator ?_
    exact (hX.measurable m (measurableSet_singleton x)).inter
      (hX.measurable k (measurableSet_singleton x'))
  have hint_row : ∀ x : α,
      Integrable (fun ω ↦ ∑ x' : α, (X m ⁻¹' {x} ∩ X k ⁻¹' {x'}).indicator
        (fun _ ↦ bhattacharyyaCoeff W x x' ^ s) ω) μ :=
    fun x ↦ integrable_finsetSum _ fun x' _ ↦ hint_term x x'
  rw [hdecomp, integral_finsetSum _ fun x _ ↦ hint_row x, bhattacharyyaMoment_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun x' _ ↦ hint_term x x']
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  have hs_meas : MeasurableSet (X m ⁻¹' {x} ∩ X k ⁻¹' {x'}) :=
    (hX.measurable m (measurableSet_singleton x)).inter
      (hX.measurable k (measurableSet_singleton x'))
  rw [integral_indicator_const _ hs_meas, smul_eq_mul, measureReal_def,
    hX.measure_inter_preimage_singleton hmk x x', ENNReal.toReal_mul]

/-- **Gallager's $s$-moment bound** on the worst-case per-message ML error probability: under a
pairwise-independent codebook ensemble with marginal law `Q` and `0 < s ≤ 1`,
`∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ ≤ ((M - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s`. -/
theorem integral_mlErrProb_rpow_le {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    (m : Fin M) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ ≤
      ((M - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s := by
  have hint_lhs : Integrable (fun ω ↦ mlErrProb W (fun i ↦ X i ω) m ^ s) μ :=
    integrable_mlErrProb_rpow hX.measurable W m s
  have hint_term : ∀ k ∈ Finset.univ.erase m,
      Integrable (fun ω ↦ bhattacharyyaCoeff W (X m ω) (X k ω) ^ s) μ :=
    fun k _ ↦ integrable_bhattacharyyaCoeff_rpow hX.measurable W m k hs₀.le
  have hint_rhs : Integrable (fun ω ↦ ∑ k ∈ Finset.univ.erase m,
      bhattacharyyaCoeff W (X m ω) (X k ω) ^ s) μ :=
    integrable_finsetSum _ hint_term
  calc
    ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ
      ≤ ∫ ω, (∑ k ∈ Finset.univ.erase m, bhattacharyyaCoeff W (X m ω) (X k ω) ^ s) ∂μ := by
        refine integral_mono hint_lhs hint_rhs fun ω ↦ ?_
        exact mlErrProb_rpow_le_sum_bhattacharyyaCoeff_rpow W (fun i ↦ X i ω) m hs₀ hs₁
    _ = ∑ k ∈ Finset.univ.erase m, ∫ ω, bhattacharyyaCoeff W (X m ω) (X k ω) ^ s ∂μ :=
        integral_finsetSum _ hint_term
    _ = ∑ _k ∈ Finset.univ.erase m, bhattacharyyaMoment W Q s := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact integral_bhattacharyyaCoeff_rpow_eq hX W (Finset.ne_of_mem_erase hk).symm s
    _ = ((M - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- **Gallager's $s$-moment bound** for any measurable family of ML decoders `g : Ω → β → Fin M`:
under a pairwise-independent codebook ensemble and `0 < s ≤ 1`,
`∫ ω, decoderErrProb W (fun i ↦ X i ω) (g ω) m ^ s ∂μ ≤ ((M - 1 : ℕ) : ℝ) * μ_s(W, Q)`. -/
theorem integral_decoderErrProb_rpow_le {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    {g : Ω → β → Fin M} (hg_meas : Measurable g)
    (hg : ∀ ω, IsMLDecoder W (fun i ↦ X i ω) (g ω))
    (m : Fin M) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ∫ ω, decoderErrProb W (fun i ↦ X i ω) (g ω) m ^ s ∂μ ≤
      ((M - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s := by
  have hint_lhs : Integrable (fun ω ↦ decoderErrProb W (fun i ↦ X i ω) (g ω) m ^ s) μ :=
    integrable_decoderErrProb_rpow hX.measurable W hg_meas m hs₀.le
  have hint_ml : Integrable (fun ω ↦ mlErrProb W (fun i ↦ X i ω) m ^ s) μ :=
    integrable_mlErrProb_rpow hX.measurable W m s
  have hle : ∫ ω, decoderErrProb W (fun i ↦ X i ω) (g ω) m ^ s ∂μ ≤
      ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ := by
    refine integral_mono hint_lhs hint_ml fun ω ↦ ?_
    exact Real.rpow_le_rpow (decoderErrProb_nonneg _ _ _ _)
      ((hg ω).decoderErrProb_le_mlErrProb m) hs₀.le
  exact hle.trans (integral_mlErrProb_rpow_le hX W m hs₀ hs₁)

/-- **Markov tail bound** (real-probability form) for the per-message ML error exponent under a
pairwise-independent codebook ensemble: for `0 < n`, `1 ≤ ρ`, `0 < γ`, and any `R : ℝ`,
`1 - (M - 1) / (2 ^ (n * R) * γ) ≤ μ.real {ω | ... < errExponent n (mlErrProb W (X · ω) m)}`. -/
theorem measureReal_lt_errExponent_ge {n : ℕ} (hn : 0 < n)
    {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M)
    {ρ γ : ℝ} (hρ : 1 ≤ ρ) (hγ : 0 < γ) (R : ℝ) :
    1 - ((M - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ) ≤
      μ.real {ω | ((expurgationObj n W Q R ρ - (ρ / (n : ℝ)) * Real.logb 2 γ : ℝ) :
        WithTop ℝ) < errExponent n (mlErrProb W (fun i ↦ X i ω) m)} := by
  set s : ℝ := 1 / ρ
  have hs₀ : 0 < s := one_div_pos.mpr (zero_lt_one.trans_le hρ)
  have hs₁ : s ≤ 1 := div_le_one_of_le₀ hρ (zero_le_one.trans hρ)
  have hμ_pos : 0 < bhattacharyyaMoment W Q s := bhattacharyyaMoment_pos W Q s
  set a : ℝ := expurgationObj n W Q R ρ - (ρ / (n : ℝ)) * Real.logb 2 γ
  set t : ℝ := (2 : ℝ) ^ (-(n : ℝ) * a)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos zero_lt_two _
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hρ_ne : ρ ≠ 0 := (zero_lt_one.trans_le hρ).ne'
  have hna : -(n : ℝ) * a =
      ρ * (Real.logb 2 (bhattacharyyaMoment W Q s) + (n : ℝ) * R + Real.logb 2 γ) := by
    simp only [a, expurgationObj_def, expurgationAuxExponent_def, s]
    field_simp [hn_ne]
    ring
  have hts : t ^ s = bhattacharyyaMoment W Q s * (2 : ℝ) ^ ((n : ℝ) * R) * γ := by
    calc
      t ^ s = (2 : ℝ) ^ ((-(n : ℝ) * a) * s) := by
          rw [← Real.rpow_mul zero_le_two]
      _ = (2 : ℝ) ^ (Real.logb 2 (bhattacharyyaMoment W Q s) + (n : ℝ) * R + Real.logb 2 γ) := by
          rw [hna]
          congr 1
          simp only [s]
          field_simp [hρ_ne]
      _ = (2 : ℝ) ^ Real.logb 2 (bhattacharyyaMoment W Q s) *
            (2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ Real.logb 2 γ := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two]
      _ = bhattacharyyaMoment W Q s * (2 : ℝ) ^ ((n : ℝ) * R) * γ := by
          rw [Real.rpow_logb zero_lt_two (by norm_num) hμ_pos,
            Real.rpow_logb zero_lt_two (by norm_num) hγ]
  let E : Set Ω := {ω | (a : WithTop ℝ) < errExponent n (mlErrProb W (fun i ↦ X i ω) m)}
  have hE_eq : E = (fun ω ↦ mlErrProb W (fun i ↦ X i ω) m) ⁻¹' Set.Iio t := by
    ext ω
    exact lt_errExponent_iff hn (mlErrProb_nonneg W (fun i ↦ X i ω) m)
  have hEc_eq : Eᶜ = {ω | t ^ s ≤ mlErrProb W (fun i ↦ X i ω) m ^ s} := by
    ext ω
    rw [Set.mem_compl_iff, hE_eq, Set.mem_preimage, Set.mem_Iio, not_lt, Set.mem_ofPred_eq,
      ← Real.rpow_le_rpow_iff ht_pos.le (mlErrProb_nonneg W (fun i ↦ X i ω) m) hs₀]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (measurable_mlErrProb hX.measurable W m) measurableSet_Iio
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (mlErrProb_nonneg _ _ _) s)
    (integrable_mlErrProb_rpow (μ := μ) hX.measurable W m s) (t ^ s)
  have hEc_le : μ.real Eᶜ ≤ ((M - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ) := by
    rw [← hEc_eq] at hmarkov
    have h1 : t ^ s * μ.real Eᶜ ≤ ((M - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s :=
      hmarkov.trans (integral_mlErrProb_rpow_le hX W m hs₀ hs₁)
    rw [le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hγ)]
    have h2 : μ.real Eᶜ * ((2 : ℝ) ^ ((n : ℝ) * R) * γ) * bhattacharyyaMoment W Q s ≤
        ((M - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s := by
      calc
        μ.real Eᶜ * ((2 : ℝ) ^ ((n : ℝ) * R) * γ) * bhattacharyyaMoment W Q s
          = t ^ s * μ.real Eᶜ := by rw [hts]; ring
        _ ≤ ((M - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s := h1
    exact le_of_mul_le_mul_right h2 hμ_pos
  have hcompl : μ.real Eᶜ = 1 - μ.real E := by
    rw [measureReal_compl hE_meas, probReal_univ]
  have hgoal : 1 - ((M - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ) ≤ μ.real E := by linarith
  exact hgoal

/-- **Markov tail bound** (`ℝ≥0∞`-measure form) for the per-message ML error exponent under a
pairwise-independent codebook ensemble. -/
theorem ofReal_le_measure_lt_errExponent {n : ℕ} (hn : 0 < n)
    {X : Fin M → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M)
    {ρ γ : ℝ} (hρ : 1 ≤ ρ) (hγ : 0 < γ) (R : ℝ) :
    ENNReal.ofReal (1 - ((M - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ)) ≤
      μ {ω | ((expurgationObj n W Q R ρ - (ρ / (n : ℝ)) * Real.logb 2 γ : ℝ) :
        WithTop ℝ) < errExponent n (mlErrProb W (fun i ↦ X i ω) m)} := by
  rw [← MeasureTheory.ofReal_measureReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (measureReal_lt_errExponent_ge hn hX W m hρ hγ R)

end GallagerMomentAndTail

/-! ### Small-$s$ limit, continuity, and attainment of optimal expurgation order -/

section ExpurgatedOptimization

variable {α β : Type*} [Fintype α] [Fintype β]

/-- As `s → 0⁺`, the Bhattacharyya moment `bhattacharyyaMoment W Q s` converges to the
positive-overlap mass `bhattacharyyaPosMass W Q`. -/
theorem tendsto_bhattacharyyaMoment_nhdsGT_zero (W : α → PMF β) (Q : PMF α) :
    Tendsto (bhattacharyyaMoment W Q) (𝓝[>] 0) (𝓝 (bhattacharyyaPosMass W Q)) := by
  classical
  have hfn : bhattacharyyaMoment W Q =
      fun s ↦ ∑ x : α, ∑ x' : α, (Q x).toReal * (Q x').toReal * bhattacharyyaCoeff W x x' ^ s :=
    funext fun s ↦ bhattacharyyaMoment_def W Q s
  rw [hfn, bhattacharyyaPosMass_def]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ tendsto_finsetSum Finset.univ fun x' _ ↦ ?_
  by_cases hZ : 0 < bhattacharyyaCoeff W x x'
  · rw [ite_eq_left hZ]
    have hlim : Tendsto (fun s : ℝ ↦ (Q x).toReal * (Q x').toReal * bhattacharyyaCoeff W x x' ^ s)
        (𝓝 0) (𝓝 ((Q x).toReal * (Q x').toReal * 1)) := by
      refine Tendsto.mul tendsto_const_nhds ?_
      simpa [Real.rpow_zero] using
        ((Real.continuous_const_rpow hZ.ne').tendsto 0)
    rw [mul_one] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · rw [ite_eq_right hZ]
    have hZ0 : bhattacharyyaCoeff W x x' = 0 :=
      le_antisymm (not_lt.mp hZ) (bhattacharyyaCoeff_nonneg W x x')
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [hZ0, Real.zero_rpow hs.ne', mul_zero]

/-- As `ρ → +∞`, `bhattacharyyaMoment W Q (1 / ρ)` converges to `bhattacharyyaPosMass W Q`. -/
theorem tendsto_bhattacharyyaMoment_inv_atTop (W : α → PMF β) (Q : PMF α) :
    Tendsto (fun ρ : ℝ ↦ bhattacharyyaMoment W Q (1 / ρ)) atTop (𝓝 (bhattacharyyaPosMass W Q)) := by
  simp_rw [one_div]
  exact (tendsto_bhattacharyyaMoment_nhdsGT_zero W Q).comp tendsto_inv_atTop_nhdsGT_zero

/-- The expurgated objective `ρ ↦ expurgationObj n W Q R ρ` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_expurgationObj (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ) :
    ContinuousOn (expurgationObj n W Q R) (Set.Ioi 0) := by
  have hmom : ContinuousOn (fun ρ : ℝ ↦ bhattacharyyaMoment W Q (1 / ρ)) (Set.Ioi 0) := by
    simp_rw [fun s ↦ bhattacharyyaMoment_def W Q s]
    refine continuousOn_finsetSum Finset.univ fun x _ ↦
      continuousOn_finsetSum Finset.univ fun x' _ ↦ ?_
    by_cases hZ : 0 < bhattacharyyaCoeff W x x'
    · refine continuousOn_const.mul ?_
      refine (Real.continuous_const_rpow hZ.ne').continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      exact continuousOn_const.div continuousOn_id fun ρ (hρ : 0 < ρ) ↦ hρ.ne'
    · have hZ0 : bhattacharyyaCoeff W x x' = 0 :=
        le_antisymm (not_lt.mp hZ) (bhattacharyyaCoeff_nonneg W x x')
      refine (continuousOn_const (c := (0 : ℝ))).congr fun ρ (hρ : 0 < ρ) ↦ ?_
      rw [hZ0, Real.zero_rpow (one_div_pos.mpr hρ).ne', mul_zero]
  have hlog : ContinuousOn
      (fun ρ : ℝ ↦ Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ))) (Set.Ioi 0) := by
    simp_rw [Real.logb]
    refine (Real.continuousOn_log.comp hmom ?_).div_const _
    intro ρ _
    exact (bhattacharyyaMoment_pos W Q (1 / ρ)).ne'
  have hobj : expurgationObj n W Q R = fun ρ ↦
      -(ρ / (n : ℝ)) * Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) - ρ * R :=
    funext fun ρ ↦ by rw [expurgationObj_def, expurgationAuxExponent_def]
  rw [hobj]
  exact ((continuousOn_id.div_const _).neg.mul hlog).sub (continuousOn_id.mul continuousOn_const)

/-- The expurgated objective `ρ ↦ expurgationObj n W Q R ρ` is continuous on `Set.Ici 1`. -/
theorem continuousOn_expurgationObj_Ici (n : ℕ) (W : α → PMF β) (Q : PMF α) (R : ℝ) :
    ContinuousOn (expurgationObj n W Q R) (Set.Ici 1) :=
  (continuousOn_expurgationObj n W Q R).mono fun _ h ↦ zero_lt_one.trans_le h

/-- Whenever `-(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R` (for any `n : ℕ`,
reducing to `0 < R` at `n = 0`), the expurgated objective diverges to `-∞` as `ρ → +∞`. -/
theorem tendsto_expurgationObj_atTop (n : ℕ) (W : α → PMF β) (Q : PMF α)
    {R : ℝ} (hR : -(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R) :
    Tendsto (expurgationObj n W Q R) atTop atBot := by
  have hp_pos : 0 < bhattacharyyaPosMass W Q := bhattacharyyaPosMass_pos W Q
  have hlim_log : Tendsto (fun ρ : ℝ ↦ Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)))
      atTop (𝓝 (Real.logb 2 (bhattacharyyaPosMass W Q))) := by
    simp_rw [Real.logb]
    exact ((Real.continuousAt_log hp_pos.ne').tendsto.comp
      (tendsto_bhattacharyyaMoment_inv_atTop W Q)).div_const _
  let c : ℝ := -(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) - R
  have hc : c < 0 := sub_neg.mpr hR
  have hlim_slope :
      Tendsto (fun ρ : ℝ ↦ -(Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) / (n : ℝ)) - R)
        atTop (𝓝 c) :=
    ((hlim_log.div_const _).neg).sub_const R
  have hev : ∀ᶠ ρ in atTop,
      -(Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) / (n : ℝ)) - R ≤ c / 2 :=
    hlim_slope (Iic_mem_nhds (by linarith))
  rw [tendsto_atBot]
  intro b
  have hhalf : c / 2 < 0 := by linarith
  have hbig : ∀ᶠ ρ in atTop, max 0 (b / (c / 2)) ≤ ρ :=
    eventually_ge_atTop (max 0 (b / (c / 2)))
  filter_upwards [hev, hbig] with ρ hρ_slope hρ_big
  rw [expurgationObj_eq_mul]
  have hρ_nn : 0 ≤ ρ := (le_max_left _ _).trans hρ_big
  calc
    ρ * (-(Real.logb 2 (bhattacharyyaMoment W Q (1 / ρ)) / (n : ℝ)) - R)
      ≤ ρ * (c / 2) := mul_le_mul_of_nonneg_left hρ_slope hρ_nn
    _ ≤ (b / (c / 2)) * (c / 2) :=
        mul_le_mul_of_nonpos_right ((le_max_right _ _).trans hρ_big) hhalf.le
    _ = b := div_mul_cancel₀ b hhalf.ne

/-- Existence of a finite optimal expurgation order `ρ ≥ 1` whenever
`-(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R`. -/
theorem exists_isOptimalExpurgationOrder (n : ℕ) (W : α → PMF β) (Q : PMF α)
    {R : ℝ} (hR : -(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R) :
    ∃ ρ : ℝ, IsOptimalExpurgationOrder n W Q R ρ := by
  have hcoer := tendsto_expurgationObj_atTop n W Q hR
  rw [tendsto_atBot] at hcoer
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hcoer (expurgationObj n W Q R 1 - 1))
  let B : ℝ := max 1 B₀
  have h1B : 1 ≤ B := le_max_left 1 B₀
  have hcomp : IsCompact (Set.Icc (1 : ℝ) B) := isCompact_Icc
  have hne : (Set.Icc (1 : ℝ) B).Nonempty := ⟨1, le_rfl, h1B⟩
  have hcont : ContinuousOn (expurgationObj n W Q R) (Set.Icc (1 : ℝ) B) :=
    (continuousOn_expurgationObj_Ici n W Q R).mono Set.Icc_subset_Ici_self
  obtain ⟨ρ, hρ_mem, hρ_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨ρ, hρ_mem.1, fun ρ' hρ' ↦ ?_⟩
  by_cases hle : ρ' ≤ B
  · exact hρ_max ⟨hρ', hle⟩
  · have hB₀_le : B₀ ≤ ρ' := (le_max_right 1 B₀).trans (not_le.mp hle).le
    have h1_mem : (1 : ℝ) ∈ Set.Icc (1 : ℝ) B := ⟨le_rfl, h1B⟩
    calc
      expurgationObj n W Q R ρ' ≤ expurgationObj n W Q R 1 - 1 := hB₀ ρ' hB₀_le
      _ ≤ expurgationObj n W Q R 1 := by linarith
      _ ≤ expurgationObj n W Q R ρ := hρ_max h1_mem

/-- An optimal expurgation order guarantees `expurgatedExponent n W Q R ≠ ⊤`. -/
theorem IsOptimalExpurgationOrder.expurgatedExponent_ne_top {n : ℕ} {W : α → PMF β} {Q : PMF α}
    {R ρ : ℝ} (hρ : IsOptimalExpurgationOrder n W Q R ρ) :
    expurgatedExponent n W Q R ≠ ⊤ := by
  rw [hρ.expurgatedExponent_eq]
  exact WithTop.coe_ne_top

/-- An optimal expurgation order guarantees `expurgatedExponent n W Q R < ⊤`. -/
theorem IsOptimalExpurgationOrder.expurgatedExponent_lt_top {n : ℕ} {W : α → PMF β} {Q : PMF α}
    {R ρ : ℝ} (hρ : IsOptimalExpurgationOrder n W Q R ρ) :
    expurgatedExponent n W Q R < ⊤ :=
  lt_top_iff_ne_top.mpr hρ.expurgatedExponent_ne_top

/-- Whenever `-(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R`, the expurgated exponent
`expurgatedExponent n W Q R` is finite (`< ⊤`). -/
theorem expurgatedExponent_lt_top (n : ℕ) (W : α → PMF β) (Q : PMF α)
    {R : ℝ} (hR : -(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R) :
    expurgatedExponent n W Q R < ⊤ := by
  obtain ⟨_, hρ⟩ := exists_isOptimalExpurgationOrder n W Q hR
  exact hρ.expurgatedExponent_lt_top

/-- Whenever `-(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R`, the expurgated exponent
`expurgatedExponent n W Q R` is finite (`≠ ⊤`). -/
theorem expurgatedExponent_ne_top (n : ℕ) (W : α → PMF β) (Q : PMF α)
    {R : ℝ} (hR : -(Real.logb 2 (bhattacharyyaPosMass W Q) / (n : ℝ)) < R) :
    expurgatedExponent n W Q R ≠ ⊤ :=
  (expurgatedExponent_lt_top n W Q hR).ne

end ExpurgatedOptimization

/-! ### Gallager $2M - 1 \to M$ and refined $(1 + \epsilon)M \to M$ expurgation existence -/

section ExpurgationExistence

/-- **Subcode monotonicity**: passing to a subcode along an injective reindexing
`σ : Fin M ↪ Fin M'` cannot increase the worst-case per-message ML error probability. -/
theorem subcode_mlErrProb_le {α β : Type*} [Fintype β] {M M' : ℕ} (W : α → PMF β)
    (c : Fin M' → α) (σ : Fin M ↪ Fin M') (m' : Fin M) :
    mlErrProb W (c ∘ σ) m' ≤ mlErrProb W c (σ m') := by
  classical
  rw [mlErrProb_def, mlErrProb_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨k, hkm', hk_le⟩ := h1
    exact False.elim (h2 ⟨σ k, fun heq ↦ hkm' (σ.injective heq), hk_le⟩)
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

section CollisionLowerBound

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Under a pairwise-independent codebook ensemble of size `M' ≥ 2`, the `s`-th moment of the
per-message ML error probability is bounded below by the collision probability `∑ x, Q(x)^2`. -/
theorem sum_sq_le_integral_mlErrProb_rpow {M' : ℕ} (hM' : 2 ≤ M')
    {X : Fin M' → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M') (s : ℝ) :
    ∑ x : α, (Q x).toReal ^ 2 ≤ ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ := by
  have hk_ne : ∃ k : Fin M', k ≠ m := by
    have hcard : 0 < (Finset.univ.erase m : Finset (Fin M')).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
    exact ⟨k, Finset.ne_of_mem_erase hk⟩
  obtain ⟨k, hkm⟩ := hk_ne
  let A : Set Ω := ⋃ x : α, (X m ⁻¹' {x} ∩ X k ⁻¹' {x})
  have hA_eq : A = {ω | X m ω = X k ω} := by
    ext ω
    simp [A, eq_comm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α) : Set α)
      (fun x ↦ X m ⁻¹' {x} ∩ X k ⁻¹' {x}) := by
    intro x _ x' _ hxx'
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hmx, _⟩ ⟨hmx', _⟩
    exact hxx' (hmx.symm.trans hmx')
  have hmeas_piece : ∀ x : α, MeasurableSet (X m ⁻¹' {x} ∩ X k ⁻¹' {x}) := fun x ↦
    (hX.measurable m (measurableSet_singleton x)).inter
      (hX.measurable k (measurableSet_singleton x))
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion hmeas_piece
  have hμA : μ A = ∑ x : α, Q x * Q x := by
    rw [show A = ⋃ x ∈ (Finset.univ : Finset α), (X m ⁻¹' {x} ∩ X k ⁻¹' {x}) by simp [A],
      measure_biUnion_finset hdisj (fun x _ ↦ hmeas_piece x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact hX.measure_inter_preimage_singleton hkm.symm x x
  have hμA_real : μ.real A = ∑ x : α, (Q x).toReal ^ 2 := by
    rw [measureReal_def, hμA, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top Q x) (PMF.apply_ne_top Q x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul, sq]
  have hint_ind : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (integrable_const _).indicator hA_meas
  have hint_ml : Integrable (fun ω ↦ mlErrProb W (fun i ↦ X i ω) m ^ s) μ :=
    integrable_mlErrProb_rpow hX.measurable W m s
  calc
    ∑ x : α, (Q x).toReal ^ 2 = μ.real A := hμA_real.symm
    _ = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_one]
    _ ≤ ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ := by
        refine integral_mono hint_ind hint_ml fun ω ↦ ?_
        by_cases hω : ω ∈ A
        · have hcol : X k ω = X m ω := by
            rw [hA_eq] at hω
            exact hω.symm
          rw [Set.indicator_of_mem hω,
            mlErrProb_eq_one_of_exists_ne_eq W (fun i ↦ X i ω) m ⟨k, hkm, hcol⟩,
            Real.one_rpow]
        · rw [Set.indicator_of_notMem hω]
          exact Real.rpow_nonneg (mlErrProb_nonneg _ _ _) s

end CollisionLowerBound

section GeneralExistence

variable {Ω α β : Type*} [MeasurableSpace Ω] [Finite α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Under a pairwise-independent codebook ensemble of size `M' ≥ 2`, the `s`-th moment of the
per-message ML error probability is strictly positive for all `s : ℝ`. -/
theorem integral_mlErrProb_rpow_pos {M' : ℕ} (hM' : 2 ≤ M')
    {X : Fin M' → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β) (m : Fin M') (s : ℝ) :
    0 < ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ := by
  let _ : Fintype α := Fintype.ofFinite α
  exact (sum_sq_pos Q).trans_le (sum_sq_le_integral_mlErrProb_rpow hM' hX W m s)

private lemma exists_subcode_expurgation_core {M M' : ℕ} (hM : 1 ≤ M)
    {X : Fin M' → Ω → α} (hX : ∀ m, Measurable (X m)) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : α → PMF β) {s α_t : ℝ} (hs : 0 < s) (hα : 1 < α_t)
    (hpos : ∀ m : Fin M', 0 < ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ)
    (hcap : (M : ℝ) - 1 < (M' : ℝ) * (1 - α_t⁻¹)) :
    ∃ (ω : Ω) (I : Finset (Fin M')), I.card = M ∧
      ∀ (σ : Fin M ↪ Fin M'), (∀ m', σ m' ∈ I) →
        ∀ m' : Fin M, mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
          α_t ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s) := by
  classical
  let e : Fin M' → ℝ := fun m ↦ ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ
  let τ : Fin M' → ℝ := fun m ↦ (α_t * e m) ^ (1 / s)
  have hα₀ : 0 < α_t := zero_lt_one.trans hα
  have hτ_pos : ∀ m : Fin M', 0 < τ m :=
    fun m ↦ Real.rpow_pos_of_pos (mul_pos hα₀ (hpos m)) (1 / s)
  have hτ_pow : ∀ m : Fin M', τ m ^ s = α_t * e m := fun m ↦ by
    dsimp [τ]
    rw [← Real.rpow_mul (mul_pos hα₀ (hpos m)).le, one_div_mul_cancel hs.ne', Real.rpow_one]
  let G : Fin M' → Set Ω := fun m ↦ {ω | mlErrProb W (fun i ↦ X i ω) m < τ m}
  have hG_meas : ∀ m : Fin M', MeasurableSet (G m) := fun m ↦
    (measurable_mlErrProb hX W m) measurableSet_Iio
  have hG_ge : ∀ m : Fin M', 1 - α_t⁻¹ ≤ μ.real (G m) := fun m ↦ by
    have hGc : (G m)ᶜ = {ω | τ m ^ s ≤ mlErrProb W (fun i ↦ X i ω) m ^ s} := by
      ext ω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt,
        ← Real.rpow_le_rpow_iff (hτ_pos m).le (mlErrProb_nonneg _ _ _) hs]
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (mlErrProb_nonneg _ _ _) s)
      (integrable_mlErrProb_rpow (μ := μ) hX W m s) (τ m ^ s)
    rw [← hGc, hτ_pow m] at hmarkov
    have hc_pos : 0 < α_t * e m := mul_pos hα₀ (hpos m)
    have he_ne : e m ≠ 0 := (hpos m).ne'
    have hle_inv : μ.real (G m)ᶜ ≤ α_t⁻¹ := by
      calc
        μ.real (G m)ᶜ ≤ e m / (α_t * e m) := (le_div_iff₀' hc_pos).mpr hmarkov
        _ = α_t⁻¹ := by field_simp [he_ne]
    have hcompl : μ.real (G m)ᶜ = 1 - μ.real (G m) := by
      rw [measureReal_compl (hG_meas m), probReal_univ]
    linarith
  let countGood : Ω → ℝ := fun ω ↦ ∑ m : Fin M', (G m).indicator (fun _ ↦ (1 : ℝ)) ω
  have hint_ind : ∀ m : Fin M', Integrable (fun ω ↦ (G m).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    fun m ↦ (integrable_const (1 : ℝ) : Integrable (fun _ ↦ (1 : ℝ)) μ).indicator (hG_meas m)
  have hint_count : Integrable countGood μ := integrable_finsetSum _ fun m _ ↦ hint_ind m
  have hexp_ge : (M' : ℝ) * (1 - α_t⁻¹) ≤ ∫ ω, countGood ω ∂μ := by
    calc
      (M' : ℝ) * (1 - α_t⁻¹)
        = ∑ _m : Fin M', (1 - α_t⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ m : Fin M', μ.real (G m) := Finset.sum_le_sum fun m _ ↦ hG_ge m
      _ = ∑ m : Fin M', ∫ ω, (G m).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_indicator_const _ (hG_meas m), smul_eq_mul, mul_one]
      _ = ∫ ω, countGood ω ∂μ := (integral_finsetSum _ fun m _ ↦ hint_ind m).symm
  have hex_good : ∃ ω : Ω,
      M ≤ (Finset.univ.filter fun m : Fin M' ↦ mlErrProb W (fun i ↦ X i ω) m < τ m).card := by
    by_contra hno
    push Not at hno
    have hle_const : ∀ ω : Ω, countGood ω ≤ ((M - 1 : ℕ) : ℝ) := fun ω ↦ by
      have hcard_le :
          (Finset.univ.filter fun m : Fin M' ↦ mlErrProb W (fun i ↦ X i ω) m < τ m).card ≤
            M - 1 :=
        Nat.le_pred_of_lt (hno ω)
      have hsum_eq : countGood ω =
          ((Finset.univ.filter fun m : Fin M' ↦
            mlErrProb W (fun i ↦ X i ω) m < τ m).card : ℝ) := by
        simp only [countGood, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : mlErrProb W (fun i ↦ X i ω) m < τ m
        · have hmG : ω ∈ G m := hm
          rw [Set.indicator_of_mem hmG, ite_eq_left hm, Nat.cast_one]
        · have hmG : ω ∉ G m := hm
          rw [Set.indicator_of_notMem hmG, ite_eq_right hm, Nat.cast_zero]
      rw [hsum_eq]
      exact_mod_cast hcard_le
    have hint_le : ∫ ω, countGood ω ∂μ ≤ ((M - 1 : ℕ) : ℝ) := by
      calc
        ∫ ω, countGood ω ∂μ ≤ ∫ _ω : Ω, ((M - 1 : ℕ) : ℝ) ∂μ :=
          integral_mono hint_count (integrable_const _) hle_const
        _ = ((M - 1 : ℕ) : ℝ) := by simp
    rw [Nat.cast_pred hM] at hint_le
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hω
  refine ⟨ω, I, hI_card, fun σ hσ m' ↦ ?_⟩
  have hmem : σ m' ∈ Finset.univ.filter fun m : Fin M' ↦
      mlErrProb W (fun i ↦ X i ω) m < τ m := hI_sub (hσ m')
  have hlt : mlErrProb W (fun i ↦ X i ω) (σ m') < τ (σ m') := (Finset.mem_filter.mp hmem).2
  have hsub : mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' ≤ mlErrProb W (fun i ↦ X i ω) (σ m') :=
    subcode_mlErrProb_le W (fun i ↦ X i ω) σ m'
  have hτ_eq : τ (σ m') = α_t ^ (1 / s) * e (σ m') ^ (1 / s) :=
    Real.mul_rpow hα₀.le (hpos (σ m')).le
  exact hsub.trans_lt (hτ_eq ▸ hlt)

/-- **Gallager's $2M - 1 \to M$ expurgation existence theorem** (general positive-moment form):
given a measurable random codebook ensemble `X : Fin (2 * M - 1) → Ω → α` (`1 ≤ M`) with strictly
positive `s`-moments (`s > 0`), there exist a realization `ω` and an `M`-element subcode index set
`I` such that every bijection `σ : Fin M ↪ Fin (2 * M - 1)` into `I` satisfies the expurgated error
bound `< 2 ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s)`. -/
theorem exists_gallager_expurgation {M : ℕ} (hM : 1 ≤ M)
    {X : Fin (2 * M - 1) → Ω → α} (hX : ∀ m, Measurable (X m))
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : α → PMF β)
    {s : ℝ} (hs : 0 < s)
    (hpos : ∀ m : Fin (2 * M - 1), 0 < ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ) :
    ∃ (ω : Ω) (I : Finset (Fin (2 * M - 1))), I.card = M ∧
      ∀ (σ : Fin M ↪ Fin (2 * M - 1)), (∀ m', σ m' ∈ I) →
        ∀ m' : Fin M, mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
          (2 : ℝ) ^ (1 / s) * (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s) := by
  have h1 : (1 : ℝ) < 2 := one_lt_two
  have h2M : 1 ≤ 2 * M := by omega
  have hcap : (M : ℝ) - 1 < ((2 * M - 1 : ℕ) : ℝ) * (1 - (2 : ℝ)⁻¹) := by
    rw [Nat.cast_sub h2M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  exact exists_subcode_expurgation_core hM hX W hs h1 hpos hcap

/-- **Refined $(1 + \epsilon)M \to M$ expurgation existence theorem**
(Scarlett–Peng–Merhav–Martinez–Guill\'en i F\`abregas, general positive-moment form): given
`1 ≤ M`, `0 < ε`, `(M : ℝ) * (1 + ε) ≤ (M' : ℝ)`, `0 < s`, and a measurable ensemble
`X : Fin M' → Ω → α` with strictly positive `s`-moments, there exists an `M`-element subcode with
maximal ML error probability strictly below `(1 + 1 / ε) ^ (1 / s)` times the `1 / s`-th power of
each surviving codeword's `s`-moment. -/
theorem exists_refined_expurgation {M M' : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε)
    (hM' : (M : ℝ) * (1 + ε) ≤ (M' : ℝ)) {X : Fin M' → Ω → α} (hX : ∀ m, Measurable (X m))
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : α → PMF β)
    {s : ℝ} (hs : 0 < s)
    (hpos : ∀ m : Fin M', 0 < ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ) :
    ∃ (ω : Ω) (I : Finset (Fin M')), I.card = M ∧
      ∀ (σ : Fin M ↪ Fin M'), (∀ m', σ m' ∈ I) →
        ∀ m' : Fin M, mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
          (1 + 1 / ε) ^ (1 / s) *
            (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s) := by
  have hα : 1 < 1 + 1 / ε := lt_add_of_pos_right 1 (one_div_pos.mpr hε)
  have hfac : 1 - (1 + 1 / ε)⁻¹ = 1 / (1 + ε) := by
    field_simp [hε.ne']
    ring
  have hcap : (M : ℝ) - 1 < (M' : ℝ) * (1 - (1 + 1 / ε)⁻¹) := by
    rw [hfac]
    have hM_le : (M : ℝ) ≤ (M' : ℝ) * (1 / (1 + ε)) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]
      exact hM'
    linarith
  exact exists_subcode_expurgation_core hM hX W hs hα hpos hcap

end GeneralExistence

section PairwiseExistence

variable {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Gallager's $2M - 1 \to M$ expurgation existence theorem** (pairwise-independent form):
when `2 ≤ M`, `0 < s ≤ 1`, and `X : Fin (2 * M - 1) → Ω → α` is a pairwise-independent codebook
ensemble with marginal law `Q`, strict moment positivity holds automatically and there exists an
`M`-codeword subcode with maximal per-message ML error probability strictly below
`2 ^ (1 / s) * (((2 * M - 2 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s)`. -/
theorem exists_gallager_expurgation_of_pairwise {M : ℕ} (hM : 2 ≤ M)
    {X : Fin (2 * M - 1) → Ω → α} {Q : PMF α} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ∃ (ω : Ω) (I : Finset (Fin (2 * M - 1))), I.card = M ∧
      ∀ (σ : Fin M ↪ Fin (2 * M - 1)), (∀ m', σ m' ∈ I) →
        ∀ m' : Fin M, mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
          (2 : ℝ) ^ (1 / s) * (((2 * M - 2 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s) := by
  have hM' : 2 ≤ 2 * M - 1 := by omega
  have hpos : ∀ m : Fin (2 * M - 1), 0 < ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ :=
    fun m ↦ integral_mlErrProb_rpow_pos hM' hX W m s
  obtain ⟨ω, I, hI, hsub⟩ :=
    exists_gallager_expurgation (by omega : 1 ≤ M) hX.measurable W hs₀ hpos
  refine ⟨ω, I, hI, fun σ hσ m' ↦ ?_⟩
  have hmom := integral_mlErrProb_rpow_le hX W (σ m') hs₀ hs₁
  have hmom' : ∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ ≤
      ((2 * M - 2 : ℕ) : ℝ) * bhattacharyyaMoment W Q s := by
    simpa only [show (2 * M - 1) - 1 = 2 * M - 2 by omega] using hmom
  have hpow :
      (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s) ≤
        (((2 * M - 2 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s) :=
    Real.rpow_le_rpow (hpos (σ m')).le hmom' (one_div_pos.mpr hs₀).le
  have hmul : (2 : ℝ) ^ (1 / s) *
      (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s) ≤
      (2 : ℝ) ^ (1 / s) * (((2 * M - 2 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s) :=
    mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg zero_le_two _)
  exact (hsub σ hσ m').trans_le hmul

/-- **Refined $(1 + \epsilon)M \to M$ expurgation existence theorem** (pairwise-independent form):
when `1 ≤ M`, `0 < ε`, `(M : ℝ) * (1 + ε) ≤ (M' : ℝ)`, `0 < s ≤ 1`, and `X : Fin M' → Ω → α` is
a pairwise-independent codebook ensemble with marginal law `Q`, strict moment positivity holds
automatically (since `2 ≤ M'`) and there exists an `M`-codeword subcode with maximal per-message
ML error probability strictly below
`(1 + 1 / ε) ^ (1 / s) * (((M' - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s)`. -/
theorem exists_refined_expurgation_of_pairwise {M M' : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε)
    (hM' : (M : ℝ) * (1 + ε) ≤ (M' : ℝ)) {X : Fin M' → Ω → α} {Q : PMF α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsPairwiseIndepCodebook X Q μ) (W : α → PMF β)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ∃ (ω : Ω) (I : Finset (Fin M')), I.card = M ∧
      ∀ (σ : Fin M ↪ Fin M'), (∀ m', σ m' ∈ I) →
        ∀ m' : Fin M, mlErrProb W ((fun i ↦ X i ω) ∘ σ) m' <
          (1 + 1 / ε) ^ (1 / s) * (((M' - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s) := by
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM'_gt_one : (1 : ℝ) < (M' : ℝ) := by
    have : (1 : ℝ) < (M : ℝ) * (1 + ε) := by nlinarith
    exact this.trans_le hM'
  have hM'_ge_two : 2 ≤ M' := by
    have h1 : (1 : ℕ) < M' := by exact_mod_cast hM'_gt_one
    omega
  have hpos : ∀ m : Fin M', 0 < ∫ ω, mlErrProb W (fun i ↦ X i ω) m ^ s ∂μ :=
    fun m ↦ integral_mlErrProb_rpow_pos hM'_ge_two hX W m s
  obtain ⟨ω, I, hI, hsub⟩ := exists_refined_expurgation hM hε hM' hX.measurable W hs₀ hpos
  refine ⟨ω, I, hI, fun σ hσ m' ↦ ?_⟩
  have hmom := integral_mlErrProb_rpow_le hX W (σ m') hs₀ hs₁
  have hpow :
      (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s) ≤
        (((M' - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s) :=
    Real.rpow_le_rpow (hpos (σ m')).le hmom (one_div_pos.mpr hs₀).le
  have hmul : (1 + 1 / ε) ^ (1 / s) *
      (∫ ω', mlErrProb W (fun i ↦ X i ω') (σ m') ^ s ∂μ) ^ (1 / s) ≤
      (1 + 1 / ε) ^ (1 / s) * (((M' - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q s) ^ (1 / s) :=
    mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity) _)
  exact (hsub σ hσ m').trans_le hmul

end PairwiseExistence

end ExpurgationExistence

/-! ### Benchmark $\mathrm{BSC}(1/5)$ and Bernstein parity-triple witnesses -/

section Witnesses

private lemma toReal_eq_half_of_uniform_bool {Q : PMF Bool}
    (hQ : ∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹) (b : Bool) :
    (Q b).toReal = 1 / 2 := by
  rw [hQ b, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma bhattacharyyaCoeff_bsc_one_fifth_ne {x x' : Bool} (hxx' : x ≠ x') :
    bhattacharyyaCoeff (symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)) x x' =
      4 / 5 := by
  rw [bhattacharyyaCoeff_symChannel_two_ne (by decide) (by decide) (1 / 5)
    (by norm_num) (by norm_num) hxx']
  have hsqrt : Real.sqrt ((1 / 5 : ℝ) * (1 - 1 / 5)) = 2 / 5 := by
    rw [show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Closed-form Bhattacharyya $s$-moment for $\mathrm{BSC}(1/5)$ under the uniform input
distribution on `Bool`: `bhattacharyyaMoment W Q s = (1 + (4 / 5 : ℝ) ^ s) / 2`. -/
theorem bhattacharyyaMoment_symChannel_bool_uniform {Q : PMF Bool}
    (hQ : ∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹) (s : ℝ) :
    bhattacharyyaMoment (symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)) Q s =
      (1 + (4 / 5 : ℝ) ^ s) / 2 := by
  rw [bhattacharyyaMoment_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [toReal_eq_half_of_uniform_bool hQ, bhattacharyyaCoeff_self, Real.one_rpow, mul_one,
    bhattacharyyaCoeff_bsc_one_fifth_ne Bool.false_ne_true,
    bhattacharyyaCoeff_bsc_one_fifth_ne Bool.false_ne_true.symm]
  ring

/-- Positive-overlap mass for $\mathrm{BSC}(1/5)$ under the uniform input distribution on `Bool`:
`bhattacharyyaPosMass W Q = 1`. -/
theorem bhattacharyyaPosMass_symChannel_bool_uniform {Q : PMF Bool}
    (hQ : ∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹) :
    bhattacharyyaPosMass (symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)) Q =
      1 := by
  classical
  rw [bhattacharyyaPosMass_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [toReal_eq_half_of_uniform_bool hQ, bhattacharyyaCoeff_self, zero_lt_one, ite_true,
    bhattacharyyaCoeff_bsc_one_fifth_ne Bool.false_ne_true,
    bhattacharyyaCoeff_bsc_one_fifth_ne Bool.false_ne_true.symm]
  norm_num

/-- Existence of a finite optimal expurgation order at blocklength `1` and rate `1 / 10` for
$\mathrm{BSC}(1/5)$ under the uniform input distribution on `Bool`. -/
theorem exists_isOptimalExpurgationOrder_symChannel_bool_uniform {Q : PMF Bool}
    (hQ : ∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹) :
    ∃ ρ : ℝ, IsOptimalExpurgationOrder 1
      (symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)) Q (1 / 10) ρ := by
  refine exists_isOptimalExpurgationOrder 1 _ Q ?_
  rw [bhattacharyyaPosMass_symChannel_bool_uniform hQ, Real.logb_one, zero_div, neg_zero]
  norm_num

/-- Quantitative localization and strict positivity for every optimal expurgation order on
$\mathrm{BSC}(1/5)$ at `n = 1`, `R = 1 / 10`, and uniform `Bool` input: `1 ≤ ρ < 5 / 3`,
`3 / 70 < expurgationObj 1 W Q (1 / 10) ρ`, and `(3 / 70 : WithTop ℝ) < expurgatedExponent ...`.
-/
theorem isOptimalExpurgationOrder_symChannel_bool_uniform_bounds {Q : PMF Bool}
    (hQ : ∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹) {ρ : ℝ}
    (hρ : IsOptimalExpurgationOrder 1
      (symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)) Q (1 / 10) ρ) :
    (1 ≤ ρ ∧ ρ < 5 / 3) ∧
      3 / 70 < expurgationObj 1
        (symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)) Q (1 / 10) ρ ∧
      ((3 / 70 : ℝ) : WithTop ℝ) <
        expurgatedExponent 1
          (symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)) Q (1 / 10) := by
  let W := symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)
  have hobj_eq : ∀ r : ℝ, 0 < r →
      expurgationObj 1 W Q (1 / 10) r =
        r * (9 / 10 - Real.logb 2 (1 + (4 / 5 : ℝ) ^ (1 / r))) := fun r hr ↦ by
    have hpos : 0 < 1 + (4 / 5 : ℝ) ^ (1 / r) := by positivity
    rw [expurgationObj_eq_mul, bhattacharyyaMoment_symChannel_bool_uniform hQ (1 / r),
      Nat.cast_one, div_one, Real.logb_div hpos.ne' two_ne_zero,
      Real.logb_self_eq_one one_lt_two]
    ring
  have hf1_gt : 3 / 70 < expurgationObj 1 W Q (1 / 10) 1 := by
    rw [hobj_eq 1 zero_lt_one, div_one, Real.rpow_one, one_mul]
    have hpow7 : (9 / 5 : ℝ) ^ (7 : ℕ) < ((2 : ℝ) ^ (6 / 7 : ℝ)) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (6 / 7 : ℝ)) 7, ← Real.rpow_mul zero_le_two]
      norm_num
    have h95 : (9 / 5 : ℝ) < (2 : ℝ) ^ (6 / 7 : ℝ) :=
      (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg zero_le_two _) (by decide)).mp hpow7
    have hlog95 : Real.logb 2 (9 / 5) < 6 / 7 :=
      (Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)).mpr h95
    linarith [show (1 : ℝ) + 4 / 5 = 9 / 5 by norm_num]
  have hobj_gt : 3 / 70 < expurgationObj 1 W Q (1 / 10) ρ :=
    hf1_gt.trans_le (hρ.le le_rfl)
  have hexp_gt : ((3 / 70 : ℝ) : WithTop ℝ) < expurgatedExponent 1 W Q (1 / 10) := by
    rw [hρ.expurgatedExponent_eq, WithTop.coe_lt_coe]
    exact hobj_gt
  have hρ_lt : ρ < 5 / 3 := by
    by_contra hge
    rw [not_lt] at hge
    have hρ_pos : 0 < ρ := (by norm_num : (0 : ℝ) < 5 / 3).trans_le hge
    have hinv_le : 1 / ρ ≤ 3 / 5 := by
      rw [div_le_iff₀ hρ_pos]
      linarith
    have hpow_ge : (4 / 5 : ℝ) ^ (3 / 5 : ℝ) ≤ (4 / 5 : ℝ) ^ (1 / ρ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hinv_le
    have hpow5 : (87 / 100 : ℝ) ^ (5 : ℕ) < ((4 / 5 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((4 / 5 : ℝ) ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h87 : (87 / 100 : ℝ) < (4 / 5 : ℝ) ^ (3 / 5 : ℝ) :=
      (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) (by decide)).mp hpow5
    have h187 : (187 / 100 : ℝ) < 1 + (4 / 5 : ℝ) ^ (1 / ρ) := by linarith
    have h187_sq : (349 / 100 : ℝ) < (187 / 100 : ℝ) ^ (2 : ℕ) := by norm_num
    have h349_pow5 : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) < (349 / 100 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 10 : ℝ)) 10, ← Real.rpow_mul zero_le_two]
      norm_num
    have hpow10 : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) <
        (1 + (4 / 5 : ℝ) ^ (1 / ρ)) ^ (10 : ℕ) := by
      calc
        ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) < (349 / 100 : ℝ) ^ (5 : ℕ) := h349_pow5
        _ < ((187 / 100 : ℝ) ^ (2 : ℕ)) ^ (5 : ℕ) :=
            pow_lt_pow_left₀ h187_sq (by norm_num) (by decide)
        _ = (187 / 100 : ℝ) ^ (10 : ℕ) := by ring
        _ < (1 + (4 / 5 : ℝ) ^ (1 / ρ)) ^ (10 : ℕ) :=
            pow_lt_pow_left₀ h187 (by norm_num) (by decide)
    have h29_lt : (2 : ℝ) ^ (9 / 10 : ℝ) < 1 + (4 / 5 : ℝ) ^ (1 / ρ) :=
      (pow_lt_pow_iff_left₀ (Real.rpow_nonneg zero_le_two _) (by positivity) (by decide)).mp
        hpow10
    have hlog_gt : 9 / 10 < Real.logb 2 (1 + (4 / 5 : ℝ) ^ (1 / ρ)) :=
      (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr h29_lt
    have hneg : expurgationObj 1 W Q (1 / 10) ρ < 0 := by
      rw [hobj_eq ρ hρ_pos]
      exact mul_neg_of_pos_of_neg hρ_pos (sub_neg.mpr hlog_gt)
    linarith
  exact ⟨⟨hρ.one_le, hρ_lt⟩, hobj_gt, hexp_gt⟩

/-- Bernstein's three-variable Boolean exclusive-or triple `ProbabilityTheory.xorTriple` under
`ProbabilityTheory.bernsteinTwoCoinMeasure` is a pairwise-independent codebook ensemble for any
uniform distribution `Q` on `Bool`. -/
theorem isPairwiseIndepCodebook_xorTriple {Q : PMF Bool}
    (hQ : ∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹) :
    IsPairwiseIndepCodebook xorTriple Q bernsteinTwoCoinMeasure := by
  refine ⟨measurable_xorTriple, fun m ↦ ?_, pairwise_indepFun_xorTriple⟩
  rw [Measure.ext_iff_singleton]
  intro b
  rw [Measure.map_apply (measurable_xorTriple m) (measurableSet_singleton b),
    bernsteinTwoCoinMeasure_xorTriple_singleton m b,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), hQ b]

/-- Joint non-vacuity and separation witness pairing Bernstein's strictly non-i.i.d. pairwise
ensemble `(xorTriple, bernsteinTwoCoinMeasure)` with $\mathrm{BSC}(1/5)$ (`M = 2`, `2M - 1 = 3`,
`s = 1`), realizing Gallager's moment bound and `2M - 1 → M` expurgation existence without mutual
independence. -/
theorem exists_gallager_expurgation_xorTriple :
    ∃ (Q : PMF Bool),
      (∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹) ∧
      let W := symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)
      IsPairwiseIndepCodebook xorTriple Q bernsteinTwoCoinMeasure ∧
        ¬ iIndepFun xorTriple bernsteinTwoCoinMeasure ∧
        (∀ m : Fin 3,
          ∫ ω, mlErrProb W (fun i ↦ xorTriple i ω) m ^ (1 : ℝ) ∂bernsteinTwoCoinMeasure ≤
            9 / 5) ∧
        ∃ (ω : Bool × Bool) (I : Finset (Fin 3)), I.card = 2 ∧
          ∀ (σ : Fin 2 ↪ Fin 3), (∀ m', σ m' ∈ I) →
            ∀ m' : Fin 2, mlErrProb W ((fun i ↦ xorTriple i ω) ∘ σ) m' < 18 / 5 := by
  let Q : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])
  have hQ : ∀ b : Bool, Q b = (2 : ℝ≥0∞)⁻¹ := fun _ ↦ rfl
  let W := symChannel Bool (by decide) (1 / 5) (by norm_num) (by norm_num)
  have hcode : IsPairwiseIndepCodebook xorTriple Q bernsteinTwoCoinMeasure :=
    isPairwiseIndepCodebook_xorTriple hQ
  have hmom_val : bhattacharyyaMoment W Q 1 = 9 / 10 := by
    rw [bhattacharyyaMoment_symChannel_bool_uniform hQ 1, Real.rpow_one]
    norm_num
  have hmom_bd : ∀ m : Fin 3,
      ∫ ω, mlErrProb W (fun i ↦ xorTriple i ω) m ^ (1 : ℝ) ∂bernsteinTwoCoinMeasure ≤ 9 / 5 := by
    intro m
    calc
      ∫ ω, mlErrProb W (fun i ↦ xorTriple i ω) m ^ (1 : ℝ) ∂bernsteinTwoCoinMeasure
        ≤ ((3 - 1 : ℕ) : ℝ) * bhattacharyyaMoment W Q 1 :=
          integral_mlErrProb_rpow_le hcode W m zero_lt_one le_rfl
      _ = 9 / 5 := by rw [hmom_val]; norm_num
  obtain ⟨ω, I, hI, hsub⟩ :=
    exists_gallager_expurgation_of_pairwise (M := 2) (by decide) hcode W zero_lt_one le_rfl
  refine ⟨Q, hQ, hcode, not_iIndepFun_xorTriple, hmom_bd, ω, I, hI, fun σ hσ m' ↦ ?_⟩
  have hlt := hsub σ hσ m'
  rw [div_one, Real.rpow_one, Real.rpow_one, hmom_val] at hlt
  norm_num at hlt
  exact hlt

end Witnesses

end InformationTheory
