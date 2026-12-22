module

public import PaperLib.Probability.MarkovProcess.Coalescent.Family
public import TauCeti.MeasureTheory.MeasurableSpace.StdSimplex
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Logic.Equiv.Fintype
import TauCeti.MeasureTheory.Constructions.BorelSpace.StdSimplex
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Multinomial.Measurability

/-!
# Mixed Multinomial Cannings Population Models

This module formalizes the mixed multinomial Cannings population model on exchangeable random
simplex weights `W : Fin N → Ω → ℝ`: collision probability families
`ProbabilityTheory.mixedMultinomialPhi`, mixed multinomial offspring distributions
`ProbabilityTheory.mixedMultinomialOffspringLaw` and joint descending factorial moments, pair
coalescence probabilities `ProbabilityTheory.coalescenceProb`, effective population sizes
`ProbabilityTheory.effectivePopSize`, Cauchy–Schwarz bounds, and the classical haploid
Wright–Fisher witness.

## Main declarations

* `ProbabilityTheory.IsExchangeableSimplexWeights`, `ProbabilityTheory.mixedMultinomialPhi`,
  `ProbabilityTheory.isCoalescentProbFamily_mixedMultinomialPhi`,
  `ProbabilityTheory.mixedMultinomialPhi_mono`: mixed multinomial collision probabilities and
  consistency/monotonicity theorems.
* `ProbabilityTheory.mixedMultinomialOffspringLaw`,
  `ProbabilityTheory.isProbabilityMeasure_mixedMultinomialOffspringLaw`,
  `ProbabilityTheory.mixedMultinomialOffspringLaw_real_singleton`,
  `ProbabilityTheory.integral_descFactorial_mixedMultinomialOffspringLaw`: mixed multinomial
  offspring distribution on `Fin N → ℕ`, singleton mass formula, and joint descending factorial
  moments.
* `ProbabilityTheory.coalescenceProb`, `ProbabilityTheory.effectivePopSize`,
  `ProbabilityTheory.one_div_le_coalescenceProb`, `ProbabilityTheory.coalescenceProb_le_one`,
  `ProbabilityTheory.effectivePopSize_le`, `ProbabilityTheory.mixedMultinomialPhi_one_le_of_le`,
  `ProbabilityTheory.mixedMultinomialPhi_two_two_le_three`,
  `ProbabilityTheory.coalescenceProb_sq_le_three`, `ProbabilityTheory.wrightFisherWeights`,
  `ProbabilityTheory.coalescenceProb_wrightFisherWeights`,
  `ProbabilityTheory.effectivePopSize_wrightFisherWeights`: pair coalescence probability $c_N$,
  effective population size $N_e = 1 / c_N$, Cauchy–Schwarz and Jensen bounds, and Wright–Fisher
  witness.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Convexity MeasureTheory Filter Finset
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### Mixed multinomial Cannings model -/

section MixedMultinomialCannings

/-- Hypothesis bundle for exchangeable simplex-valued random weights `W : Fin N → Ω → ℝ` on a
probability space `(Ω, μ)`: each `W i` is measurable, almost surely nonnegative, their sum is
almost surely `1`, and the joint distribution of `(W_0, ..., W_{N-1})` is invariant under all
permutations of `Fin N`. -/
structure IsExchangeableSimplexWeights {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) : Prop where
  /-- Measurability of each weight coordinate `W i`. -/
  measurable : ∀ i : Fin N, Measurable (W i)
  /-- Almost-sure nonnegativity `0 ≤ W i ω`. -/
  nonneg_ae : ∀ i : Fin N, ∀ᵐ ω ∂μ, 0 ≤ W i ω
  /-- Almost-sure simplex normalization `∑ i, W i ω = 1`. -/
  sum_eq_one_ae : ∀ᵐ ω ∂μ, ∑ i : Fin N, W i ω = 1
  /-- Exchangeability under permutations of `Fin N`. -/
  exchangeable : ∀ σ : Equiv.Perm (Fin N),
    Measure.map (fun ω (i : Fin N) ↦ W (σ i) ω) μ = Measure.map (fun ω (i : Fin N) ↦ W i ω) μ

/-- Almost everywhere on `Ω`, every weight `W i ω` lies in `[0, 1]`. -/
lemma IsExchangeableSimplexWeights.bounds_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {W : Fin N → Ω → ℝ} (hW : IsExchangeableSimplexWeights μ W) :
    ∀ᵐ ω ∂μ, (∀ i : Fin N, 0 ≤ W i ω ∧ W i ω ≤ 1) ∧ ∑ i : Fin N, W i ω = 1 := by
  filter_upwards [eventually_all.mpr hW.nonneg_ae, hW.sum_eq_one_ae] with ω h0 hsum
  refine ⟨fun i ↦ ⟨h0 i, ?_⟩, hsum⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)

/-- Any polynomial `∏ i : Fin j, (W (f i) ω) ^ (k i)` is integrable under a finite measure `μ`. -/
lemma IsExchangeableSimplexWeights.integrable_prod_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ} {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) {j : ℕ} (f : Fin j → Fin N) (k : Fin j → ℕ) :
    Integrable (fun ω ↦ ∏ i : Fin j, (W (f i) ω) ^ (k i)) μ := by
  refine Integrable.of_bound
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (hW.measurable (f i)).pow_const (k i)).aestronglyMeasurable 1 ?_
  filter_upwards [hW.bounds_ae] with ω hω
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hω.1 (f i)).1 _)]
  exact Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hω.1 (f i)).1 _)
    (fun i _ ↦ pow_le_one₀ (hω.1 (f i)).1 (hω.1 (f i)).2)

/-- Under exchangeability of `W`, the expectation `∫ ω, ∏ i : Fin j, W (f i) ω ^ k i ∂μ` is
invariant under post-composing `f` by any permutation `τ : Equiv.Perm (Fin N)`. -/
lemma IsExchangeableSimplexWeights.integral_prod_pow_perm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {W : Fin N → Ω → ℝ} (hW : IsExchangeableSimplexWeights μ W)
    (τ : Equiv.Perm (Fin N)) {j : ℕ} (f : Fin j → Fin N) (k : Fin j → ℕ) :
    ∫ ω, ∏ i : Fin j, W (τ (f i)) ω ^ k i ∂μ = ∫ ω, ∏ i : Fin j, W (f i) ω ^ k i ∂μ := by
  let g : (Fin N → ℝ) → ℝ := fun x ↦ ∏ i : Fin j, (x (f i)) ^ (k i)
  have hg : StronglyMeasurable g :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_pi_apply (f i)).pow_const (k i)).stronglyMeasurable
  have hm1 : AEMeasurable (fun ω (i : Fin N) ↦ W (τ i) ω) μ :=
    (measurable_pi_iff.mpr fun i ↦ hW.measurable (τ i)).aemeasurable
  have hm2 : AEMeasurable (fun ω (i : Fin N) ↦ W i ω) μ :=
    (measurable_pi_iff.mpr hW.measurable).aemeasurable
  calc ∫ ω, ∏ i : Fin j, W (τ (f i)) ω ^ k i ∂μ
      = ∫ x, g x ∂Measure.map (fun ω (i : Fin N) ↦ W (τ i) ω) μ :=
        (integral_map hm1 hg.aestronglyMeasurable).symm
    _ = ∫ x, g x ∂Measure.map (fun ω (i : Fin N) ↦ W i ω) μ := by rw [hW.exchangeable τ]
    _ = ∫ ω, ∏ i : Fin j, W (f i) ω ^ k i ∂μ :=
        integral_map hm2 hg.aestronglyMeasurable

/-- Under exchangeability of `W`, for any two injective selections `f₁, f₂ : Fin j → Fin N`,
`∫ ω, ∏ i, W (f₁ i) ω ^ k i ∂μ = ∫ ω, ∏ i, W (f₂ i) ω ^ k i ∂μ`. -/
theorem IsExchangeableSimplexWeights.integral_prod_pow_injective_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {W : Fin N → Ω → ℝ} (hW : IsExchangeableSimplexWeights μ W)
    {j : ℕ} {f₁ f₂ : Fin j → Fin N} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (k : Fin j → ℕ) :
    ∫ ω, ∏ i : Fin j, W (f₁ i) ω ^ k i ∂μ = ∫ ω, ∏ i : Fin j, W (f₂ i) ω ^ k i ∂μ := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f₂ f₁ hf₂ hf₁
  have heq : ∀ i : Fin j, f₁ i = τ (f₂ i) := fun i ↦ (hτ i).symm
  simp_rw [heq]
  exact hW.integral_prod_pow_perm τ f₂ k

/-- Mixed multinomial collision probability family
`Φ_j^{(N)}(k_1, ..., k_j) = (N)_j * 𝔼[W_1^{k_1} ⋯ W_j^{k_j}]` for `j ≤ N` (and `0` for `j > N`). -/
noncomputable def mixedMultinomialPhi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) (j : ℕ) (k : Fin j → ℕ) : ℝ :=
  if h : j ≤ N then
    (Nat.descFactorial N j : ℝ) * ∫ ω, ∏ i : Fin j, (W (Fin.castLE h i) ω) ^ (k i) ∂μ
  else 0

/-- Unfolding formula for `ProbabilityTheory.mixedMultinomialPhi`. -/
lemma mixedMultinomialPhi_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) (j : ℕ) (k : Fin j → ℕ) :
    mixedMultinomialPhi μ W j k =
      if h : j ≤ N then
        (Nat.descFactorial N j : ℝ) * ∫ ω, ∏ i : Fin j, (W (Fin.castLE h i) ω) ^ (k i) ∂μ
      else 0 := rfl

lemma mixedMultinomialPhi_of_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) {j : ℕ} (h : j ≤ N) (k : Fin j → ℕ) :
    mixedMultinomialPhi μ W j k =
      (Nat.descFactorial N j : ℝ) * ∫ ω, ∏ i : Fin j, (W (Fin.castLE h i) ω) ^ (k i) ∂μ :=
  dite_eq_left_of_eq_true (eq_true h)

lemma mixedMultinomialPhi_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) {j : ℕ} (h : N < j) (k : Fin j → ℕ) :
    mixedMultinomialPhi μ W j k = 0 :=
  dite_eq_right_of_eq_false (eq_false (not_le_of_gt h))

/-- Sum-over-tuples representation of `mixedMultinomialPhi`: for any `j : ℕ`,
`mixedMultinomialPhi μ W j k` equals the sum over all injective maps `f : Fin j ↪ Fin N` of
`∫ ω, ∏ i : Fin j, W (f i) ω ^ k i ∂μ`. -/
theorem mixedMultinomialPhi_eq_sum_embedding {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {W : Fin N → Ω → ℝ} (hW : IsExchangeableSimplexWeights μ W)
    (j : ℕ) (k : Fin j → ℕ) :
    mixedMultinomialPhi μ W j k =
      ∑ f : Fin j ↪ Fin N, ∫ ω, ∏ i : Fin j, (W (f i) ω) ^ (k i) ∂μ := by
  by_cases hj : j ≤ N
  · rw [mixedMultinomialPhi_of_le μ W hj k]
    have hconst : ∀ f : Fin j ↪ Fin N,
        ∫ ω, ∏ i : Fin j, (W (f i) ω) ^ (k i) ∂μ =
          ∫ ω, ∏ i : Fin j, (W (Fin.castLE hj i) ω) ^ (k i) ∂μ :=
      fun f ↦ hW.integral_prod_pow_injective_eq f.injective (Fin.castLE_injective hj) k
    rw [Fintype.sum_congr _ _ hconst, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  · have hlt : N < j := not_le.mp hj
    rw [mixedMultinomialPhi_of_lt μ W hlt k]
    have : IsEmpty (Fin j ↪ Fin N) :=
      ⟨fun f ↦ not_le_of_gt hlt (by simpa using Fintype.card_le_of_injective f f.injective)⟩
    simp

/-- For `1 ≤ N` and exchangeable simplex weights `W` on a probability space `(Ω, μ)`,
`mixedMultinomialPhi μ W` is a coalescent collision probability family. -/
theorem isCoalescentProbFamily_mixedMultinomialPhi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    IsCoalescentProbFamily (mixedMultinomialPhi μ W) where
  nonneg j k _ := by
    rw [mixedMultinomialPhi_def]
    split_ifs with hj
    · refine mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae ?_)
      filter_upwards [hW.bounds_ae] with ω hω
      exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (hω.1 (Fin.castLE hj i)).1 _
    · exact le_rfl
  unit := by
    rw [mixedMultinomialPhi_of_le μ W hN ![1], Nat.descFactorial_one]
    have hprod : ∀ ω, (∏ i : Fin 1, (W (Fin.castLE hN i) ω) ^ (![1] i)) = W ⟨0, hN⟩ ω := by
      intro ω; simp; rfl
    simp_rw [hprod]
    have hexch_coord : ∀ r : Fin N, ∫ ω, W r ω ∂μ = ∫ ω, W ⟨0, hN⟩ ω ∂μ := fun r ↦ by
      simpa using hW.integral_prod_pow_injective_eq (j := 1)
        (f₁ := fun _ ↦ r) (f₂ := fun _ ↦ ⟨0, hN⟩)
        (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b) ![1]
    have hsum_int : ∑ r : Fin N, ∫ ω, W r ω ∂μ = 1 := by
      rw [← integral_finsetSum Finset.univ fun r _ ↦
        by simpa using hW.integrable_prod_pow (j := 1) (fun _ ↦ r) ![1]]
      rw [integral_congr_ae hW.sum_eq_one_ae, integral_const]
      simp
    rw [Fintype.sum_congr _ _ hexch_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_int
    exact hsum_int
  perm j σ k := by
    rw [mixedMultinomialPhi_eq_sum_embedding hW, mixedMultinomialPhi_eq_sum_embedding hW]
    let e : (Fin j ↪ Fin N) ≃ (Fin j ↪ Fin N) :=
      { toFun := fun f ↦ σ.toEmbedding.trans f
        invFun := fun f ↦ σ.symm.toEmbedding.trans f
        left_inv := fun f ↦ by ext i; simp
        right_inv := fun f ↦ by ext i; simp }
    rw [← Equiv.sum_comp e]
    refine Fintype.sum_congr _ _ fun f ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [e, Function.comp_apply, Equiv.toEmbedding_apply, Function.Embedding.trans_apply]
    exact Equiv.prod_comp σ (fun i ↦ W (f i) ω ^ k i)
  consistent j k _ := by
    classical
    simp_rw [mixedMultinomialPhi_eq_sum_embedding hW]
    have hlhs : ∀ f : Fin j ↪ Fin N, ∫ ω, (∏ i : Fin j, W (f i) ω ^ k i) ∂μ =
        ∑ r : Fin N, ∫ ω, (∏ i : Fin j, W (f i) ω ^ k i) * W r ω ∂μ := fun f ↦ by
      have hae : (fun ω ↦ ∏ i : Fin j, W (f i) ω ^ k i) =ᵐ[μ]
          fun ω ↦ ∑ r : Fin N, (∏ i : Fin j, W (f i) ω ^ k i) * W r ω := by
        filter_upwards [hW.sum_eq_one_ae] with ω hsum; rw [← Finset.mul_sum, hsum, mul_one]
      rw [integral_congr_ae hae, integral_finsetSum Finset.univ]
      intro r _
      have heq : (fun ω ↦ (∏ i : Fin j, W (f i) ω ^ k i) * W r ω) = fun ω ↦ ∏ i : Fin (j + 1),
          W (Fin.snoc (α := fun _ ↦ Fin N) f r i) ω ^ (Fin.snoc (α := fun _ ↦ ℕ) k 1 i) := by
        ext ω; rw [Fin.prod_univ_castSucc]; simp
      rw [heq]; exact hW.integrable_prod_pow (Fin.snoc (α := fun _ ↦ Fin N) f r)
        (Fin.snoc (α := fun _ ↦ ℕ) k 1)
    have hsplit : ∀ f : Fin j ↪ Fin N,
        (∑ r : Fin N, ∫ ω, (∏ i : Fin j, W (f i) ω ^ k i) * W r ω ∂μ) =
        (∑ r ∈ Finset.univ.filter (fun r ↦ ∀ i, f i ≠ r), ∫ ω, ∏ i : Fin (j + 1),
            W (Fin.snoc (α := fun _ ↦ Fin N) f r i) ω ^ (Fin.snoc (α := fun _ ↦ ℕ) k 1 i) ∂μ) +
        (∑ i : Fin j, ∫ ω, ∏ a : Fin j, W (f a) ω ^ (Function.update k i (k i + 1) a) ∂μ) := by
      intro f
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N ↦ ∀ i, f i ≠ r)]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [Fin.prod_univ_castSucc]; simp
      · have himg : Finset.univ.filter (fun r : Fin N ↦ ¬ ∀ i, f i ≠ r) =
            Finset.univ.image f := by ext r; simp
        rw [himg, Finset.sum_image (fun _ _ _ _ hab ↦ f.injective hab)]
        refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        have h1 := Finset.mul_prod_erase Finset.univ
          (fun a ↦ W (f a) ω ^ Function.update k i (k i + 1) a) (Finset.mem_univ i)
        have h2 := Finset.mul_prod_erase Finset.univ (fun a ↦ W (f a) ω ^ k a) (Finset.mem_univ i)
        have herase := Finset.prod_congr (s₁ := Finset.univ.erase i) (s₂ := Finset.univ.erase i) rfl
          (f := fun a ↦ W (f a) ω ^ Function.update k i (k i + 1) a) (g := fun a ↦ W (f a) ω ^ k a)
          fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
        rw [← h1, Function.update_self, herase, pow_succ, mul_right_comm, h2]
    simp_rw [hlhs, hsplit, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ Finset.sum_comm
    let snocEmb : (Σ f : Fin j ↪ Fin N, {r : Fin N // ∀ i, f i ≠ r}) ≃ (Fin (j + 1) ↪ Fin N) :=
      { toFun := fun ⟨f, r⟩ ↦
          { toFun := Fin.snoc (α := fun _ ↦ Fin N) f r.val
            inj' := by
              refine Fin.lastCases ?_ (fun a ↦ ?_) <;> refine Fin.lastCases ?_ (fun b ↦ ?_)
              · exact fun _ ↦ rfl
              · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
                exact (r.property b h.symm).elim
              · intro h; simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
                exact (r.property a h).elim
              · intro h; simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (f.injective h) }
        invFun := fun g ↦
          ⟨⟨fun i ↦ g i.castSucc, fun _ _ h ↦ Fin.castSucc_inj.mp (g.injective h)⟩,
            ⟨g (Fin.last j), fun i h ↦ Fin.castSucc_ne_last i (g.injective h)⟩⟩
        left_inv := fun ⟨f, ⟨r, _⟩⟩ ↦ by
          dsimp only
          congr 1
          · ext x
            exact congrArg Fin.val (Fin.snoc_castSucc (α := fun _ ↦ Fin N) r f x)
          · exact Subtype.heq_iff_coe_eq (fun _ ↦ forall_congr' fun i ↦
              not_congr <| eq_iff_eq_cancel_right.mpr
                (Fin.snoc_castSucc (α := fun _ ↦ Fin N) r f i)) |>.mpr
              (Fin.snoc_last (α := fun _ ↦ Fin N) r f)
        right_inv := fun g ↦ by
          dsimp only; ext x
          refine Fin.lastCases ?_ (fun i ↦ ?_) x
          · exact congrArg Fin.val
              (Fin.snoc_last (α := fun _ ↦ Fin N) (g (Fin.last j)) (fun i : Fin j ↦ g i.castSucc))
          · exact congrArg Fin.val (Fin.snoc_castSucc (α := fun _ ↦ Fin N) (g (Fin.last j))
              (fun i : Fin j ↦ g i.castSucc) i) }
    have hsub : ∀ f : Fin j ↪ Fin N,
        (∑ r ∈ Finset.univ.filter (fun r ↦ ∀ i, f i ≠ r), ∫ ω, ∏ i : Fin (j + 1),
          W (Fin.snoc (α := fun _ ↦ Fin N) f r i) ω ^ (Fin.snoc (α := fun _ ↦ ℕ) k 1 i) ∂μ) =
        ∑ r : {r : Fin N // ∀ i, f i ≠ r}, ∫ ω, ∏ i : Fin (j + 1),
          W (Fin.snoc (α := fun _ ↦ Fin N) f r.val i) ω ^ (Fin.snoc (α := fun _ ↦ ℕ) k 1 i) ∂μ :=
      fun f ↦ (Finset.sum_coe_sort _ _).symm.trans <| Fintype.sum_equiv
        { toFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
          invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    simp_rw [hsub]
    refine (Fintype.sum_sigma (f := fun x : Σ f : Fin j ↪ Fin N, {r : Fin N // ∀ i, f i ≠ r} ↦
      ∫ ω, ∏ i : Fin (j + 1),
        W (Fin.snoc (α := fun _ ↦ Fin N) x.1 x.2.val i) ω ^
          Fin.snoc (α := fun _ ↦ ℕ) k 1 i ∂μ)).symm.trans ?_
    exact Fintype.sum_equiv snocEmb _ _ fun ⟨_, _⟩ ↦ rfl

/-- Monotonicity of the mixed multinomial collision probabilities `mixedMultinomialPhi`:
if `l ≤ j`, `1 ≤ m i` (`i : Fin l`), `1 ≤ k i` (`i : Fin j`), and `m i ≤ k (Fin.castLE h i)`,
then `mixedMultinomialPhi μ W j k ≤ mixedMultinomialPhi μ W l m`. -/
theorem mixedMultinomialPhi_mono {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) {l j : ℕ} (h : l ≤ j)
    {m : Fin l → ℕ} {k : Fin j → ℕ} (hm : ∀ i, 1 ≤ m i) (hk : ∀ i, 1 ≤ k i)
    (hmk : ∀ i : Fin l, m i ≤ k (Fin.castLE h i)) :
    mixedMultinomialPhi μ W j k ≤ mixedMultinomialPhi μ W l m :=
  (isCoalescentProbFamily_mixedMultinomialPhi hN hW).mono h hm hk hmk

/-! ### Mixed multinomial offspring distribution and descending factorial moments -/

/-- Canonical measurable simplex-projection of `W : Fin N → Ω → ℝ` into
`StdSimplex NNReal (Fin N)` (for `1 ≤ N`), using vertex `0` off the simplex null set. -/
noncomputable def simplexParamOfWeights {Ω : Type*} {N : ℕ} (hN : 1 ≤ N) (W : Fin N → Ω → ℝ)
    (ω : Ω) : StdSimplex ℝ≥0 (Fin N) :=
  (StdSimplex.single (⟨0, hN⟩ : Fin N) : StdSimplex ℝ≥0 (Fin N)).extendWeights
    (fun i ↦ Real.toNNReal (W i ω))

lemma measurable_simplexParamOfWeights {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {W : Fin N → Ω → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (simplexParamOfWeights hN W) :=
  (StdSimplex.measurable_extendWeights _).comp
    (measurable_pi_iff.mpr fun i ↦ continuous_real_toNNReal.measurable.comp (hW i))

lemma ae_weights_simplexParamOfWeights {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ} (hW : IsExchangeableSimplexWeights μ W) :
    ∀ᵐ ω ∂μ, ∀ i : Fin N, ((simplexParamOfWeights hN W ω).weights i : ℝ) = W i ω := by
  filter_upwards [hW.bounds_ae] with ω hω
  let w : Fin N → ℝ≥0 := fun i ↦ Real.toNNReal (W i ω)
  have hw_range : w ∈ Set.range (fun q : StdSimplex ℝ≥0 (Fin N) ↦ (q.weights : Fin N → ℝ≥0)) := by
    rw [StdSimplex.range_toFun_comp_weights]
    refine ⟨Set.mem_iInter.mpr fun _ ↦ NNReal.zero_le_coe, ?_⟩
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one, ← hω.2]
    exact Finset.sum_congr rfl fun i _ ↦ Real.coe_toNNReal (W i ω) (hω.1 i).1
  intro i
  have h1 := congrFun (StdSimplex.weights_extendWeights_of_mem_range
    (StdSimplex.single (⟨0, hN⟩ : Fin N) : StdSimplex ℝ≥0 (Fin N)) hw_range) i
  change ((simplexParamOfWeights hN W ω).weights i : ℝ) = W i ω
  simp only [simplexParamOfWeights]
  rw [h1]
  exact Real.coe_toNNReal (W i ω) (hω.1 i).1

/-- The **mixed multinomial offspring distribution** on `Fin N → ℕ` associated to random simplex
weights `W : Fin N → Ω → ℝ` (`1 ≤ N`), obtained by mixing `TauCeti.Probability.multinomialMeasure N`
against the law of `W`. -/
noncomputable def mixedMultinomialOffspringLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 1 ≤ N) (W : Fin N → Ω → ℝ) : Measure (Fin N → ℕ) :=
  μ.bind (fun ω ↦ TauCeti.Probability.multinomialMeasure N (simplexParamOfWeights hN W ω))

/-- Definitional formula for `ProbabilityTheory.mixedMultinomialOffspringLaw`. -/
lemma mixedMultinomialOffspringLaw_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 1 ≤ N) (W : Fin N → Ω → ℝ) :
    mixedMultinomialOffspringLaw μ hN W =
      μ.bind (fun ω ↦ TauCeti.Probability.multinomialMeasure N (simplexParamOfWeights hN W ω)) :=
  rfl

private lemma measurable_multinomialComponent {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (fun ω : Ω ↦
      TauCeti.Probability.multinomialMeasure N (simplexParamOfWeights hN W ω)) :=
  TauCeti.Probability.measurable_multinomialMeasure.comp
    (measurable_const.prodMk (measurable_simplexParamOfWeights hN hW))

/-- Under a probability measure `μ` and measurable coordinates `W i`,
`mixedMultinomialOffspringLaw μ hN W` is a probability measure on `Fin N → ℕ`. -/
theorem isProbabilityMeasure_mixedMultinomialOffspringLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : ∀ i, Measurable (W i)) :
    IsProbabilityMeasure (mixedMultinomialOffspringLaw μ hN W) :=
  isProbabilityMeasure_bind (measurable_multinomialComponent hN hW).aemeasurable
    (Eventually.of_forall fun _ ↦
      TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N _)

/-- Exact singleton mass of the mixed multinomial offspring distribution: for `∑ r, i r = N`,
`(mixedMultinomialOffspringLaw μ hN W).real {i} = (Nat.multinomial univ i) * ∫ ω, ∏ r, W r ω ^ i r`,
and `0` when `∑ r, i r ≠ N`. -/
theorem mixedMultinomialOffspringLaw_real_singleton {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) (i : Fin N → ℕ) :
    (mixedMultinomialOffspringLaw μ hN W).real {i} =
      if ∑ r : Fin N, i r = N then
        (Nat.multinomial Finset.univ i : ℝ) * ∫ ω, ∏ r : Fin N, (W r ω) ^ (i r) ∂μ
      else 0 := by
  rw [mixedMultinomialOffspringLaw_def,
    Measure.bind_apply_real (measurable_multinomialComponent hN hW.measurable).aemeasurable
      (measurableSet_singleton i)]
  · split_ifs with hi
    · have hae : (fun ω ↦
          (TauCeti.Probability.multinomialMeasure N (simplexParamOfWeights hN W ω)).real {i}) =ᵐ[μ]
          fun ω ↦ (Nat.multinomial Finset.univ i : ℝ) * ∏ r : Fin N, (W r ω) ^ (i r) := by
        filter_upwards [ae_weights_simplexParamOfWeights hN hW] with ω hω
        rw [measureReal_def, TauCeti.Probability.multinomialMeasure_singleton, ite_eq_left hi,
          TauCeti.Probability.multinomialWeight_toReal,
          TauCeti.Probability.multinomialWeightReal_def]
        congr 1
        exact Finset.prod_congr rfl fun r _ ↦ by rw [hω r]
      rw [integral_congr_ae hae, integral_const_mul]
    · have hae : (fun ω ↦
          (TauCeti.Probability.multinomialMeasure N (simplexParamOfWeights hN W ω)).real {i}) =ᵐ[μ]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [] with ω
        rw [measureReal_def, TauCeti.Probability.multinomialMeasure_singleton,
          ite_eq_right hi, ENNReal.toReal_zero]
      rw [integral_congr_ae hae, integral_zero]
  · filter_upwards [] with ω
    have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure N
      (simplexParamOfWeights hN W ω)
    exact measure_ne_top _ _

/-- Specialization of `mixedMultinomialOffspringLaw_real_singleton` when `∑ r, i r = N`. -/
theorem mixedMultinomialOffspringLaw_real_singleton_of_sum_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) {i : Fin N → ℕ} (hi : ∑ r : Fin N, i r = N) :
    (mixedMultinomialOffspringLaw μ hN W).real {i} =
      (Nat.multinomial Finset.univ i : ℝ) * ∫ ω, ∏ r : Fin N, (W r ω) ^ (i r) ∂μ := by
  rw [mixedMultinomialOffspringLaw_real_singleton hN hW i, ite_eq_left hi]

/-- Algebraic multinomial identity for joint descending factorial moments of a pure multinomial
law: for any `p : StdSimplex ℝ≥0 ι` and count tuple `k : ι → ℕ`,
`∫ ν, ∏ r, (ν r).descFactorial (k r) ∂multinomialMeasure N p` equals
`N.descFactorial (∑ r, k r) * ∏ r, p_r^{k_r}`. -/
theorem integral_descFactorial_multinomialMeasure {ι : Type*} [Fintype ι] (N : ℕ)
    (p : StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    (∫ ν, ∏ r : ι, (Nat.descFactorial (ν r) (k r) : ℝ) ∂
      TauCeti.Probability.multinomialMeasure N p) =
      (Nat.descFactorial N (∑ r : ι, k r) : ℝ) * ∏ r : ι, (p.weights r : ℝ) ^ (k r) := by
  classical
  rw [TauCeti.Probability.integral_multinomialMeasure]; simp_rw [smul_eq_mul]
  by_cases hk : ∑ r : ι, k r ≤ N
  · let M := N - ∑ r : ι, k r
    have hfilt : (∑ ν ∈ Finset.piAntidiag Finset.univ N,
          TauCeti.Probability.multinomialWeightReal p.weights ν *
            ∏ r : ι, (Nat.descFactorial (ν r) (k r) : ℝ)) =
        ∑ ν ∈ (Finset.piAntidiag Finset.univ N).filter (fun ν ↦ ∀ r, k r ≤ ν r),
          TauCeti.Probability.multinomialWeightReal p.weights ν *
            ∏ r : ι, (Nat.descFactorial (ν r) (k r) : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h; obtain ⟨r₀, hr₀⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀), mul_zero]
        simp [Nat.descFactorial_eq_zero_iff_lt.mpr hr₀]
    have himg : (Finset.piAntidiag Finset.univ M).image (fun m r ↦ m r + k r) =
        (Finset.piAntidiag Finset.univ N).filter (fun ν ↦ ∀ r, k r ≤ ν r) := by
      ext ν; simp only [Finset.mem_image, Finset.mem_piAntidiag, Finset.mem_univ, Finset.mem_filter]
      refine ⟨fun ⟨m, hm, hEq⟩ ↦ hEq ▸ ⟨⟨by rw [Finset.sum_add_distrib, hm.1]; omega,
        fun _ _ ↦ trivial⟩, fun _ ↦ Nat.le_add_left _ _⟩, fun ⟨hν, hle⟩ ↦
          ⟨fun r ↦ ν r - k r, ⟨?_, fun _ _ ↦ trivial⟩, funext fun r ↦ Nat.sub_add_cancel (hle r)⟩⟩
      have hadd : ∑ r : ι, (ν r - k r) + ∑ r : ι, k r = ∑ r : ι, ν r := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hle r)
      exact Nat.eq_sub_of_add_eq (hadd.trans hν.1)
    have hsum_img : (∑ ν ∈ (Finset.piAntidiag Finset.univ M).image (fun m r ↦ m r + k r),
          TauCeti.Probability.multinomialWeightReal p.weights ν *
            ∏ r : ι, (Nat.descFactorial (ν r) (k r) : ℝ)) =
        ∑ m ∈ Finset.piAntidiag Finset.univ M,
          TauCeti.Probability.multinomialWeightReal p.weights (fun r ↦ m r + k r) *
            ∏ r : ι, (Nat.descFactorial (m r + k r) (k r) : ℝ) :=
      Finset.sum_nbij (fun m r ↦ m r + k r)
        (fun _ hm ↦ Finset.mem_image_of_mem _ hm)
        (fun _ _ _ _ hEq ↦ funext fun r ↦ Nat.add_right_cancel (congrFun hEq r))
        (fun ν hν ↦ by rcases Finset.mem_image.mp hν with ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩)
        (fun _ _ ↦ rfl) |>.symm
    rw [hfilt, ← himg, hsum_img]
    have hterm : ∀ m ∈ Finset.piAntidiag Finset.univ M,
        TauCeti.Probability.multinomialWeightReal p.weights (fun r ↦ m r + k r) *
          (∏ r : ι, (Nat.descFactorial (m r + k r) (k r) : ℝ)) =
        ((Nat.descFactorial N (∑ r : ι, k r) : ℝ) * ∏ r : ι, (p.weights r : ℝ) ^ (k r)) *
          TauCeti.Probability.multinomialWeightReal p.weights m := by
      intro m hm
      have hm_sum : ∑ r : ι, m r = M := (Finset.mem_piAntidiag.mp hm).1
      rw [TauCeti.Probability.multinomialWeightReal_def,
        TauCeti.Probability.multinomialWeightReal_def]
      have hcomb_nat : Nat.multinomial Finset.univ (fun r ↦ m r + k r) *
            ∏ r : ι, Nat.descFactorial (m r + k r) (k r) =
          Nat.descFactorial N (∑ r : ι, k r) * Nat.multinomial Finset.univ m := by
        apply Nat.mul_left_cancel (Finset.prod_pos fun r (_ : r ∈ Finset.univ) ↦
          Nat.factorial_pos (m r + k r))
        apply Nat.mul_left_cancel (Finset.prod_pos fun r (_ : r ∈ Finset.univ) ↦
          Nat.factorial_pos (m r))
        have hsum_mk : ∑ r : ι, (m r + k r) = N := by rw [Finset.sum_add_distrib, hm_sum]; omega
        have hprod_fact : (∏ r : ι, Nat.factorial (m r)) *
            ∏ r : ι, Nat.descFactorial (m r + k r) (k r) = ∏ r : ι, Nat.factorial (m r + k r) := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
          simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left (k r) (m r))
        calc (∏ r : ι, Nat.factorial (m r)) * ((∏ r : ι, Nat.factorial (m r + k r)) *
              (Nat.multinomial Finset.univ (fun r ↦ m r + k r) *
                ∏ r : ι, Nat.descFactorial (m r + k r) (k r)))
            = ((∏ r : ι, Nat.factorial (m r + k r)) *
                Nat.multinomial Finset.univ (fun r ↦ m r + k r)) *
                ((∏ r : ι, Nat.factorial (m r)) *
                  ∏ r : ι, Nat.descFactorial (m r + k r) (k r)) := by ring
          _ = Nat.factorial N * ∏ r : ι, Nat.factorial (m r + k r) := by
                rw [Nat.multinomial_spec Finset.univ (fun r ↦ m r + k r), hsum_mk, hprod_fact]
          _ = (Nat.factorial M * Nat.descFactorial N (∑ r : ι, k r)) *
                ∏ r : ι, Nat.factorial (m r + k r) := by rw [Nat.factorial_mul_descFactorial hk]
          _ = ((∏ r : ι, Nat.factorial (m r)) * Nat.multinomial Finset.univ m *
                Nat.descFactorial N (∑ r : ι, k r)) * ∏ r : ι, Nat.factorial (m r + k r) := by
                rw [Nat.multinomial_spec Finset.univ m, hm_sum]
          _ = (∏ r : ι, Nat.factorial (m r)) * ((∏ r : ι, Nat.factorial (m r + k r)) *
                (Nat.descFactorial N (∑ r : ι, k r) * Nat.multinomial Finset.univ m)) := by ring
      have hcomb : (Nat.multinomial Finset.univ (fun r ↦ m r + k r) : ℝ) *
            (∏ r : ι, (Nat.descFactorial (m r + k r) (k r) : ℝ)) =
          (Nat.descFactorial N (∑ r : ι, k r) : ℝ) * (Nat.multinomial Finset.univ m : ℝ) := by
        exact_mod_cast hcomb_nat
      have hpow : (∏ r : ι, (p.weights r : ℝ) ^ (m r + k r)) =
          (∏ r : ι, (p.weights r : ℝ) ^ (m r)) * (∏ r : ι, (p.weights r : ℝ) ^ (k r)) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ pow_add _ _ _
      rw [hpow]
      linear_combination ((∏ r : ι, (p.weights r : ℝ) ^ k r) *
        (∏ r : ι, (p.weights r : ℝ) ^ m r)) * hcomb
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      TauCeti.Probability.sum_multinomialWeightReal_eq_one M p, mul_one]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hk), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hν_sum : ∑ r : ι, ν r = N := (Finset.mem_piAntidiag.mp hν).1
    obtain ⟨r₀, hr₀⟩ : ∃ r : ι, ν r < k r := by
      by_contra! hall; have := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hall r; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ r₀), mul_zero]
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hr₀]

/-- Joint descending factorial moments of the mixed multinomial offspring distribution:
`∫ ν, ∏ r, (ν r).descFactorial (k r) ∂(mixedMultinomialOffspringLaw μ hN W)` equals
`(N)_{∑ r, k r} * ∫ ω, ∏ r, W r ω ^ k r ∂μ`. -/
theorem integral_descFactorial_mixedMultinomialOffspringLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) (k : Fin N → ℕ) :
    (∫ ν, ∏ r : Fin N, (Nat.descFactorial (ν r) (k r) : ℝ) ∂
      mixedMultinomialOffspringLaw μ hN W) =
      (Nat.descFactorial N (∑ r : Fin N, k r) : ℝ) * ∫ ω, ∏ r : Fin N, (W r ω) ^ (k r) ∂μ := by
  let f : (Fin N → ℕ) → ℝ := fun ν ↦ ∏ r : Fin N, (Nat.descFactorial (ν r) (k r) : ℝ)
  have hf_meas : Measurable f :=
    Finset.measurable_prod Finset.univ fun r _ ↦
      measurable_from_nat.comp
        ((measurable_of_countable (fun m : ℕ ↦ m.descFactorial (k r))).comp
          (measurable_pi_apply r))
  have hK := measurable_multinomialComponent hN hW.measurable
  have hf_int : Integrable f (mixedMultinomialOffspringLaw μ hN W) := by
    rw [mixedMultinomialOffspringLaw_def,
      Measure.integrable_bind_iff hK.aemeasurable hf_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun _ ↦
      TauCeti.Probability.integrable_multinomialMeasure f N _, ?_⟩
    refine Integrable.of_bound ?_ (Nat.descFactorial N (∑ r : Fin N, k r) : ℝ)
      (Eventually.of_forall fun ω ↦ ?_)
    · have hnorm_eq : (fun ω ↦ ∫ ν, ‖f ν‖ ∂
          TauCeti.Probability.multinomialMeasure N (simplexParamOfWeights hN W ω)) =
          fun ω ↦ (Nat.descFactorial N (∑ r : Fin N, k r) : ℝ) *
            ∏ r : Fin N, ((simplexParamOfWeights hN W ω).weights r : ℝ) ^ (k r) := by
        ext ω
        have hf_nonneg : ∀ ν, ‖f ν‖ = f ν := fun ν ↦
          Real.norm_of_nonneg (Finset.prod_nonneg fun r _ ↦ Nat.cast_nonneg _)
        simp_rw [hf_nonneg]
        exact integral_descFactorial_multinomialMeasure N _ k
      rw [hnorm_eq]
      exact ((measurable_const.mul <| Finset.measurable_prod Finset.univ fun r _ ↦
        ((NNReal.continuous_coe.measurable.comp ((measurable_pi_apply r).comp
          StdSimplex.measurable_toFun_comp_weights)).comp
            (measurable_simplexParamOfWeights hN hW.measurable)).pow_const
              (k r))).aestronglyMeasurable
    · have hf_nonneg : ∀ ν, ‖f ν‖ = f ν := fun ν ↦
        Real.norm_of_nonneg (Finset.prod_nonneg fun r _ ↦ Nat.cast_nonneg _)
      simp_rw [hf_nonneg]
      rw [integral_descFactorial_multinomialMeasure N (simplexParamOfWeights hN W ω) k]
      have hprod_nonneg : 0 ≤
          ∏ r : Fin N, ((simplexParamOfWeights hN W ω).weights r : ℝ) ^ k r :=
        Finset.prod_nonneg fun _ _ ↦ pow_nonneg (NNReal.coe_nonneg _) _
      have hprod_le_one :
          ∏ r : Fin N, ((simplexParamOfWeights hN W ω).weights r : ℝ) ^ k r ≤ 1 := by
        refine Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (NNReal.coe_nonneg _) _) ?_
        intro r _
        refine pow_le_one₀ (NNReal.coe_nonneg _) ?_
        have hsum_one : ∑ j : Fin N, ((simplexParamOfWeights hN W ω).weights j : ℝ) = 1 := by
          norm_cast; simp
        rw [← hsum_one]
        exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ r)
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hprod_nonneg)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hprod_le_one
  rw [mixedMultinomialOffspringLaw_def, Measure.integral_bind hK.aemeasurable hf_int]
  have hae : (fun ω ↦ ∫ ν, f ν ∂
      TauCeti.Probability.multinomialMeasure N (simplexParamOfWeights hN W ω)) =ᵐ[μ]
      fun ω ↦ (Nat.descFactorial N (∑ r : Fin N, k r) : ℝ) *
        ∏ r : Fin N, (W r ω) ^ (k r) := by
    filter_upwards [ae_weights_simplexParamOfWeights hN hW] with ω hω
    rw [integral_descFactorial_multinomialMeasure]
    congr 1
    exact Finset.prod_congr rfl fun r _ ↦ by rw [hω r]
  rw [integral_congr_ae hae, integral_const_mul]

/-! ### Pair coalescence probability $c_N$, effective population size $N_e$, and Wright–Fisher -/

/-- Pair coalescence probability $c_N = \Phi_1^{(N)}(2) = N \mathbb{E}[W_0^2]$ of the mixed
multinomial Cannings model. -/
noncomputable def coalescenceProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) : ℝ :=
  mixedMultinomialPhi μ W 1 ![2]

/-- Definitional formula for `ProbabilityTheory.coalescenceProb`. -/
lemma coalescenceProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) :
    coalescenceProb μ W = mixedMultinomialPhi μ W 1 ![2] := rfl

/-- Explicit expectation formula `c_N = N * ∫ ω, (W ⟨0, hN⟩ ω)^2 ∂μ` for `1 ≤ N`. -/
theorem coalescenceProb_eq_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 1 ≤ N) (W : Fin N → Ω → ℝ) :
    coalescenceProb μ W = (N : ℝ) * ∫ ω, (W ⟨0, hN⟩ ω) ^ 2 ∂μ := by
  rw [coalescenceProb_def, mixedMultinomialPhi_of_le μ W hN ![2], Nat.descFactorial_one]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp; rfl

/-- Effective population size $N_e = 1 / c_N$ of the mixed multinomial Cannings model. -/
noncomputable def effectivePopSize {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) : ℝ :=
  1 / coalescenceProb μ W

/-- Definitional formula for `ProbabilityTheory.effectivePopSize`. -/
lemma effectivePopSize_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (W : Fin N → Ω → ℝ) :
    effectivePopSize μ W = 1 / coalescenceProb μ W := rfl

/-- Cauchy–Schwarz lower bound on the pair coalescence probability: `1 / N ≤ c_N` for `1 ≤ N`. -/
theorem one_div_le_coalescenceProb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    1 / (N : ℝ) ≤ coalescenceProb μ W := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [coalescenceProb_eq_mul_integral_sq μ hN W, div_le_iff₀ hN_pos]
  have hexch_sq : ∀ r : Fin N, ∫ ω, (W r ω) ^ 2 ∂μ = ∫ ω, (W ⟨0, hN⟩ ω) ^ 2 ∂μ := fun r ↦ by
    simpa using hW.integral_prod_pow_injective_eq (j := 1)
      (f₁ := fun _ ↦ r) (f₂ := fun _ ↦ ⟨0, hN⟩)
      (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b) ![2]
  have hsum_sq : (N : ℝ) * ∫ ω, (W ⟨0, hN⟩ ω) ^ 2 ∂μ = ∑ r : Fin N, ∫ ω, (W r ω) ^ 2 ∂μ := by
    rw [Fintype.sum_congr _ _ hexch_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum_sq,
    ← integral_finsetSum Finset.univ fun r _ ↦
      by simpa using hW.integrable_prod_pow (j := 1) (fun _ ↦ r) ![2]]
  have hae : ∀ᵐ ω ∂μ, 1 ≤ (∑ r : Fin N, (W r ω) ^ 2) * (N : ℝ) := by
    filter_upwards [hW.sum_eq_one_ae] with ω hsum
    have hsq_nonneg : 0 ≤ ∑ r : Fin N, (W r ω - 1 / (N : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand : ∑ r : Fin N, (W r ω - 1 / (N : ℝ)) ^ 2 =
        (∑ r : Fin N, (W r ω) ^ 2) - 2 / (N : ℝ) * (∑ r : Fin N, W r ω) + 1 / (N : ℝ) := by
      have h1 : ∀ r : Fin N, (W r ω - 1 / (N : ℝ)) ^ 2 =
          (W r ω) ^ 2 - 2 / (N : ℝ) * W r ω + (1 / (N : ℝ)) ^ 2 := fun _ ↦ by ring
      have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1; field_simp
    rw [hsum, mul_one] at hexpand
    exact (div_le_iff₀ hN_pos).mp
      (by linarith [show 2 / (N : ℝ) - 1 / (N : ℝ) = 1 / (N : ℝ) by ring])
  calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ ω, (∑ r : Fin N, (W r ω) ^ 2) * (N : ℝ) ∂μ :=
          integral_mono_ae (integrable_const 1)
            ((integrable_finsetSum Finset.univ fun r _ ↦
              by simpa using hW.integrable_prod_pow (j := 1) (fun _ ↦ r) ![2]).mul_const _) hae
    _ = (∫ ω, ∑ r : Fin N, (W r ω) ^ 2 ∂μ) * (N : ℝ) := integral_mul_const _ _

/-- The pair coalescence probability is strictly positive for `1 ≤ N`. -/
theorem coalescenceProb_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    0 < coalescenceProb μ W :=
  lt_of_lt_of_le (by positivity) (one_div_le_coalescenceProb hN hW)

/-- Upper bound `c_N ≤ 1` on the pair coalescence probability for `1 ≤ N`. -/
theorem coalescenceProb_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    coalescenceProb μ W ≤ 1 :=
  (isCoalescentProbFamily_mixedMultinomialPhi hN hW).le_one le_rfl
    (fun i ↦ by fin_cases i; simp)

/-- The effective population size is bounded above by the census population size: `N_e ≤ N`. -/
theorem effectivePopSize_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    effectivePopSize μ W ≤ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [effectivePopSize_def]
  have h := one_div_le_one_div_of_le (div_pos one_pos hN_pos) (one_div_le_coalescenceProb hN hW)
  rwa [one_div_one_div] at h

/-- Lower bound `1 ≤ N_e` on the effective population size. -/
theorem one_le_effectivePopSize {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    1 ≤ effectivePopSize μ W := by
  rw [effectivePopSize_def, le_div_iff₀ (coalescenceProb_pos hN hW), one_mul]
  exact coalescenceProb_le_one hN hW

/-- Deterministic equal weights `W_i(ω) = 1 / N` representing the classical haploid Wright–Fisher
population model of census size `N`. -/
noncomputable def wrightFisherWeights (Ω : Type*) (N : ℕ) : Fin N → Ω → ℝ :=
  fun _ _ ↦ 1 / (N : ℝ)

/-- Unfolding formula for `ProbabilityTheory.wrightFisherWeights`. -/
@[simp, grind =]
lemma wrightFisherWeights_apply {Ω : Type*} {N : ℕ} (i : Fin N) (ω : Ω) :
    wrightFisherWeights Ω N i ω = 1 / (N : ℝ) := rfl

/-- For `1 ≤ N`, `wrightFisherWeights Ω N` forms an exchangeable simplex weight vector on any
measurable space `(Ω, μ)`. -/
theorem isExchangeableSimplexWeights_wrightFisherWeights {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N : ℕ} (hN : 1 ≤ N) :
    IsExchangeableSimplexWeights μ (wrightFisherWeights Ω N) where
  measurable _ := measurable_const
  nonneg_ae _ := Eventually.of_forall fun _ ↦ by
    rw [wrightFisherWeights_apply]; positivity
  sum_eq_one_ae := Eventually.of_forall fun _ ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, hN0]
  exchangeable _ := rfl

/-- In the Wright–Fisher model (`W_i = 1 / N`, `1 ≤ N`), the pair coalescence probability is
`c_N = 1 / N`. -/
theorem coalescenceProb_wrightFisherWeights {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) :
    coalescenceProb μ (wrightFisherWeights Ω N) = 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coalescenceProb_eq_mul_integral_sq μ hN]
  simp only [wrightFisherWeights_apply, integral_const, probReal_univ, one_smul]
  field_simp

/-- In the Wright–Fisher model (`W_i = 1 / N`, `1 ≤ N`), the effective population size equals the
census size: `N_e = N`. -/
theorem effectivePopSize_wrightFisherWeights {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) :
    effectivePopSize μ (wrightFisherWeights Ω N) = N := by
  rw [effectivePopSize_def, coalescenceProb_wrightFisherWeights μ hN, one_div_one_div]

private lemma sum_sq_sq_le_sum_cube {N : ℕ} {w : Fin N → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin N, w i = 1) : (∑ i : Fin N, (w i) ^ 2) ^ 2 ≤ ∑ i : Fin N, (w i) ^ 3 := by
  have h0 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, w i * w j * (w i - w j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (sq_nonneg _)
  have hexp : (∑ i : Fin N, ∑ j : Fin N, w i * w j * (w i - w j) ^ 2) =
      2 * (∑ i : Fin N, w i) * (∑ i : Fin N, (w i) ^ 3) - 2 * (∑ i : Fin N, (w i) ^ 2) ^ 2 := by
    simp_rw [show ∀ i j : Fin N, w i * w j * (w i - w j) ^ 2 =
        (w i) ^ 3 * w j - 2 * ((w i) ^ 2 * (w j) ^ 2) + w i * (w j) ^ 3 from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  rw [hexp, hw1, mul_one] at h0; linarith

private lemma mixedMultinomialPhi_one_eq_integral_sum_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) (p : ℕ) :
    mixedMultinomialPhi μ W 1 ![p] = ∫ ω, ∑ r : Fin N, (W r ω) ^ p ∂μ := by
  rw [mixedMultinomialPhi_of_le μ W hN ![p], Nat.descFactorial_one,
    integral_finsetSum Finset.univ fun r _ ↦
      by simpa using hW.integrable_prod_pow (fun _ : Fin 1 ↦ r) ![p],
    Fintype.sum_congr _ _ fun r ↦ by
      simpa using hW.integral_prod_pow_injective_eq (f₁ := fun _ : Fin 1 ↦ r)
        (f₂ := fun _ ↦ ⟨0, hN⟩) (fun a b _ ↦ Subsingleton.elim a b)
        (fun a b _ ↦ Subsingleton.elim a b) ![p],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact congrArg ((N : ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp; rfl))

private lemma integral_sum_sq_sq_le_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    Integrable (fun ω ↦ (∑ r : Fin N, (W r ω) ^ 2) ^ 2) μ ∧
      (∫ ω, (∑ r : Fin N, (W r ω) ^ 2) ^ 2 ∂μ) ≤ mixedMultinomialPhi μ W 1 ![3] := by
  have hZ2_int : Integrable (fun ω ↦ (∑ r : Fin N, (W r ω) ^ 2) ^ 2) μ := by
    have hEq : (fun ω ↦ (∑ r : Fin N, (W r ω) ^ 2) ^ 2) =
        fun ω ↦ ∑ p : Fin N × Fin N, (W p.1 ω) ^ 2 * (W p.2 ω) ^ 2 := by
      ext ω; rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    rw [hEq]; refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
    simpa [Fin.prod_univ_two] using hW.integrable_prod_pow ![p.1, p.2] ![2, 2]
  refine ⟨hZ2_int, (mixedMultinomialPhi_one_eq_integral_sum_pow hN hW 3).symm ▸
    integral_mono_ae hZ2_int (integrable_finsetSum Finset.univ fun r _ ↦
      by simpa using hW.integrable_prod_pow (fun _ : Fin 1 ↦ r) ![3]) ?_⟩
  filter_upwards [hW.bounds_ae] with ω hω; exact sum_sq_sq_le_sum_cube (fun r ↦ (hω.1 r).1) hω.2

/-- Single-merger monotonicity: for `1 ≤ m ≤ k`, `Φ_1^{(N)}(k) ≤ Φ_1^{(N)}(m)`. -/
theorem mixedMultinomialPhi_one_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    mixedMultinomialPhi μ W 1 ![k] ≤ mixedMultinomialPhi μ W 1 ![m] :=
  (isCoalescentProbFamily_mixedMultinomialPhi hN hW).mono_same
    (fun i ↦ by fin_cases i; exact hm) (fun i ↦ by fin_cases i; exact hmk)

/-- Simultaneous pair-merger Cauchy–Schwarz bound: `Φ_2^{(N)}(2, 2) ≤ Φ_1^{(N)}(3)`. -/
theorem mixedMultinomialPhi_two_two_le_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    mixedMultinomialPhi μ W 2 ![2, 2] ≤ mixedMultinomialPhi μ W 1 ![3] := by
  have ⟨hZ2_int, hle3⟩ := integral_sum_sq_sq_le_three hN hW
  rw [mixedMultinomialPhi_eq_sum_embedding hW 2 ![2, 2],
    ← integral_finsetSum (s := Finset.univ)
      (f := fun (f : Fin 2 ↪ Fin N) ω ↦ ∏ i : Fin 2, (W (f i) ω) ^ (![2, 2] i))
      fun f _ ↦ hW.integrable_prod_pow f ![2, 2]]
  refine (integral_mono_ae
    (integrable_finsetSum Finset.univ fun (f : Fin 2 ↪ Fin N) _ ↦ hW.integrable_prod_pow f ![2, 2])
    hZ2_int (Eventually.of_forall fun ω ↦ ?_)).trans hle3
  let pairEmb : (Fin 2 ↪ Fin N) ↪ Fin N × Fin N := ⟨fun f ↦ (f 0, f 1), fun f g h ↦
    Function.Embedding.ext fun i ↦ by
      fin_cases i
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2⟩
  calc (∑ f : Fin 2 ↪ Fin N, ∏ i : Fin 2, (W (f i) ω) ^ (![2, 2] i))
      = ∑ p ∈ Finset.univ.map pairEmb, (W p.1 ω) ^ 2 * (W p.2 ω) ^ 2 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun f _ ↦ by rw [Fin.prod_univ_two]; simp; rfl
    _ ≤ ∑ p : Fin N × Fin N, (W p.1 ω) ^ 2 * (W p.2 ω) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = (∑ r : Fin N, (W r ω) ^ 2) ^ 2 := by rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

/-- Jensen and Cauchy–Schwarz Kingman-regime bound: `c_N ^ 2 ≤ Φ_1^{(N)}(3)`. -/
theorem coalescenceProb_sq_le_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {W : Fin N → Ω → ℝ}
    (hW : IsExchangeableSimplexWeights μ W) :
    coalescenceProb μ W ^ 2 ≤ mixedMultinomialPhi μ W 1 ![3] := by
  have ⟨hZ2_int, hle3⟩ := integral_sum_sq_sq_le_three hN hW
  let Z : Ω → ℝ := fun ω ↦ ∑ r : Fin N, (W r ω) ^ 2
  let c : ℝ := ∫ ω, Z ω ∂μ
  have hZ_int : Integrable Z μ := integrable_finsetSum Finset.univ fun r _ ↦
    by simpa using hW.integrable_prod_pow (fun _ : Fin 1 ↦ r) ![2]
  have hvar : 0 ≤ ∫ ω, (((Z ω) ^ 2 - (2 * c) * Z ω) + c ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by
      change 0 ≤ ((Z ω) ^ 2 - (2 * c) * Z ω) + c ^ 2
      nlinarith [sq_nonneg (Z ω - c)]
  rw [integral_add (f := fun ω ↦ (Z ω) ^ 2 - (2 * c) * Z ω) (g := fun _ ↦ c ^ 2)
      (hZ2_int.sub (hZ_int.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub (f := fun ω ↦ (Z ω) ^ 2) (g := fun ω ↦ (2 * c) * Z ω)
      hZ2_int (hZ_int.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
  rw [coalescenceProb_def, mixedMultinomialPhi_one_eq_integral_sum_pow hN hW 2]
  exact (show c ^ 2 ≤ ∫ ω, (Z ω) ^ 2 ∂μ by nlinarith).trans hle3

end MixedMultinomialCannings

end ProbabilityTheory
