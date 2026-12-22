module

public import PaperLib.InformationTheory.DifferentialPrivacy.Defs

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability

/-!
# Algorithmic Replicability and Maximal Total Variation Couplings

Discrete and measure-theoretic algorithmic replicability under shared randomness, together with
Kantorovich--Dobrushin maximal total variation couplings and sharp pure-privacy stability bounds:

1. **Discrete $\rho$-replicability**: pairwise and overall disagreement bounds in $[0, 1]$,
   coincidence identities (`1 - ρ ≤ sameOutputProb μ P A`), monotonicity, uniform pairwise
   criteria, post-processing invariance, dataset-independent $0$-replicability, and `Bool`
   witnesses.
2. **Total variation couplings and pure-privacy stability**: overlap identity
   `1 - ∑ y, min (P y) (Q y) = finTvDist P Q`, universal discrete and `TauCeti.IsCoupling` lower
   bounds, exact optimality of `InformationTheory.maximalCoupling`, and the sharp pure-DP bound
   `(Real.exp ε - 1) / (Real.exp ε + 1)` with `(Real.exp ε - 1) / 2` and `ε` relaxations.
3. **Measure-theoretic $n$-sample replicability and closure**: finite-measure-guarded
   `InformationTheory.IsSampleReplicable` and `InformationTheory.IsUniversallyReplicable`, the
   $[0, \infty]$ characterization, the finite discrete bridge to `InformationTheory.IsReplicable`,
   nontrivial witnesses, post-processing closure, and the outer-measure paired union bound.

## Main declarations

- `InformationTheory.sameOutputProb_add_disagreeProb`,
  `InformationTheory.isReplicable_iff_one_sub_le_sameOutputProb`,
  `InformationTheory.IsReplicable.comp_seed`,
  `InformationTheory.isReplicable_comp_seed_iff_of_injective`: coincidence characterization and
  post-processing calculus for discrete $\rho$-replicability.
- `InformationTheory.one_sub_sum_min_eq_finTvDist`,
  `InformationTheory.finTvDist_le_couplingDisagreementProb`,
  `InformationTheory.finTvDist_le_measureReal_of_isCoupling`,
  `InformationTheory.isDiscreteCoupling_maximalCoupling`,
  `InformationTheory.couplingDisagreementProb_maximalCoupling`,
  `InformationTheory.IsPureDP.finTvDist_le`: Kantorovich--Dobrushin coupling optimality and sharp
  pure-privacy total variation bound.
- `InformationTheory.sampleDisagreementSet`, `InformationTheory.IsSampleReplicable`,
  `InformationTheory.IsUniversallyReplicable`,
  `InformationTheory.isSampleReplicable_toMeasure_iff_isReplicable`: measure-theoretic $n$-sample
  replicability predicates and exact discrete bridge.
- `InformationTheory.IsSampleReplicable.comp_seed`,
  `InformationTheory.IsUniversallyReplicable.comp_seed`,
  `InformationTheory.IsSampleReplicable.prodMk`, `InformationTheory.IsUniversallyReplicable.prodMk`:
  post-processing closure and paired union bound without measurability hypotheses on the rules.

## References

* Achraf Azize, Yulian Wu, Junya Honda, Francesco Orabona, Shinji Ito, et al., *Optimal Regret
  of Bernoulli Bandits under Global Differential Privacy*, arXiv:2505.05613 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

section DiscreteReplicability

section SeedPairwise

variable {Ω D Y Y' : Type*} [Fintype Ω]

/-- Pairwise seed disagreement probability is nonnegative under a probability distribution $\mu$. -/
lemma seedDisagreementProb_nonneg {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → D → Y)
    (S₁ S₂ : D) : 0 ≤ seedDisagreementProb μ A S₁ S₂ := by
  rw [seedDisagreementProb_apply]
  exact Finset.sum_nonneg fun ω _ ↦ Set.indicator_nonneg (fun ω' _ ↦ hμ.nonneg ω') ω

/-- Pairwise seed disagreement probability is at most $1$ under a probability distribution $\mu$. -/
lemma seedDisagreementProb_le_one {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → D → Y)
    (S₁ S₂ : D) : seedDisagreementProb μ A S₁ S₂ ≤ 1 := by
  rw [seedDisagreementProb_apply, ← hμ.sum_eq_one]
  exact Finset.sum_le_sum fun ω _ ↦ by
    by_cases h : A ω S₁ ≠ A ω S₂ <;> simp [h, hμ.nonneg ω]

/-- Pairwise seed coincidence and disagreement probabilities sum to $1$ under $\mu$. -/
lemma seedSameOutputProb_add_seedDisagreementProb {μ : Ω → ℝ} (hμ : IsProbDist μ)
    (A : Ω → D → Y) (S₁ S₂ : D) :
    seedSameOutputProb μ A S₁ S₂ + seedDisagreementProb μ A S₁ S₂ = 1 := by
  rw [seedSameOutputProb_apply, seedDisagreementProb_apply, ← Finset.sum_add_distrib,
    ← hμ.sum_eq_one]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : A ω S₁ = A ω S₂ <;> simp [h]

/-- Seed-dependent post-processing does not increase pairwise seed disagreement probability. -/
lemma seedDisagreementProb_comp_seed_le {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → D → Y)
    (g : Ω → Y → Y') (S₁ S₂ : D) :
    seedDisagreementProb μ (fun ω S ↦ g ω (A ω S)) S₁ S₂ ≤
      seedDisagreementProb μ A S₁ S₂ := by
  rw [seedDisagreementProb_apply, seedDisagreementProb_apply]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : g ω (A ω S₁) ≠ g ω (A ω S₂)
  · have hA : A ω S₁ ≠ A ω S₂ := fun hEq ↦ h (congrArg (g ω) hEq)
    simp [h, hA]
  · simp only [Set.mem_ofPred_eq, h, not_false_eq_true, Set.indicator_of_notMem]
    exact Set.indicator_nonneg (fun ω' _ ↦ hμ.nonneg ω') ω

/-- Seed-wise injective post-processing preserves pairwise seed disagreement probability. -/
lemma seedDisagreementProb_comp_seed_eq_of_injective (μ : Ω → ℝ) (A : Ω → D → Y)
    {g : Ω → Y → Y'} (hg : ∀ ω : Ω, Function.Injective (g ω)) (S₁ S₂ : D) :
    seedDisagreementProb μ (fun ω S ↦ g ω (A ω S)) S₁ S₂ =
      seedDisagreementProb μ A S₁ S₂ := by
  rw [seedDisagreementProb_apply, seedDisagreementProb_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hset : {ω' : Ω | g ω' (A ω' S₁) ≠ g ω' (A ω' S₂)} =
      {ω' : Ω | A ω' S₁ ≠ A ω' S₂} := by ext ω'; exact (hg ω').ne_iff
  rw [hset]

/-- Dataset-independent algorithms have zero pairwise seed disagreement probability. -/
@[simp]
lemma seedDisagreementProb_const_dataset (μ : Ω → ℝ) (f : Ω → Y) (S₁ S₂ : D) :
    seedDisagreementProb μ (fun ω (_ : D) ↦ f ω) S₁ S₂ = 0 := by
  simp [seedDisagreementProb_apply]

end SeedPairwise

section OverallDisagreement

variable {Ω D Y Y' : Type*} [Fintype Ω] [Fintype D]

private lemma sum_mul_sum_const {P : D → ℝ} (hP : IsProbDist P) (c : ℝ) :
    ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * c = c := by
  have h1 : ∀ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * c = P S₁ * c := fun S₁ ↦ by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hP.sum_eq_one, mul_one]
  simp_rw [h1, ← Finset.sum_mul, hP.sum_eq_one, one_mul]

/-- Total disagreement probability is nonnegative under probability distributions $\mu$ and $P$. -/
lemma disagreeProb_nonneg {μ : Ω → ℝ} {P : D → ℝ} (hμ : IsProbDist μ)
    (hP : IsProbDist P) (A : Ω → D → Y) : 0 ≤ disagreeProb μ P A := by
  rw [disagreeProb_apply]
  exact Finset.sum_nonneg fun S₁ _ ↦ Finset.sum_nonneg fun S₂ _ ↦
    mul_nonneg (mul_nonneg (hP.nonneg S₁) (hP.nonneg S₂))
      (seedDisagreementProb_nonneg hμ A S₁ S₂)

/-- Total disagreement probability is at most $1$ under probability distributions $\mu$ and $P$. -/
lemma disagreeProb_le_one {μ : Ω → ℝ} {P : D → ℝ} (hμ : IsProbDist μ)
    (hP : IsProbDist P) (A : Ω → D → Y) : disagreeProb μ P A ≤ 1 := by
  rw [disagreeProb_apply, ← sum_mul_sum_const hP 1]
  exact Finset.sum_le_sum fun S₁ _ ↦ Finset.sum_le_sum fun S₂ _ ↦
    mul_le_mul_of_nonneg_left (seedDisagreementProb_le_one hμ A S₁ S₂)
      (mul_nonneg (hP.nonneg S₁) (hP.nonneg S₂))

/-- Overall coincidence and disagreement probabilities sum to $1$ under $\mu$ and $P$. -/
lemma sameOutputProb_add_disagreeProb {μ : Ω → ℝ} {P : D → ℝ} (hμ : IsProbDist μ)
    (hP : IsProbDist P) (A : Ω → D → Y) : sameOutputProb μ P A + disagreeProb μ P A = 1 := by
  rw [sameOutputProb_apply, disagreeProb_apply, ← Finset.sum_add_distrib]
  calc
    ∑ S₁ : D, ((∑ S₂ : D, P S₁ * P S₂ * seedSameOutputProb μ A S₁ S₂) +
        ∑ S₂ : D, P S₁ * P S₂ * seedDisagreementProb μ A S₁ S₂) =
        ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ *
          (seedSameOutputProb μ A S₁ S₂ + seedDisagreementProb μ A S₁ S₂) := by
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S₂ _ ↦ (mul_add _ _ _).symm
    _ = ∑ S₁ : D, ∑ S₂ : D, P S₁ * P S₂ * 1 := by
      simp_rw [seedSameOutputProb_add_seedDisagreementProb hμ A]
    _ = 1 := sum_mul_sum_const hP 1

/-- Overall coincidence probability equals $1$ minus overall disagreement probability. -/
lemma sameOutputProb_eq_one_sub_disagreeProb {μ : Ω → ℝ} {P : D → ℝ} (hμ : IsProbDist μ)
    (hP : IsProbDist P) (A : Ω → D → Y) : sameOutputProb μ P A = 1 - disagreeProb μ P A :=
  eq_sub_of_add_eq (sameOutputProb_add_disagreeProb hμ hP A)

/-- Coincidence characterization: under $\mu$ and $P$, `IsReplicable μ P A ρ` holds iff
`1 - ρ ≤ sameOutputProb μ P A`. -/
theorem isReplicable_iff_one_sub_le_sameOutputProb {μ : Ω → ℝ} {P : D → ℝ}
    (hμ : IsProbDist μ) (hP : IsProbDist P) (A : Ω → D → Y) (ρ : ℝ) :
    IsReplicable μ P A ρ ↔ 1 - ρ ≤ sameOutputProb μ P A := by
  rw [isReplicable_iff, sameOutputProb_eq_one_sub_disagreeProb hμ hP A]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Monotonicity of discrete $\rho$-replicability in $\rho$. -/
lemma IsReplicable.mono {μ : Ω → ℝ} {P : D → ℝ} {A : Ω → D → Y} {ρ₁ ρ₂ : ℝ}
    (h : IsReplicable μ P A ρ₁) (hρ : ρ₁ ≤ ρ₂) : IsReplicable μ P A ρ₂ :=
  isReplicable_iff.mpr ((isReplicable_iff.mp h).trans hρ)

/-- Uniform pairwise disagreement criterion for discrete $\rho$-replicability. -/
lemma IsReplicable.of_forall_seedDisagreementProb_le {μ : Ω → ℝ} {P : D → ℝ}
    (hP : IsProbDist P) {A : Ω → D → Y} {ρ : ℝ}
    (h : ∀ S₁ S₂ : D, seedDisagreementProb μ A S₁ S₂ ≤ ρ) :
    IsReplicable μ P A ρ := by
  rw [isReplicable_iff, disagreeProb_apply, ← sum_mul_sum_const hP ρ]
  exact Finset.sum_le_sum fun S₁ _ ↦ Finset.sum_le_sum fun S₂ _ ↦
    mul_le_mul_of_nonneg_left (h S₁ S₂) (mul_nonneg (hP.nonneg S₁) (hP.nonneg S₂))

/-- Seed-dependent post-processing does not increase total disagreement probability. -/
lemma disagreeProb_comp_seed_le {μ : Ω → ℝ} {P : D → ℝ} (hμ : IsProbDist μ)
    (hP : IsProbDist P) (A : Ω → D → Y) (g : Ω → Y → Y') :
    disagreeProb μ P (fun ω S ↦ g ω (A ω S)) ≤ disagreeProb μ P A := by
  rw [disagreeProb_apply, disagreeProb_apply]
  exact Finset.sum_le_sum fun S₁ _ ↦ Finset.sum_le_sum fun S₂ _ ↦
    mul_le_mul_of_nonneg_left (seedDisagreementProb_comp_seed_le hμ A g S₁ S₂)
      (mul_nonneg (hP.nonneg S₁) (hP.nonneg S₂))

/-- Closure of discrete $\rho$-replicability under seed-dependent post-processing. -/
theorem IsReplicable.comp_seed {μ : Ω → ℝ} {P : D → ℝ} {A : Ω → D → Y} {ρ : ℝ}
    (h : IsReplicable μ P A ρ) (hμ : IsProbDist μ) (hP : IsProbDist P) (g : Ω → Y → Y') :
    IsReplicable μ P (fun ω S ↦ g ω (A ω S)) ρ :=
  isReplicable_iff.mpr ((disagreeProb_comp_seed_le hμ hP A g).trans (isReplicable_iff.mp h))

/-- Closure of discrete $\rho$-replicability under seed-independent post-processing. -/
theorem IsReplicable.comp {μ : Ω → ℝ} {P : D → ℝ} {A : Ω → D → Y} {ρ : ℝ}
    (h : IsReplicable μ P A ρ) (hμ : IsProbDist μ) (hP : IsProbDist P) (f : Y → Y') :
    IsReplicable μ P (fun ω S ↦ f (A ω S)) ρ :=
  h.comp_seed hμ hP (fun _ y ↦ f y)

/-- Seed-wise injective post-processing preserves total disagreement probability. -/
lemma disagreeProb_comp_seed_eq_of_injective (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y)
    {g : Ω → Y → Y'} (hg : ∀ ω : Ω, Function.Injective (g ω)) :
    disagreeProb μ P (fun ω S ↦ g ω (A ω S)) = disagreeProb μ P A := by
  rw [disagreeProb_apply, disagreeProb_apply]
  simp_rw [seedDisagreementProb_comp_seed_eq_of_injective μ A hg]

/-- Exact invariance of discrete $\rho$-replicability under seed-wise injective post-processing. -/
theorem isReplicable_comp_seed_iff_of_injective (μ : Ω → ℝ) (P : D → ℝ)
    (A : Ω → D → Y) {g : Ω → Y → Y'} (hg : ∀ ω : Ω, Function.Injective (g ω))
    (ρ : ℝ) :
    IsReplicable μ P (fun ω S ↦ g ω (A ω S)) ρ ↔ IsReplicable μ P A ρ := by
  rw [isReplicable_iff, isReplicable_iff, disagreeProb_comp_seed_eq_of_injective μ P A hg]

/-- Exact invariance of discrete $\rho$-replicability under an equivalence $e : Y \simeq Y'$. -/
theorem isReplicable_comp_equiv_iff (μ : Ω → ℝ) (P : D → ℝ) (A : Ω → D → Y)
    (e : Y ≃ Y') (ρ : ℝ) :
    IsReplicable μ P (fun ω S ↦ e (A ω S)) ρ ↔ IsReplicable μ P A ρ :=
  isReplicable_comp_seed_iff_of_injective μ P A (fun _ ↦ e.injective) ρ

/-- Dataset-independent algorithms have zero overall disagreement probability. -/
@[simp]
lemma disagreeProb_const_dataset (μ : Ω → ℝ) (P : D → ℝ) (f : Ω → Y) :
    disagreeProb μ P (fun ω (_ : D) ↦ f ω) = 0 := by simp [disagreeProb_apply]

/-- Every dataset-independent algorithm $(\omega, S) \mapsto f(\omega)$ is $0$-replicable. -/
lemma isReplicable_const_dataset (μ : Ω → ℝ) (P : D → ℝ) (f : Ω → Y) :
    IsReplicable μ P (fun ω (_ : D) ↦ f ω) 0 := by simp [isReplicable_iff]

end OverallDisagreement
/-- Under uniform distributions on `Bool`, `Bool.and` has disagreement probability $1 / 4$. -/
lemma disagreeProb_and_bool :
    disagreeProb (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ : Bool ↦ (1 / 2 : ℝ))
      Bool.and = 1 / 4 := by
  rw [disagreeProb_apply]
  simp only [Fintype.sum_bool, seedDisagreementProb_apply, Set.mem_ofPred_eq, ne_eq,
    not_true_eq_false, Set.indicator_of_notMem, Bool.and_false, Bool.and_true, Bool.true_eq_false,
    not_false_eq_true, Set.indicator_of_mem, Bool.false_eq_true]
  norm_num

/-- Under uniform distributions on `Bool`, `Bool.and` is $(1 / 4)$-replicable. -/
lemma isReplicable_and_bool :
    IsReplicable (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ : Bool ↦ (1 / 2 : ℝ))
      Bool.and (1 / 4) := by rw [isReplicable_iff, disagreeProb_and_bool]

/-- Under uniform distributions on `Bool`, dataset projection has disagreement $1 / 2$. -/
lemma disagreeProb_snd_bool :
    disagreeProb (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ : Bool ↦ (1 / 2 : ℝ))
      (fun (_ : Bool) (S : Bool) ↦ S) = 1 / 2 := by
  rw [disagreeProb_apply]
  simp only [Fintype.sum_bool, seedDisagreementProb_apply, Set.mem_ofPred_eq, ne_eq,
    not_true_eq_false, Set.indicator_of_notMem, Bool.true_eq_false, not_false_eq_true,
    Set.indicator_of_mem, Bool.false_eq_true]
  norm_num

/-- Under uniform distributions on `Bool`, dataset projection is not $0$-replicable. -/
lemma not_isReplicable_snd_bool_zero :
    ¬ IsReplicable (fun _ : Bool ↦ (1 / 2 : ℝ)) (fun _ : Bool ↦ (1 / 2 : ℝ))
        (fun (_ : Bool) (S : Bool) ↦ S) 0 := by
  rw [isReplicable_iff, disagreeProb_snd_bool]; norm_num

end DiscreteReplicability

section TotalVariationCoupling

/-- For $\varepsilon \ge 0$, `(Real.exp ε - 1) / (Real.exp ε + 1) ≤ (Real.exp ε - 1) / 2`. -/
lemma exp_sub_one_div_exp_add_one_le_half {ε : ℝ} (hε : 0 ≤ ε) :
    (Real.exp ε - 1) / (Real.exp ε + 1) ≤ (Real.exp ε - 1) / 2 := by
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hexp) (by norm_num) (by linarith)

/-- For $\varepsilon \in [0, 1]$, `(Real.exp ε - 1) / 2 ≤ ε`. -/
lemma half_exp_sub_one_le {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (Real.exp ε - 1) / 2 ≤ ε := by
  have habs : |ε| ≤ 1 := by rwa [abs_of_nonneg hε₀]
  have hbound : |Real.exp ε - 1| ≤ 2 * |ε| := Real.abs_exp_sub_one_le habs
  rw [abs_of_nonneg hε₀] at hbound
  linarith [le_abs_self (Real.exp ε - 1)]

/-- For $\varepsilon \in [0, 1]$, `(Real.exp ε - 1) / (Real.exp ε + 1) ≤ ε`. -/
lemma exp_sub_one_div_exp_add_one_le {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    (Real.exp ε - 1) / (Real.exp ε + 1) ≤ ε :=
  (exp_sub_one_div_exp_add_one_le_half hε₀).trans (half_exp_sub_one_le hε₀ hε₁)

section FiniteOutcome

variable {D Y : Type*} [Fintype Y]

/-- Overlap identity: $1 - \sum_{y \in Y} \min(P(y), Q(y)) = d_{\mathrm{TV}}(P, Q)$ for discrete
probability distributions $P, Q$ on $Y$. -/
theorem one_sub_sum_min_eq_finTvDist {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    1 - ∑ y : Y, min (P y) (Q y) = finTvDist P Q := by
  have hsum : ∑ y : Y, (P y + Q y - 2 * min (P y) (Q y)) = ∑ y : Y, |P y - Q y| :=
    Finset.sum_congr rfl fun y _ ↦ by
      linarith [max_add_min (P y) (Q y), max_sub_min_eq_abs' (P y) (Q y)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP.sum_eq_one,
    hQ.sum_eq_one] at hsum
  rw [finTvDist_apply]; linarith

/-- Complementary overlap identity $\sum_{y \in Y} \min(P(y), Q(y)) = 1 - d_{\mathrm{TV}}(P, Q)$. -/
lemma sum_min_eq_one_sub_finTvDist {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    ∑ y : Y, min (P y) (Q y) = 1 - finTvDist P Q := by
  linarith [one_sub_sum_min_eq_finTvDist hP hQ]

/-- Right-marginal probability-distribution inheritance for a discrete coupling $\pi$. -/
lemma IsDiscreteCoupling.isProbDist_right {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (hP : IsProbDist P) : IsProbDist Q := by
  refine isProbDist_iff.mpr ⟨fun y₂ ↦ ?_, ?_⟩
  · rw [← hπ.sum_fst_eq y₂]; exact Finset.sum_nonneg fun y₁ _ ↦ hπ.nonneg (y₁, y₂)
  · calc
      ∑ y₂ : Y, Q y₂ = ∑ y₂ : Y, ∑ y₁ : Y, π (y₁, y₂) :=
        Finset.sum_congr rfl fun y₂ _ ↦ (hπ.sum_fst_eq y₂).symm
      _ = ∑ y₁ : Y, ∑ y₂ : Y, π (y₁, y₂) := Finset.sum_comm
      _ = ∑ y₁ : Y, P y₁ := Finset.sum_congr rfl fun y₁ _ ↦ hπ.sum_snd_eq y₁
      _ = 1 := hP.sum_eq_one

/-- Off-diagonal coupling disagreement identity $p_{\mathrm{dis}}(\pi) = 1 - \sum_y \pi(y, y)$. -/
lemma couplingDisagreementProb_eq_one_sub_sum_diag {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (hP : IsProbDist P) :
    couplingDisagreementProb π = 1 - ∑ y : Y, π (y, y) := by
  classical
  have htot : ∑ p : Y × Y, π p = 1 := (hπ.isProbDist hP).sum_eq_one
  have hdiag : ∑ p : Y × Y, {q : Y × Y | q.1 = q.2}.indicator π p = ∑ y : Y, π (y, y) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    have hrow : ∑ y₂ : Y, {q : Y × Y | q.1 = q.2}.indicator π (y₁, y₂) =
        ∑ y₂ : Y, if y₁ = y₂ then π (y₁, y₂) else 0 :=
      Finset.sum_congr rfl fun y₂ _ ↦ by by_cases h : y₁ = y₂ <;> simp [h]
    rw [hrow, Finset.sum_ite_eq]; simp
  have hsplit : (∑ p : Y × Y, {q : Y × Y | q.1 = q.2}.indicator π p) +
      couplingDisagreementProb π = ∑ p : Y × Y, π p := by
    rw [couplingDisagreementProb_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : p.1 = p.2 <;> simp [h]
  linarith

/-- Universal discrete coupling lower bound: $d_{\mathrm{TV}}(P, Q) \le p_{\mathrm{dis}}(\pi)$. -/
theorem finTvDist_le_couplingDisagreementProb {π : Y × Y → ℝ} {P Q : Y → ℝ}
    (hπ : IsDiscreteCoupling π P Q) (hP : IsProbDist P) :
    finTvDist P Q ≤ couplingDisagreementProb π := by
  have hQ : IsProbDist Q := hπ.isProbDist_right hP
  have hdiag : ∀ y : Y, π (y, y) ≤ min (P y) (Q y) := fun y ↦
    le_min
      (by
        rw [← hπ.sum_snd_eq y]
        exact Finset.single_le_sum (fun y₂ _ ↦ hπ.nonneg (y, y₂)) (Finset.mem_univ y))
      (by
        rw [← hπ.sum_fst_eq y]
        exact Finset.single_le_sum (fun y₁ _ ↦ hπ.nonneg (y₁, y)) (Finset.mem_univ y))
  have hsum_le : ∑ y : Y, π (y, y) ≤ ∑ y : Y, min (P y) (Q y) :=
    Finset.sum_le_sum fun y _ ↦ hdiag y
  rw [couplingDisagreementProb_eq_one_sub_sum_diag hπ hP, ← one_sub_sum_min_eq_finTvDist hP hQ]
  linarith

/-- Universal measure-theoretic transport coupling lower bound on a finite measurable space with
measurable singletons. -/
theorem finTvDist_le_measureReal_of_isCoupling [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) {γ : Measure (Y × Y)}
    (hγ : TauCeti.IsCoupling γ hP.toPMF.toMeasure hQ.toPMF.toMeasure) :
    finTvDist P Q ≤ γ.real {p : Y × Y | p.1 ≠ p.2} := by
  obtain ⟨A, rfl⟩ := hγ.exists_transportMatrix
  have hdisc : IsDiscreteCoupling A.toRealFun P Q :=
    (isDiscreteCoupling_iff_mem_realPlans hP hQ).mpr A.toRealFun_mem_realPlans
  have hpmf : (hdisc.isProbDist hP).toPMF = A.toPMF := by
    ext ⟨y₁, y₂⟩; simp [A.apply_ne_top y₁ y₂]
  rw [← hpmf, (hdisc.isProbDist hP).measureReal_toMeasure_toPMF_eq_sum,
    ← couplingDisagreementProb_apply]
  exact finTvDist_le_couplingDisagreementProb hdisc hP

/-- Coordinate-swap symmetry of `InformationTheory.maximalCoupling`. -/
lemma maximalCoupling_swap (P Q : Y → ℝ) (y₁ y₂ : Y) :
    maximalCoupling Q P (y₂, y₁) = maximalCoupling P Q (y₁, y₂) := by
  rw [maximalCoupling_apply, maximalCoupling_apply, finTvDist_comm Q P]
  congr 1
  · by_cases h : y₁ = y₂
    · subst h; simp [min_comm]
    · simp [h, Ne.symm h]
  · rw [min_comm (Q y₂) (P y₂), min_comm (Q y₁) (P y₁), mul_comm]

/-- Pointwise nonnegativity of `maximalCoupling` for discrete probability distributions $P, Q$. -/
lemma maximalCoupling_nonneg {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (p : Y × Y) : 0 ≤ maximalCoupling P Q p := by
  rw [maximalCoupling_apply]
  exact add_nonneg (Set.indicator_nonneg (fun q _ ↦ le_min (hP.nonneg q.1) (hQ.nonneg q.1)) p)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (min_le_right _ _))) (finTvDist_nonneg P Q))

/-- Row-marginal identity $\sum_{y_2 \in Y} \pi_{\max}(P, Q)(y_1, y_2) = P(y_1)$. -/
lemma sum_maximalCoupling_snd {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (y₁ : Y) :
    ∑ y₂ : Y, maximalCoupling P Q (y₁, y₂) = P y₁ := by
  classical
  simp_rw [maximalCoupling_apply]
  rw [Finset.sum_add_distrib]
  have hdiag : ∑ y₂ : Y, {q : Y × Y | q.1 = q.2}.indicator
      (fun q ↦ min (P q.1) (Q q.1)) (y₁, y₂) = min (P y₁) (Q y₁) := by
    have hite : ∑ y₂ : Y, {q : Y × Y | q.1 = q.2}.indicator
        (fun q ↦ min (P q.1) (Q q.1)) (y₁, y₂) =
        ∑ y₂ : Y, if y₁ = y₂ then min (P y₁) (Q y₁) else 0 :=
      Finset.sum_congr rfl fun y₂ _ ↦ by by_cases h : y₁ = y₂ <;> simp [h]
    rw [hite, Finset.sum_ite_eq Finset.univ y₁ (fun _ ↦ min (P y₁) (Q y₁))]; simp
  have hres : ∑ y₂ : Y,
      (P y₁ - min (P y₁) (Q y₁)) * (Q y₂ - min (P y₂) (Q y₂)) / finTvDist P Q =
      (P y₁ - min (P y₁) (Q y₁)) * finTvDist P Q / finTvDist P Q := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, hQ.sum_eq_one, one_sub_sum_min_eq_finTvDist hP hQ]
  rw [hdiag, hres]
  by_cases htv : finTvDist P Q = 0
  · rw [htv, div_zero, add_zero, finTvDist_eq_zero_iff.mp htv, min_self]
  · rw [mul_div_cancel_right₀ _ htv]; ring

/-- Column-marginal identity $\sum_{y_1 \in Y} \pi_{\max}(P, Q)(y_1, y_2) = Q(y_2)$. -/
lemma sum_maximalCoupling_fst {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (y₂ : Y) :
    ∑ y₁ : Y, maximalCoupling P Q (y₁, y₂) = Q y₂ := by
  simp_rw [← maximalCoupling_swap P Q]; exact sum_maximalCoupling_snd hQ hP y₂

/-- `maximalCoupling P Q` is a discrete coupling of probability distributions $P$ and $Q$. -/
theorem isDiscreteCoupling_maximalCoupling {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : IsProbDist Q) : IsDiscreteCoupling (maximalCoupling P Q) P Q :=
  isDiscreteCoupling_iff.mpr
    ⟨maximalCoupling_nonneg hP hQ, sum_maximalCoupling_snd hP hQ, sum_maximalCoupling_fst hP hQ⟩

/-- `maximalCoupling P Q` is a probability distribution on $Y \times Y$. -/
lemma isProbDist_maximalCoupling {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    IsProbDist (maximalCoupling P Q) :=
  (isDiscreteCoupling_maximalCoupling hP hQ).isProbDist hP

/-- Exact optimality of `maximalCoupling`: `couplingDisagreementProb = finTvDist P Q`. -/
theorem couplingDisagreementProb_maximalCoupling {P Q : Y → ℝ} (hP : IsProbDist P)
    (hQ : IsProbDist Q) : couplingDisagreementProb (maximalCoupling P Q) = finTvDist P Q := by
  rw [couplingDisagreementProb_eq_one_sub_sum_diag (isDiscreteCoupling_maximalCoupling hP hQ) hP]
  simp_rw [maximalCoupling_diag]
  exact one_sub_sum_min_eq_finTvDist hP hQ

/-- Measure-theoretic `TauCeti.IsCoupling` induced by `maximalCoupling P Q`. -/
theorem isCoupling_toMeasure_maximalCoupling [MeasurableSpace Y] {P Q : Y → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    TauCeti.IsCoupling (isProbDist_maximalCoupling hP hQ).toPMF.toMeasure
      hP.toPMF.toMeasure hQ.toPMF.toMeasure :=
  (isDiscreteCoupling_maximalCoupling hP hQ).isCoupling_toMeasure hP hQ

/-- Exact off-diagonal real mass `finTvDist P Q` achieved by the transport coupling measure of
`maximalCoupling P Q`. -/
theorem measureReal_toMeasure_maximalCoupling_ne [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P Q : Y → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    (isProbDist_maximalCoupling hP hQ).toPMF.toMeasure.real {p : Y × Y | p.1 ≠ p.2} =
      finTvDist P Q := by
  rw [(isProbDist_maximalCoupling hP hQ).measureReal_toMeasure_toPMF_eq_sum,
    ← couplingDisagreementProb_apply, couplingDisagreementProb_maximalCoupling hP hQ]

/-- Sharp pure-privacy total variation bound on mutually adjacent datasets:
$d_{\mathrm{TV}}(M(S_1), M(S_2)) \le \frac{e^\varepsilon - 1}{e^\varepsilon + 1}$. -/
theorem IsPureDP.finTvDist_le {adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hM : IsPureDP adj M ε) {S₁ S₂ : D} (h₁₂ : adj S₁ S₂) (h₂₁ : adj S₂ S₁)
    (hP₁ : IsProbDist (M S₁)) (hP₂ : IsProbDist (M S₂)) :
    finTvDist (M S₁) (M S₂) ≤ (Real.exp ε - 1) / (Real.exp ε + 1) := by
  have hpoint : ∀ y : Y,
      |M S₁ y - M S₂ y| ≤ (Real.exp ε - 1) * min (M S₁ y) (M S₂ y) := fun y ↦ by
    have hInd : ApproxIndistinguishableReal ε 0 (M S₁ y) (M S₂ y) :=
      (approxIndistinguishableReal_iff ε 0 _ _).mpr
        ⟨by linarith [hM.pointwise h₁₂ y], by linarith [hM.pointwise h₂₁ y]⟩
    simpa using hInd.abs_sub_le_min
  have hsum : ∑ y : Y, |M S₁ y - M S₂ y| ≤
      (Real.exp ε - 1) * ∑ y : Y, min (M S₁ y) (M S₂ y) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ ↦ hpoint y
  have htv : 2 * finTvDist (M S₁) (M S₂) ≤
      (Real.exp ε - 1) * (1 - finTvDist (M S₁) (M S₂)) := by
    rw [← sum_min_eq_one_sub_finTvDist hP₁ hP₂, finTvDist_apply]; linarith
  rw [le_div_iff₀ (by linarith [Real.exp_pos ε])]; linarith

/-- Sharp pure-privacy maximal-coupling disagreement bound on mutually adjacent datasets. -/
theorem IsPureDP.couplingDisagreementProb_maximalCoupling_le {adj : D → D → Prop}
    {M : D → Y → ℝ} {ε : ℝ} (hM : IsPureDP adj M ε) {S₁ S₂ : D}
    (h₁₂ : adj S₁ S₂)
    (h₂₁ : adj S₂ S₁) (hP₁ : IsProbDist (M S₁)) (hP₂ : IsProbDist (M S₂)) :
    couplingDisagreementProb (maximalCoupling (M S₁) (M S₂)) ≤
      (Real.exp ε - 1) / (Real.exp ε + 1) := by
  rw [couplingDisagreementProb_maximalCoupling hP₁ hP₂]
  exact hM.finTvDist_le h₁₂ h₂₁ hP₁ hP₂

/-- For $\varepsilon \ge 0$, pure $\varepsilon$-DP on mutually adjacent datasets gives
`finTvDist (M S₁) (M S₂) ≤ (Real.exp ε - 1) / 2`. -/
lemma IsPureDP.finTvDist_le_half_exp_sub_one {adj : D → D → Prop} {M : D → Y → ℝ}
    {ε : ℝ}
    (hM : IsPureDP adj M ε) (hε : 0 ≤ ε) {S₁ S₂ : D} (h₁₂ : adj S₁ S₂)
    (h₂₁ : adj S₂ S₁) (hP₁ : IsProbDist (M S₁)) (hP₂ : IsProbDist (M S₂)) :
    finTvDist (M S₁) (M S₂) ≤ (Real.exp ε - 1) / 2 :=
  (hM.finTvDist_le h₁₂ h₂₁ hP₁ hP₂).trans (exp_sub_one_div_exp_add_one_le_half hε)

/-- For $\varepsilon \in [0, 1]$, pure $\varepsilon$-DP on mutually adjacent datasets gives
`finTvDist (M S₁) (M S₂) ≤ ε`. -/
lemma IsPureDP.finTvDist_le_of_le_one {adj : D → D → Prop} {M : D → Y → ℝ} {ε : ℝ}
    (hM : IsPureDP adj M ε) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {S₁ S₂ : D}
    (h₁₂ : adj S₁ S₂)
    (h₂₁ : adj S₂ S₁) (hP₁ : IsProbDist (M S₁)) (hP₂ : IsProbDist (M S₂)) :
    finTvDist (M S₁) (M S₂) ≤ ε :=
  (hM.finTvDist_le h₁₂ h₂₁ hP₁ hP₂).trans (exp_sub_one_div_exp_add_one_le hε₀ hε₁)

end FiniteOutcome

end TotalVariationCoupling

section DisagreementSet

variable {X R H H' H₁ H₂ : Type*} {n : ℕ}

/-- Disagreement set $\{((S, S'), r) \mid A(S, r) \ne A(S', r)\}$ of an $n$-sample learning rule
$A : (\mathrm{Fin}\,n \to X) \to R \to H$. -/
def sampleDisagreementSet (A : (Fin n → X) → R → H) :
    Set (((Fin n → X) × (Fin n → X)) × R) := {p | A p.1.1 p.2 ≠ A p.1.2 p.2}

/-- Unfolding formula for `InformationTheory.sampleDisagreementSet`. -/
lemma sampleDisagreementSet_def (A : (Fin n → X) → R → H) :
    sampleDisagreementSet A = {p | A p.1.1 p.2 ≠ A p.1.2 p.2} := by rfl

/-- Membership characterization for `InformationTheory.sampleDisagreementSet`. -/
@[simp, grind =]
lemma mem_sampleDisagreementSet_iff {A : (Fin n → X) → R → H}
    {p : ((Fin n → X) × (Fin n → X)) × R} :
    p ∈ sampleDisagreementSet A ↔ A p.1.1 p.2 ≠ A p.1.2 p.2 := Iff.rfl

/-- Every sample-independent rule $(S, r) \mapsto f(r)$ has empty disagreement set. -/
@[simp]
lemma sampleDisagreementSet_const_sample (f : R → H) :
    sampleDisagreementSet (fun (_ : Fin n → X) (r : R) ↦ f r) = ∅ := by ext p; simp

/-- Seed-dependent post-processing shrinks `sampleDisagreementSet` as a subset. -/
lemma sampleDisagreementSet_comp_seed_subset (A : (Fin n → X) → R → H) (g : H → R → H') :
    sampleDisagreementSet (fun S r ↦ g (A S r) r) ⊆ sampleDisagreementSet A :=
  fun p hp hEq ↦ hp (congrArg (fun h ↦ g h p.2) hEq)

/-- Seed-wise injective post-processing preserves `sampleDisagreementSet` identically. -/
lemma sampleDisagreementSet_comp_seed_eq_of_injective (A : (Fin n → X) → R → H)
    {g : H → R → H'} (hg : ∀ r : R, Function.Injective (fun y ↦ g y r)) :
    sampleDisagreementSet (fun S r ↦ g (A S r) r) = sampleDisagreementSet A := by
  ext p; simp only [mem_sampleDisagreementSet_iff]; exact (hg p.2).ne_iff

/-- The disagreement set of $(S, r) \mapsto (A_1(S, r), A_2(S, r))$ is the union of the two
individual disagreement sets. -/
lemma sampleDisagreementSet_prodMk (A₁ : (Fin n → X) → R → H₁)
    (A₂ : (Fin n → X) → R → H₂) :
    sampleDisagreementSet (fun S r ↦ (A₁ S r, A₂ S r)) =
      sampleDisagreementSet A₁ ∪ sampleDisagreementSet A₂ := by
  ext p; simp only [mem_sampleDisagreementSet_iff, Set.mem_union, ne_eq, Prod.ext_iff]; tauto

end DisagreementSet

section MeasureReplicabilityDefs

variable {X R H : Type*} [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}

/-- An $n$-sample learning rule $A : (\mathrm{Fin}\,n \to X) \to R \to H$ is $\rho$-replicable for
$(\mu_D, \mu_R)$ if both measures are finite and the real outer/event measure of
`sampleDisagreementSet A` under `((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR` is at
most $\rho$. -/
def IsSampleReplicable (A : (Fin n → X) → R → H) (μD : Measure X) (μR : Measure R)
    (ρ : ℝ) : Prop :=
  μD Set.univ ≠ ⊤ ∧ μR Set.univ ≠ ⊤ ∧
    (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR).real
      (sampleDisagreementSet A) ≤ ρ

/-- Unfolding formula for `InformationTheory.IsSampleReplicable`. -/
lemma isSampleReplicable_def (A : (Fin n → X) → R → H) (μD : Measure X) (μR : Measure R)
    (ρ : ℝ) : IsSampleReplicable A μD μR ρ =
      (μD Set.univ ≠ ⊤ ∧ μR Set.univ ≠ ⊤ ∧
        (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR).real
          (sampleDisagreementSet A) ≤ ρ) := by rfl

/-- Characterization of `InformationTheory.IsSampleReplicable`. -/
@[simp, grind =]
lemma isSampleReplicable_iff {A : (Fin n → X) → R → H} {μD : Measure X} {μR : Measure R}
    {ρ : ℝ} : IsSampleReplicable A μD μR ρ ↔
      μD Set.univ ≠ ⊤ ∧ μR Set.univ ≠ ⊤ ∧
        (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR).real
          (sampleDisagreementSet A) ≤ ρ := Iff.rfl

/-- Sample-measure finiteness projection from `InformationTheory.IsSampleReplicable`. -/
lemma IsSampleReplicable.measure_univ_ne_top_sample {A : (Fin n → X) → R → H}
    {μD : Measure X} {μR : Measure R} {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) :
    μD Set.univ ≠ ⊤ := h.1

/-- Seed-measure finiteness projection from `InformationTheory.IsSampleReplicable`. -/
lemma IsSampleReplicable.measure_univ_ne_top_seed {A : (Fin n → X) → R → H}
    {μD : Measure X} {μR : Measure R} {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) :
    μR Set.univ ≠ ⊤ := h.2.1

/-- `IsFiniteMeasure μD` projection from `InformationTheory.IsSampleReplicable`. -/
lemma IsSampleReplicable.isFiniteMeasure_sample {A : (Fin n → X) → R → H} {μD : Measure X}
    {μR : Measure R} {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) : IsFiniteMeasure μD :=
  ⟨h.measure_univ_ne_top_sample.lt_top⟩

/-- `IsFiniteMeasure μR` projection from `InformationTheory.IsSampleReplicable`. -/
lemma IsSampleReplicable.isFiniteMeasure_seed {A : (Fin n → X) → R → H} {μD : Measure X}
    {μR : Measure R} {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) : IsFiniteMeasure μR :=
  ⟨h.measure_univ_ne_top_seed.lt_top⟩

/-- Disagreement real-measure bound projection from `InformationTheory.IsSampleReplicable`. -/
lemma IsSampleReplicable.measureReal_sampleDisagreementSet_le {A : (Fin n → X) → R → H}
    {μD : Measure X} {μR : Measure R} {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) :
    (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR).real
      (sampleDisagreementSet A) ≤ ρ := h.2.2

/-- An infinite atomic seed measure $\infty \cdot \delta_{r_0}$ never satisfies
`IsSampleReplicable` (guarding `Measure.real` defaulting to $0$ at $\infty$). -/
lemma not_isSampleReplicable_top_smul_dirac (A : (Fin n → X) → R → H) (μD : Measure X)
    (r₀ : R) (ρ : ℝ) :
    ¬ IsSampleReplicable A μD ((⊤ : ℝ≥0∞) • Measure.dirac r₀) ρ := by
  intro h; have huniv := h.measure_univ_ne_top_seed; simp at huniv

/-- An $n$-sample learning rule $A : (\mathrm{Fin}\,n \to X) \to R \to H$ is universally
$\rho$-replicable under seed measure $\mu_R$ if `IsSampleReplicable A μD μR ρ` holds for every
probability measure $\mu_D$ on $X$. -/
def IsUniversallyReplicable (A : (Fin n → X) → R → H) (μR : Measure R) (ρ : ℝ) : Prop :=
  ∀ μD : Measure X, IsProbabilityMeasure μD → IsSampleReplicable A μD μR ρ

/-- Unfolding formula for `InformationTheory.IsUniversallyReplicable`. -/
lemma isUniversallyReplicable_def (A : (Fin n → X) → R → H) (μR : Measure R) (ρ : ℝ) :
    IsUniversallyReplicable A μR ρ =
      (∀ μD : Measure X, IsProbabilityMeasure μD → IsSampleReplicable A μD μR ρ) := by rfl

/-- Characterization of `InformationTheory.IsUniversallyReplicable`. -/
@[simp, grind =]
lemma isUniversallyReplicable_iff {A : (Fin n → X) → R → H} {μR : Measure R} {ρ : ℝ} :
    IsUniversallyReplicable A μR ρ ↔
      ∀ μD : Measure X, IsProbabilityMeasure μD → IsSampleReplicable A μD μR ρ := Iff.rfl

/-- On a nonempty sample space $X$, universal replicability forces $\mu_R(R) < \infty$. -/
lemma IsUniversallyReplicable.measure_univ_ne_top_seed [Nonempty X] {A : (Fin n → X) → R → H}
    {μR : Measure R} {ρ : ℝ} (h : IsUniversallyReplicable A μR ρ) : μR Set.univ ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (h (Measure.dirac x₀) inferInstance).measure_univ_ne_top_seed

/-- On a nonempty sample space $X$, universal replicability yields `IsFiniteMeasure μR`. -/
lemma IsUniversallyReplicable.isFiniteMeasure_seed [Nonempty X] {A : (Fin n → X) → R → H}
    {μR : Measure R} {ρ : ℝ} (h : IsUniversallyReplicable A μR ρ) : IsFiniteMeasure μR :=
  ⟨h.measure_univ_ne_top_seed.lt_top⟩

/-- On a nonempty sample space $X$, $\infty \cdot \delta_{r_0}$ never satisfies
`IsUniversallyReplicable`. -/
lemma not_isUniversallyReplicable_top_smul_dirac [Nonempty X] (A : (Fin n → X) → R → H)
    (r₀ : R) (ρ : ℝ) :
    ¬ IsUniversallyReplicable A ((⊤ : ℝ≥0∞) • Measure.dirac r₀) ρ := by
  intro h; have huniv := h.measure_univ_ne_top_seed; simp at huniv

end MeasureReplicabilityDefs

section MeasureReplicabilityBasic

section GeneralSpaces

variable {X R H : Type*} [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}

/-- If $A$ is $n$-sample $\rho$-replicable for $(\mu_D, \mu_R)$, then $\rho \ge 0$. -/
lemma IsSampleReplicable.rho_nonneg {A : (Fin n → X) → R → H} {μD : Measure X}
    {μR : Measure R} {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) : 0 ≤ ρ :=
  measureReal_nonneg.trans h.measureReal_sampleDisagreementSet_le

/-- On a nonempty sample space $X$, universal $\rho$-replicability implies $\rho \ge 0$. -/
lemma IsUniversallyReplicable.rho_nonneg [Nonempty X] {A : (Fin n → X) → R → H}
    {μR : Measure R} {ρ : ℝ} (h : IsUniversallyReplicable A μR ρ) : 0 ≤ ρ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (h (Measure.dirac x₀) inferInstance).rho_nonneg

/-- For finite measures $\mu_D, \mu_R$ and $\rho \ge 0$, `IsSampleReplicable` is equivalent to the
$[0, \infty]$-measure inequality against `ENNReal.ofReal ρ`. -/
lemma isSampleReplicable_iff_measure_le (A : (Fin n → X) → R → H) (μD : Measure X)
    [IsFiniteMeasure μD] (μR : Measure R) [IsFiniteMeasure μR] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsSampleReplicable A μD μR ρ ↔
      (((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR) (sampleDisagreementSet A) ≤
        ENNReal.ofReal ρ := by
  rw [isSampleReplicable_iff, and_iff_right (measure_ne_top μD Set.univ),
    and_iff_right (measure_ne_top μR Set.univ), MeasureTheory.measureReal_def]
  exact ⟨fun h ↦ (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hρ).mpr h,
    fun h ↦ ENNReal.toReal_le_of_le_ofReal hρ h⟩

/-- Monotonicity of `IsSampleReplicable` in $\rho$. -/
lemma IsSampleReplicable.mono {A : (Fin n → X) → R → H} {μD : Measure X} {μR : Measure R}
    {ρ₁ ρ₂ : ℝ} (h : IsSampleReplicable A μD μR ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    IsSampleReplicable A μD μR ρ₂ := ⟨h.1, h.2.1, h.2.2.trans hρ⟩

/-- Monotonicity of `IsUniversallyReplicable` in $\rho$. -/
lemma IsUniversallyReplicable.mono {A : (Fin n → X) → R → H} {μR : Measure R}
    {ρ₁ ρ₂ : ℝ} (h : IsUniversallyReplicable A μR ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    IsUniversallyReplicable A μR ρ₂ := fun μD hμD ↦ (h μD hμD).mono hρ

/-- Under probability measures $\mu_D$ and $\mu_R$, every $n$-sample rule $A$ is $1$-replicable. -/
lemma isSampleReplicable_one (A : (Fin n → X) → R → H) (μD : Measure X)
    [IsProbabilityMeasure μD] (μR : Measure R) [IsProbabilityMeasure μR] :
    IsSampleReplicable A μD μR 1 :=
  ⟨measure_ne_top μD Set.univ, measure_ne_top μR Set.univ, measureReal_le_one⟩

/-- Under a probability seed measure $\mu_R$, every rule $A$ is universally $1$-replicable. -/
lemma isUniversallyReplicable_one (A : (Fin n → X) → R → H) (μR : Measure R)
    [IsProbabilityMeasure μR] : IsUniversallyReplicable A μR 1 := by
  intro μD hμD; have : IsProbabilityMeasure μD := hμD; exact isSampleReplicable_one A μD μR

/-- Every sample-independent rule $(S, r) \mapsto f(r)$ is $0$-replicable for finite measures. -/
lemma isSampleReplicable_const_sample (f : R → H) (μD : Measure X) [IsFiniteMeasure μD]
    (μR : Measure R) [IsFiniteMeasure μR] :
    IsSampleReplicable (fun (_ : Fin n → X) (r : R) ↦ f r) μD μR 0 :=
  ⟨measure_ne_top μD Set.univ, measure_ne_top μR Set.univ, by simp⟩

/-- Every sample-independent rule $(S, r) \mapsto f(r)$ is universally $0$-replicable under a
finite seed measure $\mu_R$. -/
lemma isUniversallyReplicable_const_sample (f : R → H) (μR : Measure R) [IsFiniteMeasure μR] :
    IsUniversallyReplicable (fun (_ : Fin n → X) (r : R) ↦ f r) μR 0 := by
  intro μD hμD; have : IsProbabilityMeasure μD := hμD
  exact isSampleReplicable_const_sample f μD μR

/-- Non-constant seed-dependent universally $\rho$-replicable witness on nontrivial $R$ and $H$. -/
lemma exists_seed_dependent_isUniversallyReplicable [Nontrivial R] [Nontrivial H] (n : ℕ)
    (μR : Measure R) [IsFiniteMeasure μR] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ A : (Fin n → X) → R → H,
      (∃ r₁ r₂ : R, ∀ S : Fin n → X, A S r₁ ≠ A S r₂) ∧
        IsUniversallyReplicable A μR ρ := by
  classical
  obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne R
  obtain ⟨h₁, h₂, hh⟩ := exists_pair_ne H
  let f : R → H := fun r ↦ if r = r₁ then h₁ else h₂
  exact ⟨fun _ r ↦ f r, ⟨r₁, r₂, fun _ ↦ by simp [f, hr.symm, hh]⟩,
    (isUniversallyReplicable_const_sample f μR).mono hρ⟩

/-- Genuinely sample- and seed-dependent universal $\rho$-replicable witness on nontrivial $X$ and
$H$ for $n \ge 1$ and $\rho > 0$ over a Bernoulli probability seed measure on `Bool`. -/
theorem exists_sample_and_seed_dependent_isUniversallyReplicable [Nontrivial X] [Nontrivial H]
    [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (μR : Measure Bool) (A : (Fin n → X) → Bool → H),
      IsProbabilityMeasure μR ∧
        (∃ (S₁ S₂ : Fin n → X) (r : Bool), A S₁ r ≠ A S₂ r) ∧
        (∃ (S : Fin n → X) (r₁ r₂ : Bool), A S r₁ ≠ A S r₂) ∧
        IsUniversallyReplicable A μR ρ := by
  classical
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  obtain ⟨h₁, h₂, hh⟩ := exists_pair_ne H
  let p : ℝ := min (ρ / 2) (1 / 2)
  have hp0 : 0 ≤ p := le_min (by linarith) (by norm_num)
  have hp1 : 0 ≤ 1 - p := by linarith [min_le_right (ρ / 2) (1 / 2)]
  have hpρ : p ≤ ρ := (min_le_left (ρ / 2) (1 / 2)).trans (by linarith)
  let μR : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  have hProbR : IsProbabilityMeasure μR := ⟨by
    simp only [μR, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp0 hp1, add_sub_cancel, ENNReal.ofReal_one]⟩
  let A : (Fin n → X) → Bool → H :=
    fun S r ↦ if r then (if S 0 = x₀ then h₁ else h₂) else h₁
  refine ⟨μR, A, hProbR, ⟨fun _ ↦ x₀, fun _ ↦ x₁, true, by simp [A, hx.symm, hh]⟩,
    ⟨fun _ ↦ x₁, true, false, by simp [A, hx.symm, hh.symm]⟩, fun μD hμD ↦ ?_⟩
  have : IsProbabilityMeasure μD := hμD
  let ν := ((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR
  refine ⟨measure_ne_top μD Set.univ, measure_ne_top μR Set.univ, ?_⟩
  have hsub : sampleDisagreementSet A ⊆ Set.univ ×ˢ ({true} : Set Bool) := by
    rintro ⟨⟨S₁, S₂⟩, r⟩ hmem
    cases r with
    | false => exact False.elim ((mem_sampleDisagreementSet_iff.mp hmem) rfl)
    | true => exact ⟨trivial, rfl⟩
  have htrue : μR.real {true} = p := by
    simp [MeasureTheory.measureReal_def, μR, ENNReal.toReal_ofReal hp0]
  calc
    ν.real (sampleDisagreementSet A) ≤ ν.real (Set.univ ×ˢ ({true} : Set Bool)) :=
      measureReal_mono hsub
    _ = p := by rw [measureReal_prod_prod, probReal_univ, one_mul, htrue]
    _ ≤ ρ := hpρ

end GeneralSpaces

section DiscreteBridgeAndBoolWitnesses

/-- On finite measurable spaces $X$ and $R$ with measurable singletons, the real joint measure of
`sampleDisagreementSet A` equals `disagreeProb` of the curried algorithm `(r, S) ↦ A S r`. -/
lemma measureReal_sampleDisagreementSet_toMeasure_eq_disagreeProb {X R H : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {n : ℕ} {PX : X → ℝ} (hPX : IsProbDist PX) {PR : R → ℝ}
    (hPR : IsProbDist PR) (A : (Fin n → X) → R → H) :
    (((sampleMeasure hPX.toPMF.toMeasure n).prod
        (sampleMeasure hPX.toPMF.toMeasure n)).prod hPR.toPMF.toMeasure).real
      (sampleDisagreementSet A) =
      disagreeProb PR (fun S : Fin n → X ↦ ∏ i : Fin n, PX (S i)) (fun r S ↦ A S r) := by
  let μD := hPX.toPMF.toMeasure
  let μR := hPR.toPMF.toMeasure
  let ν := ((sampleMeasure μD n).prod (sampleMeasure μD n)).prod μR
  have hsing : ∀ (S₁ S₂ : Fin n → X) (r : R),
      ν.real {((S₁, S₂), r)} =
        (∏ i : Fin n, PX (S₁ i)) * (∏ i : Fin n, PX (S₂ i)) * PR r := fun S₁ S₂ r ↦ by
    have hset : ({((S₁, S₂), r)} : Set (((Fin n → X) × (Fin n → X)) × R)) =
        (({S₁} : Set (Fin n → X)) ×ˢ ({S₂} : Set (Fin n → X))) ×ˢ ({r} : Set R) := by
      ext ⟨⟨a, b⟩, c⟩; simp [Prod.ext_iff]
    rw [hset, measureReal_prod_prod, measureReal_prod_prod, sampleMeasure_real_singleton,
      sampleMeasure_real_singleton]
    simp only [μD, μR, hPX.measureReal_toMeasure_toPMF_singleton,
      hPR.measureReal_toMeasure_toPMF_singleton]
  rw [measureReal_eq_sum_singleton ν (sampleDisagreementSet A), Fintype.sum_prod_type,
    disagreeProb_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  rw [seedDisagreementProb_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by by_cases h : A S₁ r ≠ A S₂ r <;> simp [h, hsing]

/-- Discrete bridge equating `IsSampleReplicable` on `hPX.toPMF.toMeasure` and
`hPR.toPMF.toMeasure` with discrete `IsReplicable`. -/
theorem isSampleReplicable_toMeasure_iff_isReplicable {X R H : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {n : ℕ} {PX : X → ℝ} (hPX : IsProbDist PX) {PR : R → ℝ}
    (hPR : IsProbDist PR) (A : (Fin n → X) → R → H) (ρ : ℝ) :
    IsSampleReplicable A hPX.toPMF.toMeasure hPR.toPMF.toMeasure ρ ↔
      IsReplicable PR (fun S : Fin n → X ↦ ∏ i : Fin n, PX (S i)) (fun r S ↦ A S r) ρ := by
  rw [isSampleReplicable_iff, isReplicable_iff,
    and_iff_right (measure_ne_top hPX.toPMF.toMeasure Set.univ),
    and_iff_right (measure_ne_top hPR.toPMF.toMeasure Set.univ),
    measureReal_sampleDisagreementSet_toMeasure_eq_disagreeProb hPX hPR A]

/-- Concrete witness on `Fin 2 → Bool`: `(S, r) ↦ r && S 0` is universally $(1 / 2)$-replicable
under the uniform Bernoulli probability measure on `Bool`. -/
lemma isUniversallyReplicable_and_eval_zero_bool :
    IsUniversallyReplicable (fun (S : Fin 2 → Bool) (r : Bool) ↦ r && S 0)
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) (1 / 2) := by
  let μR : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hProbR : IsProbabilityMeasure μR := ⟨by simp [μR, ENNReal.inv_two_add_inv_two]⟩
  intro μD hμD
  have : IsProbabilityMeasure μD := hμD
  let ν := ((sampleMeasure μD 2).prod (sampleMeasure μD 2)).prod μR
  refine ⟨measure_ne_top μD Set.univ, measure_ne_top μR Set.univ, ?_⟩
  have hsub : sampleDisagreementSet (fun (S : Fin 2 → Bool) (r : Bool) ↦ r && S 0) ⊆
      Set.univ ×ˢ ({true} : Set Bool) := by
    rintro ⟨⟨S₁, S₂⟩, r⟩ hmem
    cases r with
    | false => exact False.elim ((mem_sampleDisagreementSet_iff.mp hmem) rfl)
    | true => exact ⟨trivial, rfl⟩
  have htrue : μR.real {true} = 1 / 2 := by
    simp only [MeasureTheory.measureReal_def, μR, smul_apply, add_apply, MeasurableSet.singleton,
      Measure.dirac_apply', Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true,
      Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, add_zero, smul_eq_mul, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  calc
    ν.real (sampleDisagreementSet (fun (S : Fin 2 → Bool) (r : Bool) ↦ r && S 0)) ≤
        ν.real (Set.univ ×ˢ ({true} : Set Bool)) := measureReal_mono hsub
    _ = 1 / 2 := by rw [measureReal_prod_prod, probReal_univ, one_mul, htrue]

/-- Negative witness on `Fin 2 → Bool`: `(S, r) ↦ S 0` is not $0$-sample-replicable under the
uniform Bernoulli sample measure and any probability seed measure $\mu_R$. -/
lemma not_isSampleReplicable_eval_zero_bool {R : Type*} [MeasurableSpace R] (μR : Measure R)
    [IsProbabilityMeasure μR] :
    ¬ IsSampleReplicable (fun (S : Fin 2 → Bool) (_ : R) ↦ S 0)
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)) μR 0 := by
  let μD : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hProbD : IsProbabilityMeasure μD := ⟨by simp [μD, ENNReal.inv_two_add_inv_two]⟩
  let ν := ((sampleMeasure μD 2).prod (sampleMeasure μD 2)).prod μR
  let E : Set (((Fin 2 → Bool) × (Fin 2 → Bool)) × R) :=
    (({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) ×ˢ
      ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool))) ×ˢ (Set.univ : Set R)
  intro hRep
  have hSub : E ⊆ sampleDisagreementSet (fun (S : Fin 2 → Bool) (_ : R) ↦ S 0) := by
    rintro ⟨⟨S, S'⟩, _⟩ ⟨⟨hS, hS'⟩, _⟩
    rw [Set.mem_singleton_iff] at hS hS'; subst hS hS'; simp
  have hSing : ∀ b : Bool, (sampleMeasure μD 2).real {fun _ : Fin 2 ↦ b} = (4 : ℝ)⁻¹ :=
    fun b ↦ by
      rw [sampleMeasure_real_singleton]
      cases b <;> simp [MeasureTheory.measureReal_def, μD] <;> norm_num
  have hPos : 0 < ν.real E := by
    dsimp only [E, ν]
    rw [measureReal_prod_prod, measureReal_prod_prod, hSing true, hSing false, probReal_univ]
    norm_num
  linarith [measureReal_mono (μ := ν) hSub, hRep.measureReal_sampleDisagreementSet_le]

/-- Negative witness on `Fin 2 → Bool`: `(S, r) ↦ S 0` is not universally $0$-replicable under
any probability seed measure $\mu_R$. -/
lemma not_isUniversallyReplicable_eval_zero {R : Type*} [MeasurableSpace R] (μR : Measure R)
    [IsProbabilityMeasure μR] :
    ¬ IsUniversallyReplicable (fun (S : Fin 2 → Bool) (_ : R) ↦ S 0) μR 0 := by
  let μD : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)
  have hProbD : IsProbabilityMeasure μD := ⟨by simp [μD, ENNReal.inv_two_add_inv_two]⟩
  exact fun hUniv ↦ not_isSampleReplicable_eval_zero_bool μR (hUniv μD hProbD)

end DiscreteBridgeAndBoolWitnesses

end MeasureReplicabilityBasic

section MeasureReplicabilityClosure

variable {X R H H' H₁ H₂ : Type*} [MeasurableSpace X] [MeasurableSpace R] {n : ℕ}

/-- Closure of `IsSampleReplicable` under seed-dependent post-processing $g : H \to R \to H'$. -/
theorem IsSampleReplicable.comp_seed {A : (Fin n → X) → R → H} {μD : Measure X}
    {μR : Measure R} {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) (g : H → R → H') :
    IsSampleReplicable (fun S r ↦ g (A S r) r) μD μR ρ := by
  have : IsFiniteMeasure μD := h.isFiniteMeasure_sample
  have : IsFiniteMeasure μR := h.isFiniteMeasure_seed
  refine ⟨h.1, h.2.1, ?_⟩
  exact (measureReal_mono (sampleDisagreementSet_comp_seed_subset A g)).trans h.2.2

/-- Closure of `IsUniversallyReplicable` under seed-dependent post-processing
$g : H \to R \to H'$. -/
theorem IsUniversallyReplicable.comp_seed {A : (Fin n → X) → R → H} {μR : Measure R}
    {ρ : ℝ} (h : IsUniversallyReplicable A μR ρ) (g : H → R → H') :
    IsUniversallyReplicable (fun S r ↦ g (A S r) r) μR ρ :=
  fun μD hμD ↦ (h μD hμD).comp_seed g

/-- Closure of `IsSampleReplicable` under seed-independent post-processing $f : H \to H'$. -/
theorem IsSampleReplicable.comp {A : (Fin n → X) → R → H} {μD : Measure X} {μR : Measure R}
    {ρ : ℝ} (h : IsSampleReplicable A μD μR ρ) (f : H → H') :
    IsSampleReplicable (fun S r ↦ f (A S r)) μD μR ρ :=
  h.comp_seed (fun y _ ↦ f y)

/-- Closure of `IsUniversallyReplicable` under seed-independent post-processing $f : H \to H'$. -/
theorem IsUniversallyReplicable.comp {A : (Fin n → X) → R → H} {μR : Measure R} {ρ : ℝ}
    (h : IsUniversallyReplicable A μR ρ) (f : H → H') :
    IsUniversallyReplicable (fun S r ↦ f (A S r)) μR ρ :=
  h.comp_seed (fun y _ ↦ f y)

/-- Exact equivalence of `IsSampleReplicable` under seed-wise injective post-processing. -/
theorem isSampleReplicable_comp_seed_iff_of_injective (A : (Fin n → X) → R → H)
    {g : H → R → H'} (hg : ∀ r : R, Function.Injective (fun y ↦ g y r)) (μD : Measure X)
    (μR : Measure R) (ρ : ℝ) :
    IsSampleReplicable (fun S r ↦ g (A S r) r) μD μR ρ ↔
      IsSampleReplicable A μD μR ρ := by
  rw [isSampleReplicable_iff, isSampleReplicable_iff,
    sampleDisagreementSet_comp_seed_eq_of_injective A hg]

/-- Exact equivalence of `IsUniversallyReplicable` under seed-wise injective post-processing. -/
theorem isUniversallyReplicable_comp_seed_iff_of_injective (A : (Fin n → X) → R → H)
    {g : H → R → H'} (hg : ∀ r : R, Function.Injective (fun y ↦ g y r)) (μR : Measure R)
    (ρ : ℝ) :
    IsUniversallyReplicable (fun S r ↦ g (A S r) r) μR ρ ↔
      IsUniversallyReplicable A μR ρ := by
  simp_rw [isUniversallyReplicable_iff, isSampleReplicable_comp_seed_iff_of_injective A hg]

/-- Exact equivalence of `IsSampleReplicable` under post-composition with $e : H \simeq H'$. -/
theorem isSampleReplicable_comp_equiv_iff (A : (Fin n → X) → R → H) (e : H ≃ H')
    (μD : Measure X) (μR : Measure R) (ρ : ℝ) :
    IsSampleReplicable (fun S r ↦ e (A S r)) μD μR ρ ↔ IsSampleReplicable A μD μR ρ :=
  isSampleReplicable_comp_seed_iff_of_injective A (fun _ ↦ e.injective) μD μR ρ

/-- Exact equivalence of `IsUniversallyReplicable` under post-composition with $e : H \simeq H'$. -/
theorem isUniversallyReplicable_comp_equiv_iff (A : (Fin n → X) → R → H) (e : H ≃ H')
    (μR : Measure R) (ρ : ℝ) :
    IsUniversallyReplicable (fun S r ↦ e (A S r)) μR ρ ↔ IsUniversallyReplicable A μR ρ :=
  isUniversallyReplicable_comp_seed_iff_of_injective A (fun _ ↦ e.injective) μR ρ

/-- Paired composition union bound for `IsSampleReplicable` (without measurability assumptions on
$A_1$ or $A_2$). -/
theorem IsSampleReplicable.prodMk {A₁ : (Fin n → X) → R → H₁}
    {A₂ : (Fin n → X) → R → H₂} {μD : Measure X} {μR : Measure R} {ρ₁ ρ₂ : ℝ}
    (h₁ : IsSampleReplicable A₁ μD μR ρ₁) (h₂ : IsSampleReplicable A₂ μD μR ρ₂) :
    IsSampleReplicable (fun S r ↦ (A₁ S r, A₂ S r)) μD μR (ρ₁ + ρ₂) := by
  refine ⟨h₁.1, h₁.2.1, ?_⟩
  rw [sampleDisagreementSet_prodMk]
  exact (measureReal_union_le _ _).trans (add_le_add h₁.2.2 h₂.2.2)

/-- Paired composition union bound for `IsUniversallyReplicable` (without measurability
assumptions on $A_1$ or $A_2$). -/
theorem IsUniversallyReplicable.prodMk {A₁ : (Fin n → X) → R → H₁}
    {A₂ : (Fin n → X) → R → H₂} {μR : Measure R} {ρ₁ ρ₂ : ℝ}
    (h₁ : IsUniversallyReplicable A₁ μR ρ₁)
    (h₂ : IsUniversallyReplicable A₂ μR ρ₂) :
    IsUniversallyReplicable (fun S r ↦ (A₁ S r, A₂ S r)) μR (ρ₁ + ρ₂) :=
  fun μD hμD ↦ (h₁ μD hμD).prodMk (h₂ μD hμD)

end MeasureReplicabilityClosure

end InformationTheory
