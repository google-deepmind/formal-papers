module

public import PaperLib.Probability.Independence.NegativeAssociation

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import PaperLib.Probability.Independence.MultinomialNegativeAssociation
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Product Expectation Bounds, Multinomial Negative Association, and Uniform Subset Intersections

This module establishes three foundational tools connecting negative association, multinomial laws,
and uniform fixed-cardinality subset intersections:

- **Product expectation inequalities under negative association**: for any negatively associated
  family `X` on a probability space `(Ω, P)` and nonnegative coordinatewise monotone measurable
  functions `f i`, `∫ ω, ∏ i ∈ s, f i (X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P`, provided
  either every subproduct lies in `L^2(P)`, each `f i` is bounded above (with `AEMeasurable`
  coordinates), or `Ω` is finite with measurable singletons.
- **One-trial negative association and multinomial product expectation**: a direct proof of the
  one-trial multinomial negative association property (`isNegAssociated_multinomialMeasure_one`,
  Joag-Dev and Proschan) combined with `isNegAssociated_multinomialMeasure` from
  `PaperLib.Probability.Independence.MultinomialNegativeAssociation` to yield the multinomial
  product expectation inequality without extra integrability hypotheses.
- **Uniform fixed-size subset intersections**: `ProbabilityTheory.uniformPowersetCardMeasure z s`
  models a uniformly random `s`-element subset of `Fin z`, the intersection cardinality with a
  fixed `s`-element subset `S` has law `TauCeti.Probability.hypergeometricMeasure z s s`, and its
  `t`-power moment-generating expectation is bounded by `Real.exp ((s : ℝ) ^ 2 / z * (t - 1))` for
  `t > 0` (and in particular `t ≥ 1`).
- **Non-vacuity and sharpness witnesses**: a two-cell fair multinomial witness with strictly
  negative off-diagonal covariance `-1 / 2 < 0`, and a counterexample showing that coordinatewise
  monotonicity of `f i` cannot be omitted in the multinomial product expectation bound.

## Main declarations

* `ProbabilityTheory.IsNegAssociated.integral_prod_le_prod_integral`,
  `ProbabilityTheory.IsNegAssociated.integral_prod_le_prod_integral_of_bdd`,
  `ProbabilityTheory.IsNegAssociated.integral_prod_le_prod_integral_of_finite`.
* `ProbabilityTheory.isNegAssociated_multinomialMeasure_one`,
  `ProbabilityTheory.integral_prod_le_prod_integral_multinomialMeasure`.
* `ProbabilityTheory.uniformPowersetCardMeasure`,
  `ProbabilityTheory.uniformPowersetCardMeasure_def`,
  `ProbabilityTheory.uniformPowersetCardMeasure_eq_zero_of_lt`,
  `ProbabilityTheory.uniformPowersetCardMeasure_singleton`,
  `ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure`,
  `ProbabilityTheory.integrable_uniformPowersetCardMeasure`,
  `ProbabilityTheory.integral_uniformPowersetCardMeasure`,
  `ProbabilityTheory.hasLaw_card_inter_uniformPowersetCardMeasure_of_card`,
  `ProbabilityTheory.hasLaw_card_inter_uniformPowersetCardMeasure`,
  `ProbabilityTheory.integral_rpow_card_inter_le_exp_of_pos`,
  `ProbabilityTheory.integral_rpow_card_inter_le_exp`.
* `ProbabilityTheory.exists_multinomialMeasure_neg_cov`,
  `ProbabilityTheory.exists_not_integral_prod_le_multinomialMeasure`.

## References

* Rong Jiang, Cong Ma, *The Adaptivity Barrier in Batched Nonparametric Bandits: Sharp
  Characterization of the Price of Unknown Margin*, arXiv:2511.03708 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Product expectation inequalities under negative association -/

section ProductExpectation

variable {Ω ι : Type*} {α : ι → Type*} [MeasurableSpace Ω] [∀ i, Preorder (α i)]
  [∀ i, MeasurableSpace (α i)]

/-- **Product expectation bound under negative association (`L^2` subproduct form)**: on a
probability space `(Ω, P)`, if `X` is negatively associated and `f i : α i → ℝ` (`i ∈ s`) are
nonnegative, monotone, and measurable with every subproduct `∏ i ∈ t, f i (X i ·)` (`t ⊆ s`)
lying in `L^2(P)`, then `∫ ω, ∏ i ∈ s, f i (X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P`. -/
theorem IsNegAssociated.integral_prod_le_prod_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P) (s : Finset ι) {f : ∀ i, α i → ℝ}
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hf_mono : ∀ i ∈ s, Monotone (f i))
    (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_mem : ∀ t ⊆ s, MemLp (fun ω ↦ ∏ i ∈ t, f i (X i ω)) 2 P) :
    ∫ ω, (∏ i ∈ s, f i (X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
    have ht_sub : t ⊆ insert a t := Finset.subset_insert a t
    have ht_nn : ∀ i ∈ t, ∀ x, 0 ≤ f i x := fun i hi ↦ hf_nn i (ht_sub hi)
    have ht_mono : ∀ i ∈ t, Monotone (f i) := fun i hi ↦ hf_mono i (ht_sub hi)
    have ht_meas : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf_meas i (ht_sub hi)
    have ht_mem : ∀ u ⊆ t, MemLp (fun ω ↦ ∏ i ∈ u, f i (X i ω)) 2 P :=
      fun u hu ↦ hf_mem u (hu.trans ht_sub)
    let pt : ({a} : Finset ι) := ⟨a, Finset.mem_singleton_self a⟩
    let F : ((i : ({a} : Finset ι)) → α i.val) → ℝ := fun x ↦ f a (x pt)
    let G : ((j : t) → α j.val) → ℝ := fun y ↦ ∏ j : t, f j.val (y j)
    have hFa : (fun ω ↦ F (fun i ↦ X i.val ω)) = fun ω ↦ f a (X a ω) := rfl
    have hGt : (fun ω ↦ G (fun j ↦ X j.val ω)) = fun ω ↦ ∏ i ∈ t, f i (X i ω) := by
      ext ω; exact Finset.prod_attach t fun i ↦ f i (X i ω)
    have hF2 : MemLp (fun ω ↦ F (fun i ↦ X i.val ω)) 2 P := by
      simpa [hFa] using hf_mem {a} (Finset.singleton_subset_iff.mpr ha_mem)
    have hG2 : MemLp (fun ω ↦ G (fun j ↦ X j.val ω)) 2 P := by
      simpa [hGt] using hf_mem t ht_sub
    have hF_mono : Monotone F := fun _ _ hxy ↦ hf_mono a ha_mem (hxy pt)
    have hG_mono : Monotone G := fun x _ hxy ↦
      Finset.prod_le_prod₀ (fun j _ ↦ ht_nn j.val j.property (x j))
        (fun j _ ↦ ht_mono j.val j.property (hxy j))
    have hF_meas : Measurable F := (hf_meas a ha_mem).comp (measurable_pi_apply pt)
    have hG_meas : Measurable G :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (ht_meas j.val j.property).comp (measurable_pi_apply j)
    have hcov := hX.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton_left.mpr hat)
      hF_mono hG_mono hF_meas hG_meas hF2 hG2
    rw [covariance_eq_sub hF2 hG2, hFa, hGt] at hcov
    have hmul : (fun ω ↦ f a (X a ω) * ∏ i ∈ t, f i (X i ω)) =
        fun ω ↦ ∏ i ∈ insert a t, f i (X i ω) := by
      ext ω; rw [Finset.prod_insert hat]
    simp only [Pi.mul_apply, hmul] at hcov
    have hfa_nn : 0 ≤ ∫ ω, f a (X a ω) ∂P := integral_nonneg fun ω ↦ hf_nn a ha_mem (X a ω)
    rw [Finset.prod_insert hat]
    exact (sub_nonpos.mp hcov).trans
      (mul_le_mul_of_nonneg_left (ih ht_nn ht_mono ht_meas ht_mem) hfa_nn)

/-- **Product expectation bound under negative association (bounded form)**: on a probability space
`(Ω, P)`, if `X` is negatively associated with `AEMeasurable` coordinates on `s` and
`f i : α i → ℝ` (`i ∈ s`) are nonnegative, monotone, measurable, and bounded above, then
`∫ ω, ∏ i ∈ s, f i (X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P`. -/
theorem IsNegAssociated.integral_prod_le_prod_integral_of_bdd {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P) (s : Finset ι)
    (hX_meas : ∀ i ∈ s, AEMeasurable (X i) P) {f : ∀ i, α i → ℝ}
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hf_mono : ∀ i ∈ s, Monotone (f i))
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_bdd : ∀ i ∈ s, ∃ C, ∀ x, f i x ≤ C) :
    ∫ ω, (∏ i ∈ s, f i (X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P := by
  classical
  refine hX.integral_prod_le_prod_integral s hf_nn hf_mono hf_meas fun t ht ↦ ?_
  let C : ι → ℝ := fun i ↦ if hi : i ∈ s then max (Classical.choose (hf_bdd i hi)) 0 else 0
  have hC_nn (i : ι) : 0 ≤ C i := by
    dsimp [C]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have hfi_le {i : ι} (hi : i ∈ s) (x : α i) : f i x ≤ C i := by
    dsimp [C]; simp only [hi, ↓reduceDIte]
    exact (Classical.choose_spec (hf_bdd i hi) x).trans (le_max_left _ _)
  have hae : AEStronglyMeasurable (fun ω ↦ ∏ i ∈ t, f i (X i ω)) P := by
    suffices h : AEMeasurable (fun ω ↦ ∏ i ∈ t, f i (X i ω)) P from h.aestronglyMeasurable
    clear hC_nn hfi_le
    induction t using Finset.induction_on with
    | empty => simp [aemeasurable_const]
    | @insert a u hau ih =>
      simp_rw [Finset.prod_insert hau]
      have ha_s : a ∈ s := ht (Finset.mem_insert_self a u)
      exact ((hf_meas a ha_s).comp_aemeasurable (hX_meas a ha_s)).mul
        (ih fun j hj ↦ ht (Finset.mem_insert_of_mem hj))
  refine MemLp.of_bound hae (∏ i ∈ t, C i) (Eventually.of_forall fun ω ↦ ?_)
  have hprod_nn : 0 ≤ ∏ i ∈ t, f i (X i ω) :=
    Finset.prod_nonneg fun i hi ↦ hf_nn i (ht hi) (X i ω)
  rw [Real.norm_of_nonneg hprod_nn]
  exact Finset.prod_le_prod₀ (fun i hi ↦ hf_nn i (ht hi) (X i ω))
    fun i hi ↦ hfi_le (ht hi) (X i ω)

/-- **Product expectation bound under negative association on finite probability spaces**: if `Ω` is
finite with measurable singletons, `X` is negatively associated under `P`, and `f i : α i → ℝ`
(`i ∈ s`) are nonnegative, monotone, and measurable, then
`∫ ω, ∏ i ∈ s, f i (X i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P`. -/
theorem IsNegAssociated.integral_prod_le_prod_integral_of_finite [Finite Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i}
    (hX : IsNegAssociated X P) (s : Finset ι) {f : ∀ i, α i → ℝ}
    (hf_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hf_mono : ∀ i ∈ s, Monotone (f i))
    (hf_meas : ∀ i ∈ s, Measurable (f i)) :
    ∫ ω, (∏ i ∈ s, f i (X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P :=
  hX.integral_prod_le_prod_integral s hf_nn hf_mono hf_meas fun _ _ ↦
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr
      Integrable.of_finite

end ProductExpectation

/-! ### Negative association of the multinomial distribution -/

section MultinomialNegativeAssociation

open TauCeti.Probability

/-- **Negative association of the one-trial multinomial distribution** (Joag-Dev and Proschan):
for any finite category type `ι` and `p : Convexity.StdSimplex ℝ≥0 ι`, the coordinate counts
`k ↦ k i` are negatively associated under `TauCeti.Probability.multinomialMeasure 1 p`. -/
theorem isNegAssociated_multinomialMeasure_one {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ k i) (multinomialMeasure 1 p) := by
  classical
  let μ := multinomialMeasure 1 p
  have : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure 1 p
  rw [isNegAssociated_iff]
  intro A B hAB f g hf hg _ _ hf2 hg2
  let F : (ι → ℕ) → ℝ := fun k ↦ f fun i ↦ k i.val
  let G : (ι → ℕ) → ℝ := fun k ↦ g fun j ↦ k j.val
  have hae_sum : ∀ᵐ k ∂μ, ∑ i, k i = 1 := by
    rw [ae_iff]
    have hm : MeasurableSet ({k : ι → ℕ | ∑ i, k i = 1} : Set (ι → ℕ)) :=
      MeasurableSet.of_discrete
    have hcompl := measure_compl hm (measure_ne_top μ _)
    rw [multinomialMeasure_sum_eq 1 p, measure_univ, tsub_self] at hcompl
    simpa [Set.compl_def] using hcompl
  have hae_zero : ∀ᵐ k ∂μ, (F k - F 0) * (G k - G 0) = 0 := by
    filter_upwards [hae_sum] with k hk
    by_cases hA : ∀ i ∈ A, k i = 0
    · have hkA : (fun i : A ↦ k i.val) = 0 := funext fun i ↦ hA i.val i.property
      have hFk : F k = F 0 := by dsimp [F]; rw [hkA]; rfl
      rw [hFk, sub_self, zero_mul]
    · push Not at hA
      rcases hA with ⟨i, hiA, hi0⟩
      have hB : ∀ j ∈ B, k j = 0 := by
        intro j hjB
        by_contra hj0
        have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hAB hiA (h ▸ hjB)
        have hle : k i + k j ≤ ∑ u, k u := by
          rw [← Finset.sum_pair hij]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hge : 2 ≤ k i + k j := by omega
        omega
      have hkB : (fun j : B ↦ k j.val) = 0 := funext fun j ↦ hB j.val j.property
      have hGk : G k = G 0 := by dsimp [G]; rw [hkB]; rfl
      rw [hGk, sub_self, mul_zero]
  have hint0 : ∫ k, (F k - F 0) * (G k - G 0) ∂μ = 0 := by
    rw [integral_congr_ae hae_zero, integral_zero]
  have hid := integral_mul_sub_eq_covariance_add hf2 hg2 (0 : ι → ℕ)
  rw [hint0] at hid
  have hF_le : F 0 ≤ ∫ k, F k ∂μ := by
    have hpt : ∀ k : ι → ℕ, F 0 ≤ F k := fun k ↦ hf fun i ↦ Nat.zero_le (k i.val)
    simpa using integral_mono (integrable_const (F 0)) (hf2.integrable one_le_two) hpt
  have hG_le : G 0 ≤ ∫ k, G k ∂μ := by
    have hpt : ∀ k : ι → ℕ, G 0 ≤ G k := fun k ↦ hg fun j ↦ Nat.zero_le (k j.val)
    simpa using integral_mono (integrable_const (G 0)) (hg2.integrable one_le_two) hpt
  have hprod : 0 ≤ (∫ k, F k ∂μ - F 0) * (∫ k, G k ∂μ - G 0) :=
    mul_nonneg (sub_nonneg.mpr hF_le) (sub_nonneg.mpr hG_le)
  change cov[F, G; μ] ≤ 0
  linarith

end MultinomialNegativeAssociation

section MultinomialProductExpectation

open MeasureTheory TauCeti.Probability

/-- **Multinomial product expectation inequality**: for any finite category type `ι`, sample size
`n : ℕ`, `p : Convexity.StdSimplex ℝ≥0 ι`, subset `s : Finset ι`, and nonnegative monotone functions
`f : ι → ℕ → ℝ` on `s`,
`∫ k, ∏ i ∈ s, f i (k i) ∂(multinomialMeasure n p) ≤`
`  ∏ i ∈ s, ∫ k, f i (k i) ∂(multinomialMeasure n p)`. -/
theorem integral_prod_le_prod_integral_multinomialMeasure {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf_nn : ∀ i ∈ s, ∀ m, 0 ≤ f i m) (hf_mono : ∀ i ∈ s, Monotone (f i)) :
    ∫ k, (∏ i ∈ s, f i (k i)) ∂(multinomialMeasure n p) ≤
      ∏ i ∈ s, ∫ k, f i (k i) ∂(multinomialMeasure n p) := by
  have : IsProbabilityMeasure (multinomialMeasure n p) :=
    isProbabilityMeasure_multinomialMeasure n p
  refine (isNegAssociated_multinomialMeasure n p).integral_prod_le_prod_integral s
    hf_nn hf_mono (fun _ _ ↦ Measurable.of_discrete) fun t _ ↦ ?_
  have hm : Measurable (fun k : ι → ℕ ↦ ∏ i ∈ t, f i (k i)) :=
    Finset.measurable_prod t fun i _ ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (integrable_multinomialMeasure _ n p)

end MultinomialProductExpectation

/-! ### Uniform fixed-cardinality subset measures and hypergeometric MGF bounds -/

section UniformPowersetCard

open MeasureTheory TauCeti.Probability

/-- The uniform probability measure over all `s`-element subsets of `Fin z` when `s ≤ z` (and
the zero measure when `z < s`). -/
noncomputable def uniformPowersetCardMeasure (z s : ℕ) : Measure (Finset (Fin z)) :=
  uniformOn ((Finset.univ : Finset (Fin z)).powersetCard s : Set (Finset (Fin z)))

/-- Definitional formula for `ProbabilityTheory.uniformPowersetCardMeasure`. -/
theorem uniformPowersetCardMeasure_def (z s : ℕ) :
    uniformPowersetCardMeasure z s =
      uniformOn ((Finset.univ : Finset (Fin z)).powersetCard s : Set (Finset (Fin z))) :=
  (rfl)

/-- Outside the valid range `s ≤ z`, `uniformPowersetCardMeasure z s` is the zero measure. -/
@[simp]
theorem uniformPowersetCardMeasure_eq_zero_of_lt {z s : ℕ} (hs : z < s) :
    uniformPowersetCardMeasure z s = 0 := by
  rw [uniformPowersetCardMeasure_def,
    Finset.powersetCard_eq_empty.mpr (by simpa [Finset.card_univ] using hs)]
  simp

/-- The singleton mass of `uniformPowersetCardMeasure z s` is `(z.choose s)⁻¹` on `s`-element
subsets of `Fin z` and `0` otherwise. -/
@[simp]
theorem uniformPowersetCardMeasure_singleton (z s : ℕ) (S' : Finset (Fin z)) :
    uniformPowersetCardMeasure z s {S'} =
      if S'.card = s then (z.choose s : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformPowersetCardMeasure_def, Finset.uniformOn_coe_finset_apply_singleton]
  simp [Finset.mem_powersetCard, Finset.card_powersetCard]

/-- When `s ≤ z`, `uniformPowersetCardMeasure z s` is a probability measure. -/
theorem isProbabilityMeasure_uniformPowersetCardMeasure {z s : ℕ} (hs : s ≤ z) :
    IsProbabilityMeasure (uniformPowersetCardMeasure z s) := by
  rw [uniformPowersetCardMeasure_def]
  have hne : ((Finset.univ : Finset (Fin z)).powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hs
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne

/-- Every function on `Finset (Fin z)` is integrable against `uniformPowersetCardMeasure z s`. -/
theorem integrable_uniformPowersetCardMeasure {E : Type*} [SeminormedAddGroup E]
    (z s : ℕ) (f : Finset (Fin z) → E) :
    Integrable f (uniformPowersetCardMeasure z s) :=
  Set.integrable_uniformOn _ f

/-- Integration against `uniformPowersetCardMeasure z s` is the normalized sum over all
`s`-element subsets of `Fin z`. -/
theorem integral_uniformPowersetCardMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (z s : ℕ) (f : Finset (Fin z) → E) :
    ∫ S', f S' ∂uniformPowersetCardMeasure z s =
      (z.choose s : ℝ)⁻¹ •
        ∑ S' ∈ (Finset.univ : Finset (Fin z)).powersetCard s, f S' := by
  rw [uniformPowersetCardMeasure_def, Finset.integral_uniformOn_finset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For any fixed `S : Finset (Fin z)` with `S.card = s` and any sample size `k : ℕ`, the
intersection cardinality `S' ↦ (S ∩ S').card` under `uniformPowersetCardMeasure z k` has law
`hypergeometricMeasure z s k`. -/
theorem hasLaw_card_inter_uniformPowersetCardMeasure_of_card {z s k : ℕ}
    {S : Finset (Fin z)} (hS : S.card = s) :
    HasLaw (fun S' ↦ (S ∩ S').card) (hypergeometricMeasure z s k)
      (uniformPowersetCardMeasure z k) := by
  refine ⟨Set.aemeasurable_uniformOn _ _, ?_⟩
  have hmap := Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin z)) S k
  simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter, hS] at hmap
  rw [uniformPowersetCardMeasure_def, ← hmap]
  congr 1
  ext S'
  rw [Finset.inter_comm]

/-- For any fixed `S : Finset (Fin z)` with `S.card = s`, the intersection cardinality
`S' ↦ (S ∩ S').card` under `uniformPowersetCardMeasure z s` has law
`hypergeometricMeasure z s s`. -/
theorem hasLaw_card_inter_uniformPowersetCardMeasure {z s : ℕ}
    {S : Finset (Fin z)} (hS : S.card = s) :
    HasLaw (fun S' ↦ (S ∩ S').card) (hypergeometricMeasure z s s)
      (uniformPowersetCardMeasure z s) :=
  hasLaw_card_inter_uniformPowersetCardMeasure_of_card hS

/-- **Hypergeometric exponential moment bound for uniform subset intersections** (all `t > 0`):
for any `S : Finset (Fin z)` with `S.card = s` and any `t : ℝ` with `0 < t`,
`∫ S', t ^ ((S ∩ S').card : ℝ) ∂(uniformPowersetCardMeasure z s) ≤
  Real.exp ((s : ℝ) ^ 2 / z * (t - 1))`. -/
theorem integral_rpow_card_inter_le_exp_of_pos {z s : ℕ} {S : Finset (Fin z)} (hS : S.card = s)
    {t : ℝ} (ht : 0 < t) :
    ∫ S', t ^ ((S ∩ S').card : ℝ) ∂(uniformPowersetCardMeasure z s) ≤
      Real.exp ((s : ℝ) ^ 2 / z * (t - 1)) := by
  have hs : s ≤ z := by simpa [hS] using S.card_le_univ
  have hmgf :=
    (hasLaw_card_inter_uniformPowersetCardMeasure hS).mgf_natCast_le_exp_of_hypergeometricMeasure
      hs hs (Real.log t)
  rw [mgf, Real.exp_log ht] at hmgf
  refine le_trans (le_of_eq ?_) (hmgf.trans_eq ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun S' ↦ ?_)
    exact Real.rpow_def_of_pos ht ((S ∩ S').card : ℝ)
  · rw [sq]

/-- **Hypergeometric exponential moment bound for uniform subset intersections** (`1 ≤ t`):
for any `S : Finset (Fin z)` with `S.card = s` and any `t : ℝ` with `1 ≤ t`,
`∫ S', t ^ ((S ∩ S').card : ℝ) ∂(uniformPowersetCardMeasure z s) ≤
  Real.exp ((s : ℝ) ^ 2 / z * (t - 1))`. -/
theorem integral_rpow_card_inter_le_exp {z s : ℕ} {S : Finset (Fin z)} (hS : S.card = s)
    {t : ℝ} (ht : 1 ≤ t) :
    ∫ S', t ^ ((S ∩ S').card : ℝ) ∂(uniformPowersetCardMeasure z s) ≤
      Real.exp ((s : ℝ) ^ 2 / z * (t - 1)) :=
  integral_rpow_card_inter_le_exp_of_pos hS (zero_lt_one.trans_le ht)

end UniformPowersetCard

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open MeasureTheory TauCeti.Probability

private noncomputable def fairTwoSimplex : Convexity.StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp

private lemma fairTwoSimplex_weights (i : Fin 2) : fairTwoSimplex.weights i = 1 / 2 := by
  simp [fairTwoSimplex]

/-- **Non-vacuity witness for multinomial negative association**: on `Fin 2` with fair cell
weights `(1 / 2, 1 / 2)` and `n = 2` trials, the count coordinates are negatively associated under
`TauCeti.Probability.multinomialMeasure 2 p` and have strictly negative covariance `-1 / 2 < 0`. -/
theorem exists_multinomialMeasure_neg_cov :
    ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 2),
      p.weights 0 = 1 / 2 ∧ p.weights 1 = 1 / 2 ∧
      cov[fun k : Fin 2 → ℕ ↦ (k 0 : ℝ), fun k ↦ (k 1 : ℝ); multinomialMeasure 2 p] < 0 ∧
      IsNegAssociated (fun i (k : Fin 2 → ℕ) ↦ k i) (multinomialMeasure 2 p) := by
  refine ⟨fairTwoSimplex, fairTwoSimplex_weights 0, fairTwoSimplex_weights 1, ?_,
    isNegAssociated_multinomialMeasure 2 fairTwoSimplex⟩
  rw [covariance_cast_apply_multinomialMeasure, fairTwoSimplex_weights 0,
    fairTwoSimplex_weights 1]
  norm_num

/-- **Sharpness witness for coordinatewise monotonicity**: on `Fin 2` with fair weights
`(1 / 2, 1 / 2)` and `n = 2` trials, taking the non-monotone nonnegative function
`f 0 k = if k = 0 then 1 else 0` and the monotone nonnegative function `f 1 k = (k : ℝ)` yields
`(∫ f₀) * (∫ f₁) = 1 / 4 < 1 / 2 = ∫ (f₀ * f₁)`, reversing the product expectation inequality. -/
theorem exists_not_integral_prod_le_multinomialMeasure :
    ∃ (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 (Fin 2)) (f : Fin 2 → ℕ → ℝ),
      (∀ i m, 0 ≤ f i m) ∧ Monotone (f 1) ∧ ¬ Monotone (f 0) ∧
      ∏ i : Fin 2, (∫ k, f i (k i) ∂multinomialMeasure n p) <
        ∫ k, (∏ i : Fin 2, f i (k i)) ∂multinomialMeasure n p := by
  let f : Fin 2 → ℕ → ℝ := ![fun k ↦ if k = 0 then 1 else 0, fun k ↦ (k : ℝ)]
  have hf_nn : ∀ i m, 0 ≤ f i m := fun i m ↦ by
    fin_cases i
    · dsimp [f]; split_ifs <;> norm_num
    · exact Nat.cast_nonneg m
  have hf1_mono : Monotone (f 1) := fun _ _ h ↦ Nat.cast_le.mpr h
  have hf0_not_mono : ¬ Monotone (f 0) := fun h ↦ by
    have h01 := h (Nat.zero_le 1)
    norm_num [f] at h01
  let μ := multinomialMeasure 2 fairTwoSimplex
  have : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure 2 fairTwoSimplex
  have hf0_int : ∫ k, f 0 (k 0) ∂μ = 1 / 4 := by
    have hlaw : (multinomialMeasure 2 fairTwoSimplex).map (fun k : Fin 2 → ℕ ↦ k 0) =
        Bin(2, fairTwoSimplex.multinomialCellProbability 0) :=
      map_eval_multinomialMeasure 2 fairTwoSimplex 0
    have hind : (fun k : Fin 2 → ℕ ↦ f 0 (k 0)) =
        ({k : Fin 2 → ℕ | k 0 = 0} : Set (Fin 2 → ℕ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext k; by_cases hk : k 0 = 0 <;> simp [f, hk]
    rw [hind, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
      measureReal_def]
    have hpre : ({k : Fin 2 → ℕ | k 0 = 0} : Set (Fin 2 → ℕ)) =
        (fun k : Fin 2 → ℕ ↦ k 0) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), hlaw,
      binomial_singleton]
    simp [fairTwoSimplex_weights]
    norm_num
  have hf1_int : ∫ k, f 1 (k 1) ∂μ = 1 := by
    dsimp [f]
    rw [integral_cast_apply_multinomialMeasure, fairTwoSimplex_weights 1]
    norm_num
  have hae_sum : ∀ᵐ k ∂μ, k 0 + k 1 = 2 := by
    rw [ae_iff]
    have hm : MeasurableSet ({k : Fin 2 → ℕ | ∑ i, k i = 2} : Set (Fin 2 → ℕ)) :=
      MeasurableSet.of_discrete
    have hcompl := measure_compl hm (measure_ne_top μ _)
    rw [multinomialMeasure_sum_eq 2 fairTwoSimplex, measure_univ, tsub_self] at hcompl
    simpa [Set.compl_def, Fin.sum_univ_two] using hcompl
  have hprod_ae : (fun k : Fin 2 → ℕ ↦ ∏ i : Fin 2, f i (k i)) =ᵐ[μ]
      fun k ↦ 2 * f 0 (k 0) := by
    filter_upwards [hae_sum] with k hk
    rw [Fin.prod_univ_two]
    dsimp [f]
    by_cases hk0 : k 0 = 0
    · have hk1 : k 1 = 2 := by omega
      simp [hk0, hk1]
    · simp [hk0]
  have hprod_int : ∫ k, (∏ i : Fin 2, f i (k i)) ∂μ = 1 / 2 := by
    rw [integral_congr_ae hprod_ae, integral_const_mul, hf0_int]
    norm_num
  refine ⟨2, fairTwoSimplex, f, hf_nn, hf1_mono, hf0_not_mono, ?_⟩
  rw [Fin.prod_univ_two, hf0_int, hf1_int, hprod_int]
  norm_num

end Witnesses

end ProbabilityTheory
