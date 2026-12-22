module

public import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
public import TauCeti.Probability.Distributions.Multinomial.Sampling

import PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Multinomial.Marginal

/-!
# Uniform-Simplex Multinomial Local Central Limit Theorem

Purely real-analytic quantitative local central limit theorem for sums of independent uniform
categorical simplex-vertex increments in `Fin ℓ → ℤ` (`1 ≤ ℓ`):

1. **Uniform simplex and simplex-vertex law (`TauCeti.Probability.uniformSimplex`,
   `ProbabilityTheory.simplexOutcome`, `ProbabilityTheory.uniformSimplexOutcomeLaw`)**: maps
   `Fin (ℓ + 1)` injectively to `{0, e₁, …, e_ℓ} ⊆ (Fin ℓ → ℤ)` and forms its uniform law.
2. **Multinomial bridge (`ProbabilityTheory.targetCountVec`,
   `ProbabilityTheory.measureReal_sum_eq_uniformSimplexOutcomeLaw`)**: identifies
   `P.real {ω | ∑ i, W i ω = w}` with `(multinomialMeasure n (uniformSimplex (Fin (ℓ + 1)))).real`
   at `{targetCountVec ℓ n w}` when `(∀ j, 0 ≤ w j) ∧ ∑ j, (w j).toNat ≤ n`, and `0` otherwise.
3. **Uniform-simplex multinomial local CLT (`ProbabilityTheory.uniformMultinomialGaussian`,
   `ProbabilityTheory.lcltErrorScale`,
   `ProbabilityTheory.abs_multinomialMeasure_uniform_sub_gaussian_le`,
   `ProbabilityTheory.exists_tendsto_zero_abs_sum_simplexOutcome_sub_gaussian_le`,
   `ProbabilityTheory.exists_two_sided_sum_simplexOutcome_bound`)**: proves the
   `O(n^(-1/4) * n^(-ℓ/2) * lcltErrorScale ℓ n w)` quantitative bound (`n ≥ n₀`), the arbitrary-
   probability-space `o(n^(-ℓ/2) * lcltErrorScale ℓ n w)` theorem (`n ≥ 1`), and a two-sided
   Gaussian sandwich, accompanied by a `[Nontrivial]` witness.

## Main declarations

- `TauCeti.Probability.uniformSimplex`, `TauCeti.Probability.uniformSimplex_def`,
  `TauCeti.Probability.uniformSimplex_weights_apply`: uniform simplex on a nonempty finite type.
- `ProbabilityTheory.simplexOutcome`, `ProbabilityTheory.simplexOutcome_def`,
  `ProbabilityTheory.simplexOutcome_zero`, `ProbabilityTheory.simplexOutcome_succ`,
  `ProbabilityTheory.simplexOutcome_injective`: simplex vertex embedding into `Fin ℓ → ℤ`.
- `ProbabilityTheory.uniformSimplexOutcomeLaw`, `ProbabilityTheory.uniformSimplexOutcomeLaw_def`,
  `ProbabilityTheory.isProbabilityMeasure_uniformSimplexOutcomeLaw`,
  `ProbabilityTheory.uniformSimplexOutcomeLaw_singleton`,
  `ProbabilityTheory.uniformSimplexOutcomeLaw_real_singleton`: uniform categorical vertex law.
- `ProbabilityTheory.targetCountVec`, `ProbabilityTheory.targetCountVec_def`,
  `ProbabilityTheory.targetCountVec_zero`, `ProbabilityTheory.targetCountVec_succ`,
  `ProbabilityTheory.sum_targetCountVec_eq_iff`,
  `ProbabilityTheory.measureReal_sum_eq_uniformSimplexOutcomeLaw`: independent-sum bridge.
- `ProbabilityTheory.uniformMultinomialGaussian`,
  `ProbabilityTheory.uniformMultinomialGaussian_def`,
  `ProbabilityTheory.uniformMultinomialGaussian_nonneg`,
  `ProbabilityTheory.uniformMultinomialGaussian_pos`, `ProbabilityTheory.lcltErrorScale`,
  `ProbabilityTheory.lcltErrorScale_def`, `ProbabilityTheory.lcltErrorScale_pos`,
  `ProbabilityTheory.lcltErrorScale_le_one`, `ProbabilityTheory.inv_lcltErrorScale`: Gaussian local
  density and spatial error scale.
- `ProbabilityTheory.abs_multinomialMeasure_uniform_sub_gaussian_le`,
  `ProbabilityTheory.exists_tendsto_zero_abs_sum_simplexOutcome_sub_gaussian_le`,
  `ProbabilityTheory.exists_two_sided_sum_simplexOutcome_bound`,
  `ProbabilityTheory.uniformMultinomial_lclt_witness`: main local CLT bounds and witness.

## References

* Jan Hązła, *On arithmetic progressions in symmetric sets in finite field model*,
  arXiv:1811.09947 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace TauCeti.Probability

/-! ### Uniform Standard Simplex -/

/-- Uniform probability vector on a nonempty finite type `ι` (`weights i = (Fintype.card ι)⁻¹`). -/
noncomputable def uniformSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    Convexity.StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card ι : ℝ≥0)⁻¹
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Defining weights formula for `uniformSimplex`. -/
theorem uniformSimplex_def (ι : Type*) [Fintype ι] [Nonempty ι] :
    (uniformSimplex ι).weights =
      Finsupp.equivFunOnFinite.symm fun _ ↦ (Fintype.card ι : ℝ≥0)⁻¹ := rfl

/-- Each coordinate weight of `uniformSimplex ι` equals `(Fintype.card ι : ℝ≥0)⁻¹`. -/
@[simp] theorem uniformSimplex_weights_apply (ι : Type*) [Fintype ι] [Nonempty ι] (i : ι) :
    (uniformSimplex ι).weights i = (Fintype.card ι : ℝ≥0)⁻¹ := by simp [uniformSimplex_def]

end TauCeti.Probability

namespace ProbabilityTheory

/-! ### Simplex-Vertex Outcome Law and Multinomial Sum Bridge -/

/-- Maps category `0` to `0 : Fin ℓ → ℤ` and `j.succ` to `Pi.single j (1 : ℤ)`. -/
def simplexOutcome (ℓ : ℕ) : Fin (ℓ + 1) → (Fin ℓ → ℤ) := Fin.cases 0 (fun j ↦ Pi.single j 1)

/-- Defining formula for `simplexOutcome`. -/
theorem simplexOutcome_def (ℓ : ℕ) :
    simplexOutcome ℓ = Fin.cases 0 (fun j : Fin ℓ ↦ Pi.single j (1 : ℤ)) := rfl

@[simp] theorem simplexOutcome_zero (ℓ : ℕ) : simplexOutcome ℓ 0 = 0 := by simp [simplexOutcome_def]

@[simp] theorem simplexOutcome_succ (ℓ : ℕ) (j : Fin ℓ) :
    simplexOutcome ℓ j.succ = Pi.single j 1 := by simp [simplexOutcome_def]

/-- `simplexOutcome ℓ` is injective on `Fin (ℓ + 1)`. -/
theorem simplexOutcome_injective (ℓ : ℕ) : Function.Injective (simplexOutcome ℓ) := by
  intro a b hab
  induction a using Fin.cases with
  | zero => induction b using Fin.cases with
    | zero => rfl
    | succ j => have h := congrFun hab j; simp at h
  | succ i => induction b using Fin.cases with
    | zero => have h := congrFun hab i; simp at h
    | succ j =>
      have h := congrFun hab i
      rw [simplexOutcome_succ, simplexOutcome_succ, Pi.single_eq_same] at h
      by_cases hij : i = j
      · exact congrArg Fin.succ hij
      · simp [hij] at h

/-- Uniform distribution on the `ℓ + 1` simplex vertices `{0, e₁, …, e_ℓ}` in `Fin ℓ → ℤ`. -/
noncomputable def uniformSimplexOutcomeLaw (ℓ : ℕ) : Measure (Fin ℓ → ℤ) :=
  (TauCeti.Probability.categoricalMeasure
    (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).map (simplexOutcome ℓ)

/-- Defining formula for `uniformSimplexOutcomeLaw`. -/
theorem uniformSimplexOutcomeLaw_def (ℓ : ℕ) :
    uniformSimplexOutcomeLaw ℓ =
      (TauCeti.Probability.categoricalMeasure
        (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).map (simplexOutcome ℓ) := rfl

/-- `uniformSimplexOutcomeLaw ℓ` is a probability measure. -/
instance isProbabilityMeasure_uniformSimplexOutcomeLaw (ℓ : ℕ) :
    IsProbabilityMeasure (uniformSimplexOutcomeLaw ℓ) := by
  rw [uniformSimplexOutcomeLaw_def]; infer_instance

/-- Singleton `ℝ≥0∞`-mass of `uniformSimplexOutcomeLaw ℓ` at `v : Fin ℓ → ℤ`. -/
@[simp] theorem uniformSimplexOutcomeLaw_singleton (ℓ : ℕ) (v : Fin ℓ → ℤ) :
    uniformSimplexOutcomeLaw ℓ {v} =
      if ∃ a : Fin (ℓ + 1), simplexOutcome ℓ a = v then (ℓ + 1 : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformSimplexOutcomeLaw_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton v)]
  split_ifs with hv
  · obtain ⟨a, rfl⟩ := hv
    have hpre : simplexOutcome ℓ ⁻¹' {simplexOutcome ℓ a} = {a} := by
      ext b; exact (simplexOutcome_injective ℓ).eq_iff
    rw [hpre, TauCeti.Probability.categoricalMeasure_singleton,
      TauCeti.Probability.uniformSimplex_weights_apply, Fintype.card_fin,
      ENNReal.coe_inv (by positivity)]; push_cast; rfl
  · have hpre : simplexOutcome ℓ ⁻¹' {v} = ∅ := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hb ↦ hv ⟨b, hb⟩
    rw [hpre, measure_empty]

/-- Singleton real mass of `uniformSimplexOutcomeLaw ℓ` at `v : Fin ℓ → ℤ`. -/
@[simp] theorem uniformSimplexOutcomeLaw_real_singleton (ℓ : ℕ) (v : Fin ℓ → ℤ) :
    (uniformSimplexOutcomeLaw ℓ).real {v} =
      if ∃ a : Fin (ℓ + 1), simplexOutcome ℓ a = v then ((ℓ : ℝ) + 1)⁻¹ else 0 := by
  rw [Measure.real, uniformSimplexOutcomeLaw_singleton]
  split_ifs
  · rw [ENNReal.toReal_inv]; norm_cast
  · simp

/-- Converts `w : Fin ℓ → ℤ` and sample size `n` to a count vector on `Fin (ℓ + 1)`. -/
def targetCountVec (ℓ n : ℕ) (w : Fin ℓ → ℤ) : Fin (ℓ + 1) → ℕ :=
  Fin.cases (n - ∑ j : Fin ℓ, (w j).toNat) (fun j ↦ (w j).toNat)

/-- Defining formula for `targetCountVec`. -/
theorem targetCountVec_def (ℓ n : ℕ) (w : Fin ℓ → ℤ) :
    targetCountVec ℓ n w =
      Fin.cases (n - ∑ j : Fin ℓ, (w j).toNat) (fun j ↦ (w j).toNat) := rfl

@[simp] theorem targetCountVec_zero (ℓ n : ℕ) (w : Fin ℓ → ℤ) :
    targetCountVec ℓ n w 0 = n - ∑ j : Fin ℓ, (w j).toNat := by simp [targetCountVec_def]

@[simp] theorem targetCountVec_succ (ℓ n : ℕ) (w : Fin ℓ → ℤ) (j : Fin ℓ) :
    targetCountVec ℓ n w j.succ = (w j).toNat := by simp [targetCountVec_def]

/-- The entries of `targetCountVec ℓ n w` sum to `n` iff `∑ j, (w j).toNat ≤ n`. -/
theorem sum_targetCountVec_eq_iff (ℓ n : ℕ) (w : Fin ℓ → ℤ) :
    ∑ a : Fin (ℓ + 1), targetCountVec ℓ n w a = n ↔ ∑ j : Fin ℓ, (w j).toNat ≤ n := by
  rw [Fin.sum_univ_succ]; simp only [targetCountVec_zero, targetCountVec_succ]; omega

private lemma simplexOutcome_apply_eq_ite (ℓ : ℕ) (a : Fin (ℓ + 1)) (j : Fin ℓ) :
    simplexOutcome ℓ a j = if a = j.succ then (1 : ℤ) else 0 := by
  induction a using Fin.cases with
  | zero => simp [Ne.symm (Fin.succ_ne_zero j)]
  | succ k => simp [Pi.single_apply, Fin.succ_inj, eq_comm]

/-- **Multinomial bridge for independent simplex-vertex sums**: on any probability space, for
mutually independent `W : Fin n → Ω → (Fin ℓ → ℤ)` with `HasLaw (W i) (uniformSimplexOutcomeLaw ℓ)`,
`P.real {ω | ∑ i, W i ω = w}` equals `(multinomialMeasure n (uniformSimplex (Fin (ℓ + 1)))).real`
at `{targetCountVec ℓ n w}` when `(∀ j, 0 ≤ w j) ∧ ∑ j, (w j).toNat ≤ n`, and `0` otherwise. -/
theorem measureReal_sum_eq_uniformSimplexOutcomeLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℓ n : ℕ} {W : Fin n → Ω → (Fin ℓ → ℤ)} (hW_ind : iIndepFun W P)
    (hW_law : ∀ i, HasLaw (W i) (uniformSimplexOutcomeLaw ℓ) P) (w : Fin ℓ → ℤ) :
    P.real {ω | ∑ i, W i ω = w} =
      if (∀ j, 0 ≤ w j) ∧ ∑ j : Fin ℓ, (w j).toNat ≤ n then
        (TauCeti.Probability.multinomialMeasure n
          (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real {targetCountVec ℓ n w}
      else 0 := by
  classical
  have hprob : IsProbabilityMeasure P := hW_ind.isProbabilityMeasure
  let p := TauCeti.Probability.uniformSimplex (Fin (ℓ + 1))
  let g := Function.invFun (simplexOutcome ℓ)
  have hg_left : Function.LeftInverse g (simplexOutcome ℓ) :=
    Function.leftInverse_invFun (simplexOutcome_injective ℓ)
  let X : Fin n → Ω → Fin (ℓ + 1) := fun i ω ↦ g (W i ω)
  have hX_ind : iIndepFun X P := hW_ind.comp (fun _ ↦ g) (fun _ ↦ Measurable.of_discrete)
  have hX_law : ∀ i, HasLaw (X i) (TauCeti.Probability.categoricalMeasure p) P := fun i ↦
    { aemeasurable := (Measurable.of_discrete (f := g)).comp_aemeasurable (hW_law i).aemeasurable
      map_eq := by
        have hmap : P.map (X i) = (P.map (W i)).map g :=
          (AEMeasurable.map_map_of_aemeasurable
            (Measurable.of_discrete : Measurable g).aemeasurable (hW_law i).aemeasurable).symm
        rw [hmap, (hW_law i).map_eq, uniformSimplexOutcomeLaw_def,
          Measure.map_map (Measurable.of_discrete : Measurable g) Measurable.of_discrete,
          hg_left.comp_eq_id, Measure.map_id] }
  let C : Ω → Fin (ℓ + 1) → ℕ := fun ω a ↦ (Finset.univ.filter fun i : Fin n ↦ X i ω = a).card
  have hC_law : HasLaw C (TauCeti.Probability.multinomialMeasure n p) P := by
    simpa [C, Fintype.card_fin] using
      hX_ind.hasLaw_card_filter_multinomialMeasure hX_law (Finset.univ : Finset (Fin n))
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, W i ω = simplexOutcome ℓ (X i ω) := by
    rw [ae_all_iff]; intro i
    have hzero : (uniformSimplexOutcomeLaw ℓ) (Set.range (simplexOutcome ℓ))ᶜ = 0 := by
      rw [uniformSimplexOutcomeLaw_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hpre : simplexOutcome ℓ ⁻¹' (Set.range (simplexOutcome ℓ))ᶜ = ∅ := by ext a; simp
      rw [hpre, measure_empty]
    filter_upwards [((hW_law i).ae_iff Measurable.of_discrete).mpr (ae_iff.mpr hzero)] with ω hω
    exact (Function.invFun_eq hω).symm
  have hsum_C : ∀ ω, ∑ a : Fin (ℓ + 1), C ω a = n := fun ω ↦ by
    dsimp only [C]
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr
      fun i _ hia hib ↦ hab (hia.symm.trans hib))]
    have huniv : Finset.univ.biUnion (fun a : Fin (ℓ + 1) ↦
        Finset.univ.filter fun i : Fin n ↦ X i ω = a) = Finset.univ := by ext i; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hsum_W : ∀ ω, (∀ i : Fin n, W i ω = simplexOutcome ℓ (X i ω)) →
      ∀ j : Fin ℓ, (∑ i : Fin n, W i ω) j = (C ω j.succ : ℤ) := fun ω hω j ↦ by
    rw [Finset.sum_apply]; simp_rw [hω, simplexOutcome_apply_eq_ite]; rw [Finset.sum_boole]
  split_ifs with hw
  · obtain ⟨hw_nn, hw_sum⟩ := hw
    have hae_set : ({ω | ∑ i, W i ω = w} : Set Ω) =ᵐ[P] {ω | C ω = targetCountVec ℓ n w} := by
      filter_upwards [hae_all] with ω hω
      refine ⟨fun heq ↦ ?_, fun hC ↦ ?_⟩
      · ext a; induction a using Fin.cases with
        | zero =>
          have h0 : C ω 0 = n - ∑ j : Fin ℓ, C ω j.succ := by
            have hs := hsum_C ω; rw [Fin.sum_univ_succ] at hs; omega
          have hsucc : ∀ j : Fin ℓ, C ω j.succ = (w j).toNat := fun j ↦ by
            have hj := hsum_W ω hω j; rw [heq] at hj
            have hwj : ((w j).toNat : ℤ) = w j := Int.toNat_of_nonneg (hw_nn j); omega
          simp [h0, hsucc]
        | succ j =>
          have hj := hsum_W ω hω j; rw [heq] at hj
          have hwj : ((w j).toNat : ℤ) = w j := Int.toNat_of_nonneg (hw_nn j)
          simp only [targetCountVec_succ]; omega
      · ext j; rw [hsum_W ω hω j, hC, targetCountVec_succ]; exact Int.toNat_of_nonneg (hw_nn j)
    rw [measureReal_congr hae_set,
      hC_law.measureReal_eq (p := fun k ↦ k = targetCountVec ℓ n w) MeasurableSet.of_discrete]; rfl
  · have hae_empty : ({ω | ∑ i, W i ω = w} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hae_all] with ω hω
      simp only [Set.mem_empty_iff_false]; refine ⟨fun heq ↦ ?_, False.elim⟩
      apply hw
      have hw_nn : ∀ j : Fin ℓ, 0 ≤ w j := fun j ↦ by
        have hj := hsum_W ω hω j; rw [heq] at hj; omega
      refine ⟨hw_nn, ?_⟩
      have hsucc : ∀ j : Fin ℓ, (w j).toNat = C ω j.succ := fun j ↦ by
        have hj := hsum_W ω hω j; rw [heq] at hj
        have hwj : ((w j).toNat : ℤ) = w j := Int.toNat_of_nonneg (hw_nn j); omega
      simp_rw [hsucc]; have hs := hsum_C ω; rw [Fin.sum_univ_succ] at hs; omega
    rw [measureReal_congr hae_empty, measureReal_empty]

/-! ### Gaussian Density, Error Scale, and Elementary Analytic Helpers -/

/-- Centered `ℓ`-dimensional Gaussian local limit density for the `(ℓ + 1)`-category uniform
multinomial distribution at sample size `n` and integer target `w : Fin ℓ → ℤ`. -/
noncomputable def uniformMultinomialGaussian (ℓ n : ℕ) (w : Fin ℓ → ℤ) : ℝ :=
  let d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
  (((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi * (n : ℝ)) ^ ((ℓ : ℝ) / 2)) *
    Real.exp (-(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) *
      (∑ j : Fin ℓ, d j ^ 2 + (∑ j : Fin ℓ, d j) ^ 2))

/-- Defining formula for `uniformMultinomialGaussian`. -/
theorem uniformMultinomialGaussian_def (ℓ n : ℕ) (w : Fin ℓ → ℤ) :
    uniformMultinomialGaussian ℓ n w =
      let d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
      (((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi * (n : ℝ)) ^ ((ℓ : ℝ) / 2)) *
        Real.exp (-(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) *
          (∑ j : Fin ℓ, d j ^ 2 + (∑ j : Fin ℓ, d j) ^ 2)) := rfl

/-- `uniformMultinomialGaussian ℓ n w` is always nonnegative. -/
theorem uniformMultinomialGaussian_nonneg (ℓ n : ℕ) (w : Fin ℓ → ℤ) :
    0 ≤ uniformMultinomialGaussian ℓ n w := by rw [uniformMultinomialGaussian_def]; positivity

/-- `uniformMultinomialGaussian ℓ n w` is strictly positive whenever `1 ≤ n`. -/
theorem uniformMultinomialGaussian_pos {ℓ n : ℕ} (hn : 1 ≤ n) (w : Fin ℓ → ℤ) :
    0 < uniformMultinomialGaussian ℓ n w := by
  rw [uniformMultinomialGaussian_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < 2 * Real.pi * (n : ℝ) := mul_pos (mul_pos two_pos Real.pi_pos) hn_pos
  positivity

/-- Non-uniform spatial error scale `min 1 (n / ∑ j, (w j - n / (ℓ + 1)) ^ 2)`, guarded to `1`
when the squared deviation vanishes. -/
noncomputable def lcltErrorScale (ℓ n : ℕ) (w : Fin ℓ → ℤ) : ℝ :=
  let normSq : ℝ := ∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / (ℓ + 1)) ^ 2
  if normSq = 0 then 1 else min 1 ((n : ℝ) / normSq)

/-- Defining formula for `lcltErrorScale`. -/
theorem lcltErrorScale_def (ℓ n : ℕ) (w : Fin ℓ → ℤ) :
    lcltErrorScale ℓ n w =
      let normSq : ℝ := ∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / (ℓ + 1)) ^ 2
      if normSq = 0 then 1 else min 1 ((n : ℝ) / normSq) := rfl

/-- `lcltErrorScale ℓ n w` is strictly positive whenever `1 ≤ n`. -/
theorem lcltErrorScale_pos {ℓ n : ℕ} (hn : 1 ≤ n) (w : Fin ℓ → ℤ) :
    0 < lcltErrorScale ℓ n w := by
  rw [lcltErrorScale_def]; dsimp only; split_ifs with h0
  · exact zero_lt_one
  · exact lt_min zero_lt_one (div_pos (Nat.cast_pos.mpr hn)
      (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)))

/-- `lcltErrorScale ℓ n w` is always at most `1`. -/
theorem lcltErrorScale_le_one (ℓ n : ℕ) (w : Fin ℓ → ℤ) : lcltErrorScale ℓ n w ≤ 1 := by
  rw [lcltErrorScale_def]; dsimp only; split_ifs; exacts [le_rfl, min_le_left _ _]

/-- Inverse identity for `lcltErrorScale` when `1 ≤ n`. -/
theorem inv_lcltErrorScale {ℓ n : ℕ} (hn : 1 ≤ n) (w : Fin ℓ → ℤ) :
    (lcltErrorScale ℓ n w)⁻¹ =
      max 1 ((∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / (ℓ + 1)) ^ 2) / (n : ℝ)) := by
  rw [lcltErrorScale_def]; dsimp only
  set normSq : ℝ := ∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / (ℓ + 1)) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  split_ifs with h0
  · rw [h0, zero_div, inv_one, max_eq_left zero_le_one]
  · have hns_pos : 0 < normSq :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
    rcases le_total 1 ((n : ℝ) / normSq) with h1 | h1
    · rw [min_eq_left h1, inv_one]
      exact (max_eq_left (by rwa [div_le_one hn_pos, ← one_le_div hns_pos])).symm
    · rw [min_eq_right h1, inv_div]
      exact (max_eq_right (by rwa [one_le_div hn_pos, ← div_le_one hns_pos])).symm

private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (d : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial d : ℝ) / x ^ d := by
  have hd_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hmul := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp x hx.le d)
    (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, div_mul_eq_mul_div, div_le_one hd_pos] at hmul
  rw [le_div_iff₀ (pow_pos hx d), mul_comm]; exact hmul

private lemma abs_log_one_add_le {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |Real.log (1 + y)| ≤ 2 * |y| := by
  have h1y_pos : 0 < 1 + y := by linarith
  rcases le_total 0 y with hy_nn | hy_np
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hy_nn]
    linarith [Real.log_le_sub_one_of_pos h1y_pos]
  · have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1y_pos)
    rw [Real.log_div one_ne_zero h1y_pos.ne', Real.log_one, zero_sub] at hinv
    have hdiv : 1 / (1 + y) - 1 ≤ -2 * y := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1y_pos]; nlinarith
    rw [abs_of_nonpos (Real.log_nonpos h1y_pos.le (by linarith)), abs_of_nonpos hy_np]; linarith

private lemma abs_exp_sub_one_le_three_mul {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 3 * |x| := by
  have hb := Real.abs_exp_sub_one_sub_id_le hx
  have hsq : x ^ 2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have htri := abs_add_le (Real.exp x - 1 - x) x
  rw [show Real.exp x - 1 - x + x = Real.exp x - 1 by ring] at htri; linarith [abs_nonneg x]

private lemma poly_exp_inner_bound {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / 2) * (1 + t ^ 2) * (a ^ 2 / 6 + a * t + a / 3 * t ^ 3) ≤ 48 * a ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, zero_add] at hsum
  norm_num at hsum
  have h1 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h3 : t ^ 3 ≤ 1 + t ^ 4 := by
    rcases le_total t 1 with h | h; · linarith [pow_le_one₀ ht h (n := 3), pow_nonneg ht 4]
    · linarith [pow_le_pow_right₀ h (by norm_num : 3 ≤ 4)]
  have h5 : t ^ 5 ≤ 1 + t ^ 6 := by
    rcases le_total t 1 with h | h; · linarith [pow_le_one₀ ht h (n := 5), pow_nonneg ht 6]
    · linarith [pow_le_pow_right₀ h (by norm_num : 5 ≤ 6)]
  have hpoly : (1 + t ^ 2) * (1 / 6 + t + t ^ 3 / 3) ≤ 48 * Real.exp (t ^ 2 / 2) := by
    have h48 : 48 * (1 + t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 + (t ^ 2 / 2) ^ 3 / 6) ≤
        48 * Real.exp (t ^ 2 / 2) := by gcongr
    linarith [pow_nonneg ht 2, pow_nonneg ht 4, pow_nonneg ht 6]
  have ha_sq : a ≤ a ^ 2 := by nlinarith
  have hlin : a ^ 2 / 6 + a * t + a / 3 * t ^ 3 ≤ a ^ 2 * (1 / 6 + t + t ^ 3 / 3) := by
    have : a * t ≤ a ^ 2 * t := mul_le_mul_of_nonneg_right ha_sq ht
    have : a / 3 * t ^ 3 ≤ a ^ 2 / 3 * t ^ 3 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_sq (by norm_num)) (by positivity)
    linarith
  have hnum := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 1 + t ^ 2 by positivity)
  rw [show (1 + t ^ 2) * (a ^ 2 * (1 / 6 + t + t ^ 3 / 3)) =
    a ^ 2 * ((1 + t ^ 2) * (1 / 6 + t + t ^ 3 / 3)) by ring] at hnum
  calc Real.exp (-t ^ 2 / 2) * (1 + t ^ 2) * (a ^ 2 / 6 + a * t + a / 3 * t ^ 3)
      = Real.exp (-t ^ 2 / 2) * ((1 + t ^ 2) * (a ^ 2 / 6 + a * t + a / 3 * t ^ 3)) := by ring
    _ ≤ Real.exp (-t ^ 2 / 2) * (a ^ 2 * (48 * Real.exp (t ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (hnum.trans (mul_le_mul_of_nonneg_left hpoly (sq_nonneg a)))
          (Real.exp_pos _).le
    _ = 48 * a ^ 2 * (Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2)) := by ring
    _ = 48 * a ^ 2 := by rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]

private lemma multinomial_prefactor_pos (ℓ : ℕ) :
    0 < ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2) := by
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos; positivity

private lemma uniformMultinomialGaussian_eq_prefactor_mul {ℓ n : ℕ} (hn : 1 ≤ n)
    (w : Fin ℓ → ℤ) :
    let d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
    let c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
    uniformMultinomialGaussian ℓ n w = c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) *
      Real.exp (-(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) *
        (∑ j : Fin ℓ, d j ^ 2 + (∑ j : Fin ℓ, d j) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [uniformMultinomialGaussian_def]; dsimp only
  rw [Real.mul_rpow hpi_pos.le hn_pos.le, neg_div, Real.rpow_neg hn_pos.le]; congr 1; ring

private lemma gaussian_le_prefactor_mul_rpow_mul_errorScale {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (w : Fin ℓ → ℤ) :
    uniformMultinomialGaussian ℓ n w ≤
      (((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)) *
        (n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w := by
  rw [← div_le_iff₀ (lcltErrorScale_pos hn w), div_eq_mul_inv, inv_lcltErrorScale hn w,
    uniformMultinomialGaussian_eq_prefactor_mul hn w]; dsimp only
  set d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
  set D_sq : ℝ := ∑ j : Fin ℓ, d j ^ 2
  set R_sq : ℝ := D_sq + (∑ j : Fin ℓ, d j) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) / 2 := by
    have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ; linarith
  have hDR_le : D_sq / (n : ℝ) ≤ (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq := by
    calc D_sq / (n : ℝ) ≤ R_sq / (n : ℝ) :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hn_pos.le
      _ ≤ (((ℓ : ℝ) + 1) / 2) * (R_sq / (n : ℝ)) := le_mul_of_one_le_left
          (div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
            hn_pos.le) hl1
      _ = (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq := by ring
  set x : ℝ := (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq
  have hexp_max : Real.exp (-x) * max 1 (D_sq / (n : ℝ)) ≤ 1 := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos (-x)).le, mul_one]
    refine max_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) ?_
    calc Real.exp (-x) * (D_sq / (n : ℝ)) ≤ Real.exp (-x) * x := by gcongr
      _ ≤ 1 := by
          have hmul := mul_le_mul_of_nonneg_left (show x ≤ Real.exp x by
            linarith [Real.add_one_le_exp x]) (Real.exp_pos (-x)).le
          rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  rw [mul_assoc, show -(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq = -x by ring]
  exact mul_le_of_le_one_right
    (mul_nonneg (multinomial_prefactor_pos ℓ).le (by positivity)) hexp_max

private lemma valid_counts_max_le {ℓ n m : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hnm : n ≤ m)
    {w : Fin ℓ → ℤ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j : Fin ℓ, (w j).toNat ≤ n) :
    max 1 ((∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) ^ 2) / (n : ℝ)) ≤
      (ℓ : ℝ) * (m : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) ^ 2 ≤ (n : ℝ) ^ 2 := fun j ↦ by
    have hwj0 : (0 : ℝ) ≤ (w j : ℝ) := by exact_mod_cast hw_nn j
    have hwjn : (w j : ℝ) ≤ (n : ℝ) := by
      rw [← Int.toNat_of_nonneg (hw_nn j)]
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans hw_sum
    have hq0 : (0 : ℝ) ≤ (n : ℝ) / ((ℓ : ℝ) + 1) := by positivity
    have hq1 : (n : ℝ) / ((ℓ : ℝ) + 1) ≤ (n : ℝ) := div_le_self hn_pos.le (by linarith)
    have habs : |(w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)| ≤ (n : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hD_le : ∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) ^ 2 ≤ (ℓ : ℝ) * (n : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
  have hl1 : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (hn.trans hnm)
  have hnm_r : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
  have hD_div : (∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) ^ 2) / (n : ℝ) ≤
      (ℓ : ℝ) * (m : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    calc ∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) ^ 2
        ≤ (ℓ : ℝ) * (n : ℝ) ^ 2 := hD_le
      _ = (ℓ : ℝ) * (n : ℝ) * (n : ℝ) := by ring
      _ ≤ (ℓ : ℝ) * (m : ℝ) * (n : ℝ) := by gcongr
  exact max_le (one_le_mul_of_one_le_of_one_le hl1 hm1) hD_div

private lemma valid_counts_diff {ℓ n : ℕ} (w : Fin ℓ → ℤ)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j : Fin ℓ, (w j).toNat ≤ n) (a : Fin (ℓ + 1)) :
    (targetCountVec ℓ n w a : ℝ) = (n : ℝ) / ((ℓ : ℝ) + 1) +
      Fin.cases (-∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)))
        (fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) a := by
  induction a using Fin.cases with
  | zero =>
    have hsum_toNat : (∑ j : Fin ℓ, ((w j).toNat : ℝ)) = ∑ j : Fin ℓ, (w j : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by exact_mod_cast Int.toNat_of_nonneg (hw_nn j)
    have h0 : (targetCountVec ℓ n w 0 : ℝ) = (n : ℝ) - ∑ j : Fin ℓ, (w j : ℝ) := by
      rw [targetCountVec_zero, Nat.cast_sub hw_sum, Nat.cast_sum, hsum_toNat]
    have hsum_d : ∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) =
        (∑ j : Fin ℓ, (w j : ℝ)) - (ℓ : ℝ) * ((n : ℝ) / ((ℓ : ℝ) + 1)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Fin.cases_zero, h0, hsum_d]; field_simp [show (ℓ : ℝ) + 1 ≠ 0 by positivity]; ring
  | succ j =>
    rw [targetCountVec_succ, Fin.cases_succ]
    have hwj : ((w j).toNat : ℝ) = (w j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hw_nn j)
    rw [hwj]; ring

private lemma twelfthRoot_identities {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : (4 * (ℓ + 1) ^ 2) ^ 12 ≤ n) :
    1 ≤ n ∧ 0 < (n : ℝ) ^ ((1 : ℝ) / 12) ∧ ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 12 = (n : ℝ) ∧
      (4 : ℝ) * ((ℓ : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 12) ∧ 16 ≤ (n : ℝ) ^ ((1 : ℝ) / 12) ∧
      ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 6 = Real.sqrt (n : ℝ) ∧
      (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 := by
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 12)
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by positivity)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hn_pos _
  have hs12 : s ^ 12 = (n : ℝ) := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hs_ge : (4 : ℝ) * ((ℓ : ℝ) + 1) ^ 2 ≤ s := by
    by_contra hlt; push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt hs_pos.le (by norm_num : 12 ≠ 0)
    have hn_r : (((4 * (ℓ + 1) ^ 2) ^ 12 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hn_r; linarith
  have hs_ge16 : (16 : ℝ) ≤ s := by have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ; nlinarith
  have hs6 : s ^ 6 = Real.sqrt (n : ℝ) := by
    rw [← hs12, show s ^ 12 = (s ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs3 : s ^ 3 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  exact ⟨hn1, hs_pos, hs12, hs_ge, hs_ge16, hs6, by rw [Real.rpow_neg hn_pos.le, ← hs3, one_div]⟩

private lemma log_factorial_stirling {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Nat.factorial m : ℝ) = Real.log (Stirling.stirlingSeq m / √Real.pi) +
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)) + (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact Stirling.stirlingSeq'_pos j
  rw [Real.log_div hst_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne',
    Stirling.log_stirlingSeq_formula m, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) hm_r.ne', Real.log_mul (by positivity) hm_r.ne',
    Real.log_mul (by norm_num) Real.pi_pos.ne',
    Real.log_div hm_r.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring

/-! ### Quantitative Uniform-Simplex Multinomial Local CLT -/

private lemma multinomial_log_ratio_identity {ℓ n : ℕ} (hn : 1 ≤ n)
    {k : Fin (ℓ + 1) → ℕ} (hk_pos : ∀ a, 1 ≤ k a) (hk_sum : ∑ a, k a = n)
    {d_tilde u : Fin (ℓ + 1) → ℝ}
    (hk_eq : ∀ a, (k a : ℝ) = (n : ℝ) / ((ℓ : ℝ) + 1) * (1 + u a))
    (hu_def : ∀ a, u a = ((ℓ : ℝ) + 1) * d_tilde a / (n : ℝ))
    (hd_sum : ∑ a, d_tilde a = 0) (hu_pos : ∀ a, 0 < 1 + u a) :
    let S : ℕ → ℝ := fun m ↦ Real.log (Stirling.stirlingSeq m / √Real.pi)
    let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
    Real.log (((Nat.factorial n : ℝ) / ∏ a : Fin (ℓ + 1), (Nat.factorial (k a) : ℝ)) *
        (1 / ((ℓ : ℝ) + 1)) ^ n) -
      Real.log ((((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi * (n : ℝ)) ^ ((ℓ : ℝ) / 2)) *
        Real.exp (-(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * ∑ a : Fin (ℓ + 1), d_tilde a ^ 2)) =
      (S n - ∑ a : Fin (ℓ + 1), S (k a)) - (1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a) -
        ((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), klFun (u a) := by
  let S : ℕ → ℝ := fun m ↦ Real.log (Stirling.stirlingSeq m / √Real.pi)
  let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hm_pos : (0 : ℝ) < (n : ℝ) / ((ℓ : ℝ) + 1) := div_pos hn_pos hl_pos
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hprod_ne : (∏ a : Fin (ℓ + 1), (Nat.factorial (k a) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlogP :
      Real.log (((Nat.factorial n : ℝ) / ∏ a : Fin (ℓ + 1), (Nat.factorial (k a) : ℝ)) *
          (1 / ((ℓ : ℝ) + 1)) ^ n) =
        (S n - ∑ a : Fin (ℓ + 1), S (k a)) +
          (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (n : ℝ)) -
            ∑ a : Fin (ℓ + 1), Real.log (2 * Real.pi * (k a : ℝ))) +
          ((n : ℝ) * Real.log (n : ℝ) - ∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (k a : ℝ) -
            ((n : ℝ) - ∑ a : Fin (ℓ + 1), (k a : ℝ))) - (n : ℝ) * Real.log ((ℓ : ℝ) + 1) := by
    rw [Real.log_mul (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hprod_ne)
        (pow_ne_zero n (one_div_ne_zero hl_pos.ne')),
      Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hprod_ne,
      Real.log_prod (fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      Real.log_pow, one_div, Real.log_inv, log_factorial_stirling hn]
    have hk_logs : ∑ a : Fin (ℓ + 1), Real.log (Nat.factorial (k a) : ℝ) =
        (∑ a : Fin (ℓ + 1), S (k a)) +
          (1 / 2 : ℝ) * (∑ a : Fin (ℓ + 1), Real.log (2 * Real.pi * (k a : ℝ))) +
          (∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (k a : ℝ)) -
          ∑ a : Fin (ℓ + 1), (k a : ℝ) := by
      simp_rw [log_factorial_stirling (hk_pos _), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]; rfl
    rw [hk_logs]; ring
  have hlog_ka : ∀ a : Fin (ℓ + 1),
      Real.log (k a : ℝ) = Real.log (n : ℝ) - Real.log ((ℓ : ℝ) + 1) + Real.log (1 + u a) :=
    fun a ↦ by
    rw [hk_eq a, Real.log_mul hm_pos.ne' (hu_pos a).ne', Real.log_div hn_pos.ne' hl_pos.ne']
  have hlog_sqrt :
      (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (n : ℝ)) -
          ∑ a : Fin (ℓ + 1), Real.log (2 * Real.pi * (k a : ℝ))) =
        (((ℓ : ℝ) + 1) / 2) * Real.log ((ℓ : ℝ) + 1) -
          ((ℓ : ℝ) / 2) * Real.log (2 * Real.pi * (n : ℝ)) -
          (1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a) := by
    have hterm : ∀ a : Fin (ℓ + 1), Real.log (2 * Real.pi * (k a : ℝ)) =
        Real.log (2 * Real.pi * (n : ℝ)) - Real.log ((ℓ : ℝ) + 1) + Real.log (1 + u a) := fun a ↦ by
      rw [Real.log_mul hpi_pos.ne' (Nat.cast_pos.mpr (hk_pos a)).ne', hlog_ka a,
        Real.log_mul hpi_pos.ne' hn_pos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; push_cast; ring
  have hsum_k_real : ∑ a : Fin (ℓ + 1), (k a : ℝ) = (n : ℝ) := by exact_mod_cast hk_sum
  have hlog_kl :
      (n : ℝ) * Real.log (n : ℝ) - ∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (k a : ℝ) -
          ((n : ℝ) - ∑ a : Fin (ℓ + 1), (k a : ℝ)) - (n : ℝ) * Real.log ((ℓ : ℝ) + 1) =
        -∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (1 + u a) := by
    have hterm : ∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (k a : ℝ) =
        (∑ a : Fin (ℓ + 1), (k a : ℝ)) * (Real.log (n : ℝ) - Real.log ((ℓ : ℝ) + 1)) +
          ∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (1 + u a) := by
      simp_rw [hlog_ka, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hterm, hsum_k_real]; ring
  have hkl_expand :
      ∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (1 + u a) =
        (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * (∑ a : Fin (ℓ + 1), d_tilde a ^ 2) +
          ((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), klFun (u a) := by
    have hu_sum : ∑ a : Fin (ℓ + 1), u a = 0 := by
      simp_rw [hu_def, ← Finset.sum_div, ← Finset.mul_sum, hd_sum, mul_zero, zero_div]
    have hquad : ((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), u a ^ 2 / 2 =
        (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * ∑ a : Fin (ℓ + 1), d_tilde a ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hu_def a]; field_simp [hl_pos.ne', hn_pos.ne']
    have hsplit : ∑ a : Fin (ℓ + 1), (k a : ℝ) * Real.log (1 + u a) =
        ((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), (klFun (u a) + u a + u a ^ 2 / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [klFun]; rw [hk_eq a]; ring
    rw [hsplit]; simp_rw [Finset.sum_add_distrib, hu_sum, add_zero, mul_add, hquad]; ring
  have hlogG :
      Real.log ((((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi * (n : ℝ)) ^ ((ℓ : ℝ) / 2)) *
          Real.exp (-(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * ∑ a : Fin (ℓ + 1), d_tilde a ^ 2)) =
        (((ℓ : ℝ) + 1) / 2) * Real.log ((ℓ : ℝ) + 1) -
          ((ℓ : ℝ) / 2) * Real.log (2 * Real.pi * (n : ℝ)) -
          (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * ∑ a : Fin (ℓ + 1), d_tilde a ^ 2 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_rpow hl_pos, Real.log_rpow (mul_pos hpi_pos hn_pos), Real.log_exp]; ring
  dsimp only [S, klFun] at hlogP hkl_expand ⊢
  linarith [hlogP, hlog_sqrt, hlog_kl, hkl_expand, hlogG]

private lemma multinomial_llt_inner_error_bound {ℓ n : ℕ} (hn : 1 ≤ n)
    {k : Fin (ℓ + 1) → ℕ} (hk_pos : ∀ a, 1 ≤ k a)
    (hk_lower : ∀ a, (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) ≤ (k a : ℝ))
    {d_tilde u : Fin (ℓ + 1) → ℝ} (hu_def : ∀ a, u a = ((ℓ : ℝ) + 1) * d_tilde a / (n : ℝ))
    (hu_ge : ∀ a, -(1 / 2 : ℝ) ≤ u a) {E : ℝ}
    (hE_eq : E =
      (Real.log (Stirling.stirlingSeq n / √Real.pi) -
          ∑ a : Fin (ℓ + 1), Real.log (Stirling.stirlingSeq (k a) / √Real.pi)) -
        (1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a) -
        ((n : ℝ) / ((ℓ : ℝ) + 1)) *
          ∑ a : Fin (ℓ + 1), ((1 + u a) * Real.log (1 + u a) - u a - u a ^ 2 / 2)) :
    let t : ℝ := Real.sqrt (((ℓ : ℝ) + 1) * (∑ a : Fin (ℓ + 1), d_tilde a ^ 2) / (n : ℝ))
    |E| ≤ ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) + (((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ)) * t +
      (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) * t ^ 3 := by
  let S : ℕ → ℝ := fun m ↦ Real.log (Stirling.stirlingSeq m / √Real.pi)
  let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
  set R_sq : ℝ := ∑ a : Fin (ℓ + 1), d_tilde a ^ 2
  set t : ℝ := Real.sqrt (((ℓ : ℝ) + 1) * R_sq / (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = ((ℓ : ℝ) + 1) * R_sq / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hl_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hn_pos.le)
  have hS_bound : |S n - ∑ a : Fin (ℓ + 1), S (k a)| ≤ ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) := by
    have hSn0 : 0 ≤ S n := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hn
    have hSk0 : 0 ≤ ∑ a : Fin (ℓ + 1), S (k a) :=
      Finset.sum_nonneg fun a _ ↦ Stirling.log_stirlingSeq_div_sqrt_pi_nonneg (hk_pos a)
    have hSk1 : ∑ a : Fin (ℓ + 1), S (k a) ≤ ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) := by
      have hterm : ∀ a : Fin (ℓ + 1), S (k a) ≤ ((ℓ : ℝ) + 1) / (6 * (n : ℝ)) := fun a ↦ by
        have hdiv : 1 / (12 * (k a : ℝ)) ≤ 1 / (12 * ((n : ℝ) / (2 * ((ℓ : ℝ) + 1)))) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (hk_lower a) (by norm_num))
        exact (Stirling.log_stirlingSeq_div_sqrt_pi_le (hk_pos a)).trans
          (hdiv.trans_eq (by field_simp [hn_pos.ne', hl_pos.ne']; ring))
      calc ∑ a : Fin (ℓ + 1), S (k a)
          ≤ ∑ _a : Fin (ℓ + 1), ((ℓ : ℝ) + 1) / (6 * (n : ℝ)) := Finset.sum_le_sum fun a _ ↦ hterm a
        _ = ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    have hSn_le : S n ≤ ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) :=
      (Stirling.log_stirlingSeq_div_sqrt_pi_le hn).trans
        (div_le_div₀ (by positivity) (by nlinarith [show (1 : ℝ) ≤ (ℓ : ℝ) + 1 by linarith])
          (by positivity) (by linarith))
    rw [abs_le]; constructor <;> linarith
  have hu_sq_sum : ∑ a : Fin (ℓ + 1), u a ^ 2 = (((ℓ : ℝ) + 1) / (n : ℝ)) * t ^ 2 := by
    have hterm : ∑ a : Fin (ℓ + 1), u a ^ 2 = (((ℓ : ℝ) + 1) / (n : ℝ)) ^ 2 * R_sq := by
      dsimp only [R_sq]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hu_def a]; ring
    rw [hterm, ht_sq]; field_simp [hn_pos.ne', hl_pos.ne']
  have hlog_bound : |(1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a)| ≤
      (((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ)) * t := by
    have hcs_sq : (∑ a : Fin (ℓ + 1), |u a|) ^ 2 ≤ (((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ) * t) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (ℓ + 1)))
        (fun _ ↦ (1 : ℝ)) (fun a ↦ |u a|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        sq_abs, Nat.cast_add, Nat.cast_one] at hcs
      exact hcs.trans_eq (by rw [hu_sq_sum, mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring)
    have hsum_abs_le : ∑ a : Fin (ℓ + 1), |u a| ≤ ((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ) * t :=
      (Real.le_sqrt_of_sq_le hcs_sq).trans_eq (Real.sqrt_sq (by positivity))
    calc |(1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a)|
        = (1 / 2 : ℝ) * |∑ a : Fin (ℓ + 1), Real.log (1 + u a)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), |Real.log (1 + u a)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), (2 * |u a|) := by
          gcongr with a; exact abs_log_one_add_le (hu_ge a)
      _ = ∑ a : Fin (ℓ + 1), |u a| := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := hsum_abs_le
  have hkl_bound : |((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), klFun (u a)| ≤
      (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) * t ^ 3 := by
    set S₂ : ℝ := ∑ a : Fin (ℓ + 1), u a ^ 2
    have hle_sqrt : ∀ a : Fin (ℓ + 1), |u a| ≤ Real.sqrt S₂ := fun a ↦
      Real.le_sqrt_of_sq_le (by
        rw [sq_abs]
        exact Finset.single_le_sum (fun b _ ↦ sq_nonneg (u b)) (Finset.mem_univ a))
    have hcub : ∑ a : Fin (ℓ + 1), |u a| ^ 3 ≤ Real.sqrt S₂ * S₂ :=
      calc ∑ a : Fin (ℓ + 1), |u a| ^ 3
          = ∑ a : Fin (ℓ + 1), |u a| * u a ^ 2 :=
            Finset.sum_congr rfl fun a _ ↦ by rw [← sq_abs (u a)]; ring
        _ ≤ ∑ a : Fin (ℓ + 1), Real.sqrt S₂ * u a ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hle_sqrt a) (sq_nonneg _)
        _ = Real.sqrt S₂ * S₂ := (Finset.mul_sum _ _ _).symm
    have hsqrt_S₂ : Real.sqrt S₂ = Real.sqrt ((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ) * t := by
      rw [show S₂ = (((ℓ : ℝ) + 1) / (n : ℝ)) * t ^ 2 from hu_sq_sum,
        Real.sqrt_mul (by positivity), Real.sqrt_div hl_pos.le, Real.sqrt_sq ht_nn]
    calc |((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), klFun (u a)|
        = ((n : ℝ) / ((ℓ : ℝ) + 1)) * |∑ a : Fin (ℓ + 1), klFun (u a)| := by
          rw [abs_mul, abs_of_pos (div_pos hn_pos hl_pos)]
      _ ≤ ((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), |klFun (u a)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), (|u a| ^ 3 / 3) := by
          gcongr with a; exact kl_remainder_abs_le (hu_ge a)
      _ = ((n : ℝ) / (3 * ((ℓ : ℝ) + 1))) * ∑ a : Fin (ℓ + 1), |u a| ^ 3 := by
          rw [← Finset.sum_div]; field_simp [hl_pos.ne']
      _ ≤ ((n : ℝ) / (3 * ((ℓ : ℝ) + 1))) * (Real.sqrt S₂ * S₂) := by gcongr
      _ = (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) * t ^ 3 := by
          rw [hsqrt_S₂, show S₂ = (((ℓ : ℝ) + 1) / (n : ℝ)) * t ^ 2 from hu_sq_sum]
          have hs_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hs_hl : Real.sqrt ((ℓ : ℝ) + 1) ^ 2 = (ℓ : ℝ) + 1 := Real.sq_sqrt hl_pos.le
          field_simp [hl_pos.ne', hn_pos.ne', hsqrt_n_pos.ne']
  calc |E| ≤ |S n - ∑ a : Fin (ℓ + 1), S (k a) -
          (1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a)| +
        |((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), klFun (u a)| := by
          rw [hE_eq]; exact abs_sub _ _
    _ ≤ |S n - ∑ a : Fin (ℓ + 1), S (k a)| +
          |(1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a)| +
          |((n : ℝ) / ((ℓ : ℝ) + 1)) * ∑ a : Fin (ℓ + 1), klFun (u a)| := by
          gcongr; exact abs_sub _ _
    _ ≤ _ := add_le_add (add_le_add hS_bound hlog_bound) hkl_bound

private lemma multinomial_llt_case_outer {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : (4 * (ℓ + 1) ^ 2) ^ 12 ≤ n) (w : Fin ℓ → ℤ)
    (houter : ∃ a : Fin (ℓ + 1), ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 7 <
      |Fin.cases (-∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)))
        (fun j : Fin ℓ ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) a|) :
    let c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
    let P_val : ℝ :=
      if (∀ j, 0 ≤ w j) ∧ ∑ j : Fin ℓ, (w j).toNat ≤ n then
        (TauCeti.Probability.multinomialMeasure n
          (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real {targetCountVec ℓ n w}
      else 0
    |P_val - uniformMultinomialGaussian ℓ n w| ≤
      (6 * c_l + 2 * (ℓ : ℝ) * ((3 * ℓ + 8).factorial : ℝ)) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w := by
  set c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
  set P_val : ℝ :=
    if (∀ j, 0 ≤ w j) ∧ ∑ j : Fin ℓ, (w j).toNat ≤ n then
      (TauCeti.Probability.multinomialMeasure n
        (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real {targetCountVec ℓ n w}
    else 0
  set d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
  set d_tilde : Fin (ℓ + 1) → ℝ := Fin.cases (-∑ j : Fin ℓ, d j) d
  set D_sq : ℝ := ∑ j : Fin ℓ, d j ^ 2
  set R_sq : ℝ := D_sq + (∑ j : Fin ℓ, d j) ^ 2
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 12)
  obtain ⟨hn1, hs_pos, hs12, -, hs_ge16, -, hn_neg_quarter⟩ := twelfthRoot_identities hℓ hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hs_ge8 : (8 : ℝ) ≤ s := by linarith
  have hs_ge1 : (1 : ℝ) ≤ s := by linarith
  obtain ⟨a₀, ha₀⟩ := houter
  have hR_sum : R_sq = ∑ a : Fin (ℓ + 1), d_tilde a ^ 2 := by
    dsimp only [R_sq, D_sq, d_tilde]; rw [Fin.sum_univ_succ, Fin.cases_zero]
    simp_rw [Fin.cases_succ, neg_sq]; ring
  have hR_div_gt : s ^ 2 < R_sq / (n : ℝ) := by
    have hsq : s ^ 14 < (d_tilde a₀) ^ 2 := by
      have ha₀' : s ^ 7 < |d_tilde a₀| := ha₀
      rw [← sq_abs]
      exact (pow_lt_pow_left₀ ha₀' (by positivity) (by norm_num : 2 ≠ 0)).trans_eq' (by ring)
    have hterm : (d_tilde a₀) ^ 2 ≤ R_sq :=
      hR_sum ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
    rw [← hs12, lt_div_iff₀ (pow_pos hs_pos 12)]; linarith [show s ^ 2 * s ^ 12 = s ^ 14 by ring]
  have hG_bound : uniformMultinomialGaussian ℓ n w * max 1 (D_sq / (n : ℝ)) ≤
      (6 * c_l) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
    have hs2_gt1 : (1 : ℝ) < s ^ 2 := by nlinarith
    have hmax_le : max 1 (D_sq / (n : ℝ)) ≤ R_sq / (n : ℝ) :=
      max_le (hs2_gt1.trans hR_div_gt).le
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hn_pos.le)
    set x : ℝ := (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq
    have hl_ge1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) / 2 := by
      have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ; linarith
    have hR_le_x : R_sq / (n : ℝ) ≤ x :=
      (le_mul_of_one_le_left (by positivity) hl_ge1).trans_eq (by dsimp only [x]; ring)
    have hx_ge : s ^ 2 < x := hR_div_gt.trans_le hR_le_x
    have hx_pos : 0 < x := lt_trans (by positivity) hx_ge
    have hexp_le : R_sq / (n : ℝ) * Real.exp (-x) ≤ 6 / s ^ 3 := by
      have hexp3 := exp_neg_le_factorial_div_pow hx_pos 3; norm_num [Nat.factorial] at hexp3
      calc R_sq / (n : ℝ) * Real.exp (-x) ≤ x * Real.exp (-x) := by gcongr
        _ ≤ x * (6 / x ^ 3) := by gcongr
        _ = 6 / x ^ 2 := by field_simp [hx_pos.ne']
        _ ≤ 6 / s ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            ((pow_le_pow_left₀ (by positivity) hx_ge.le 2).trans_eq' (by ring))
        _ ≤ 6 / s ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_right₀ hs_ge1 (by norm_num : 3 ≤ 4))
    rw [uniformMultinomialGaussian_eq_prefactor_mul hn1 w]; dsimp only
    rw [show -(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq = -x by dsimp only [x]; ring]
    calc c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * Real.exp (-x) * max 1 (D_sq / (n : ℝ))
        = c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * (Real.exp (-x) * max 1 (D_sq / (n : ℝ))) := by ring
      _ ≤ c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * (R_sq / (n : ℝ) * Real.exp (-x)) := by
          rw [mul_comm (R_sq / (n : ℝ))]; gcongr
      _ ≤ c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * (6 / s ^ 3) := by gcongr
      _ = (6 * c_l) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
          rw [hn_neg_quarter]; ring
  have hP_nn : 0 ≤ P_val := by dsimp only [P_val]; split_ifs; exacts [measureReal_nonneg, le_rfl]
  have hP_bound : P_val * max 1 (D_sq / (n : ℝ)) ≤
      (2 * (ℓ : ℝ) * ((3 * ℓ + 8).factorial : ℝ)) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
    dsimp only [P_val]; split_ifs with hw
    · obtain ⟨hw_nn, hw_sum⟩ := hw
      let p := TauCeti.Probability.uniformSimplex (Fin (ℓ + 1))
      let k := targetCountVec ℓ n w
      have hk_diff := valid_counts_diff w hw_nn hw_sum
      have hmax_le := valid_counts_max_le hℓ hn1 le_rfl hw_nn hw_sum
      let q : unitInterval := p.multinomialCellProbability a₀
      have hq_val : (q : ℝ) = 1 / ((ℓ : ℝ) + 1) := by
        simp [q, p, Convexity.StdSimplex.coe_multinomialCellProbability,
          TauCeti.Probability.uniformSimplex_weights_apply]
      have hsub : ({k} : Set (Fin (ℓ + 1) → ℕ)) ⊆
          (fun m : Fin (ℓ + 1) → ℕ ↦ m a₀) ⁻¹' {r : ℕ | s ^ 7 ≤ |(r : ℝ) - (q : ℝ) * n|} := by
        intro m hm
        rw [Set.mem_singleton_iff.mp hm, Set.mem_preimage, Set.mem_ofPred_eq, hq_val,
          show 1 / ((ℓ : ℝ) + 1) * (n : ℝ) = (n : ℝ) / ((ℓ : ℝ) + 1) by ring, hk_diff a₀,
          add_sub_cancel_left]
        exact ha₀.le
      have hprob_mult := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n p
      have hrate : s ^ 2 ≤ (s ^ 7) ^ 2 / (2 * ((n : ℝ) * (q : ℝ) * (1 - q) + s ^ 7 / 3)) := by
        have hq_var : (q : ℝ) * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg ((q : ℝ) - 1 / 2)]
        have hs5_ge : (4 : ℝ) ≤ s ^ 5 := by
          linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hs_ge8 5]
        have hs7_le : s ^ 7 / 3 ≤ s ^ 12 / 4 := by
          have : 4 * s ^ 7 ≤ s ^ 5 * s ^ 7 := mul_le_mul_of_nonneg_right hs5_ge (by positivity)
          linarith [show s ^ 5 * s ^ 7 = s ^ 12 by ring]
        have hden_le : 2 * ((n : ℝ) * (q : ℝ) * (1 - q) + s ^ 7 / 3) ≤ s ^ 12 := by
          have hnq : (n : ℝ) * (q : ℝ) * (1 - q) ≤ s ^ 12 / 4 := by
            rw [← hs12, mul_assoc, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (by rwa [← one_div]) (pow_nonneg hs_pos.le 12)
          linarith
        have hden_pos : 0 < 2 * ((n : ℝ) * (q : ℝ) * (1 - q) + s ^ 7 / 3) := by
          have : 0 ≤ (n : ℝ) * (q : ℝ) * (1 - q) :=
            mul_nonneg (mul_nonneg hn_pos.le (unitInterval.nonneg q))
              (sub_nonneg.mpr (unitInterval.le_one q))
          positivity
        calc s ^ 2 = (s ^ 7) ^ 2 / s ^ 12 := by field_simp [hs_pos.ne']
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hP_exp : (TauCeti.Probability.multinomialMeasure n p).real {k} ≤ 2 * Real.exp (-s ^ 2) :=
        calc (TauCeti.Probability.multinomialMeasure n p).real {k}
            ≤ (TauCeti.Probability.multinomialMeasure n p).real
                ((fun m : Fin (ℓ + 1) → ℕ ↦ m a₀) ⁻¹' {r : ℕ | s ^ 7 ≤ |(r : ℝ) - (q : ℝ) * n|}) :=
                measureReal_mono hsub (measure_ne_top _ _)
          _ = ((TauCeti.Probability.multinomialMeasure n p).map
                (fun m : Fin (ℓ + 1) → ℕ ↦ m a₀)).real
                  {r : ℕ | s ^ 7 ≤ |(r : ℝ) - (q : ℝ) * n|} := by
                symm
                rw [Measure.real, Measure.real,
                  Measure.map_apply (measurable_pi_apply a₀) MeasurableSet.of_discrete]
          _ = Bin(n, q).real {r : ℕ | s ^ 7 ≤ |(r : ℝ) - (q : ℝ) * n|} := by
                rw [TauCeti.Probability.map_eval_multinomialMeasure]
          _ ≤ 2 * Real.exp (-(s ^ 7) ^ 2 / (2 * ((n : ℝ) * (q : ℝ) * (1 - q) + s ^ 7 / 3))) :=
                PaperLib.ProbabilityTheory.binomial_abs_sub_ge_le_exp n q
                  (δ := s ^ 7) (by positivity)
          _ ≤ 2 * Real.exp (-s ^ 2) := by gcongr; rw [neg_div]; exact neg_le_neg hrate
      let M : ℕ := 3 * ℓ + 8
      have hpow_le : (n : ℝ) * (n : ℝ) ^ ((ℓ : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (s ^ 2) ^ M := by
        have h1 : (n : ℝ) * (n : ℝ) ^ ((ℓ : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4) =
            s ^ (12 + 6 * ℓ + 3 : ℝ) := by
          have hs_eq : (n : ℝ) = s ^ (12 : ℝ) := by
            change (n : ℝ) = s ^ ((12 : ℕ) : ℝ); rw [Real.rpow_natCast, hs12]
          rw [hs_eq, ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hs_pos.le,
            ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
          congr 1; ring
        have h2 : s ^ (12 + 6 * ℓ + 3 : ℝ) ≤ s ^ ((2 * M : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 (by dsimp only [M]; push_cast; linarith)
        exact h1.symm ▸ (h2.trans_eq (by rw [Real.rpow_natCast, pow_mul]))
      have hprod_le :
          Real.exp (-s ^ 2) * ((n : ℝ) * (n : ℝ) ^ ((ℓ : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
            (M.factorial : ℝ) :=
        calc Real.exp (-s ^ 2) * ((n : ℝ) * (n : ℝ) ^ ((ℓ : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4))
            ≤ ((M.factorial : ℝ) / (s ^ 2) ^ M) * (s ^ 2) ^ M :=
              mul_le_mul (exp_neg_le_factorial_div_pow (by positivity) M) hpow_le (by positivity)
                (by positivity)
          _ = (M.factorial : ℝ) := div_mul_cancel₀ _ (pow_ne_zero M (by positivity))
      calc (TauCeti.Probability.multinomialMeasure n p).real {k} * max 1 (D_sq / (n : ℝ))
          ≤ (2 * Real.exp (-s ^ 2)) * ((ℓ : ℝ) * (n : ℝ)) := by gcongr
        _ = 2 * (ℓ : ℝ) * (Real.exp (-s ^ 2) *
              ((n : ℝ) * (n : ℝ) ^ ((ℓ : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 4))) *
              (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
            rw [neg_div, Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le]
            field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
        _ ≤ 2 * (ℓ : ℝ) * (M.factorial : ℝ) *
              (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by gcongr
    · rw [zero_mul]; positivity
  rw [← div_le_iff₀ (lcltErrorScale_pos hn1 w), div_eq_mul_inv, inv_lcltErrorScale hn1 w]
  calc |P_val - uniformMultinomialGaussian ℓ n w| * max 1 (D_sq / (n : ℝ))
      ≤ (P_val + uniformMultinomialGaussian ℓ n w) * max 1 (D_sq / (n : ℝ)) := by
        gcongr; exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg hP_nn, abs_of_nonneg (uniformMultinomialGaussian_nonneg ℓ n w)])
    _ = P_val * max 1 (D_sq / (n : ℝ)) +
          uniformMultinomialGaussian ℓ n w * max 1 (D_sq / (n : ℝ)) := add_mul _ _ _
    _ ≤ _ := add_le_add hP_bound hG_bound
    _ = (6 * c_l + 2 * (ℓ : ℝ) * ((3 * ℓ + 8).factorial : ℝ)) *
          (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by ring

private lemma multinomial_llt_inner_E_bounds {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : (4 * (ℓ + 1) ^ 2) ^ 12 ≤ n) {d_tilde : Fin (ℓ + 1) → ℝ}
    (hinner : ∀ a, |d_tilde a| ≤ ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 7) {E : ℝ}
    (hE_bound : |E| ≤ ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) +
      (((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ)) *
        Real.sqrt (((ℓ : ℝ) + 1) * (∑ a : Fin (ℓ + 1), d_tilde a ^ 2) / (n : ℝ)) +
      (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) *
        Real.sqrt (((ℓ : ℝ) + 1) * (∑ a : Fin (ℓ + 1), d_tilde a ^ 2) / (n : ℝ)) ^ 3) :
    let t : ℝ := Real.sqrt (((ℓ : ℝ) + 1) * (∑ a : Fin (ℓ + 1), d_tilde a ^ 2) / (n : ℝ))
    |E| ≤ 1 ∧ |E| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) *
      (((ℓ : ℝ) + 1) ^ 2 / 6 + ((ℓ : ℝ) + 1) * t + ((ℓ : ℝ) + 1) / 3 * t ^ 3) := by
  set R_sq : ℝ := ∑ a : Fin (ℓ + 1), d_tilde a ^ 2
  set t : ℝ := Real.sqrt (((ℓ : ℝ) + 1) * R_sq / (n : ℝ))
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 12)
  obtain ⟨hn1, hs_pos, hs12, hs_ge, hs_ge16, hs6_eq, _⟩ := twelfthRoot_identities hℓ hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hl_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hs_ge1 : (1 : ℝ) ≤ s := by linarith
  have hs_le_n : s ≤ (n : ℝ) := hs12 ▸ le_self_pow₀ hs_ge1 (by norm_num)
  have hsqrt_le : Real.sqrt ((ℓ : ℝ) + 1) ≤ (ℓ : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨hl_pos.le, by nlinarith [show (1 : ℝ) ≤ (ℓ : ℝ) + 1 by linarith]⟩
  have hE_le_one : |E| ≤ 1 := by
    have hR_le : R_sq ≤ ((ℓ : ℝ) + 1) * s ^ 14 := by
      calc R_sq ≤ ∑ _a : Fin (ℓ + 1), (s ^ 7) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hinner a) 2
        _ = ((ℓ : ℝ) + 1) * s ^ 14 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    have ht_le : t ≤ ((ℓ : ℝ) + 1) * s := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; rw [← hs12]
      calc ((ℓ : ℝ) + 1) * R_sq / s ^ 12 ≤ ((ℓ : ℝ) + 1) * (((ℓ : ℝ) + 1) * s ^ 14) / s ^ 12 := by
            gcongr
        _ = (((ℓ : ℝ) + 1) * s) ^ 2 := by field_simp [hs_pos.ne']
    have hs5_ge_s : s ≤ s ^ 5 := by have : 1 ≤ s ^ 4 := one_le_pow₀ hs_ge1; nlinarith
    have h1 : ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by positivity)]; have : ((ℓ : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by linarith
      linarith
    have h2 : (((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ)) * t ≤ 1 / 3 := by
      calc (((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ)) * t
          ≤ (((ℓ : ℝ) + 1) / s ^ 6) * (((ℓ : ℝ) + 1) * s) := by rw [← hs6_eq]; gcongr
        _ = ((ℓ : ℝ) + 1) ^ 2 / s ^ 5 := by field_simp [hs_pos.ne']
        _ ≤ 1 / 3 := by
            rw [div_le_iff₀ (by positivity)]; have : ((ℓ : ℝ) + 1) ^ 2 ≤ s ^ 5 := by linarith
            linarith
    have h3 : (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) * t ^ 3 ≤ 1 / 3 := by
      have hs3_ge : ((ℓ : ℝ) + 1) ^ 4 ≤ s ^ 3 := by
        have h2' : ((ℓ : ℝ) + 1) ^ 4 ≤ (((ℓ : ℝ) + 1) ^ 2) ^ 3 :=
          (pow_le_pow_right₀ (by nlinarith [show (1 : ℝ) ≤ (ℓ : ℝ) + 1 by linarith])
            (by norm_num : 2 ≤ 3)).trans_eq' (by ring)
        exact h2'.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      calc (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) * t ^ 3
          ≤ (((ℓ : ℝ) + 1) / (3 * s ^ 6)) * (((ℓ : ℝ) + 1) * s) ^ 3 := by rw [← hs6_eq]; gcongr
        _ = ((ℓ : ℝ) + 1) ^ 4 / (3 * s ^ 3) := by field_simp [hs_pos.ne']
        _ ≤ 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact hE_bound.trans (by linarith)
  have hsqrt_n_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n : ℝ) := by
    rw [show (n : ℝ) ^ ((1 : ℝ) / 4) = s ^ 3 from by
      dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num, ← hs6_eq]
    exact (pow_le_pow_right₀ hs_ge1 (by norm_num : 3 ≤ 6)).trans_eq (by ring)
  have hinv_sqrt : 1 / Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hsqrt_n_ge
  have hinv_n : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos)
      (by rw [Real.sqrt_le_left hn_pos.le]; nlinarith [show (1 : ℝ) ≤ n from
        Nat.one_le_cast.mpr hn1])).trans hinv_sqrt
  have hE_rpow : |E| ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) *
      (((ℓ : ℝ) + 1) ^ 2 / 6 + ((ℓ : ℝ) + 1) * t + ((ℓ : ℝ) + 1) / 3 * t ^ 3) := by
    have hterm3 : (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) * t ^ 3 ≤
        ((ℓ : ℝ) + 1) / 3 * t ^ 3 * (1 / Real.sqrt (n : ℝ)) := by
      calc (Real.sqrt ((ℓ : ℝ) + 1) / (3 * Real.sqrt (n : ℝ))) * t ^ 3
          = Real.sqrt ((ℓ : ℝ) + 1) * (t ^ 3 / (3 * Real.sqrt (n : ℝ))) := by ring
        _ ≤ ((ℓ : ℝ) + 1) * (t ^ 3 / (3 * Real.sqrt (n : ℝ))) := by gcongr
        _ = _ := by ring
    calc |E| ≤ ((ℓ : ℝ) + 1) ^ 2 / 6 * (1 / (n : ℝ)) + ((ℓ : ℝ) + 1) * t * (1 / Real.sqrt (n : ℝ)) +
          ((ℓ : ℝ) + 1) / 3 * t ^ 3 * (1 / Real.sqrt (n : ℝ)) := by
          linarith [hE_bound,
            show ((ℓ : ℝ) + 1) ^ 2 / (6 * (n : ℝ)) = ((ℓ : ℝ) + 1) ^ 2 / 6 * (1 / (n : ℝ)) by ring,
            show ((ℓ : ℝ) + 1) / Real.sqrt (n : ℝ) * t =
              ((ℓ : ℝ) + 1) * t * (1 / Real.sqrt (n : ℝ)) by ring]
      _ ≤ ((ℓ : ℝ) + 1) ^ 2 / 6 * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
            ((ℓ : ℝ) + 1) * t * (n : ℝ) ^ (-(1 / 4 : ℝ)) +
            ((ℓ : ℝ) + 1) / 3 * t ^ 3 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
      _ = _ := by ring
  exact ⟨hE_le_one, hE_rpow⟩

private lemma inner_regime_valid_counts {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : (4 * (ℓ + 1) ^ 2) ^ 12 ≤ n)
    (w : Fin ℓ → ℤ)
    (hinner : ∀ a : Fin (ℓ + 1),
      |Fin.cases (-∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)))
        (fun j : Fin ℓ ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) a| ≤
        ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 7) :
    (∀ j, 0 ≤ w j) ∧ (∑ j : Fin ℓ, (w j).toNat ≤ n) ∧
      (∀ a : Fin (ℓ + 1), (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) ≤ (targetCountVec ℓ n w a : ℝ)) ∧
      (1 : ℝ) ≤ (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) ∧
      ∀ a : Fin (ℓ + 1), |Fin.cases (-∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)))
        (fun j : Fin ℓ ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) a| ≤
        (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) := by
  set d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
  set d_tilde : Fin (ℓ + 1) → ℝ := Fin.cases (-∑ j : Fin ℓ, d j) d
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 12)
  obtain ⟨hn1, hs_pos, hs12, hs_ge, hs_ge16, -, -⟩ := twelfthRoot_identities hℓ hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hl_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hs_ge1 : (1 : ℝ) ≤ s := by linarith
  have hs5_ge : 2 * ((ℓ : ℝ) + 1) ≤ s ^ 5 := by
    have hl1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
    have hs5 : s ≤ s ^ 5 := by have : 1 ≤ s ^ 4 := one_le_pow₀ hs_ge1; nlinarith
    have h2l : 2 * ((ℓ : ℝ) + 1) ≤ 4 * ((ℓ : ℝ) + 1) ^ 2 := by nlinarith
    linarith
  have hd_le_half : ∀ a : Fin (ℓ + 1), |d_tilde a| ≤ (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) := fun a ↦ by
    calc |d_tilde a| ≤ s ^ 7 := hinner a
      _ = s ^ 12 / s ^ 5 := by field_simp [hs_pos.ne']
      _ ≤ (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) := by
          rw [hs12]; exact div_le_div_of_nonneg_left hn_pos.le (by positivity) hs5_ge
  have hhalf_eq : (n : ℝ) / ((ℓ : ℝ) + 1) = 2 * ((n : ℝ) / (2 * ((ℓ : ℝ) + 1))) := by
    field_simp [hl_pos.ne']
  have hw_ge : ∀ j : Fin ℓ, (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) ≤ (w j : ℝ) := fun j ↦ by
    have h1 := (abs_le.mp (hd_le_half j.succ)).1
    dsimp only [d_tilde, d] at h1; rw [Fin.cases_succ] at h1; linarith [hhalf_eq]
  have hsum_w_le : ∑ j : Fin ℓ, (w j : ℝ) ≤ (n : ℝ) - (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) := by
    have h0 := (abs_le.mp (hd_le_half 0)).1
    dsimp only [d_tilde, d] at h0; rw [Fin.cases_zero] at h0
    have hsum_d : ∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) =
        (∑ j : Fin ℓ, (w j : ℝ)) - (ℓ : ℝ) * ((n : ℝ) / ((ℓ : ℝ) + 1)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hid : (ℓ : ℝ) * ((n : ℝ) / ((ℓ : ℝ) + 1)) = (n : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1) := by
      field_simp [hl_pos.ne']; ring
    linarith [h0, hsum_d, hid, hhalf_eq]
  have hn_lower_ge1 : (1 : ℝ) ≤ (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) := by
    rw [one_le_div (by positivity)]
    have hs_le_n : s ≤ (n : ℝ) := hs12 ▸ le_self_pow₀ hs_ge1 (by norm_num)
    have h2l : 2 * ((ℓ : ℝ) + 1) ≤ 4 * ((ℓ : ℝ) + 1) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (ℓ : ℝ) + 1 by linarith]
    linarith
  have hw_nn : ∀ j : Fin ℓ, 0 ≤ w j := fun j ↦ by
    have h0 : (0 : ℝ) ≤ (w j : ℝ) := by linarith [hw_ge j]
    exact_mod_cast h0
  have hw_sum : ∑ j : Fin ℓ, (w j).toNat ≤ n := by
    have hcast : ((∑ j : Fin ℓ, (w j).toNat : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hsum_eq : ∑ j : Fin ℓ, ((w j).toNat : ℝ) = ∑ j : Fin ℓ, (w j : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by exact_mod_cast Int.toNat_of_nonneg (hw_nn j)
      linarith [hsum_eq, hsum_w_le]
    exact_mod_cast hcast
  have hk_lower : ∀ a : Fin (ℓ + 1), (n : ℝ) / (2 * ((ℓ : ℝ) + 1)) ≤ (targetCountVec ℓ n w a : ℝ) :=
    fun a ↦ by
      have h1 := (abs_le.mp (hd_le_half a)).1
      have h2 : (targetCountVec ℓ n w a : ℝ) = (n : ℝ) / ((ℓ : ℝ) + 1) + d_tilde a :=
        valid_counts_diff w hw_nn hw_sum a
      have hhalf_eq : (n : ℝ) / ((ℓ : ℝ) + 1) = 2 * ((n : ℝ) / (2 * ((ℓ : ℝ) + 1))) := by
        field_simp [hl_pos.ne']
      linarith
  exact ⟨hw_nn, hw_sum, hk_lower, hn_lower_ge1, hd_le_half⟩

private lemma multinomial_llt_case_inner {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : (4 * (ℓ + 1) ^ 2) ^ 12 ≤ n) (w : Fin ℓ → ℤ)
    (hinner : ∀ a : Fin (ℓ + 1),
      |Fin.cases (-∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)))
        (fun j : Fin ℓ ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) a| ≤
        ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 7) :
    let c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
    let P_val : ℝ :=
      if (∀ j, 0 ≤ w j) ∧ ∑ j : Fin ℓ, (w j).toNat ≤ n then
        (TauCeti.Probability.multinomialMeasure n
          (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real {targetCountVec ℓ n w}
      else 0
    |P_val - uniformMultinomialGaussian ℓ n w| ≤
      (144 * c_l * ((ℓ : ℝ) + 1) ^ 2) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w := by
  set c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
  set d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
  set d_tilde : Fin (ℓ + 1) → ℝ := Fin.cases (-∑ j : Fin ℓ, d j) d
  set D_sq : ℝ := ∑ j : Fin ℓ, d j ^ 2
  set R_sq : ℝ := ∑ a : Fin (ℓ + 1), d_tilde a ^ 2
  obtain ⟨hn1, -, -, -, -, -, -⟩ := twelfthRoot_identities hℓ hn
  obtain ⟨hw_nn, hw_sum, hk_lower, hn_lower_ge1, hd_le_half⟩ :=
    inner_regime_valid_counts hℓ hn w hinner
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hl_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  let p := TauCeti.Probability.uniformSimplex (Fin (ℓ + 1))
  let k := targetCountVec ℓ n w
  have hk_sum : ∑ a : Fin (ℓ + 1), k a = n := (sum_targetCountVec_eq_iff ℓ n w).mpr hw_sum
  have hk_diff : ∀ a : Fin (ℓ + 1), (k a : ℝ) = (n : ℝ) / ((ℓ : ℝ) + 1) + d_tilde a :=
    valid_counts_diff w hw_nn hw_sum
  have hk_pos : ∀ a : Fin (ℓ + 1), 1 ≤ k a := fun a ↦ by
    exact_mod_cast hn_lower_ge1.trans (hk_lower a)
  let u : Fin (ℓ + 1) → ℝ := fun a ↦ ((ℓ : ℝ) + 1) * d_tilde a / (n : ℝ)
  have hu_ge : ∀ a, -(1 / 2 : ℝ) ≤ u a := fun a ↦ by
    have habs : |u a| ≤ 1 / 2 := by
      dsimp only [u]
      rw [abs_div, abs_mul, abs_of_pos hl_pos, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      have h1 := mul_le_mul_of_nonneg_left (hd_le_half a) hl_pos.le
      have h2 : ((ℓ : ℝ) + 1) * ((n : ℝ) / (2 * ((ℓ : ℝ) + 1))) = 1 / 2 * (n : ℝ) := by
        field_simp [hl_pos.ne']
      linarith
    exact (abs_le.mp habs).1
  have hk_eq_u : ∀ a, (k a : ℝ) = (n : ℝ) / ((ℓ : ℝ) + 1) * (1 + u a) := fun a ↦ by
    dsimp only [u]; rw [hk_diff a]; field_simp [hl_pos.ne', hn_pos.ne']
  have hd_sum : ∑ a : Fin (ℓ + 1), d_tilde a = 0 := by
    dsimp only [d_tilde]; rw [Fin.sum_univ_succ, Fin.cases_zero]; simp_rw [Fin.cases_succ]; ring
  have hP_eq :
      (TauCeti.Probability.multinomialMeasure n p).real {k} =
        ((Nat.factorial n : ℝ) / ∏ a : Fin (ℓ + 1), (Nat.factorial (k a) : ℝ)) *
          (1 / ((ℓ : ℝ) + 1)) ^ n := by
    rw [TauCeti.Probability.multinomialMeasure_real_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hk_sum h]; congr 1
    have hprod : ∏ a : Fin (ℓ + 1), (p.weights a : ℝ) ^ k a =
        ∏ a : Fin (ℓ + 1), (1 / ((ℓ : ℝ) + 1)) ^ k a :=
      Finset.prod_congr rfl fun a _ ↦ by simp [p, TauCeti.Probability.uniformSimplex_weights_apply]
    rw [hprod, Finset.prod_pow_eq_pow_sum, hk_sum]
  have hP_pos : 0 < (TauCeti.Probability.multinomialMeasure n p).real {k} := by
    rw [hP_eq]
    exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Finset.prod_pos fun a _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))) (by positivity)
  have hR_eq : R_sq = D_sq + (∑ j : Fin ℓ, d j) ^ 2 := by
    dsimp only [R_sq, D_sq, d_tilde]; rw [Fin.sum_univ_succ, Fin.cases_zero]
    simp_rw [Fin.cases_succ, neg_sq]; ring
  have hG_pos : 0 < uniformMultinomialGaussian ℓ n w := uniformMultinomialGaussian_pos hn1 w
  set G : ℝ := uniformMultinomialGaussian ℓ n w
  have hG_eq : G =
      (((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi * (n : ℝ)) ^ ((ℓ : ℝ) / 2)) *
        Real.exp (-(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq) := by
    dsimp only [G]; rw [uniformMultinomialGaussian_def]; dsimp only; rw [← hR_eq]
  set E : ℝ := Real.log ((TauCeti.Probability.multinomialMeasure n p).real {k}) - Real.log G
  have hE_eq : E =
      (Real.log (Stirling.stirlingSeq n / √Real.pi) -
          ∑ a : Fin (ℓ + 1), Real.log (Stirling.stirlingSeq (k a) / √Real.pi)) -
        (1 / 2 : ℝ) * ∑ a : Fin (ℓ + 1), Real.log (1 + u a) -
        ((n : ℝ) / ((ℓ : ℝ) + 1)) *
          ∑ a : Fin (ℓ + 1), ((1 + u a) * Real.log (1 + u a) - u a - u a ^ 2 / 2) := by
    dsimp only [E]; rw [hP_eq, hG_eq]
    exact multinomial_log_ratio_identity hn1 hk_pos hk_sum hk_eq_u (fun _ ↦ rfl) hd_sum
      (fun a ↦ by linarith [hu_ge a])
  have hE_bound := multinomial_llt_inner_error_bound hn1 hk_pos hk_lower (fun _ ↦ rfl) hu_ge hE_eq
  dsimp only at hE_bound
  obtain ⟨hE_le_one, hE_rpow⟩ := multinomial_llt_inner_E_bounds hℓ hn hinner hE_bound
  set t : ℝ := Real.sqrt (((ℓ : ℝ) + 1) * R_sq / (n : ℝ))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = ((ℓ : ℝ) + 1) * R_sq / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hl_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hn_pos.le)
  have hPG :
      |(TauCeti.Probability.multinomialMeasure n p).real {k} - G| = G * |Real.exp E - 1| := by
    have hmul : (TauCeti.Probability.multinomialMeasure n p).real {k} = G * Real.exp E := by
      dsimp only [E]; rw [Real.exp_sub, Real.exp_log hP_pos, Real.exp_log hG_pos]
      field_simp [hG_pos.ne']
    rw [hmul, show G * Real.exp E - G = G * (Real.exp E - 1) by ring, abs_mul, abs_of_pos hG_pos]
  have hG_eq_t : G = c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * Real.exp (-t ^ 2 / 2) := by
    dsimp only [G]; rw [uniformMultinomialGaussian_eq_prefactor_mul hn1 w]; dsimp only
    rw [← hR_eq, show -(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * R_sq = -t ^ 2 / 2 by rw [ht_sq]; ring]
  have hmax_le : max 1 (D_sq / (n : ℝ)) ≤ 1 + t ^ 2 := by
    have hDn_le : D_sq / (n : ℝ) ≤ t ^ 2 := by
      rw [ht_sq]
      calc D_sq / (n : ℝ) ≤ R_sq / (n : ℝ) :=
            div_le_div_of_nonneg_right (by rw [hR_eq]; exact le_add_of_nonneg_right (sq_nonneg _))
              hn_pos.le
        _ ≤ (((ℓ : ℝ) + 1) * R_sq) / (n : ℝ) := by
            gcongr; exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (by linarith)
    exact max_le (by linarith [sq_nonneg t]) (by linarith)
  have hpoly_exp := poly_exp_inner_bound (show (1 : ℝ) ≤ (ℓ : ℝ) + 1 by linarith) ht_nn
  rw [← div_le_iff₀ (lcltErrorScale_pos hn1 w), div_eq_mul_inv, inv_lcltErrorScale hn1 w,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hw_nn, hw_sum⟩ h), hPG, hG_eq_t]
  calc c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * Real.exp (-t ^ 2 / 2) * |Real.exp E - 1| *
        max 1 (D_sq / (n : ℝ))
      ≤ c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * Real.exp (-t ^ 2 / 2) * (3 * |E|) * (1 + t ^ 2) := by
        gcongr; exact abs_exp_sub_one_le_three_mul hE_le_one
    _ ≤ c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * Real.exp (-t ^ 2 / 2) *
          (3 * ((n : ℝ) ^ (-(1 / 4 : ℝ)) *
            (((ℓ : ℝ) + 1) ^ 2 / 6 + ((ℓ : ℝ) + 1) * t + ((ℓ : ℝ) + 1) / 3 * t ^ 3))) *
          (1 + t ^ 2) := by gcongr
    _ = (3 * c_l) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) *
          (Real.exp (-t ^ 2 / 2) * (1 + t ^ 2) *
            (((ℓ : ℝ) + 1) ^ 2 / 6 + ((ℓ : ℝ) + 1) * t + ((ℓ : ℝ) + 1) / 3 * t ^ 3)) := by ring
    _ ≤ (3 * c_l) * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) *
          (48 * ((ℓ : ℝ) + 1) ^ 2) := by gcongr
    _ = (144 * c_l * ((ℓ : ℝ) + 1) ^ 2) *
          (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by ring

/-- **Quantitative uniform-simplex multinomial local central limit theorem**: for every `1 ≤ ℓ`,
there exist `C > 0` and `n₀ ≥ 1` such that for every `n ≥ n₀` and every `w : Fin ℓ → ℤ`,
the point mass of `multinomialMeasure n (uniformSimplex (Fin (ℓ + 1)))` (guarded to `0` off valid
nonnegative prefix counts summing to at most `n`) approximates `uniformMultinomialGaussian ℓ n w`
within `C * n ^ (-(1 / 4 : ℝ)) * n ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w`. -/
theorem abs_multinomialMeasure_uniform_sub_gaussian_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ w : Fin ℓ → ℤ,
      |(if (∀ j, 0 ≤ w j) ∧ ∑ j : Fin ℓ, (w j).toNat ≤ n then
          (TauCeti.Probability.multinomialMeasure n
            (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real {targetCountVec ℓ n w}
        else 0) - uniformMultinomialGaussian ℓ n w| ≤
        C * (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w := by
  let c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
  have hc_pos : 0 < c_l := multinomial_prefactor_pos ℓ
  let C : ℝ := 144 * c_l * ((ℓ : ℝ) + 1) ^ 2 + 6 * c_l + 2 * (ℓ : ℝ) * ((3 * ℓ + 8).factorial : ℝ)
  let n₀ : ℕ := (4 * (ℓ + 1) ^ 2) ^ 12
  have hn₀_pos : 1 ≤ n₀ := Nat.one_le_pow _ _ (by positivity)
  refine ⟨C, by positivity, n₀, hn₀_pos, fun n hn w ↦ ?_⟩
  have hn1 : 1 ≤ n := hn₀_pos.trans hn
  have hrhs_nn : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (lcltErrorScale_pos hn1 w).le
  by_cases houter : ∃ a : Fin (ℓ + 1), ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 7 <
      |Fin.cases (-∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)))
        (fun j : Fin ℓ ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)) a|
  · refine (multinomial_llt_case_outer hℓ hn w houter).trans ?_
    have hCle : 6 * c_l + 2 * (ℓ : ℝ) * ((3 * ℓ + 8).factorial : ℝ) ≤ C := by
      dsimp only [C]; linarith [show 0 ≤ 144 * c_l * ((ℓ : ℝ) + 1) ^ 2 by positivity]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hCle hrhs_nn
  · push Not at houter
    refine (multinomial_llt_case_inner hℓ hn w houter).trans ?_
    have hCle : 144 * c_l * ((ℓ : ℝ) + 1) ^ 2 ≤ C := by
      dsimp only [C]; linarith [show 0 ≤ 6 * c_l + 2 * (ℓ : ℝ) * ((3 * ℓ + 8).factorial : ℝ) by
        positivity]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hCle hrhs_nn

/-- **Uniform-simplex multinomial local central limit theorem** on arbitrary probability spaces:
for every `1 ≤ ℓ`, there exists `err : ℕ → ℝ` tending to `0` such that for any probability space
`(Ω, P)`, `1 ≤ n`, mutually independent `W : Fin n → Ω → (Fin ℓ → ℤ)` with law
`uniformSimplexOutcomeLaw ℓ`, and target `w : Fin ℓ → ℤ`,
`|P.real {ω | ∑ i, W i ω = w} - uniformMultinomialGaussian ℓ n w| ≤
  err n * (n ^ (-ℓ / 2) * lcltErrorScale ℓ n w)`. -/
theorem exists_tendsto_zero_abs_sum_simplexOutcome_sub_gaussian_le.{u} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}, 1 ≤ n →
        ∀ {W : Fin n → Ω → (Fin ℓ → ℤ)}, iIndepFun W P →
          (∀ i, HasLaw (W i) (uniformSimplexOutcomeLaw ℓ) P) →
          ∀ w : Fin ℓ → ℤ,
            |P.real {ω | ∑ i, W i ω = w} - uniformMultinomialGaussian ℓ n w| ≤
              err n * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) := by
  obtain ⟨C, hC_pos, n₀, hn₀_pos, hmain⟩ := abs_multinomialMeasure_uniform_sub_gaussian_le hℓ
  let c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
  let M₀ : ℝ := (n₀ : ℝ) ^ ((ℓ : ℝ) / 2) * ((ℓ : ℝ) * (n₀ : ℝ)) + c_l
  let err : ℕ → ℝ := fun n ↦ if n < n₀ then M₀ else C * (n : ℝ) ^ (-(1 / 4 : ℝ))
  refine ⟨err, ?_, fun {Ω} _ {P} {n} hn {W} hW_ind hW_law w ↦ ?_⟩
  · have htend_rpow : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
        tendsto_natCast_atTop_atTop
      simpa [neg_div] using h0.const_mul C
    refine htend_rpow.congr' (eventually_atTop.mpr ⟨n₀, fun n hn_ge ↦ ?_⟩)
    dsimp only [err]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn_ge)]
  · rw [measureReal_sum_eq_uniformSimplexOutcomeLaw hW_ind hW_law w]
    by_cases hn_ge : n₀ ≤ n
    · dsimp only [err]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hn_ge)]
      exact (hmain n hn_ge w).trans_eq (by ring)
    · push Not at hn_ge; dsimp only [err]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hn_ge h]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hG_bound := gaussian_le_prefactor_mul_rpow_mul_errorScale hℓ hn w
      have hG_nn := uniformMultinomialGaussian_nonneg ℓ n w
      split_ifs with hw
      · obtain ⟨hw_nn, hw_sum⟩ := hw
        have hP_nn : 0 ≤ (TauCeti.Probability.multinomialMeasure n
            (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real
              {targetCountVec ℓ n w} := measureReal_nonneg
        have hprob_mult := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n
          (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))
        have hP_le_one : (TauCeti.Probability.multinomialMeasure n
            (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real
              {targetCountVec ℓ n w} ≤ 1 := measureReal_le_one
        have hone_le : 1 ≤ (n₀ : ℝ) ^ ((ℓ : ℝ) / 2) * ((ℓ : ℝ) * (n₀ : ℝ)) *
              ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) := by
          rw [← div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hn_pos _) (lcltErrorScale_pos hn w)),
            div_eq_mul_inv, one_mul, mul_inv, inv_lcltErrorScale hn w, neg_div,
            Real.rpow_neg hn_pos.le, inv_inv]
          exact mul_le_mul
            (Real.rpow_le_rpow hn_pos.le (Nat.cast_le.mpr hn_ge.le) (by positivity))
            (valid_counts_max_le hℓ hn hn_ge.le hw_nn hw_sum) (by positivity) (by positivity)
        calc |(TauCeti.Probability.multinomialMeasure n
                (TauCeti.Probability.uniformSimplex (Fin (ℓ + 1)))).real {targetCountVec ℓ n w} -
              uniformMultinomialGaussian ℓ n w|
            ≤ 1 + uniformMultinomialGaussian ℓ n w := by rw [abs_le]; constructor <;> linarith
          _ ≤ (n₀ : ℝ) ^ ((ℓ : ℝ) / 2) * ((ℓ : ℝ) * (n₀ : ℝ)) *
                ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) +
                c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w :=
              add_le_add hone_le hG_bound
          _ = M₀ * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) := by dsimp only [M₀]; ring
      · rw [zero_sub, abs_neg, abs_of_nonneg hG_nn]; refine hG_bound.trans ?_
        have hM_ge : c_l ≤ M₀ := by
          dsimp only [M₀]; linarith [show 0 ≤ (n₀ : ℝ) ^ ((ℓ : ℝ) / 2) * ((ℓ : ℝ) * (n₀ : ℝ)) by
            positivity]
        rw [mul_assoc c_l]
        exact mul_le_mul_of_nonneg_right hM_ge
          (mul_nonneg (by positivity) (lcltErrorScale_pos hn w).le)

/-- **Two-sided Gaussian sandwich for uniform-simplex multinomial sums**: for every `1 ≤ ℓ`, there
exist `C > 0` and `err : ℕ → ℝ` tending to `0` such that on any probability space `(Ω, P)`, for any
`1 ≤ n`, mutually independent `W : Fin n → Ω → (Fin ℓ → ℤ)` with law `uniformSimplexOutcomeLaw ℓ`,
and target `w : Fin ℓ → ℤ`,
`(1 / (C * n ^ (ℓ / 2))) * (exp (-C * ∑ j, (w j - n / (ℓ + 1)) ^ 2 / n) + err n) ≤
  P.real {ω | ∑ i, W i ω = w} ≤ C / n ^ (ℓ / 2)`. -/
theorem exists_two_sided_sum_simplexOutcome_bound.{u} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C > 0, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}, 1 ≤ n →
        ∀ {W : Fin n → Ω → (Fin ℓ → ℤ)}, iIndepFun W P →
          (∀ i, HasLaw (W i) (uniformSimplexOutcomeLaw ℓ) P) →
          ∀ w : Fin ℓ → ℤ,
            (1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2))) *
                (Real.exp (-C * (∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / (ℓ + 1)) ^ 2) / n) +
                  err n) ≤ P.real {ω | ∑ i, W i ω = w} ∧
              P.real {ω | ∑ i, W i ω = w} ≤ C / (n : ℝ) ^ ((ℓ : ℝ) / 2) := by
  obtain ⟨err₀, htend₀, hlocal⟩ :=
    exists_tendsto_zero_abs_sum_simplexOutcome_sub_gaussian_le.{u} hℓ
  let B : ℝ := TauCeti.Probability.multinomialPointMassConst (ℓ + 1) (1 / ((ℓ : ℝ) + 1))
  have hB_pos : 0 < B := TauCeti.Probability.multinomialPointMassConst_pos (ℓ + 1) (by positivity)
  let c_l : ℝ := ((ℓ : ℝ) + 1) ^ (((ℓ : ℝ) + 1) / 2) / (2 * Real.pi) ^ ((ℓ : ℝ) / 2)
  have hc_pos : 0 < c_l := multinomial_prefactor_pos ℓ
  let C : ℝ := max B (max c_l⁻¹ (((ℓ : ℝ) + 1) ^ 2 / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le hB_pos (le_max_left _ _)
  have hC_ge_B : B ≤ C := le_max_left _ _
  have hC_ge_inv : c_l⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_quad : ((ℓ : ℝ) + 1) ^ 2 / 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let err : ℕ → ℝ := fun n ↦ -C * |err₀ n|
  refine ⟨C, hC_pos, err, by simpa [err] using (htend₀.abs.const_mul (-C)),
    fun {Ω} _ {P} {n} hn {W} hW_ind hW_law w ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ ((ℓ : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  constructor
  · have hlow : uniformMultinomialGaussian ℓ n w -
        err₀ n * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) ≤
        P.real {ω | ∑ i, W i ω = w} := by
      linarith [(abs_le.mp (hlocal hn hW_ind hW_law w)).1]
    have herr_le : err₀ n * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) ≤
        |err₀ n| * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
      calc err₀ n * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w)
          ≤ |err₀ n| * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) :=
            mul_le_mul_of_nonneg_right (le_abs_self _)
              (mul_nonneg (by positivity) (lcltErrorScale_pos hn w).le)
        _ ≤ |err₀ n| * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (lcltErrorScale_le_one ℓ n w) (by positivity))
              (abs_nonneg _)
        _ = |err₀ n| * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by rw [mul_one]
    set d : Fin ℓ → ℝ := fun j ↦ (w j : ℝ) - (n : ℝ) / ((ℓ : ℝ) + 1)
    set D_sq : ℝ := ∑ j : Fin ℓ, d j ^ 2
    have hcs : (∑ j : Fin ℓ, d j) ^ 2 ≤ (ℓ : ℝ) * D_sq := by
      simpa [D_sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin ℓ))
        (fun _ ↦ (1 : ℝ)) d
    have hexp_arg : -C * D_sq / (n : ℝ) ≤
        -(((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * (D_sq + (∑ j : Fin ℓ, d j) ^ 2) := by
      have hD_nn : 0 ≤ D_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * (D_sq + (∑ j : Fin ℓ, d j) ^ 2) ≤
          (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * (((ℓ : ℝ) + 1) * D_sq) := by gcongr; linarith
      have h2 : (((ℓ : ℝ) + 1) / (2 * (n : ℝ))) * (((ℓ : ℝ) + 1) * D_sq) =
          (((ℓ : ℝ) + 1) ^ 2 / 2) * (D_sq / (n : ℝ)) := by field_simp [hn_pos.ne']
      have h3 : (((ℓ : ℝ) + 1) ^ 2 / 2) * (D_sq / (n : ℝ)) ≤ C * (D_sq / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_ge_quad (div_nonneg hD_nn hn_pos.le)
      linarith [show -C * D_sq / (n : ℝ) = -(C * (D_sq / (n : ℝ))) by ring]
    have hG_ge :
        (1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2))) * Real.exp (-C * D_sq / (n : ℝ)) ≤
          uniformMultinomialGaussian ℓ n w := by
      rw [uniformMultinomialGaussian_eq_prefactor_mul hn w]; dsimp only
      have hinv_C : 1 / C ≤ c_l := (one_div_le hC_pos hc_pos).mpr (by rwa [one_div])
      have hpref_ge : 1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2)) ≤ c_l * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
        rw [show 1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2)) = (1 / C) * (n : ℝ) ^ (-(ℓ : ℝ) / 2) by
          rw [neg_div, Real.rpow_neg hn_pos.le]; ring]
        exact mul_le_mul_of_nonneg_right hinv_C (by positivity)
      exact mul_le_mul hpref_ge (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
    have herr_eq : (1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2))) * err n =
        -(|err₀ n| * (n : ℝ) ^ (-(ℓ : ℝ) / 2)) := by
      dsimp only [err]; rw [neg_div, Real.rpow_neg hn_pos.le]; field_simp [hC_pos.ne', hpow_pos.ne']
    calc (1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2))) *
            (Real.exp (-C * (∑ j : Fin ℓ, ((w j : ℝ) - (n : ℝ) / (ℓ + 1)) ^ 2) / n) + err n)
        = (1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2))) * Real.exp (-C * D_sq / (n : ℝ)) +
            (1 / (C * (n : ℝ) ^ ((ℓ : ℝ) / 2))) * err n := by dsimp only [D_sq, d]; ring
      _ ≤ uniformMultinomialGaussian ℓ n w - |err₀ n| * (n : ℝ) ^ (-(ℓ : ℝ) / 2) := by
            rw [herr_eq]; linarith
      _ ≤ uniformMultinomialGaussian ℓ n w -
            err₀ n * ((n : ℝ) ^ (-(ℓ : ℝ) / 2) * lcltErrorScale ℓ n w) := by linarith
      _ ≤ P.real {ω | ∑ i, W i ω = w} := hlow
  · rw [measureReal_sum_eq_uniformSimplexOutcomeLaw hW_ind hW_law w]
    split_ifs with hw
    · have hp : ∀ i : Fin (ℓ + 1),
          ((TauCeti.Probability.uniformSimplex (Fin (ℓ + 1))).weights i : ℝ) =
            1 / (Fintype.card (Fin (ℓ + 1)) : ℝ) := fun i ↦ by
        simp [TauCeti.Probability.uniformSimplex_weights_apply]
      have hmult := TauCeti.Probability.multinomialMeasure_real_singleton_uniform_le
        (ι := Fin (ℓ + 1)) (by simp) hp hn (targetCountVec ℓ n w)
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hmult
      exact hmult.trans (div_le_div_of_nonneg_right hC_ge_B hpow_pos.le)
    · exact div_nonneg hC_pos.le hpow_pos.le

/-- Concrete `[Nontrivial]` witness for the uniform-simplex multinomial local central limit theorem
on `Ω := Fin 2 → (Fin 1 → ℤ)` (`ℓ = 1`, `n = 2`, `w = fun _ ↦ 1`), realizing `Nontrivial Ω`,
independent `uniformSimplexOutcomeLaw 1` summands, exact mass `1 / 2`, Gaussian limit `1 / √π`,
and unit spatial scale `lcltErrorScale 1 2 w = 1`. -/
theorem uniformMultinomial_lclt_witness :
    let Ω := Fin 2 → (Fin 1 → ℤ)
    let P : Measure Ω := Measure.pi fun _ : Fin 2 ↦ uniformSimplexOutcomeLaw 1
    let W : Fin 2 → Ω → (Fin 1 → ℤ) := fun i ω ↦ ω i
    let w : Fin 1 → ℤ := fun _ ↦ 1
    Nontrivial Ω ∧ iIndepFun W P ∧ (∀ i, HasLaw (W i) (uniformSimplexOutcomeLaw 1) P) ∧
      P.real {ω | ∑ i, W i ω = w} = 1 / 2 ∧
      uniformMultinomialGaussian 1 2 w = 1 / Real.sqrt Real.pi ∧
      lcltErrorScale 1 2 w = 1 := by
  intro Ω P W w
  have hnt : Nontrivial Ω :=
    ⟨⟨0, fun _ _ ↦ 1, fun h ↦ by
      have h0 := congrFun (congrFun h 0) 0; change (0 : ℤ) = 1 at h0; omega⟩⟩
  have hind : iIndepFun W P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i, HasLaw (W i) (uniformSimplexOutcomeLaw 1) P := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ uniformSimplexOutcomeLaw 1) i).hasLaw
  have hmass : P.real {ω | ∑ i, W i ω = w} = 1 / 2 := by
    have h0 : targetCountVec 1 2 w 0 = 1 := by simp [w]
    have h1 : targetCountVec 1 2 w 1 = 1 := by
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, targetCountVec_succ]; norm_num [w]
    have hsum : ∑ i : Fin 2, targetCountVec 1 2 w i = 2 := by rw [Fin.sum_univ_two, h0, h1]
    rw [measureReal_sum_eq_uniformSimplexOutcomeLaw hind hlaw w,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨fun _ ↦ by norm_num [w], by simp [w]⟩ h,
      TauCeti.Probability.multinomialMeasure_real_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hsum h, Fin.prod_univ_two, Fin.prod_univ_two, h0, h1]
    simp [TauCeti.Probability.uniformSimplex_weights_apply]
  have hgauss : uniformMultinomialGaussian 1 2 w = 1 / Real.sqrt Real.pi := by
    rw [uniformMultinomialGaussian_def]
    simp only [w, Int.cast_one, Nat.cast_one, Nat.cast_ofNat, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, one_mul]
    rw [show (((1 : ℝ) + 1) / 2) = 1 by norm_num, Real.rpow_one, ← Real.sqrt_eq_rpow,
      show (2 * Real.pi * 2 : ℝ) = 2 ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num; rw [← div_div, div_self (by norm_num), one_div]
  have hscale : lcltErrorScale 1 2 w = 1 := by rw [lcltErrorScale_def]; norm_num [w]
  exact ⟨hnt, hind, hlaw, hmass, hgauss, hscale⟩

end ProbabilityTheory
