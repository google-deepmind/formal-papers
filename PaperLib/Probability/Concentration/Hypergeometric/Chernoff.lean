module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Multiplicative Chernoff Bounds for the Hypergeometric Distribution

This module develops convex comparison, moment-generating domination, and multiplicative upper-
and lower-tail Chernoff concentration inequalities for `TauCeti.Probability.hypergeometricMeasure`
and random variables `X : Ω → ℕ` satisfying `HasLaw X (hypergeometricMeasure N K n) P`:

- **Convex order and MGF domination**: By Hoeffding's finite-population convex comparison
  (`ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_castLE`), for all
  `K ≤ N` and `n ≤ N`, the real cast of `hypergeometricMeasure N K n` is dominated in convex order
  by `Bin(ℝ, n, K / N)` for every convex function on `[0, n]`. Specializing to `x ↦ exp (t * x)`
  yields `mgf id ((hypergeometricMeasure N K n).map Nat.cast) t ≤ mgf id Bin(ℝ, n, K / N) t ≤
  exp (μ * (exp t - 1))` across all `t : ℝ`, where `μ = (K : ℝ) * n / N`.
- **Multiplicative upper-tail Chernoff bounds**: For `K ≤ N` and `n ≤ N`, Bennett-rate
  (`exp (-μ * bennettRate δ)`), Bernstein (`exp (-μ * δ ^ 2 / (2 + 2 * δ / 3))`), standard
  rational (`exp (-μ * δ ^ 2 / (2 + δ))`), quadratic (`exp (-μ * δ ^ 2 / 3)` on `δ ∈ [0, 1]`),
  and exact threshold (`exp (-(ϑ - μ) ^ 2 / (ϑ + μ))` for `μ ≤ ϑ`, handling `μ = 0` cleanly via
  the degenerate Dirac law at `0`) upper-tail bounds, together with `HasLaw` transfers.
- **Multiplicative lower-tail Chernoff bounds**: Negative-tilt Bennett-rate
  (`exp (-μ * bennettRate (-δ))` on `δ ∈ [0, 1)`), zero-hit (`exp (-μ)`), universal quadratic
  (`exp (-μ * δ ^ 2 / 2)` for all `δ ≥ 0`), and threshold (`exp (-(μ - ϑ) ^ 2 / (2 * μ))` for
  `0 ≤ ϑ ≤ μ`) lower-tail bounds, together with `HasLaw` transfers.
- **Non-vacuity and sharpness witnesses**: A concrete `[Nontrivial]` witness at
  `(N, K, n) = (6, 3, 4)` (`μ = 2`, `δ = 1 / 2`, `ϑ = 3`) exhibiting nontrivial tail mass
  `1 / 5 ∈ (0, 1)` strictly separated along the rate hierarchy, and a sharpness witness at
  `ϑ = 1 < 2` showing necessity of `μ ≤ ϑ`.

## Main declarations

- `TauCeti.Probability.integral_map_cast_hypergeometricMeasure_le_binomial`: convex order domination
  by `Bin(ℝ, n, K / N)` on `[0, n]`.
- `TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure_le_binomial`,
  `TauCeti.Probability.mgf_id_map_cast_hypergeometricMeasure_le_exp`: binomial and Poissonian MGF
  majorants across all real tilts `t : ℝ`.
- `TauCeti.Probability.hypergeometricMeasure_real_ge_one_add_mul_le_exp_bennettRate`,
  `TauCeti.Probability.hypergeometricMeasure_real_ge_one_add_mul_le_exp_bernstein`,
  `TauCeti.Probability.hypergeometricMeasure_real_ge_one_add_mul_le_exp`,
  `TauCeti.Probability.hypergeometricMeasure_real_ge_one_add_mul_le_exp_div_three`,
  `TauCeti.Probability.hypergeometricMeasure_real_ge_le_exp`: upper-tail multiplicative Chernoff
  inequalities on `hypergeometricMeasure N K n`.
- `TauCeti.Probability.hypergeometricMeasure_real_le_one_sub_mul_le_exp_bennettRate`,
  `TauCeti.Probability.hypergeometricMeasure_real_le_zero_le_exp_neg`,
  `TauCeti.Probability.hypergeometricMeasure_real_le_one_sub_mul_le_exp`,
  `TauCeti.Probability.hypergeometricMeasure_real_le_le_exp`: lower-tail multiplicative Chernoff
  inequalities on `hypergeometricMeasure N K n`.
- `ProbabilityTheory.HasLaw.integrable_exp_mul_natCast_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.mgf_natCast_le_exp_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_ge_one_add_mul_le_exp_bennettRate_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_ge_one_add_mul_le_exp_bernstein_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_ge_one_add_mul_le_exp_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_ge_one_add_mul_le_exp_div_three_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_ge_le_exp_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_le_one_sub_mul_le_exp_bennettRate_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_le_one_sub_mul_le_exp_of_hypergeometricMeasure`,
  `ProbabilityTheory.HasLaw.measureReal_le_le_exp_of_hypergeometricMeasure`: `HasLaw` transfers.
- `TauCeti.Probability.exists_nontrivial_hypergeometric_chernoff_witness`,
  `TauCeti.Probability.exists_hypergeometric_chernoff_threshold_sharpness`: non-vacuity and
  sharpness witnesses.

## References

* Lucas Aragão, Maurício Collares, Gabriel Dahia, João Pedro Marciano, *The diameter of randomly
  twisted hypercubes*, arXiv:2306.01728 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Convex comparison and moment-generating domination -/

section ConvexAndMGF

private noncomputable def hypergeometricInd {N : ℕ} (K : ℕ) (j : Fin N) : ℝ :=
  if j.val < K then 1 else 0

private lemma sum_weighted_hypergeometricInd_mem_Icc {N K n : ℕ} (w : Fin N → ℕ)
    (hw : ∑ j : Fin N, w j = n) :
    (∑ j : Fin N, (w j : ℝ) • hypergeometricInd K j) ∈ Set.Icc (0 : ℝ) n := by
  refine ⟨Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
  · dsimp only [hypergeometricInd, smul_eq_mul]
    split_ifs <;> positivity
  · calc
      ∑ j : Fin N, (w j : ℝ) • hypergeometricInd K j
          ≤ ∑ j : Fin N, (w j : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            dsimp only [hypergeometricInd, smul_eq_mul]
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; exact Nat.cast_nonneg _
      _ = n := by norm_cast

private lemma sum_perm_hypergeometricInd_eq {N K n : ℕ} (hn : n ≤ N) (φ : ℝ → ℝ) :
    (Nat.factorial N : ℝ)⁻¹ *
        ∑ p_perm : Equiv.Perm (Fin N),
          φ (∑ i : Fin n, hypergeometricInd K (p_perm (Fin.castLEEmb hn i))) =
      (N.choose n : ℝ)⁻¹ *
        ∑ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          φ (#(u ∩ Finset.univ.filter (fun j : Fin N ↦ j.val < K)) : ℝ) := by
  classical
  let t : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < K
  let img : Equiv.Perm (Fin N) → Finset (Fin N) := fun p_perm ↦
    Finset.univ.image fun i : Fin n ↦ p_perm (Fin.castLEEmb hn i)
  have himg_mem : ∀ p_perm : Equiv.Perm (Fin N),
      img p_perm ∈ (Finset.univ : Finset (Fin N)).powersetCard n := fun p_perm ↦ by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _
        (fun a b h ↦ (Fin.castLEEmb hn).injective (p_perm.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hval : ∀ p_perm : Equiv.Perm (Fin N),
      ∑ i : Fin n, hypergeometricInd K (p_perm (Fin.castLEEmb hn i)) = (#(img p_perm ∩ t) : ℝ) :=
    fun p_perm ↦ by
    have hinj : Function.Injective fun i : Fin n ↦ p_perm (Fin.castLEEmb hn i) :=
      p_perm.injective.comp (Fin.castLEEmb hn).injective
    have hcard : #(img p_perm ∩ t) = #{i : Fin n | (p_perm (Fin.castLEEmb hn i)).val < K} := by
      have himg_eq : img p_perm ∩ t =
          (Finset.univ.filter fun i : Fin n ↦ (p_perm (Fin.castLEEmb hn i)).val < K).image
            fun i : Fin n ↦ p_perm (Fin.castLEEmb hn i) := by
        ext j
        simp only [img, t, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro ⟨⟨i, rfl⟩, hj⟩
          exact ⟨i, hj, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, rfl⟩, hi⟩
      rw [himg_eq, Finset.card_image_of_injective _ hinj]
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [hypergeometricInd]
    split_ifs <;> simp
  let fiber : Finset (Fin N) → Finset (Equiv.Perm (Fin N)) := fun u ↦
    Finset.univ.filter fun p_perm : Equiv.Perm (Fin N) ↦ img p_perm = u
  have hfiber_card : ∀ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      #(fiber u) = #(fiber (img 1)) := fun u hu ↦ by
    have hcard_eq : #(img 1) = #u := by
      rw [(Finset.mem_powersetCard.mp (himg_mem 1)).2, (Finset.mem_powersetCard.mp hu).2]
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq (img 1) u hcard_eq
    refine (Finset.card_nbij (fun p_perm ↦ τ * p_perm) ?_ ?_ ?_).symm
    · intro p_perm hp_perm
      rw [Finset.mem_coe, Finset.mem_filter] at hp_perm ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have himg_mul : img (τ * p_perm) = (img p_perm).map τ.toEmbedding := by
        ext j
        simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨p_perm (Fin.castLEEmb hn i), ⟨i, rfl⟩, rfl⟩
        · rintro ⟨x, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      rw [himg_mul, hp_perm.2, hτ]
    · intro p₁ _ p₂ _ h
      exact mul_left_cancel h
    · intro p_perm hp_perm
      rw [Finset.mem_coe, Finset.mem_filter] at hp_perm
      refine ⟨τ⁻¹ * p_perm, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
      · have himg_inv : img (τ⁻¹ * p_perm) = (img p_perm).map τ⁻¹.toEmbedding := by
          ext j
          simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨p_perm (Fin.castLEEmb hn i), ⟨i, rfl⟩, rfl⟩
          · rintro ⟨x, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
        rw [himg_inv, hp_perm.2, ← hτ, Finset.map_map]
        ext j
        simp
      · simp
  have hC_pos : 0 < #(fiber (img 1)) := by
    rw [Finset.card_pos]
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfac_eq : (Nat.factorial N : ℝ) = (N.choose n : ℝ) * (#(fiber (img 1)) : ℝ) := by
    have hnat : Nat.factorial N = N.choose n * #(fiber (img 1)) := by
      have hsum_card := Finset.card_eq_sum_card_fiberwise
        (f := img) (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
        (t := (Finset.univ : Finset (Fin N)).powersetCard n) fun p_perm _ ↦ himg_mem p_perm
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum_card
      calc
        Nat.factorial N = ∑ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n, #(fiber u) :=
          hsum_card
        _ = ∑ _u ∈ (Finset.univ : Finset (Fin N)).powersetCard n, #(fiber (img 1)) :=
          Finset.sum_congr rfl hfiber_card
        _ = N.choose n * #(fiber (img 1)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
    exact_mod_cast hnat
  have hsum_eq :
      ∑ p_perm : Equiv.Perm (Fin N),
          φ (∑ i : Fin n, hypergeometricInd K (p_perm (Fin.castLEEmb hn i))) =
        (#(fiber (img 1)) : ℝ) *
          ∑ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n, φ (#(u ∩ t) : ℝ) := by
    calc
      ∑ p_perm : Equiv.Perm (Fin N),
          φ (∑ i : Fin n, hypergeometricInd K (p_perm (Fin.castLEEmb hn i)))
          = ∑ p_perm : Equiv.Perm (Fin N), φ (#(img p_perm ∩ t) : ℝ) :=
            Finset.sum_congr rfl fun p_perm _ ↦ by rw [hval p_perm]
      _ = ∑ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            ∑ _p ∈ fiber u, φ (#(u ∩ t) : ℝ) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun p_perm _ ↦ himg_mem p_perm)
              fun p_perm ↦ φ (#(img p_perm ∩ t) : ℝ)]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p_perm hp_perm ↦ ?_
            rw [(Finset.mem_filter.mp hp_perm).2]
      _ = ∑ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            (#(fiber (img 1)) : ℝ) * φ (#(u ∩ t) : ℝ) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [Finset.sum_const, hfiber_card u hu, nsmul_eq_mul]
      _ = (#(fiber (img 1)) : ℝ) *
            ∑ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n, φ (#(u ∩ t) : ℝ) :=
            (Finset.mul_sum ..).symm
  have hC_ne : (#(fiber (img 1)) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC_pos).ne'
  have hch_ne : (N.choose n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'
  rw [hsum_eq, hfac_eq]
  dsimp only [t]
  field_simp [hC_ne, hch_ne]

private lemma integral_map_cast_hypergeometricMeasure_eq_powersetCard
    {N K n : ℕ} (hK : K ≤ N) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) =
      (N.choose n : ℝ)⁻¹ *
        ∑ u ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          φ (#(u ∩ Finset.univ.filter (fun j : Fin N ↦ j.val < K)) : ℝ) := by
  let s : Finset (Fin N) := Finset.univ
  let t : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < K
  have hcard_t : #t = K := by
    have hbij : #t = #(Finset.univ : Finset (Fin K)) :=
      (Finset.card_nbij (fun j : Fin K ↦ Fin.castLEEmb hK j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h ↦ (Fin.castLEEmb hK).injective h)
        (fun j hj ↦ by
          have hjK : j.val < K := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.val, hjK⟩, Finset.mem_univ _, rfl⟩)).symm
    simpa using hbij
  have hs_card : #s = N := by simp [s]
  have hs_inter_t : #(s ∩ t) = K := by
    rw [Finset.univ_inter]
    exact hcard_t
  have hmap : (uniformOn (s.powersetCard n : Set (Finset (Fin N)))).map
      (fun u ↦ #(u ∩ t)) = hypergeometricMeasure N K n := by
    have h := Finset.map_card_inter_uniformOn_powersetCard s t n
    rwa [hs_card, hs_inter_t] at h
  rw [integral_map_cast_hypergeometricMeasure φ hK,
    ← integral_hypergeometricMeasure (fun k ↦ φ (k : ℝ)) hK,
    ← hmap, integral_map (Set.aemeasurable_uniformOn _ _)
      Measurable.of_discrete.aestronglyMeasurable,
    Finset.integral_uniformOn_finset (s.powersetCard n) (fun u ↦ φ (#(u ∩ t) : ℝ))]
  dsimp only [s, t]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma sum_withReplacement_hypergeometricInd_eq_integral_binomial
    {N K n : ℕ} (hK : K ≤ N) (hN : 0 < N) {p : unitInterval} (hp : (p : ℝ) = (K : ℝ) / N)
    (φ : ℝ → ℝ) :
    ((N : ℝ) ^ n)⁻¹ *
        ∑ σ : Fin n → Fin N, φ (∑ i : Fin n, hypergeometricInd K (σ i)) =
      ∫ x, φ x ∂Bin(ℝ, n, p) := by
  classical
  let μN : Measure (Fin N) := uniformOn (Set.univ : Set (Fin N))
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : IsProbabilityMeasure μN :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : Fin N → ℕ := fun j ↦ if j.val < K then 1 else 0
  have hcard_lt : #(Finset.univ.filter fun j : Fin N ↦ j.val < K) = K := by
    have hbij : #(Finset.univ.filter fun j : Fin N ↦ j.val < K) =
        #(Finset.univ : Finset (Fin K)) :=
      (Finset.card_nbij (fun j : Fin K ↦ Fin.castLEEmb hK j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h ↦ (Fin.castLEEmb hK).injective h)
        (fun j hj ↦ by
          have hjK : j.val < K := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.val, hjK⟩, Finset.mem_univ _, rfl⟩)).symm
    simpa using hbij
  have hber_law : HasLaw f Ber((1 : ℕ), 0, p) μN := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    apply Measure.ext_of_singleton
    intro k
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
    by_cases hk1 : k = 1
    · subst hk1
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μN _) (measure_ne_top _ _)]
      change μN.real (f ⁻¹' {1}) = Ber((1 : ℕ), 0, p).real {1}
      have hpre : f ⁻¹' {1} = ((Finset.univ.filter fun j : Fin N ↦ j.val < K : Finset (Fin N)) :
          Set (Fin N)) := by
        ext j; simp [f]
      rw [hpre, Finset.uniformOn_univ_real_finset, hcard_lt, Fintype.card_fin,
        bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp),
        hp]
    · by_cases hk0 : k = 0
      · subst hk0
        rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μN _) (measure_ne_top _ _)]
        change μN.real (f ⁻¹' {0}) = Ber((1 : ℕ), 0, p).real {0}
        have hpre : f ⁻¹' {0} =
            ((Finset.univ.filter fun j : Fin N ↦ ¬ j.val < K : Finset (Fin N)) :
              Set (Fin N)) := by
          ext j; simp [f]
        have hcard_ge : #(Finset.univ.filter fun j : Fin N ↦ ¬ j.val < K) = N - K := by
          have hdisj : Disjoint (Finset.univ.filter fun j : Fin N ↦ j.val < K)
              (Finset.univ.filter fun j : Fin N ↦ ¬ j.val < K) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
          have hunion : (Finset.univ.filter fun j : Fin N ↦ j.val < K) ∪
              (Finset.univ.filter fun j : Fin N ↦ ¬ j.val < K) = Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_true_intro (Classical.em _)
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum
          omega
        rw [hpre, Finset.uniformOn_univ_real_finset, hcard_ge, Fintype.card_fin,
          bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl,
          hp, Nat.cast_sub hK]
        have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
        field_simp [hN_ne]
      · have hpre : f ⁻¹' {k} = ∅ := by
          ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, f]
          split_ifs <;> omega
        rw [hpre, measure_empty, bernoulliMeasure_apply_of_notMem_of_notMem p
          (measurableSet_singleton k) (Ne.symm hk1) (Ne.symm hk0)]
  let πμ : Measure (Fin n → Fin N) := Measure.pi fun _ : Fin n ↦ μN
  have hpi_unif : πμ = uniformOn (Set.univ : Set (Fin n → Fin N)) := by
    apply Measure.ext_of_singleton
    intro σ
    have hsing : ({σ} : Set (Fin n → Fin N)) =
        Set.univ.pi fun i : Fin n ↦ ({σ i} : Set (Fin N)) := by
      ext τ; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    have hμN : ∀ i : Fin n, μN {σ i} = (N : ℝ≥0∞)⁻¹ := fun i ↦ by
      dsimp only [μN]
      rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
      simp
    simp_rw [hμN, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
    rw [← hsing, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp [Finset.card_univ, Fintype.card_fin]
  have hind : iIndepFun (fun (i : Fin n) (σ : Fin n → Fin N) ↦ f (σ i)) πμ := by
    have hpi : iIndepFun (fun (i : Fin n) (σ : Fin n → Fin N) ↦ σ i) πμ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    simpa [Function.comp_def] using hpi.comp (fun _ ↦ f) (fun _ ↦ Measurable.of_discrete)
  have hcoord : ∀ i : Fin n, HasLaw (fun σ : Fin n → Fin N ↦ f (σ i)) Ber((1 : ℕ), 0, p) πμ :=
    fun i ↦ hber_law.comp (measurePreserving_eval (fun _ : Fin n ↦ μN) i).hasLaw
  have hsum_bin : HasLaw (fun σ : Fin n → Fin N ↦ ∑ i : Fin n, f (σ i)) Bin(n, p) πμ := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hcoord
  rw [integral_map Measurable.of_discrete.aemeasurable
      (integrable_map_cast_binomial φ).aestronglyMeasurable,
    ← hsum_bin.map_eq,
    integral_map hsum_bin.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    hpi_unif, ← Finset.coe_univ, Finset.integral_uniformOn_finset Finset.univ]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f, hypergeometricInd]
  split_ifs <;> simp

/-- **Convex order domination of `hypergeometricMeasure` by `Bin(n, K / N)`**: for any
`K ≤ N`, `n ≤ N`, `p : unitInterval` with `(p : ℝ) = (K : ℝ) / N`, and any function `φ : ℝ → ℝ`
convex on `[0, n]`, `∫ x, φ x ∂((hypergeometricMeasure N K n).map Nat.cast) ≤
  ∫ x, φ x ∂Bin(ℝ, n, p)`. -/
theorem integral_map_cast_hypergeometricMeasure_le_binomial
    {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) {p : unitInterval} (hp : (p : ℝ) = (K : ℝ) / N)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc (0 : ℝ) n) φ) :
    ∫ x, φ x ∂((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) ≤
      ∫ x, φ x ∂Bin(ℝ, n, p) := by
  by_cases hN : N = 0
  · subst N
    have hK0 : K = 0 := Nat.le_zero.mp hK
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst K; subst n
    have hp0 : p = 0 := Subtype.ext (by simp [hp])
    subst hp0
    simp
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  rw [integral_map_cast_hypergeometricMeasure_eq_powersetCard hK φ,
    ← sum_perm_hypergeometricInd_eq hn φ,
    ← sum_withReplacement_hypergeometricInd_eq_integral_binomial hK hN_pos hp φ]
  exact ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_castLE
    hφ hn (hypergeometricInd K) fun w hw ↦ sum_weighted_hypergeometricInd_mem_Icc w hw

/-- **Binomial MGF majorant for `hypergeometricMeasure`**: for all `K ≤ N`, `n ≤ N`,
`p : unitInterval` with `(p : ℝ) = (K : ℝ) / N`, and all real tilts `t : ℝ`,
`mgf id ((hypergeometricMeasure N K n).map Nat.cast) t ≤ mgf id Bin(ℝ, n, p) t`. -/
theorem mgf_id_map_cast_hypergeometricMeasure_le_binomial
    {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) {p : unitInterval} (hp : (p : ℝ) = (K : ℝ) / N)
    (t : ℝ) :
    mgf id ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) t ≤
      mgf id Bin(ℝ, n, p) t := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (t * x)
  have hφ_univ : ConvexOn ℝ Set.univ φ := by
    have hcomp : φ = Real.exp ∘ (fun x : ℝ ↦ t * x) := rfl
    rw [hcomp]
    exact convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ t)
  have hφ : ConvexOn ℝ (Set.Icc (0 : ℝ) n) φ :=
    hφ_univ.subset (Set.subset_univ _) (convex_Icc (0 : ℝ) n)
  simpa [mgf, φ] using integral_map_cast_hypergeometricMeasure_le_binomial hK hn hp hφ

/-- **Poissonian MGF majorant for `hypergeometricMeasure` across all `t : ℝ`**: for all `K ≤ N`,
`n ≤ N`, and all real tilts `t : ℝ`, with mean `μ = (K : ℝ) * n / N`,
`mgf id ((hypergeometricMeasure N K n).map Nat.cast) t ≤ Real.exp (μ * (Real.exp t - 1))`. -/
theorem mgf_id_map_cast_hypergeometricMeasure_le_exp
    {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (t : ℝ) :
    mgf id ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) t ≤
      Real.exp (((K : ℝ) * n / N) * (Real.exp t - 1)) := by
  let p : unitInterval := ⟨(K : ℝ) / N, div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (Nat.cast_le.mpr hK) (Nat.cast_nonneg N)⟩
  have hbin := mgf_id_map_cast_hypergeometricMeasure_le_binomial hK hn (p := p) rfl t
  have hexp := ProbabilityTheory.mgf_id_map_cast_binomial_le_exp n p t
  have hmean : (p : ℝ) * n = (K : ℝ) * n / N := by
    change (K : ℝ) / N * n = (K : ℝ) * n / N
    exact div_mul_eq_mul_div _ _ _
  rw [hmean] at hexp
  exact hbin.trans hexp

end ConvexAndMGF

/-! ### Multiplicative Chernoff upper- and lower-tail bounds on `hypergeometricMeasure` -/

section TailBounds

private lemma measureReal_map_cast_ge_eq (N K n : ℕ) (a : ℝ) :
    ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)).real {x : ℝ | a ≤ x} =
      (hypergeometricMeasure N K n).real {k : ℕ | a ≤ (k : ℝ)} := by
  rw [show ({x : ℝ | a ≤ x} : Set ℝ) = Set.Ici a from rfl,
    map_measureReal_apply (Measurable.of_discrete) measurableSet_Ici]
  rfl

private lemma measureReal_map_cast_le_eq (N K n : ℕ) (a : ℝ) :
    ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)).real {x : ℝ | x ≤ a} =
      (hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ a} := by
  rw [show ({x : ℝ | x ≤ a} : Set ℝ) = Set.Iic a from rfl,
    map_measureReal_apply (Measurable.of_discrete) measurableSet_Iic]
  rfl

private lemma hypergeometricMeasure_eq_dirac_zero_of_mean_eq_zero {N K n : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) (hμ : (K : ℝ) * n / N = 0) :
    hypergeometricMeasure N K n = Measure.dirac 0 := by
  by_cases hN : N = 0
  · subst N
    have hK0 : K = 0 := Nat.le_zero.mp hK
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst K; subst n
    exact hypergeometricMeasure_zero_sample (le_refl 0)
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hKn : (K : ℝ) * n = 0 := (div_eq_zero_iff.mp hμ).resolve_right hN_ne
    rcases mul_eq_zero.mp hKn with hK0 | hn0
    · have hK' : K = 0 := Nat.cast_eq_zero.mp hK0
      subst K
      exact hypergeometricMeasure_eq_dirac_of_support hK hn (by omega)
    · have hn' : n = 0 := Nat.cast_eq_zero.mp hn0
      subst n
      exact hypergeometricMeasure_zero_sample hK

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound for `hypergeometricMeasure`**: for
`K ≤ N`, `n ≤ N`, and `δ ≥ 0`, with `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (1 + δ) * μ ≤ (k : ℝ)} ≤ exp (-μ * bennettRate δ)`. -/
theorem hypergeometricMeasure_real_ge_one_add_mul_le_exp_bennettRate
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    (hypergeometricMeasure N K n).real {k : ℕ | (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * bennettRate δ) := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K n) :=
    isProbabilityMeasure_hypergeometricMeasure hK hn
  let ν := (hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)
  let μ : ℝ := (K : ℝ) * n / N
  have h1d : 0 < 1 + δ := by linarith
  let t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν :=
    integrable_map_cast_hypergeometricMeasure _ N K n
  rw [← measureReal_map_cast_ge_eq]
  calc
    ν.real {x : ℝ | (1 + δ) * μ ≤ x}
        ≤ Real.exp (-t * ((1 + δ) * μ)) * mgf id ν t :=
          measure_ge_le_exp_mul_mgf ((1 + δ) * μ) ht hint
    _ ≤ Real.exp (-t * ((1 + δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
          gcongr
          exact mgf_id_map_cast_hypergeometricMeasure_le_exp hK hn t
    _ = Real.exp (-μ * bennettRate δ) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [t]
          rw [Real.exp_log h1d, bennettRate_def]
          ring

/-- **Upper-tail Bernstein rational multiplicative Chernoff bound for `hypergeometricMeasure`**:
for `K ≤ N`, `n ≤ N`, and `δ ≥ 0`, with `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (1 + δ) * μ ≤ (k : ℝ)} ≤
  exp (-μ * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem hypergeometricMeasure_real_ge_one_add_mul_le_exp_bernstein
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    (hypergeometricMeasure N K n).real {k : ℕ | (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  refine (hypergeometricMeasure_real_ge_one_add_mul_le_exp_bennettRate hK hn hδ).trans ?_
  let μ : ℝ := (K : ℝ) * n / N
  have hμ : 0 ≤ μ := by positivity
  have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hδ) hμ
  have halg : μ * (δ ^ 2 / (2 * (1 + δ / 3))) = μ * δ ^ 2 / (2 + 2 * δ / 3) := by
    have hden1 : (2 * (1 + δ / 3) : ℝ) ≠ 0 := by positivity
    have hden2 : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
    field_simp [hden1, hden2]
  rw [halg] at hrate
  refine Real.exp_le_exp.mpr ?_
  have hneg : -(μ * δ ^ 2 / (2 + 2 * δ / 3)) = -μ * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  linarith

/-- **Upper-tail rational multiplicative Chernoff bound for `hypergeometricMeasure`**: for
`K ≤ N`, `n ≤ N`, and `δ ≥ 0`, with `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (1 + δ) * μ ≤ (k : ℝ)} ≤
  exp (-μ * δ ^ 2 / (2 + δ))`. -/
theorem hypergeometricMeasure_real_ge_one_add_mul_le_exp
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    (hypergeometricMeasure N K n).real {k : ℕ | (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / (2 + δ)) := by
  refine (hypergeometricMeasure_real_ge_one_add_mul_le_exp_bernstein hK hn hδ).trans ?_
  let μ : ℝ := (K : ℝ) * n / N
  have hμ : 0 ≤ μ := by positivity
  have hdiv : μ * δ ^ 2 / (2 + δ) ≤ μ * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(μ * δ ^ 2 / (2 + 2 * δ / 3)) = -μ * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(μ * δ ^ 2 / (2 + δ)) = -μ * δ ^ 2 / (2 + δ) := by ring
  linarith

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for `hypergeometricMeasure`**: for
`K ≤ N`, `n ≤ N`, and `δ ∈ [0, 1]`, with `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (1 + δ) * μ ≤ (k : ℝ)} ≤
  exp (-μ * δ ^ 2 / 3)`. -/
theorem hypergeometricMeasure_real_ge_one_add_mul_le_exp_div_three
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (hypergeometricMeasure N K n).real {k : ℕ | (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 3) := by
  refine (hypergeometricMeasure_real_ge_one_add_mul_le_exp hK hn hδ0).trans ?_
  let μ : ℝ := (K : ℝ) * n / N
  have hμ : 0 ≤ μ := by positivity
  have hdiv : μ * δ ^ 2 / 3 ≤ μ * δ ^ 2 / (2 + δ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(μ * δ ^ 2 / (2 + δ)) = -μ * δ ^ 2 / (2 + δ) := by ring
  have h2 : -(μ * δ ^ 2 / 3) = -μ * δ ^ 2 / 3 := by ring
  linarith

/-- **Exact threshold form of the hypergeometric Chernoff upper-tail bound**: for `K ≤ N`,
`n ≤ N`, and any `ϑ ≥ μ` where `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | ϑ ≤ (k : ℝ)} ≤ exp (-(ϑ - μ) ^ 2 / (ϑ + μ))`,
handling `μ = 0` and `ϑ = μ = 0` cleanly. -/
theorem hypergeometricMeasure_real_ge_le_exp
    {N K n : ℕ} {ϑ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hϑ : (K : ℝ) * n / N ≤ ϑ) :
    (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
      Real.exp (-(ϑ - (K : ℝ) * n / N) ^ 2 / (ϑ + (K : ℝ) * n / N)) := by
  set μ : ℝ := (K : ℝ) * n / N
  have hμ_nn : 0 ≤ μ := by positivity
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · have hμ0' : μ = 0 := hμ0.symm
    have hdirac := hypergeometricMeasure_eq_dirac_zero_of_mean_eq_zero hK hn hμ0'
    rcases (show 0 ≤ ϑ by linarith).eq_or_lt with hϑ0 | hϑ_pos
    · rw [← hϑ0, hμ0']
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        add_zero, zero_div, Real.exp_zero]
      let _ : IsProbabilityMeasure (hypergeometricMeasure N K n) :=
        isProbabilityMeasure_hypergeometricMeasure hK hn
      exact measureReal_le_one
    · rw [hdirac, measureReal_def, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
      have hnot : (0 : ℕ) ∉ {k : ℕ | ϑ ≤ (k : ℝ)} := by simpa using hϑ_pos
      simp [Set.indicator_of_notMem hnot, (Real.exp_pos _).le]
  · let δ : ℝ := (ϑ - μ) / μ
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hϑ) hμ_pos.le
    have hthresh : (1 + δ) * μ = ϑ := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
      ring
    have hbound := hypergeometricMeasure_real_ge_one_add_mul_le_exp hK hn hδ
    rw [hthresh] at hbound
    refine hbound.trans_eq ?_
    congr 1
    have hsum_pos : 0 < ϑ + μ := by linarith
    dsimp only [δ]
    field_simp [hμ_pos.ne', hsum_pos.ne']
    ring

/-- **Lower-tail Bennett-rate multiplicative Chernoff bound for `hypergeometricMeasure`**: for
`K ≤ N`, `n ≤ N`, and `δ ∈ [0, 1)`, with `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (k : ℝ) ≤ (1 - δ) * μ} ≤ exp (-μ * bennettRate (-δ))`. -/
theorem hypergeometricMeasure_real_le_one_sub_mul_le_exp_bennettRate
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N)} ≤
      Real.exp (-((K : ℝ) * n / N) * bennettRate (-δ)) := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K n) :=
    isProbabilityMeasure_hypergeometricMeasure hK hn
  let ν := (hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)
  let μ : ℝ := (K : ℝ) * n / N
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  let t : ℝ := Real.log (1 - δ)
  have ht : t ≤ 0 := Real.log_nonpos h1d.le (by linarith)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν :=
    integrable_map_cast_hypergeometricMeasure _ N K n
  rw [← measureReal_map_cast_le_eq]
  calc
    ν.real {x : ℝ | x ≤ (1 - δ) * μ}
        ≤ Real.exp (-t * ((1 - δ) * μ)) * mgf id ν t :=
          measure_le_le_exp_mul_mgf ((1 - δ) * μ) ht hint
    _ ≤ Real.exp (-t * ((1 - δ) * μ)) * Real.exp (μ * (Real.exp t - 1)) := by
          gcongr
          exact mgf_id_map_cast_hypergeometricMeasure_le_exp hK hn t
    _ = Real.exp (-μ * bennettRate (-δ)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [t]
          have harg : 1 + -δ = 1 - δ := (sub_eq_add_neg 1 δ).symm
          rw [Real.exp_log h1d, bennettRate_def (-δ), harg]
          ring

/-- **Zero-hit lower-tail bound for `hypergeometricMeasure`**: for `K ≤ N` and `n ≤ N`, with
`μ = (K : ℝ) * n / N`, `(hypergeometricMeasure N K n).real {k | (k : ℝ) ≤ 0} ≤ exp (-μ)`. -/
theorem hypergeometricMeasure_real_le_zero_le_exp_neg
    {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) :
    (hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ 0} ≤
      Real.exp (-((K : ℝ) * n / N)) := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K n) :=
    isProbabilityMeasure_hypergeometricMeasure hK hn
  let ν := (hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)
  let μ : ℝ := (K : ℝ) * n / N
  rw [← measureReal_map_cast_le_eq]
  have hstep : ∀ m : ℕ, ν.real {x : ℝ | x ≤ 0} ≤ Real.exp (μ * (Real.exp (-(m : ℝ)) - 1)) := by
    intro m
    have hm : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-(m : ℝ) * x)) ν :=
      integrable_map_cast_hypergeometricMeasure _ N K n
    calc
      ν.real {x : ℝ | x ≤ 0}
          ≤ Real.exp (-(-(m : ℝ)) * 0) * mgf id ν (-(m : ℝ)) :=
            measure_le_le_exp_mul_mgf 0 hm hint
      _ ≤ 1 * Real.exp (μ * (Real.exp (-(m : ℝ)) - 1)) := by
            rw [mul_zero, Real.exp_zero]
            gcongr
            exact mgf_id_map_cast_hypergeometricMeasure_le_exp hK hn (-(m : ℝ))
      _ = Real.exp (μ * (Real.exp (-(m : ℝ)) - 1)) := one_mul _
  have hexp0 : Filter.Tendsto (fun m : ℕ ↦ Real.exp (-(m : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlin : Filter.Tendsto (fun m : ℕ ↦ μ * (Real.exp (-(m : ℝ)) - 1))
      Filter.atTop (nhds (-μ)) := by
    have h := (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul μ
    rwa [show μ * ((0 : ℝ) - 1) = -μ by ring] at h
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hlin)
    (Filter.Eventually.of_forall hstep)

/-- **Universal quadratic lower-tail multiplicative Chernoff bound for `hypergeometricMeasure`**:
for `K ≤ N`, `n ≤ N`, and *every* `δ ≥ 0`, with `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (k : ℝ) ≤ (1 - δ) * μ} ≤ exp (-μ * δ ^ 2 / 2)`. -/
theorem hypergeometricMeasure_real_le_one_sub_mul_le_exp
    {N K n : ℕ} {δ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    (hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 2) := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K n) :=
    isProbabilityMeasure_hypergeometricMeasure hK hn
  set μ : ℝ := (K : ℝ) * n / N
  have hμ : 0 ≤ μ := by positivity
  rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
  · refine (hypergeometricMeasure_real_le_one_sub_mul_le_exp_bennettRate hK hn hδ hδ_lt).trans ?_
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ hδ_lt) hμ
    refine Real.exp_le_exp.mpr ?_
    have halg : -(μ * (δ ^ 2 / 2)) = -μ * δ ^ 2 / 2 := by ring
    linarith
  · simp only [sub_self, zero_mul, one_pow, mul_one]
    exact (hypergeometricMeasure_real_le_zero_le_exp_neg hK hn).trans
      (Real.exp_le_exp.mpr (by linarith))
  · rcases hμ.eq_or_lt with hμ0 | hμ_pos
    · rw [← hμ0]
      simp only [mul_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hneg : (1 - δ) * μ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hδ_gt) hμ_pos
      have hempty : {k : ℕ | (k : ℝ) ≤ (1 - δ) * μ} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le

/-- **Threshold form of the hypergeometric Chernoff lower-tail bound**: for `K ≤ N`, `n ≤ N`, and
`ϑ ≤ μ` where `μ = (K : ℝ) * n / N`,
`(hypergeometricMeasure N K n).real {k | (k : ℝ) ≤ ϑ} ≤ exp (-(μ - ϑ) ^ 2 / (2 * μ))`. -/
theorem hypergeometricMeasure_real_le_le_exp
    {N K n : ℕ} {ϑ : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hϑ : ϑ ≤ (K : ℝ) * n / N) :
    (hypergeometricMeasure N K n).real {k : ℕ | (k : ℝ) ≤ ϑ} ≤
      Real.exp (-((K : ℝ) * n / N - ϑ) ^ 2 / (2 * ((K : ℝ) * n / N))) := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K n) :=
    isProbabilityMeasure_hypergeometricMeasure hK hn
  set μ : ℝ := (K : ℝ) * n / N
  have hμ_nn : 0 ≤ μ := by positivity
  rcases hμ_nn.eq_or_lt with hμ0 | hμ_pos
  · rw [← hμ0]
    simp only [mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · let δ : ℝ := (μ - ϑ) / μ
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hϑ) hμ_pos.le
    have hthresh : (1 - δ) * μ = ϑ := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
      ring
    have hbound := hypergeometricMeasure_real_le_one_sub_mul_le_exp hK hn hδ
    rw [hthresh] at hbound
    refine hbound.trans_eq ?_
    congr 1
    dsimp only [δ]
    field_simp [hμ_pos.ne']
    ring

end TailBounds

end TauCeti.Probability

/-! ### `HasLaw` transfers for hypergeometric random variables -/

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

section HasLawTransfers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {N K n : ℕ}

/-- Every real exponential moment of a hypergeometric random variable is `P`-integrable. -/
theorem integrable_exp_mul_natCast_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * (X ω : ℝ))) P := by
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ))
      ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ))
        (hypergeometricMeasure N K n)).fun_comp hX
  rw [← Function.comp_def (fun x : ℝ ↦ Real.exp (t * x)),
    ← integrable_map_measure (by fun_prop) hcast.aemeasurable, hcast.map_eq]
  exact integrable_map_cast_hypergeometricMeasure (fun x : ℝ ↦ Real.exp (t * x)) N K n

/-- **Poissonian MGF majorant for hypergeometric random variables**: if `X` has law
`hypergeometricMeasure N K n` under `P` with `K ≤ N` and `n ≤ N`, then for all `t : ℝ`,
`mgf (fun ω ↦ (X ω : ℝ)) P t ≤ exp (((K : ℝ) * n / N) * (exp t - 1))`. -/
theorem mgf_natCast_le_exp_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) (hK : K ≤ N) (hn : n ≤ N) (t : ℝ) :
    mgf (fun ω ↦ (X ω : ℝ)) P t ≤ Real.exp (((K : ℝ) * n / N) * (Real.exp t - 1)) := by
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ))
      ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ))
        (hypergeometricMeasure N K n)).fun_comp hX
  have heq : mgf (fun ω ↦ (X ω : ℝ)) P t =
      mgf id ((hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) t := by
    rw [← hcast.map_eq]
    exact (congrFun (mgf_id_map hcast.aemeasurable) t).symm
  exact heq ▸ mgf_id_map_cast_hypergeometricMeasure_le_exp hK hn t

/-- Upper-tail Bennett-rate multiplicative Chernoff bound for
`HasLaw X (hypergeometricMeasure N K n) P`. -/
theorem measureReal_ge_one_add_mul_le_exp_bennettRate_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {δ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((K : ℝ) * n / N) ≤ (X ω : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * bennettRate δ) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_ge_one_add_mul_le_exp_bennettRate hK hn hδ

/-- Upper-tail Bernstein rational multiplicative Chernoff bound for
`HasLaw X (hypergeometricMeasure N K n) P`. -/
theorem measureReal_ge_one_add_mul_le_exp_bernstein_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {δ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((K : ℝ) * n / N) ≤ (X ω : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_ge_one_add_mul_le_exp_bernstein hK hn hδ

/-- Upper-tail rational multiplicative Chernoff bound for
`HasLaw X (hypergeometricMeasure N K n) P`. -/
theorem measureReal_ge_one_add_mul_le_exp_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {δ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((K : ℝ) * n / N) ≤ (X ω : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / (2 + δ)) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_ge_one_add_mul_le_exp hK hn hδ

/-- Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for
`HasLaw X (hypergeometricMeasure N K n) P` (`δ ∈ [0, 1]`). -/
theorem measureReal_ge_one_add_mul_le_exp_div_three_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {δ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((K : ℝ) * n / N) ≤ (X ω : ℝ)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 3) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * ((K : ℝ) * n / N) ≤ (k : ℝ))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_ge_one_add_mul_le_exp_div_three hK hn hδ0 hδ1

/-- Exact threshold form of the hypergeometric Chernoff upper-tail bound for
`HasLaw X (hypergeometricMeasure N K n) P` (`(K : ℝ) * n / N ≤ ϑ`). -/
theorem measureReal_ge_le_exp_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {ϑ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hϑ : (K : ℝ) * n / N ≤ ϑ) :
    P.real {ω | ϑ ≤ (X ω : ℝ)} ≤
      Real.exp (-(ϑ - (K : ℝ) * n / N) ^ 2 / (ϑ + (K : ℝ) * n / N)) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ ϑ ≤ (k : ℝ)) MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_ge_le_exp hK hn hϑ

/-- Lower-tail Bennett-rate multiplicative Chernoff bound for
`HasLaw X (hypergeometricMeasure N K n) P` (`δ ∈ [0, 1)`). -/
theorem measureReal_le_one_sub_mul_le_exp_bennettRate_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {δ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N)} ≤
      Real.exp (-((K : ℝ) * n / N) * bennettRate (-δ)) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_le_one_sub_mul_le_exp_bennettRate hK hn hδ0 hδ1

/-- Universal quadratic lower-tail multiplicative Chernoff bound for
`HasLaw X (hypergeometricMeasure N K n) P` (`0 ≤ δ`). -/
theorem measureReal_le_one_sub_mul_le_exp_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {δ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hδ : 0 ≤ δ) :
    P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N)} ≤
      Real.exp (-((K : ℝ) * n / N) * δ ^ 2 / 2) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ (1 - δ) * ((K : ℝ) * n / N))
    MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_le_one_sub_mul_le_exp hK hn hδ

/-- Threshold form of the hypergeometric Chernoff lower-tail bound for
`HasLaw X (hypergeometricMeasure N K n) P` (`ϑ ≤ (K : ℝ) * n / N`). -/
theorem measureReal_le_le_exp_of_hypergeometricMeasure
    (hX : HasLaw X (hypergeometricMeasure N K n) P) {ϑ : ℝ}
    (hK : K ≤ N) (hn : n ≤ N) (hϑ : ϑ ≤ (K : ℝ) * n / N) :
    P.real {ω | (X ω : ℝ) ≤ ϑ} ≤
      Real.exp (-((K : ℝ) * n / N - ϑ) ^ 2 / (2 * ((K : ℝ) * n / N))) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) ≤ ϑ) MeasurableSet.of_discrete]
  exact hypergeometricMeasure_real_le_le_exp hK hn hϑ

end HasLawTransfers

end ProbabilityTheory.HasLaw

/-! ### Non-vacuity and sharpness witnesses -/

namespace TauCeti.Probability

section Witnesses

/-- **Non-vacuity and rate-hierarchy witness on `hypergeometricMeasure 6 3 4`**: on `[Nontrivial ℕ]`
and `[Nontrivial (Fin 6)]`, sampling `n = 4` elements without replacement from a population of size
`N = 6` with `K = 3` marked elements yields a `HasLaw` witness on uniform `4`-subsets with mean
`μ = 2`, exact upper-tail mass `1 / 5 ∈ (0, 1)` at `δ = 1 / 2` (`ϑ = 3`) strictly ordered below
the Bennett, Bernstein, `2 + δ` threshold, and `δ ^ 2 / 3` upper bounds, and exact lower-tail mass
`1 / 5 ∈ (0, 1)` at `δ = 1 / 2` strictly ordered below the Bennett and quadratic lower bounds. -/
theorem exists_nontrivial_hypergeometric_chernoff_witness :
    Nontrivial ℕ ∧ Nontrivial (Fin 6) ∧
      HasLaw (fun u : Finset (Fin 6) ↦ #(u ∩ ({0, 1, 2} : Finset (Fin 6))))
        (hypergeometricMeasure 6 3 4)
        (uniformOn ((Finset.univ : Finset (Fin 6)).powersetCard 4 : Set (Finset (Fin 6)))) ∧
      (3 : ℝ) * 4 / 6 = 2 ∧
      (hypergeometricMeasure 6 3 4).real {k : ℕ | (1 + 1 / 2) * ((3 : ℝ) * 4 / 6) ≤ (k : ℝ)} =
        1 / 5 ∧
      0 < (hypergeometricMeasure 6 3 4).real
        {k : ℕ | (1 + 1 / 2) * ((3 : ℝ) * 4 / 6) ≤ (k : ℝ)} ∧
      (hypergeometricMeasure 6 3 4).real {k : ℕ | (1 + 1 / 2) * ((3 : ℝ) * 4 / 6) ≤ (k : ℝ)} <
        Real.exp (-((3 : ℝ) * 4 / 6) * bennettRate (1 / 2)) ∧
      Real.exp (-((3 : ℝ) * 4 / 6) * bennettRate (1 / 2)) <
        Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / (2 + 2 * (1 / 2) / 3)) ∧
      Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / (2 + 2 * (1 / 2) / 3)) <
        Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / (2 + 1 / 2)) ∧
      Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / (2 + 1 / 2)) <
        Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / 3) ∧
      Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / 3) < 1 ∧
      (hypergeometricMeasure 6 3 4).real {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((3 : ℝ) * 4 / 6)} =
        1 / 5 ∧
      (hypergeometricMeasure 6 3 4).real {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((3 : ℝ) * 4 / 6)} <
        Real.exp (-((3 : ℝ) * 4 / 6) * bennettRate (-(1 / 2))) ∧
      Real.exp (-((3 : ℝ) * 4 / 6) * bennettRate (-(1 / 2))) <
        Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / 2) ∧
      Real.exp (-((3 : ℝ) * 4 / 6) * (1 / 2) ^ 2 / 2) < 1 := by
  let _ : IsProbabilityMeasure (hypergeometricMeasure 6 3 4) :=
    isProbabilityMeasure_hypergeometricMeasure (by omega) (by omega)
  have hmean : (3 : ℝ) * 4 / 6 = 2 := by norm_num
  have hlaw : HasLaw (fun u : Finset (Fin 6) ↦ #(u ∩ ({0, 1, 2} : Finset (Fin 6))))
      (hypergeometricMeasure 6 3 4)
      (uniformOn ((Finset.univ : Finset (Fin 6)).powersetCard 4 : Set (Finset (Fin 6)))) := by
    have h := Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin 6))
      ({0, 1, 2} : Finset (Fin 6)) 4
    have hcard1 : #(Finset.univ : Finset (Fin 6)) = 6 := by decide
    have hcard2 : #((Finset.univ : Finset (Fin 6)) ∩ ({0, 1, 2} : Finset (Fin 6))) = 3 := by
      decide
    rw [hcard1, hcard2] at h
    exact ⟨Set.aemeasurable_uniformOn _ _, h⟩
  have hae : ∀ᵐ k ∂(hypergeometricMeasure 6 3 4), k ≤ 3 ∧ k ≤ 4 ∧ 4 - k ≤ 6 - 3 := by
    rw [ae_iff_of_countable]
    intro k hk
    exact (hypergeometricMeasure_singleton_ne_zero_iff (by omega) k).mp hk
  have hup_val : (hypergeometricMeasure 6 3 4).real
      {k : ℕ | (1 + 1 / 2) * ((3 : ℝ) * 4 / 6) ≤ (k : ℝ)} = 1 / 5 := by
    rw [hmean]
    have hcongr : ({k : ℕ | (1 + 1 / 2) * (2 : ℝ) ≤ (k : ℝ)} : Set ℕ) =ᵐ[hypergeometricMeasure
        6 3 4] ({3} : Set ℕ) := by
      filter_upwards [hae] with k hk
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hge ↦ ?_, fun h ↦ by subst h; norm_num⟩
      have hk3 : 3 ≤ k := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (k : ℝ))
      omega
    rw [measureReal_congr hcongr, hypergeometricMeasure_real_singleton (by omega) 3]
    norm_num [Nat.choose]
  have hlow_val : (hypergeometricMeasure 6 3 4).real
      {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((3 : ℝ) * 4 / 6)} = 1 / 5 := by
    rw [hmean]
    have hcongr : ({k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * (2 : ℝ)} : Set ℕ) =ᵐ[hypergeometricMeasure 6
        3 4] ({1} : Set ℕ) := by
      filter_upwards [hae] with k hk
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hle ↦ ?_, fun h ↦ by subst h; norm_num⟩
      have hk1 : k ≤ 1 := by exact_mod_cast (by linarith : (k : ℝ) ≤ (1 : ℝ))
      omega
    rw [measureReal_congr hcongr, hypergeometricMeasure_real_singleton (by omega) 1]
    norm_num [Nat.choose]
  have hup_lt_bennett : (1 / 5 : ℝ) < Real.exp (-(2 : ℝ) * bennettRate (1 / 2)) := by
    have hben_lt : bennettRate (1 / 2) < 1 / 2 := by
      rw [bennettRate_def]
      have h32 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
      rw [h32]
      have hlog : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hge : Real.exp (-1 : ℝ) < Real.exp (-(2 : ℝ) * bennettRate (1 / 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h15_exp : (1 / 5 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
      have hexp1 : Real.exp 1 < 5 := by
        have h := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by omega)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith [abs_le.mp h]
      linarith
    exact h15_exp.trans hge
  have hlow_lt_bennett : (1 / 5 : ℝ) < Real.exp (-(2 : ℝ) * bennettRate (-(1 / 2))) := by
    have hrate_lt : bennettRate (-(1 / 2 : ℝ)) < 1 / 2 := by
      rw [bennettRate_def]
      have hhalf : (1 + -(1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [hhalf]
      linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    have hexp_gt : Real.exp (-1 : ℝ) < Real.exp (-(2 : ℝ) * bennettRate (-(1 / 2 : ℝ))) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h15_exp : (1 / 5 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
      have hexp1 : Real.exp 1 < 5 := by
        have h := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by omega)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith [abs_le.mp h]
      linarith
    exact h15_exp.trans hexp_gt
  refine ⟨inferInstance, inferInstance, hlaw, hmean, hup_val, ?_, ?_, ?_, ?_, ?_, ?_,
    hlow_val, ?_, ?_, ?_⟩
  · rw [hup_val]; norm_num
  · rwa [hup_val, hmean]
  · rw [hmean]
    exact ProbabilityTheory.exp_neg_mul_bennettRate_lt_exp_neg_mul_div (by norm_num) (by norm_num)
  · rw [hmean]
    exact Real.exp_lt_exp.mpr (by norm_num)
  · rw [hmean]
    exact Real.exp_lt_exp.mpr (by norm_num)
  · rw [hmean]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  · rwa [hlow_val, hmean]
  · rw [hmean]
    exact ProbabilityTheory.exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two
      (by norm_num) (by norm_num) (by norm_num)
  · rw [hmean]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Sharpness witness for the threshold condition `μ ≤ ϑ`**: on `hypergeometricMeasure 6 3 4`
(with mean `μ = 2`), choosing `ϑ = 1 < 2` violates the Chernoff upper-tail inequality, since the
exact probability is `1` while `exp (-(1 - 2) ^ 2 / (1 + 2)) = exp (-1 / 3) < 1`. -/
theorem exists_hypergeometric_chernoff_threshold_sharpness :
    ∃ (N K n : ℕ) (ϑ : ℝ),
      K ≤ N ∧ n ≤ N ∧ ϑ < (K : ℝ) * n / N ∧
      (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} = 1 ∧
      Real.exp (-(ϑ - (K : ℝ) * n / N) ^ 2 / (ϑ + (K : ℝ) * n / N)) <
        (hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} := by
  have hprob1 : (hypergeometricMeasure 6 3 4).real {k : ℕ | (1 : ℝ) ≤ (k : ℝ)} = 1 := by
    let _ : IsProbabilityMeasure (hypergeometricMeasure 6 3 4) :=
      isProbabilityMeasure_hypergeometricMeasure (by omega) (by omega)
    have hae : ∀ᵐ k ∂(hypergeometricMeasure 6 3 4), k ≤ 3 ∧ k ≤ 4 ∧ 4 - k ≤ 6 - 3 := by
      rw [ae_iff_of_countable]
      intro k hk
      exact (hypergeometricMeasure_singleton_ne_zero_iff (by omega) k).mp hk
    have hcongr : ({k : ℕ | (1 : ℝ) ≤ (k : ℝ)} : Set ℕ) =ᵐ[hypergeometricMeasure 6 3 4]
        Set.univ := by
      filter_upwards [hae] with k hk
      simp only [Set.mem_univ, iff_true]
      have hk1 : 1 ≤ k := by omega
      exact_mod_cast hk1
    rw [measureReal_congr hcongr, probReal_univ]
  refine ⟨6, 3, 4, 1, by omega, by omega, by norm_num, hprob1, ?_⟩
  rw [hprob1, Real.exp_lt_one_iff]
  norm_num

end Witnesses

end TauCeti.Probability
