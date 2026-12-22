module

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Defs

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import Mathlib.Tactic

/-!
# Subsequence Transfer, Uniform Distribution Equivalence, and van der Corput Sequence

This module develops transfer criteria and concrete sequence constructions for inhomogeneous and
homogeneous pair correlations and equidistribution modulo $1$:

- **Rational-to-real subsequence transfer (`Real.tendsto_inhomPairCorrelationCount_of_subseq`,
  `Real.hasInhomPoissonianPairCorrelations_of_subseq`,
  `Real.hasPoissonianPairCorrelation_of_subseq`)**: if $f : \mathbb{N} \to \mathbb{N}$ is strictly
  increasing with $f(k) > 0$ and $f(k + 1) / f(k) \to 1$, and if
  $R_2(x, \gamma, q, f(k)) \to 2 q L$ for every rational $q > 0$, then
  $R_2(x, \gamma, s, N) \to 2 s L$ for every real $s > 0$.
- **Asymptotic distribution vs. equidistribution modulo $1$
  (`Real.hasAsymptoticDistribution_id_iff_isEquidistributedModOne`,
  `Real.not_isEquidistributedModOne_of_hasAsymptoticDistribution_ne`)**: for any sequence
  $x : \mathbb{N} \to \mathbb{R}$ taking values in $[0, 1]$ for $n \ge 1$, $x$ has asymptotic
  distribution function $t \mapsto t$ on $[0, 1]$ if and only if $x$ is equidistributed modulo $1$;
  consequently, any sequence in $[0, 1]$ with an asymptotic distribution function
  $G \neq \mathrm{id}$ on $[0, 1]$ fails to be equidistributed modulo $1$.
- **$1$-indexed binary van der Corput sequence (`Real.vanDerCorputSeq`)**: definition
  $c_n = \phi_2(n - 1) \in [0, 1)$ via the base-$2$ radical inverse, dyadic grid bijection on
  $\{1, \dots, 2^K\}$ (`Real.vanDerCorputSeq_eq_div_two_pow`,
  `Real.exists_vanDerCorputSeq_eq_div_two_pow`, `Real.injOn_vanDerCorputSeq_Icc`), dyadic shell
  shift identity (`Real.vanDerCorputSeq_shell_shift`), uniform elementary-interval discrepancy
  bounds on $\{1, \dots, 2^K\}$ and $\{2^K + 1, \dots, 2^{K+1}\}$
  (`Real.abs_card_filter_vanDerCorputSeq_Icc_sub_le`,
  `Real.abs_card_filter_vanDerCorputSeq_Ioc_sub_le`), equidistribution modulo $1$
  (`Real.isEquidistributedModOne_vanDerCorputSeq`), and uniform asymptotic distribution on $[0, 1]$
  (`Real.hasAsymptoticDistribution_vanDerCorputSeq_id`).

## Main declarations

- `Real.tendsto_inhomPairCorrelationCount_of_subseq`,
  `Real.hasInhomPoissonianPairCorrelations_of_subseq`,
  `Real.hasPoissonianPairCorrelation_of_subseq`: rational-to-real subsequence transfer for pair
  correlation limits.
- `Real.hasAsymptoticDistribution_id_iff_isEquidistributedModOne`,
  `Real.not_isEquidistributedModOne_of_hasAsymptoticDistribution_ne`: equivalence between uniform
  asymptotic distribution on $[0, 1]$ and equidistribution modulo $1$.
- `Real.vanDerCorputSeq`, `Real.vanDerCorputSeq_def`, `Real.vanDerCorputSeq_one`,
  `Real.vanDerCorputSeq_mem_Ico`, `Real.vanDerCorputSeq_nonneg`, `Real.vanDerCorputSeq_lt_one`,
  `Real.vanDerCorputSeq_eq_div_two_pow`, `Real.vanDerCorputSeq_shell_shift`,
  `Real.exists_vanDerCorputSeq_eq_div_two_pow`, `Real.injOn_vanDerCorputSeq_Icc`,
  `Real.abs_card_filter_vanDerCorputSeq_Icc_sub_le`,
  `Real.abs_card_filter_vanDerCorputSeq_Ioc_sub_le`,
  `Real.isEquidistributedModOne_vanDerCorputSeq`,
  `Real.hasAsymptoticDistribution_vanDerCorputSeq_id`: $1$-indexed binary van der Corput sequence,
  dyadic shell structure, discrepancy bounds, and equidistribution.

## References

* Manuel Hauke, Agamemnon Zafeiropoulos, *On inhomogeneous Poissonian pair correlations*,
  arXiv:2404.16542 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-! ### Rational-to-real subsequence transfer -/

private noncomputable def rawPairCount (x : ℕ → ℝ) (γ r : ℝ) (M : ℕ) : ℕ :=
  ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
    p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ r).card

private lemma inhomPairCorrelationCount_eq_rawPairCount_div (x : ℕ → ℝ) (γ s : ℝ) (M : ℕ) :
    inhomPairCorrelationCount x γ s M = (rawPairCount x γ (s / (M : ℝ)) M : ℝ) / (M : ℝ) := by
  rw [inhomPairCorrelationCount_def, rawPairCount]

private lemma rawPairCount_mono_left (x : ℕ → ℝ) (γ : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (M : ℕ) :
    rawPairCount x γ r₁ M ≤ rawPairCount x γ r₂ M := by
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans hr⟩

private lemma rawPairCount_mono_right (x : ℕ → ℝ) (γ r : ℝ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    rawPairCount x γ r M₁ ≤ rawPairCount x γ r M₂ := by
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
  have hsub := Finset.Icc_subset_Icc_right (a := 1) hM
  exact ⟨⟨hsub hp.1.1, hsub hp.1.2⟩, hp.2⟩

/-- Rational-to-real subsequence transfer for pair correlations: if $f : \mathbb{N} \to \mathbb{N}$
is strictly increasing with $f(k) > 0$ and $f(k + 1) / f(k) \to 1$, and if
$R_2(x, \gamma, q, f(k)) \to 2 q L$ for all rational $q > 0$, then $R_2(x, \gamma, s, N) \to 2 s L$
for all real $s > 0$. -/
theorem tendsto_inhomPairCorrelationCount_of_subseq (x : ℕ → ℝ) (γ L : ℝ) (f : ℕ → ℕ)
    (hf_mono : StrictMono f) (hf_pos : ∀ k, 0 < f k)
    (hf_ratio : Filter.Tendsto (fun k : ℕ ↦ (f (k + 1) : ℝ) / (f k : ℝ))
      Filter.atTop (nhds 1))
    (hsub : ∀ q : ℚ, 0 < q →
      Filter.Tendsto (fun k : ℕ ↦ inhomPairCorrelationCount x γ (q : ℝ) (f k))
        Filter.atTop (nhds (2 * (q : ℝ) * L))) :
    ∀ s : ℝ, 0 < s →
      Filter.Tendsto (inhomPairCorrelationCount x γ s) Filter.atTop (nhds (2 * s * L)) := by
  intro s hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (s / 2) (ε / (4 * (|L| + 1)))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self s hδ_pos)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_add_of_pos_right s hδ_pos)
  have hq₁_pos_r : (0 : ℝ) < (q₁ : ℝ) := by
    have hδ_le : δ ≤ s / 2 := min_le_left _ _
    linarith
  have hq₁_pos : 0 < q₁ := Rat.cast_pos.mp hq₁_pos_r
  have hq₂_pos : 0 < q₂ := Rat.cast_pos.mp (hs.trans hq₂_gt)
  have hL1 : (0 : ℝ) < |L| + 1 := by positivity
  have hq₁_dist : |2 * (q₁ : ℝ) * L - 2 * s * L| < ε / 2 := by
    have hsub1 : |(q₁ : ℝ) - s| ≤ ε / (4 * (|L| + 1)) :=
      (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩).le.trans (min_le_right _ _)
    have hfac : 2 * (q₁ : ℝ) * L - 2 * s * L = 2 * L * ((q₁ : ℝ) - s) := by ring
    calc
      |2 * (q₁ : ℝ) * L - 2 * s * L|
        = 2 * |L| * |(q₁ : ℝ) - s| := by
          rw [hfac, abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * |L| * (ε / (4 * (|L| + 1))) := by gcongr
      _ = (ε / 2) * (|L| / (|L| + 1)) := by field_simp [hL1.ne']; ring
      _ < ε / 2 := mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one hL1).mpr (lt_add_one _))
  have hq₂_dist : |2 * (q₂ : ℝ) * L - 2 * s * L| < ε / 2 := by
    have hsub2 : |(q₂ : ℝ) - s| ≤ ε / (4 * (|L| + 1)) :=
      (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩).le.trans (min_le_right _ _)
    have hfac : 2 * (q₂ : ℝ) * L - 2 * s * L = 2 * L * ((q₂ : ℝ) - s) := by ring
    calc
      |2 * (q₂ : ℝ) * L - 2 * s * L|
        = 2 * |L| * |(q₂ : ℝ) - s| := by
          rw [hfac, abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * |L| * (ε / (4 * (|L| + 1))) := by gcongr
      _ = (ε / 2) * (|L| / (|L| + 1)) := by field_simp [hL1.ne']; ring
      _ < ε / 2 := mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one hL1).mpr (lt_add_one _))
  let M : ℝ := min (s / (q₁ : ℝ)) ((q₂ : ℝ) / s)
  have hM_gt : 1 < M := lt_min ((one_lt_div hq₁_pos_r).mpr hq₁_lt) ((one_lt_div hs).mpr hq₂_gt)
  have hev_ratio : ∀ᶠ k : ℕ in Filter.atTop, (f (k + 1) : ℝ) / (f k : ℝ) ≤ M :=
    hf_ratio.eventually (Iic_mem_nhds hM_gt)
  let lo : ℕ → ℝ := fun k ↦
    ((f k : ℝ) / (f (k + 1) : ℝ)) * inhomPairCorrelationCount x γ (q₁ : ℝ) (f k)
  let hi : ℕ → ℝ := fun k ↦
    ((f (k + 1) : ℝ) / (f k : ℝ)) * inhomPairCorrelationCount x γ (q₂ : ℝ) (f (k + 1))
  have hlo_lim : Filter.Tendsto lo Filter.atTop (nhds (2 * (q₁ : ℝ) * L)) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (f k : ℝ) / (f (k + 1) : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : (1 : ℝ)⁻¹ = 1 := inv_one
      have hinv' := hf_ratio.inv₀ one_ne_zero
      rw [h1] at hinv'
      refine hinv'.congr fun k ↦ ?_
      rw [inv_div]
    have hmul := hinv.mul (hsub q₁ hq₁_pos)
    rwa [one_mul] at hmul
  have hhi_lim : Filter.Tendsto hi Filter.atTop (nhds (2 * (q₂ : ℝ) * L)) := by
    have hsub2 : Filter.Tendsto (fun k : ℕ ↦ inhomPairCorrelationCount x γ (q₂ : ℝ) (f (k + 1)))
        Filter.atTop (nhds (2 * (q₂ : ℝ) * L)) :=
      (hsub q₂ hq₂_pos).comp (Filter.tendsto_add_atTop_nat 1)
    have hmul := hf_ratio.mul hsub2
    rwa [one_mul] at hmul
  have hev_lo : ∀ᶠ k : ℕ in Filter.atTop, 2 * s * L - ε < lo k :=
    hlo_lim.eventually (Ioi_mem_nhds (by linarith [(abs_lt.mp hq₁_dist).1]))
  have hev_hi : ∀ᶠ k : ℕ in Filter.atTop, hi k < 2 * s * L + ε :=
    hhi_lim.eventually (Iio_mem_nhds (by linarith [(abs_lt.mp hq₂_dist).2]))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hev_ratio.and (hev_lo.and hev_hi))
  refine ⟨f K, fun N hN ↦ ?_⟩
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun m ↦ f m ≤ N
  have hKS : K ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hf_mono.id_le K).trans hN)), hN⟩
  let k : ℕ := S.max' ⟨K, hKS⟩
  have hkK : K ≤ k := Finset.le_max' S K hKS
  have hfkN : f k ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S ⟨K, hKS⟩)).2
  have hNfk1 : N < f (k + 1) := by
    by_contra hle
    push Not at hle
    have hk1S : k + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hf_mono.id_le (k + 1)).trans hle)), hle⟩
    have hle_max : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1S
    omega
  obtain ⟨hratio_k, hlo_k, hhi_k⟩ := hK k hkK
  have fk_pos : (0 : ℝ) < (f k : ℝ) := Nat.cast_pos.mpr (hf_pos k)
  have fk1_pos : (0 : ℝ) < (f (k + 1) : ℝ) := Nat.cast_pos.mpr (hf_pos (k + 1))
  have N_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le fk_pos (by exact_mod_cast hfkN)
  have hq₁_div_le : (q₁ : ℝ) / (f k : ℝ) ≤ s / (N : ℝ) := by
    have hr1 : (f (k + 1) : ℝ) / (f k : ℝ) ≤ s / (q₁ : ℝ) := hratio_k.trans (min_le_left _ _)
    have hmul1 : (q₁ : ℝ) * (f (k + 1) : ℝ) ≤ s * (f k : ℝ) := by
      rw [mul_comm]
      exact (div_le_div_iff₀ fk_pos hq₁_pos_r).mp hr1
    have hdiv1 : (q₁ : ℝ) / (f k : ℝ) ≤ s / (f (k + 1) : ℝ) :=
      (div_le_div_iff₀ fk_pos fk1_pos).mpr hmul1
    have hdiv2 : s / (f (k + 1) : ℝ) ≤ s / (N : ℝ) :=
      div_le_div_of_nonneg_left hs.le N_pos (by exact_mod_cast hNfk1.le)
    exact hdiv1.trans hdiv2
  have hs_div_le : s / (N : ℝ) ≤ (q₂ : ℝ) / (f (k + 1) : ℝ) := by
    have hr2 : (f (k + 1) : ℝ) / (f k : ℝ) ≤ (q₂ : ℝ) / s := hratio_k.trans (min_le_right _ _)
    have hmul2 : s * (f (k + 1) : ℝ) ≤ (q₂ : ℝ) * (f k : ℝ) := by
      rw [mul_comm]
      exact (div_le_div_iff₀ fk_pos hs).mp hr2
    have hdiv1 : s / (N : ℝ) ≤ s / (f k : ℝ) :=
      div_le_div_of_nonneg_left hs.le fk_pos (by exact_mod_cast hfkN)
    have hdiv2 : s / (f k : ℝ) ≤ (q₂ : ℝ) / (f (k + 1) : ℝ) :=
      (div_le_div_iff₀ fk_pos fk1_pos).mpr hmul2
    exact hdiv1.trans hdiv2
  have hlo_le : lo k ≤ inhomPairCorrelationCount x γ s N := by
    have hinv_le : (f k : ℝ) / (f (k + 1) : ℝ) ≤ (f k : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_left fk_pos.le N_pos (by exact_mod_cast hNfk1.le)
    have hcnt1 : lo k ≤ ((f k : ℝ) / (N : ℝ)) * inhomPairCorrelationCount x γ (q₁ : ℝ) (f k) :=
      mul_le_mul_of_nonneg_right hinv_le (inhomPairCorrelationCount_nonneg _ _ _ _)
    have hcnt2 : ((f k : ℝ) / (N : ℝ)) * inhomPairCorrelationCount x γ (q₁ : ℝ) (f k) =
        (rawPairCount x γ ((q₁ : ℝ) / (f k : ℝ)) (f k) : ℝ) / (N : ℝ) := by
      rw [inhomPairCorrelationCount_eq_rawPairCount_div]
      field_simp [fk_pos.ne']
    have hcnt3 : (rawPairCount x γ ((q₁ : ℝ) / (f k : ℝ)) (f k) : ℝ) / (N : ℝ) ≤
        (rawPairCount x γ (s / (N : ℝ)) N : ℝ) / (N : ℝ) := by
      gcongr
      exact (rawPairCount_mono_left x γ hq₁_div_le (f k)).trans
        (rawPairCount_mono_right x γ (s / (N : ℝ)) hfkN)
    rw [inhomPairCorrelationCount_eq_rawPairCount_div]
    linarith
  have hle_hi : inhomPairCorrelationCount x γ s N ≤ hi k := by
    have hcnt1 : (rawPairCount x γ (s / (N : ℝ)) N : ℝ) / (N : ℝ) ≤
        (rawPairCount x γ ((q₂ : ℝ) / (f (k + 1) : ℝ)) (f (k + 1)) : ℝ) / (N : ℝ) := by
      gcongr
      exact (rawPairCount_mono_right x γ (s / (N : ℝ)) hNfk1.le).trans
        (rawPairCount_mono_left x γ hs_div_le (f (k + 1)))
    have hcnt2 : (rawPairCount x γ ((q₂ : ℝ) / (f (k + 1) : ℝ)) (f (k + 1)) : ℝ) / (N : ℝ) =
        ((f (k + 1) : ℝ) / (N : ℝ)) * inhomPairCorrelationCount x γ (q₂ : ℝ) (f (k + 1)) := by
      rw [inhomPairCorrelationCount_eq_rawPairCount_div]
      field_simp [fk1_pos.ne']
    have hrat_le : (f (k + 1) : ℝ) / (N : ℝ) ≤ (f (k + 1) : ℝ) / (f k : ℝ) :=
      div_le_div_of_nonneg_left fk1_pos.le fk_pos (by exact_mod_cast hfkN)
    have hcnt3 :
        ((f (k + 1) : ℝ) / (N : ℝ)) * inhomPairCorrelationCount x γ (q₂ : ℝ) (f (k + 1)) ≤
          hi k :=
      mul_le_mul_of_nonneg_right hrat_le (inhomPairCorrelationCount_nonneg _ _ _ _)
    rw [inhomPairCorrelationCount_eq_rawPairCount_div]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Rational-to-real subsequence transfer for inhomogeneous Poissonian pair correlations ($L = 1$).
-/
theorem hasInhomPoissonianPairCorrelations_of_subseq (x : ℕ → ℝ) (γ : ℝ) (f : ℕ → ℕ)
    (hf_mono : StrictMono f) (hf_pos : ∀ k, 0 < f k)
    (hf_ratio : Filter.Tendsto (fun k : ℕ ↦ (f (k + 1) : ℝ) / (f k : ℝ))
      Filter.atTop (nhds 1))
    (hsub : ∀ q : ℚ, 0 < q →
      Filter.Tendsto (fun k : ℕ ↦ inhomPairCorrelationCount x γ (q : ℝ) (f k))
        Filter.atTop (nhds (2 * (q : ℝ)))) :
    HasInhomPoissonianPairCorrelations x γ := by
  rw [hasInhomPoissonianPairCorrelations_iff]
  simpa only [mul_one] using
    tendsto_inhomPairCorrelationCount_of_subseq x γ 1 f hf_mono hf_pos hf_ratio
      (by simpa only [mul_one] using hsub)

/-- Rational-to-real subsequence transfer for homogeneous Poissonian pair correlations. -/
theorem hasPoissonianPairCorrelation_of_subseq (x : ℕ → ℝ) (f : ℕ → ℕ)
    (hf_mono : StrictMono f) (hf_pos : ∀ k, 0 < f k)
    (hf_ratio : Filter.Tendsto (fun k : ℕ ↦ (f (k + 1) : ℝ) / (f k : ℝ))
      Filter.atTop (nhds 1))
    (hsub : ∀ q : ℚ, 0 < q →
      Filter.Tendsto (fun k : ℕ ↦ pairCorrelationCount x (f k) (q : ℝ))
        Filter.atTop (nhds (2 * (q : ℝ)))) :
    HasPoissonianPairCorrelation x :=
  (hasInhomPoissonianPairCorrelations_zero_iff x).mp
    (hasInhomPoissonianPairCorrelations_of_subseq x 0 f hf_mono hf_pos hf_ratio
      fun q hq ↦ (hsub q hq).congr fun k ↦
        (inhomPairCorrelationCount_zero_eq_pairCorrelationCount x (q : ℝ) (f k)).symm)

/-! ### Asymptotic distribution vs. equidistribution modulo one -/

private lemma tendsto_card_eq_zero_of_hasAsymptoticDistribution_id {x : ℕ → ℝ}
    (hx : ∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1)
    (hG : HasAsymptoticDistribution x (fun t ↦ t)) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦ x n = c).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  rw [hasAsymptoticDistribution_iff] at hG
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · refine (hG 0 ⟨le_rfl, zero_le_one⟩).congr fun N ↦ ?_
    have hfilt : ((Finset.Icc 1 N).filter fun n ↦ x n = 0) =
        (Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ 0 := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun hn ↦ ?_
      have hn0 : 0 ≤ x n := (hx n (Finset.mem_Icc.mp hn).1).1
      exact ⟨fun h ↦ ⟨hn0, h.le⟩, fun h ↦ le_antisymm h.2 hn0⟩
    rw [hfilt]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := min (ε / 2) c
    have hη_pos : 0 < η := lt_min (half_pos hε) hc_pos
    have hcη_mem : c - η ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (min_le_right _ _), (sub_le_self c hη_pos.le).trans hc.2⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hG c hc) (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hG (c - η) hcη_mem) (ε / 4) (by positivity)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have h1 := hN₁ N ((le_max_left N₁ N₂).trans hN)
    have h2 := hN₂ N ((le_max_right N₁ N₂).trans hN)
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hdisj : Disjoint
        ((Finset.Icc 1 N).filter fun n ↦ x n = c)
        ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c - η) := by
      rw [Finset.disjoint_filter]
      intro n _ hEq hLe
      linarith
    have hunion :
        ((Finset.Icc 1 N).filter fun n ↦ x n = c) ∪
          ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c - η) ⊆
          (Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c := by
      intro n hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hn
      rw [Finset.mem_filter]
      rcases hn with ⟨hnI, hEq⟩ | ⟨hnI, h0, hLe⟩
      · exact ⟨hnI, hEq ▸ hc.1, hEq.le⟩
      · exact ⟨hnI, h0, hLe.trans (sub_le_self c hη_pos.le)⟩
    have hcard_le :
        ((Finset.Icc 1 N).filter fun n ↦ x n = c).card +
          ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c - η).card ≤
          ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion
    have hcard_le_r :
        (((Finset.Icc 1 N).filter fun n ↦ x n = c).card : ℝ) +
          (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c - η).card : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c).card : ℝ) := by
      exact_mod_cast hcard_le
    have hdiv_le :
        (((Finset.Icc 1 N).filter fun n ↦ x n = c).card : ℝ) / (N : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c).card : ℝ) / (N : ℝ) -
          (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ c - η).card : ℝ) / (N : ℝ) := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hN0
    have hnonneg :
        0 ≤ (((Finset.Icc 1 N).filter fun n ↦ x n = c).card : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hη_le : η ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith

/-- For a sequence $x : \mathbb{N} \to \mathbb{R}$ taking values in $[0, 1]$ for $n \ge 1$,
having asymptotic distribution function $t \mapsto t$ on $[0, 1]$ is equivalent to being
equidistributed modulo $1$. -/
theorem hasAsymptoticDistribution_id_iff_isEquidistributedModOne {x : ℕ → ℝ}
    (hx : ∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1) :
    HasAsymptoticDistribution x (fun t ↦ t) ↔ IsEquidistributedModOne x := by
  classical
  refine ⟨fun hG ↦ ?_, fun hxEq ↦ ?_⟩
  · rw [isEquidistributedModOne_iff_Ico]
    intro a b ha hab hb
    let A : ℕ → Finset ℕ := fun N ↦
      (Finset.Icc 1 N).filter fun n ↦ a ≤ Int.fract (x n) ∧ Int.fract (x n) < b
    let B : ℕ → Finset ℕ := fun N ↦ (Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ b
    let C : ℕ → Finset ℕ := fun N ↦ (Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ a
    let E : ℝ → ℕ → Finset ℕ := fun c N ↦ (Finset.Icc 1 N).filter fun n ↦ x n = c
    have hCB : ∀ N : ℕ, C N ⊆ B N := fun N n hn ↦ by
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1, hn.2.2.trans hab.le⟩
    have hA_sub : ∀ N : ℕ, A N ⊆ ((B N \ C N) ∪ E a N) ∪ E 1 N := by
      intro N n hn
      rw [Finset.mem_filter] at hn
      have hx_mem := hx n (Finset.mem_Icc.mp hn.1).1
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      rcases eq_or_lt_of_le hx_mem.2 with hx1 | hx1
      · exact Or.inr ⟨hn.1, hx1⟩
      · have hfr : Int.fract (x n) = x n := Int.fract_eq_self.mpr ⟨hx_mem.1, hx1⟩
        have hax : a ≤ x n := hfr ▸ hn.2.1
        have hxb : x n < b := hfr ▸ hn.2.2
        rcases eq_or_lt_of_le hax with hxa | hxa
        · exact Or.inl (Or.inr ⟨hn.1, hxa.symm⟩)
        · exact Or.inl (Or.inl ⟨⟨hn.1, hx_mem.1, hxb.le⟩, fun h ↦ by linarith [h.2.2]⟩)
    have hBC_sub : ∀ N : ℕ, B N \ C N ⊆ (A N ∪ E b N) ∪ E 1 N := by
      intro N n hn
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hn
      have hx_mem := hx n (Finset.mem_Icc.mp hn.1.1).1
      have hax : a < x n := by
        by_contra hle
        push Not at hle
        exact hn.2 ⟨hn.1.1, hx_mem.1, hle⟩
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter]
      rcases eq_or_lt_of_le hx_mem.2 with hx1 | hx1
      · exact Or.inr ⟨hn.1.1, hx1⟩
      · have hfr : Int.fract (x n) = x n := Int.fract_eq_self.mpr ⟨hx_mem.1, hx1⟩
        rcases eq_or_lt_of_le hn.1.2.2 with hxb | hxb
        · exact Or.inl (Or.inr ⟨hn.1.1, hxb⟩)
        · exact Or.inl (Or.inl ⟨hn.1.1, by rw [hfr]; exact hax.le, by rw [hfr]; exact hxb⟩)
    have hdiff_lim : Filter.Tendsto
        (fun N : ℕ ↦ ((B N).card : ℝ) / (N : ℝ) - ((C N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (b - a)) := by
      rw [hasAsymptoticDistribution_iff] at hG
      exact (hG b ⟨ha.trans hab.le, hb⟩).sub (hG a ⟨ha, hab.le.trans hb⟩)
    have hEa_lim : Filter.Tendsto (fun N : ℕ ↦ ((E a N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_card_eq_zero_of_hasAsymptoticDistribution_id hx hG ⟨ha, hab.le.trans hb⟩
    have hEb_lim : Filter.Tendsto (fun N : ℕ ↦ ((E b N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_card_eq_zero_of_hasAsymptoticDistribution_id hx hG ⟨ha.trans hab.le, hb⟩
    have hE1_lim : Filter.Tendsto (fun N : ℕ ↦ ((E 1 N).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_card_eq_zero_of_hasAsymptoticDistribution_id hx hG ⟨zero_le_one, le_rfl⟩
    have herr_lim : Filter.Tendsto
        (fun N : ℕ ↦
          ((A N).card : ℝ) / (N : ℝ) - (((B N).card : ℝ) / (N : ℝ) - ((C N).card : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using (hEa_lim.add hEb_lim).add hE1_lim)
        (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      simp only [sub_zero, Real.norm_eq_abs]
      have hBC_card : ((B N \ C N).card : ℝ) = ((B N).card : ℝ) - ((C N).card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (hCB N), Nat.cast_sub (Finset.card_le_card (hCB N))]
      have hcard1 : ((A N).card : ℝ) ≤
          ((B N \ C N).card : ℝ) + ((E a N).card : ℝ) + ((E 1 N).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (hA_sub N)).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hcard2 : ((B N \ C N).card : ℝ) ≤
          ((A N).card : ℝ) + ((E b N).card : ℝ) + ((E 1 N).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (hBC_sub N)).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hEa0 : (0 : ℝ) ≤ ((E a N).card : ℝ) := Nat.cast_nonneg _
      have hEb0 : (0 : ℝ) ≤ ((E b N).card : ℝ) := Nat.cast_nonneg _
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have habs_card :
          |((A N).card : ℝ) - (((B N).card : ℝ) - ((C N).card : ℝ))| ≤
            ((E a N).card : ℝ) + ((E b N).card : ℝ) + ((E 1 N).card : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sub_div, ← sub_div, abs_div, abs_of_nonneg hN0, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right habs_card hN0
    simpa only [sub_add_cancel, zero_add] using herr_lim.add hdiff_lim
  · rw [hasAsymptoticDistribution_iff]
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hfilt : ((Finset.Icc 1 N).filter fun n : ℕ ↦ 0 ≤ x n ∧ x n ≤ 1) = Finset.Icc 1 N :=
        Finset.filter_eq_self.mpr fun n hn ↦ hx n (Finset.mem_Icc.mp hn).1
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfilt, Nat.card_Icc, show N + 1 - 1 = N by omega, div_self hNne]
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · refine squeeze_zero (fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (fun N ↦ ?_) (hxEq.tendsto_card_fract_eq_zero 0)
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
          (Nat.cast_nonneg N)
        rw [Finset.mem_filter] at hn ⊢
        have hx0 : x n = 0 := le_antisymm hn.2.2 hn.2.1
        exact ⟨hn.1, by rw [hx0, Int.fract_zero]⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        let η : ℝ := min (ε / 2) (t / 2)
        have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos ht0)
        have hη_lt_t : η < t := (min_le_right _ _).trans_lt (half_lt_self ht0)
        have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
        rw [isEquidistributedModOne_iff] at hxEq
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
          (hxEq η t hη_pos.le hη_lt_t ht1.le) ((ε - η) / 2) (by linarith)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
          (hxEq 0 t le_rfl ht0 ht1.le) (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
        have h1 := hN₁ N ((le_max_left N₁ N₂).trans hN)
        have h2 := hN₂ N ((le_max_right N₁ N₂).trans hN)
        rw [Real.dist_eq, abs_lt] at h1 h2
        have hsub1 :
            ((Finset.Icc 1 N).filter fun n ↦ η ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ t) ⊆
              (Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ t := by
          intro n hn
          rw [Finset.mem_filter] at hn ⊢
          have hx_mem := hx n (Finset.mem_Icc.mp hn.1).1
          have hx_lt1 : x n < 1 := by
            rcases eq_or_lt_of_le hx_mem.2 with hx1 | hx1
            · exfalso
              rw [hx1, Int.fract_one] at hn
              linarith
            · exact hx1
          have hfr : Int.fract (x n) = x n := Int.fract_eq_self.mpr ⟨hx_mem.1, hx_lt1⟩
          exact ⟨hn.1, hx_mem.1, hfr ▸ hn.2.2⟩
        have hsub2 :
            ((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ t) ⊆
              (Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ t := by
          intro n hn
          rw [Finset.mem_filter] at hn ⊢
          have hfr : Int.fract (x n) = x n := Int.fract_eq_self.mpr ⟨hn.2.1, hn.2.2.trans_lt ht1⟩
          exact ⟨hn.1, by rw [hfr]; exact hn.2.1, by rw [hfr]; exact hn.2.2⟩
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hle1 :
            (((Finset.Icc 1 N).filter fun n ↦ η ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ t).card :
              ℝ) / (N : ℝ) ≤
              (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ t).card : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub1)) hN0
        have hle2 :
            (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ x n ∧ x n ≤ t).card : ℝ) / (N : ℝ) ≤
              (((Finset.Icc 1 N).filter fun n ↦ 0 ≤ Int.fract (x n) ∧ Int.fract (x n) ≤ t).card :
                ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub2)) hN0
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩

/-- Any sequence $x : \mathbb{N} \to \mathbb{R}$ taking values in $[0, 1]$ for $n \ge 1$ that has
an asymptotic distribution function $G \neq \mathrm{id}$ on $[0, 1]$ is not equidistributed
modulo $1$. -/
theorem not_isEquidistributedModOne_of_hasAsymptoticDistribution_ne {x : ℕ → ℝ} {G : ℝ → ℝ}
    (hx : ∀ n : ℕ, 1 ≤ n → x n ∈ Set.Icc (0 : ℝ) 1)
    (hG : HasAsymptoticDistribution x G) (hne : ∃ t ∈ Set.Icc (0 : ℝ) 1, G t ≠ t) :
    ¬ IsEquidistributedModOne x := by
  intro hxEq
  obtain ⟨t, ht, hGt⟩ := hne
  have hid : HasAsymptoticDistribution x (fun u ↦ u) :=
    (hasAsymptoticDistribution_id_iff_isEquidistributedModOne hx).mpr hxEq
  rw [hasAsymptoticDistribution_iff] at hG hid
  exact hGt (tendsto_nhds_unique (hG t ht) (hid t ht))

/-! ### Binary van der Corput sequence -/

/-- The $1$-indexed binary van der Corput sequence $c_n = \phi_2(n - 1) \in [0, 1)$ for
$n \ge 1$ (returning $0$ at $n = 0$). -/
noncomputable def vanDerCorputSeq (n : ℕ) : ℝ :=
  NumberTheory.Discrepancy.radicalInverse 2 (n - 1)

/-- Definitional equality for `Real.vanDerCorputSeq`. -/
theorem vanDerCorputSeq_def (n : ℕ) :
    vanDerCorputSeq n = NumberTheory.Discrepancy.radicalInverse 2 (n - 1) := by
  rfl

/-- Initial value `Real.vanDerCorputSeq 1 = 0`. -/
@[simp, grind =]
theorem vanDerCorputSeq_one : vanDerCorputSeq 1 = 0 := by
  simp [vanDerCorputSeq_def]

/-- Every term of `Real.vanDerCorputSeq` lies in $[0, 1)$. -/
theorem vanDerCorputSeq_mem_Ico (n : ℕ) : vanDerCorputSeq n ∈ Set.Ico (0 : ℝ) 1 :=
  NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 (n - 1)

/-- Nonnegativity of `Real.vanDerCorputSeq`. -/
theorem vanDerCorputSeq_nonneg (n : ℕ) : 0 ≤ vanDerCorputSeq n :=
  NumberTheory.Discrepancy.radicalInverse_nonneg 2 (n - 1)

/-- Strict upper bound `Real.vanDerCorputSeq n < 1`. -/
theorem vanDerCorputSeq_lt_one (n : ℕ) : vanDerCorputSeq n < 1 :=
  NumberTheory.Discrepancy.radicalInverse_lt_one 2 (n - 1)

private lemma radicalInverse_two_eq_div_two_pow :
    ∀ K m : ℕ, m < 2 ^ K →
      ∃ j : ℕ, j < 2 ^ K ∧
        NumberTheory.Discrepancy.radicalInverse 2 m = (j : ℝ) / (2 : ℝ) ^ K
  | 0, m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    exact ⟨0, zero_lt_one, by simp⟩
  | K + 1, m, hm => by
    have hm_div : m / 2 < 2 ^ K := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hm; exact hm)
    obtain ⟨j, hj, hrec⟩ := radicalInverse_two_eq_div_two_pow K (m / 2) hm_div
    refine ⟨m % 2 * 2 ^ K + j, ?_, ?_⟩
    · have hmod : m % 2 < 2 := Nat.mod_lt m two_pos
      rw [pow_succ']
      nlinarith
    · rw [NumberTheory.Discrepancy.radicalInverse_rec one_lt_two m, hrec, pow_succ']
      push_cast
      have h2K : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
      field_simp [h2K]

/-- Every value of `Real.vanDerCorputSeq n` on $1 \le n \le 2^K$ is a dyadic rational $j / 2^K$
with $0 \le j < 2^K$. -/
theorem vanDerCorputSeq_eq_div_two_pow {K n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ 2 ^ K) :
    ∃ j : ℕ, j < 2 ^ K ∧ vanDerCorputSeq n = (j : ℝ) / (2 : ℝ) ^ K := by
  rw [vanDerCorputSeq_def]
  exact radicalInverse_two_eq_div_two_pow K (n - 1) (by omega)

private lemma radicalInverse_two_add_two_pow :
    ∀ K r : ℕ, r < 2 ^ K →
      NumberTheory.Discrepancy.radicalInverse 2 (r + 2 ^ K) =
        NumberTheory.Discrepancy.radicalInverse 2 r + 1 / (2 : ℝ) ^ (K + 1)
  | 0, r, hr => by
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    rw [pow_zero, zero_add, NumberTheory.Discrepancy.radicalInverse_rec one_lt_two 1]
    norm_num
  | K + 1, r, hr => by
    have hr_div : r / 2 < 2 ^ K := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hr; exact hr)
    have hr_eq : r + 2 ^ (K + 1) = r + 2 ^ K * 2 := by rw [pow_succ]
    rw [NumberTheory.Discrepancy.radicalInverse_rec one_lt_two (r + 2 ^ (K + 1)),
      NumberTheory.Discrepancy.radicalInverse_rec one_lt_two r, hr_eq,
      Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ two_pos,
      radicalInverse_two_add_two_pow K (r / 2) hr_div, pow_succ (2 : ℝ) (K + 1)]
    ring

/-- Dyadic shell shift identity: for $2^K < n \le 2^{K+1}$,
$c_n = c_{n - 2^K} + 2^{-(K + 1)}$. -/
theorem vanDerCorputSeq_shell_shift {K n : ℕ} (hlo : 2 ^ K < n) (hhi : n ≤ 2 ^ (K + 1)) :
    vanDerCorputSeq n = vanDerCorputSeq (n - 2 ^ K) + 1 / (2 : ℝ) ^ (K + 1) := by
  rw [vanDerCorputSeq_def, vanDerCorputSeq_def]
  have hn_sub : n - 1 = (n - 2 ^ K - 1) + 2 ^ K := by omega
  have hr_lt : n - 2 ^ K - 1 < 2 ^ K := by
    rw [pow_succ'] at hhi
    omega
  rw [hn_sub]
  exact radicalInverse_two_add_two_pow K (n - 2 ^ K - 1) hr_lt

private lemma exists_radicalInverse_two_eq_div_two_pow :
    ∀ K j : ℕ, j < 2 ^ K →
      ∃ m : ℕ, m < 2 ^ K ∧
        NumberTheory.Discrepancy.radicalInverse 2 m = (j : ℝ) / (2 : ℝ) ^ K
  | 0, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact ⟨0, zero_lt_one, by simp⟩
  | K + 1, j, hj => by
    have h2K_pos : 0 < 2 ^ K := pow_pos two_pos K
    have hq_lt : j / 2 ^ K < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hj; exact hj)
    have hr_lt : j % 2 ^ K < 2 ^ K := Nat.mod_lt j h2K_pos
    obtain ⟨m₀, hm₀, hrec⟩ := exists_radicalInverse_two_eq_div_two_pow K (j % 2 ^ K) hr_lt
    refine ⟨2 * m₀ + j / 2 ^ K, ?_, ?_⟩
    · rw [pow_succ']
      omega
    · have hmod : (2 * m₀ + j / 2 ^ K) % 2 = j / 2 ^ K := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq_lt]
      have hdiv : (2 * m₀ + j / 2 ^ K) / 2 = m₀ := by
        rw [Nat.mul_add_div two_pos, Nat.div_eq_of_lt hq_lt, add_zero]
      rw [NumberTheory.Discrepancy.radicalInverse_rec one_lt_two (2 * m₀ + j / 2 ^ K),
        hmod, hdiv, hrec, pow_succ']
      have h2K : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
      have hj_eq : 2 ^ K * (j / 2 ^ K) + j % 2 ^ K = j := Nat.div_add_mod j (2 ^ K)
      have hj_eq_r : ((2 ^ K : ℕ) : ℝ) * ((j / 2 ^ K : ℕ) : ℝ) + ((j % 2 ^ K : ℕ) : ℝ) =
          (j : ℝ) := by
        exact_mod_cast hj_eq
      rw [Nat.cast_pow, Nat.cast_ofNat] at hj_eq_r
      field_simp [h2K]
      linarith

/-- Surjectivity of $n \mapsto c_n$ from $\{1, \dots, 2^K\}$ onto $\{j / 2^K : 0 \le j < 2^K\}$. -/
theorem exists_vanDerCorputSeq_eq_div_two_pow (K : ℕ) {j : ℕ} (hj : j < 2 ^ K) :
    ∃ n ∈ Finset.Icc 1 (2 ^ K), vanDerCorputSeq n = (j : ℝ) / (2 : ℝ) ^ K := by
  obtain ⟨m, hm, hval⟩ := exists_radicalInverse_two_eq_div_two_pow K j hj
  refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  simpa only [vanDerCorputSeq_def, Nat.add_sub_cancel] using hval

private lemma injOn_radicalInverse_two :
    ∀ K m₁ m₂ : ℕ, m₁ < 2 ^ K → m₂ < 2 ^ K →
      NumberTheory.Discrepancy.radicalInverse 2 m₁ =
        NumberTheory.Discrepancy.radicalInverse 2 m₂ → m₁ = m₂
  | 0, m₁, m₂, hm₁, hm₂, _ => by
    simp at hm₁ hm₂
    omega
  | K + 1, m₁, m₂, hm₁, hm₂, heq => by
    rw [NumberTheory.Discrepancy.radicalInverse_rec one_lt_two m₁,
      NumberTheory.Discrepancy.radicalInverse_rec one_lt_two m₂] at heq
    have h1 := NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 (m₁ / 2)
    have h2 := NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 (m₂ / 2)
    have hsum : ((m₁ % 2 : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse 2 (m₁ / 2) =
        ((m₂ % 2 : ℕ) : ℝ) + NumberTheory.Discrepancy.radicalInverse 2 (m₂ / 2) := by
      linarith
    have hm1_mod : m₁ % 2 < 2 := Nat.mod_lt m₁ two_pos
    have hm2_mod : m₂ % 2 < 2 := Nat.mod_lt m₂ two_pos
    have hmod : m₁ % 2 = m₂ % 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h0 : m₁ % 2 = 0 := by omega
        have h1' : m₂ % 2 = 1 := by omega
        rw [h0, h1'] at hsum
        simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hsum
        linarith [h1.2, h2.1]
      · have h0 : m₂ % 2 = 0 := by omega
        have h1' : m₁ % 2 = 1 := by omega
        rw [h1', h0] at hsum
        simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hsum
        linarith [h1.1, h2.2]
    have hrec : NumberTheory.Discrepancy.radicalInverse 2 (m₁ / 2) =
        NumberTheory.Discrepancy.radicalInverse 2 (m₂ / 2) := by
      rw [hmod] at hsum
      linarith
    have hm1_div : m₁ / 2 < 2 ^ K := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hm₁; exact hm₁)
    have hm2_div : m₂ / 2 < 2 ^ K := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hm₂; exact hm₂)
    have hdiv := injOn_radicalInverse_two K (m₁ / 2) (m₂ / 2) hm1_div hm2_div hrec
    have hd1 := Nat.div_add_mod m₁ 2
    have hd2 := Nat.div_add_mod m₂ 2
    rw [hdiv, hmod] at hd1
    omega

/-- Injectivity of `Real.vanDerCorputSeq` on $\{1, \dots, 2^K\}$. -/
theorem injOn_vanDerCorputSeq_Icc (K : ℕ) :
    Set.InjOn vanDerCorputSeq (Finset.Icc 1 (2 ^ K)) := by
  intro n₁ hn₁ n₂ hn₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
  rw [vanDerCorputSeq_def, vanDerCorputSeq_def] at heq
  have hm := injOn_radicalInverse_two K (n₁ - 1) (n₂ - 1) (by omega) (by omega) heq
  omega

/-- Discrepancy bound for `Real.vanDerCorputSeq` on the initial dyadic block
$\{1, \dots, 2^K\}$. -/
theorem abs_card_filter_vanDerCorputSeq_Icc_sub_le (K : ℕ) (a b : ℝ) :
    |(((Finset.Icc 1 (2 ^ K)).filter fun n ↦
        a ≤ vanDerCorputSeq n ∧ vanDerCorputSeq n ≤ b).card : ℝ) -
      (2 : ℝ) ^ K * max (min b 1 - max a 0) 0| ≤ 2 := by
  let a₀ : ℝ := max a 0
  let b₀ : ℝ := min b 1
  have hfilt_eq :
      ((Finset.Icc 1 (2 ^ K)).filter fun n ↦ a ≤ vanDerCorputSeq n ∧ vanDerCorputSeq n ≤ b) =
        (Finset.Icc 1 (2 ^ K)).filter fun n ↦ a₀ ≤ vanDerCorputSeq n ∧ vanDerCorputSeq n ≤ b₀ := by
    refine Finset.filter_congr fun n _ ↦ ?_
    have h0 : 0 ≤ vanDerCorputSeq n := vanDerCorputSeq_nonneg n
    have h1 : vanDerCorputSeq n ≤ 1 := (vanDerCorputSeq_lt_one n).le
    simp only [a₀, b₀, max_le_iff, le_min_iff]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨ha, h0⟩, ⟨hb, h1⟩⟩, fun ⟨⟨ha, _⟩, ⟨hb, _⟩⟩ ↦ ⟨ha, hb⟩⟩
  rw [hfilt_eq]
  rcases lt_or_ge b₀ a₀ with hba | hab
  · have hempty :
        ((Finset.Icc 1 (2 ^ K)).filter fun n ↦
          a₀ ≤ vanDerCorputSeq n ∧ vanDerCorputSeq n ≤ b₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨ha, hb⟩
      linarith
    have hmax : max (b₀ - a₀) 0 = 0 := max_eq_right (sub_nonpos.mpr hba.le)
    rw [hempty, Finset.card_empty, Nat.cast_zero, hmax, mul_zero, sub_zero, abs_zero]
    norm_num
  · have ha₀ : 0 ≤ a₀ := le_max_right a 0
    have hb₀ : b₀ ≤ 1 := min_le_right b 1
    have hb₀_nonneg : 0 ≤ b₀ := ha₀.trans hab
    have hmax : max (b₀ - a₀) 0 = b₀ - a₀ := max_eq_left (sub_nonneg.mpr hab)
    rw [hmax]
    let M : ℕ := 2 ^ K
    have hM_pos : 0 < M := pow_pos two_pos K
    have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hMr_eq : (M : ℝ) = (2 : ℝ) ^ K := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    have hcard_bij :
        ((Finset.Icc 1 M).filter fun n ↦
          a₀ ≤ vanDerCorputSeq n ∧ vanDerCorputSeq n ≤ b₀).card =
          ((Finset.range M).filter fun j : ℕ ↦
            a₀ * (M : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ b₀ * (M : ℝ)).card := by
      refine Finset.card_bij
        (fun n hn ↦
          (vanDerCorputSeq_eq_div_two_pow
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).choose)
        ?_ ?_ ?_
      · intro n hn
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hspec := (vanDerCorputSeq_eq_div_two_pow hnI.1 hnI.2).choose_spec
        have hmem := (Finset.mem_filter.mp hn).2
        have hval : vanDerCorputSeq n =
            (((vanDerCorputSeq_eq_div_two_pow hnI.1 hnI.2).choose : ℕ) : ℝ) / (M : ℝ) :=
          hspec.2.trans (by rw [hMr_eq])
        rw [hval] at hmem
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hspec.1, (le_div_iff₀ hMr_pos).mp hmem.1, (div_le_iff₀ hMr_pos).mp hmem.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have hn₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1
        have hn₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1
        have hspec₁ := (vanDerCorputSeq_eq_div_two_pow hn₁I.1 hn₁I.2).choose_spec
        have hspec₂ := (vanDerCorputSeq_eq_div_two_pow hn₂I.1 hn₂I.2).choose_spec
        have hval : vanDerCorputSeq n₁ = vanDerCorputSeq n₂ := by
          rw [hspec₁.2, hspec₂.2, heq]
        exact injOn_vanDerCorputSeq_Icc K (Finset.mem_Icc.mpr hn₁I) (Finset.mem_Icc.mpr hn₂I) hval
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨n, hnI, hval⟩ := exists_vanDerCorputSeq_eq_div_two_pow K hj.1
        have hmem : n ∈ (Finset.Icc 1 M).filter fun m ↦
            a₀ ≤ vanDerCorputSeq m ∧ vanDerCorputSeq m ≤ b₀ := by
          rw [Finset.mem_filter]
          refine ⟨hnI, ?_, ?_⟩
          · rw [hval, ← hMr_eq]
            exact (le_div_iff₀ hMr_pos).mpr hj.2.1
          · rw [hval, ← hMr_eq]
            exact (div_le_iff₀ hMr_pos).mpr hj.2.2
        refine ⟨n, hmem, ?_⟩
        have hnI' := Finset.mem_Icc.mp hnI
        have hspec := (vanDerCorputSeq_eq_div_two_pow hnI'.1 hnI'.2).choose_spec
        have hdiv_eq :
            (((vanDerCorputSeq_eq_div_two_pow hnI'.1 hnI'.2).choose : ℕ) : ℝ) / (2 : ℝ) ^ K =
              (j : ℝ) / (2 : ℝ) ^ K :=
          hspec.2.symm.trans hval
        have h2K : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
        exact Nat.cast_injective ((div_left_inj₀ h2K).mp hdiv_eq)
    let u : ℕ := ⌈a₀ * (M : ℝ)⌉₊
    let v : ℕ := ⌊b₀ * (M : ℝ)⌋₊
    have hau : a₀ * (M : ℝ) ≤ (u : ℝ) := Nat.le_ceil _
    have hua : (u : ℝ) ≤ a₀ * (M : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg ha₀ hMr_pos.le)).le
    have hvb : (v : ℝ) ≤ b₀ * (M : ℝ) := Nat.floor_le (mul_nonneg hb₀_nonneg hMr_pos.le)
    have hbv : b₀ * (M : ℝ) - 1 ≤ (v : ℝ) := by
      linarith [Nat.lt_floor_add_one (b₀ * (M : ℝ))]
    have huM : u ≤ M := Nat.ceil_le.mpr (by nlinarith)
    have hvM : v ≤ M := Nat.floor_le_of_le (by nlinarith)
    have huv : u ≤ v + 1 := by
      have hu_lt : (u : ℝ) < a₀ * (M : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg ha₀ hMr_pos.le)
      have hv_lt : b₀ * (M : ℝ) < (v : ℝ) + 1 := Nat.lt_floor_add_one (b₀ * (M : ℝ))
      have hlt : (u : ℝ) < ((v + 2 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      have hnat : u < v + 2 := Nat.cast_lt.mp hlt
      omega
    rw [hcard_bij, ← hMr_eq]
    rcases eq_or_lt_of_le hvM with hv_eq | hv_lt
    · have hfilt_Ico :
          ((Finset.range M).filter fun j : ℕ ↦
            a₀ * (M : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ b₀ * (M : ℝ)) =
            Finset.Ico u M := by
        ext j
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        refine ⟨fun ⟨hjM, hlo, _⟩ ↦ ⟨Nat.ceil_le.mpr hlo, hjM⟩, fun ⟨huj, hjM⟩ ↦ ⟨hjM, ?_, ?_⟩⟩
        · exact Nat.ceil_le.mp huj
        · refine (Nat.le_floor_iff (mul_nonneg hb₀_nonneg hMr_pos.le)).mp ?_
          change j ≤ v
          rw [hv_eq]
          exact hjM.le
      have hMb1 : (M : ℝ) ≤ b₀ * (M : ℝ) := by simpa [hv_eq] using hvb
      have hMb2 : b₀ * (M : ℝ) - 1 ≤ (M : ℝ) := by simpa [hv_eq] using hbv
      rw [hfilt_Ico, Nat.card_Ico, Nat.cast_sub huM, mul_sub, mul_comm (M : ℝ) b₀,
        mul_comm (M : ℝ) a₀, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hfilt_Icc :
          ((Finset.range M).filter fun j : ℕ ↦
            a₀ * (M : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ b₀ * (M : ℝ)) =
            Finset.Icc u v := by
        ext j
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        refine ⟨fun ⟨_, hlo, hhi⟩ ↦ ⟨Nat.ceil_le.mpr hlo, ?_⟩, fun ⟨huj, hjv⟩ ↦ ?_⟩
        · exact (Nat.le_floor_iff (mul_nonneg hb₀_nonneg hMr_pos.le)).mpr hhi
        · exact ⟨hjv.trans_lt hv_lt, Nat.ceil_le.mp huj,
            (Nat.le_floor_iff (mul_nonneg hb₀_nonneg hMr_pos.le)).mp hjv⟩
      rw [hfilt_Icc, Nat.card_Icc, Nat.cast_sub huv, Nat.cast_add, Nat.cast_one, mul_sub,
        mul_comm (M : ℝ) b₀, mul_comm (M : ℝ) a₀, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Discrepancy bound for `Real.vanDerCorputSeq` on the $K$-th dyadic shell
$\{2^K + 1, \dots, 2^{K+1}\}$. -/
theorem abs_card_filter_vanDerCorputSeq_Ioc_sub_le (K : ℕ) (a b : ℝ) :
    |(((Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter fun n ↦
        a ≤ vanDerCorputSeq n ∧ vanDerCorputSeq n ≤ b).card : ℝ) -
      (2 : ℝ) ^ K * max (min b 1 - max a 0) 0| ≤ 3 := by
  let δ : ℝ := 1 / (2 : ℝ) ^ (K + 1)
  have hδ_pos : 0 < δ := by positivity
  have hcard_eq :
      ((Finset.Ioc (2 ^ K) (2 ^ (K + 1))).filter fun n ↦
        a ≤ vanDerCorputSeq n ∧ vanDerCorputSeq n ≤ b).card =
        ((Finset.Icc 1 (2 ^ K)).filter fun m ↦
          a - δ ≤ vanDerCorputSeq m ∧ vanDerCorputSeq m ≤ b - δ).card := by
    refine Finset.card_bij (fun n _ ↦ n - 2 ^ K) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hshift := vanDerCorputSeq_shell_shift hn.1.1 hn.1.2
      have hhi : n ≤ 2 ^ K * 2 := by rw [← pow_succ]; exact hn.1.2
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · dsimp only [δ]
        linarith
      · dsimp only [δ]
        linarith
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₁).1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₂).1).1
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have h2K : m + 2 ^ K ≤ 2 ^ (K + 1) := by
        rw [pow_succ]
        omega
      refine ⟨m + 2 ^ K, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2K⟩, ?_, ?_⟩,
        by omega⟩
      · have hshift := vanDerCorputSeq_shell_shift (by omega : 2 ^ K < m + 2 ^ K) h2K
        rw [Nat.add_sub_cancel] at hshift
        dsimp only [δ] at hm
        linarith
      · have hshift := vanDerCorputSeq_shell_shift (by omega : 2 ^ K < m + 2 ^ K) h2K
        rw [Nat.add_sub_cancel] at hshift
        dsimp only [δ] at hm
        linarith
  have hIcc := abs_card_filter_vanDerCorputSeq_Icc_sub_le K (a - δ) (b - δ)
  rw [← hcard_eq, abs_le] at hIcc
  have hmin_lo : min b 1 - δ ≤ min (b - δ) 1 := le_min (by linarith [min_le_left b 1])
    (by linarith [min_le_right b 1])
  have hmin_hi : min (b - δ) 1 ≤ min b 1 := min_le_min (by linarith) le_rfl
  have hmax_lo : max a 0 - δ ≤ max (a - δ) 0 := by
    have h : max a 0 ≤ max (a - δ) 0 + δ :=
      max_le (by linarith [le_max_left (a - δ) 0]) (by linarith [le_max_right (a - δ) 0])
    linarith
  have hmax_hi : max (a - δ) 0 ≤ max a 0 := max_le (by linarith [le_max_left a 0])
    (le_max_right a 0)
  have hdiff_lo : (min b 1 - max a 0) - δ ≤ min (b - δ) 1 - max (a - δ) 0 := by linarith
  have hdiff_hi : min (b - δ) 1 - max (a - δ) 0 ≤ (min b 1 - max a 0) + δ := by linarith
  have hmax_diff_lo : max (min b 1 - max a 0) 0 - δ ≤
      max (min (b - δ) 1 - max (a - δ) 0) 0 := by
    have h : max (min b 1 - max a 0) 0 ≤ max (min (b - δ) 1 - max (a - δ) 0) 0 + δ :=
      max_le (by linarith [le_max_left (min (b - δ) 1 - max (a - δ) 0) 0])
        (by linarith [le_max_right (min (b - δ) 1 - max (a - δ) 0) 0])
    linarith
  have hmax_diff_hi : max (min (b - δ) 1 - max (a - δ) 0) 0 ≤
      max (min b 1 - max a 0) 0 + δ :=
    max_le (by linarith [le_max_left (min b 1 - max a 0) 0])
      (by linarith [le_max_right (min b 1 - max a 0) 0])
  have h2K_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
  have h2K_mul_lo : (2 : ℝ) ^ K * max (min b 1 - max a 0) 0 - (2 : ℝ) ^ K * δ ≤
      (2 : ℝ) ^ K * max (min (b - δ) 1 - max (a - δ) 0) 0 := by
    nlinarith
  have h2K_mul_hi : (2 : ℝ) ^ K * max (min (b - δ) 1 - max (a - δ) 0) 0 ≤
      (2 : ℝ) ^ K * max (min b 1 - max a 0) 0 + (2 : ℝ) ^ K * δ := by
    nlinarith
  have h2K_δ : (2 : ℝ) ^ K * δ ≤ 1 := by
    have h2K_ne : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
    have heq : (2 : ℝ) ^ K * δ = 1 / 2 := by
      dsimp only [δ]
      rw [pow_succ']
      field_simp [h2K_ne]
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- The $1$-indexed binary van der Corput sequence `Real.vanDerCorputSeq` is equidistributed
modulo $1$. -/
theorem isEquidistributedModOne_vanDerCorputSeq : IsEquidistributedModOne vanDerCorputSeq := by
  have hcnt : Nat.count Nat.Prime 2 = 0 := by decide
  have hp0 : Nat.nth Nat.Prime 0 = 2 := by simpa [hcnt] using Nat.nth_count Nat.prime_two
  have hhalton : NumberTheory.Discrepancy.haltonSeq 1 =
      fun j (_ : Fin 1) ↦ Int.fract (NumberTheory.Discrepancy.radicalInverse 2 j) := by
    ext j i
    rw [Subsingleton.elim i 0, NumberTheory.Discrepancy.haltonSeq_apply, Fin.val_zero, hp0,
      Int.fract_eq_self.mpr (NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 j)]
  have heq : IsEquidistributedModOne (NumberTheory.Discrepancy.radicalInverse 2) :=
    (NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff _).mp
      (hhalton ▸ NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq 1)
  refine (isEquidistributedModOne_shift_iff 1).mp ?_
  simpa only [vanDerCorputSeq_def, Nat.add_sub_cancel] using heq

/-- The $1$-indexed binary van der Corput sequence `Real.vanDerCorputSeq` has asymptotic
distribution function $t \mapsto t$ on $[0, 1]$. -/
theorem hasAsymptoticDistribution_vanDerCorputSeq_id :
    HasAsymptoticDistribution vanDerCorputSeq (fun t ↦ t) :=
  (hasAsymptoticDistribution_id_iff_isEquidistributedModOne fun n _ ↦
    Set.Ico_subset_Icc_self (vanDerCorputSeq_mem_Ico n)).mpr
    isEquidistributedModOne_vanDerCorputSeq

end Real
