module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz

/-!
# The Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve Inequality

This module exposes product-space and `iIndepFun` forms of the finite-sample
Dvoretzky–Kiefer–Wolfowitz–Massart (DKWM) concentration inequalities for
`ProbabilityTheory.empiricalCdfOfFintype` and `ProbabilityTheory.kolmogorovSmirnovDist` of i.i.d.
real random variables with arbitrary Borel probability law `Q`, derived from
`PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz`.

## Main declarations

- `ProbabilityTheory.dkw_one_sided_uniform`: sharp one-sided DKWM bounds `exp (-2 * n * ε ^ 2)`
  for both deviations `F̂_n - F_U` and `F_U - F̂_n` on `n` i.i.d. `Uniform(0, 1)` variables.
- `ProbabilityTheory.dkw_one_sided_sSup_empirical_sub_cdf`,
  `ProbabilityTheory.dkw_one_sided_sSup_cdf_sub_empirical`: one-sided supremum tail bounds for any
  Borel probability measure `Q` on `ℝ` and any nonempty finite sample index `κ`.
- `ProbabilityTheory.dkw_one_sided_empirical_sub_cdf_ge`,
  `ProbabilityTheory.dkw_one_sided_cdf_sub_empirical_ge`: existential-threshold one-sided DKWM
  inequalities on `(Measure.pi fun _ : κ ↦ Q)`.
- `ProbabilityTheory.dkw_two_sided`, `ProbabilityTheory.dkw_two_sided_lt`: two-sided Massart
  concentration `2 * exp (-2 * |κ| * ε ^ 2)` for `ProbabilityTheory.kolmogorovSmirnovDist`.
- `ProbabilityTheory.iIndepFun.dkw_one_sided_empirical_sub_cdf_ge`,
  `ProbabilityTheory.iIndepFun.dkw_one_sided_cdf_sub_empirical_ge`,
  `ProbabilityTheory.iIndepFun.dkw_two_sided`,
  `ProbabilityTheory.iIndepFun.dkw_two_sided_lt`: probability-space formulations for mutually
  independent identically distributed real random variables.

## References

* Tianyi Ma, Kabir A. Verchand, Chao Gao, Richard J. Samworth, *Adaptive confidence intervals
  with missing data*, arXiv:2609.28336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma bddAbove_empirical_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) (x : κ → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t) :=
  ⟨1, fun _ ⟨t, ht⟩ ↦ ht ▸ by linarith [empiricalCdfOfFintype_le_one x t, cdf_nonneg Q t]⟩

private lemma bddAbove_cdf_sub_empirical {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) (x : κ → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t) :=
  ⟨1, fun _ ⟨t, ht⟩ ↦ ht ▸ by linarith [cdf_le_one Q t, empiricalCdfOfFintype_nonneg x t]⟩

/-- **One-sided DKWMR inequality for `Uniform(0, 1)`**: for `n : ℕ` with `[NeZero n]` i.i.d.
`Uniform(0, 1)` random variables and any `ε ≥ 0`, both one-sided empirical-process suprema exceed
`ε` with probability at most `exp(-2 n ε^2)`. -/
theorem dkw_one_sided_uniform {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u : Fin n → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦
            empiricalCdfOfFintype (fun i : Fin n ↦ u i) t -
              cdf (TauCeti.Probability.uniformMeasure 0 1) t)} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) ∧
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u : Fin n → ℝ |
          ε ≤ sSup (Set.range fun t : ℝ ↦
            cdf (TauCeti.Probability.uniformMeasure 0 1) t -
              empiricalCdfOfFintype (fun i : Fin n ↦ u i) t)} ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  simpa [Fintype.card_fin] using And.intro
    (PaperLib.ProbabilityTheory.measureReal_pi_sSup_empiricalCdfOfFintype_sub_cdf_ge_le
      (κ := Fin n) (TauCeti.Probability.uniformMeasure 0 1) hε)
    (PaperLib.ProbabilityTheory.measureReal_pi_sSup_cdf_sub_empiricalCdfOfFintype_ge_le
      (κ := Fin n) (TauCeti.Probability.uniformMeasure 0 1) hε)

/-- **One-sided DKWMR supremum inequality (empirical minus true CDF)**: for any Borel probability
measure `Q` on `ℝ`, any nonempty finite sample index `κ`, and any `ε ≥ 0`,
$\mathbb{P}_{Q^{\otimes \kappa}}(\sup_{t \in \mathbb{R}} (\hat{F}_x(t) - F_Q(t)) \ge \varepsilon)
\le \exp(-2|\kappa|\varepsilon^2)$. -/
theorem dkw_one_sided_sSup_empirical_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_pi_sSup_empiricalCdfOfFintype_sub_cdf_ge_le Q hε

/-- **One-sided DKWMR supremum inequality (true CDF minus empirical)**: for any Borel probability
measure `Q` on `ℝ`, any nonempty finite sample index `κ`, and any `ε ≥ 0`,
$\mathbb{P}_{Q^{\otimes \kappa}}(\sup_{t \in \mathbb{R}} (F_Q(t) - \hat{F}_x(t)) \ge \varepsilon)
\le \exp(-2|\kappa|\varepsilon^2)$. -/
theorem dkw_one_sided_sSup_cdf_sub_empirical {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ sSup (Set.range fun t : ℝ ↦ cdf Q t - empiricalCdfOfFintype x t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_pi_sSup_cdf_sub_empiricalCdfOfFintype_ge_le Q hε

/-- **One-sided DKWMR inequality at some threshold (empirical minus true CDF)** on product
space `(Measure.pi fun _ : κ ↦ Q)`. -/
theorem dkw_one_sided_empirical_sub_cdf_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ∃ t : ℝ, ε ≤ empiricalCdfOfFintype x t - cdf Q t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (dkw_one_sided_sSup_empirical_sub_cdf Q hε)
  rcases hx with ⟨t, ht⟩
  exact ht.trans (le_csSup (bddAbove_empirical_sub_cdf Q x) ⟨t, rfl⟩)

/-- **One-sided DKWMR inequality at some threshold (true CDF minus empirical)** on product
space `(Measure.pi fun _ : κ ↦ Q)`. -/
theorem dkw_one_sided_cdf_sub_empirical_ge {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ∃ t : ℝ, ε ≤ cdf Q t - empiricalCdfOfFintype x t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine (measureReal_mono fun x hx ↦ ?_).trans (dkw_one_sided_sSup_cdf_sub_empirical Q hε)
  rcases hx with ⟨t, ht⟩
  exact ht.trans (le_csSup (bddAbove_cdf_sub_empirical Q x) ⟨t, rfl⟩)

/-- **Two-sided Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve inequality**: for any Borel probability
measure `Q` on `ℝ`, any nonempty finite sample index `κ`, and any `ε ≥ 0`,
$\mathbb{P}_{Q^{\otimes \kappa}}(D_{\mathrm{KS}}(\hat{P}_x, Q) \ge \varepsilon)
\le 2 \exp(-2|\kappa|\varepsilon^2)$. -/
theorem dkw_two_sided {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_ge_le Q hε

/-- Strict-threshold two-sided DKWMR tail bound:
$\mathbb{P}_{Q^{\otimes \kappa}}(D_{\mathrm{KS}}(\hat{P}_x, Q) > \varepsilon)
\le 2 \exp(-2|\kappa|\varepsilon^2)$ for all `ε ≥ 0`. -/
theorem dkw_two_sided_lt {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ | ε < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le Q hε

/-- One-sided DKWMR inequality (empirical minus true CDF) for a mutually independent i.i.d.
family `(X_i)_{i ∈ κ}` on an arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_one_sided_empirical_sub_cdf_ge {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ∃ t : ℝ, ε ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (PaperLib.ProbabilityTheory.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_ge_le
      (fun i ↦ (hX i).aemeasurable) hindep hmap hε)
  rcases hω with ⟨t, ht⟩
  exact ht.trans (le_csSup (bddAbove_empirical_sub_cdf Q _) ⟨t, rfl⟩)

/-- One-sided DKWMR inequality (true CDF minus empirical) for a mutually independent i.i.d.
family `(X_i)_{i ∈ κ}` on an arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_one_sided_cdf_sub_empirical_ge {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ∃ t : ℝ, ε ≤ cdf Q t - empiricalCdfOfFintype (fun i ↦ X i ω) t} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (PaperLib.ProbabilityTheory.measureReal_sSup_cdf_sub_empiricalCdfOfFintype_ge_le
      (fun i ↦ (hX i).aemeasurable) hindep hmap hε)
  rcases hω with ⟨t, ht⟩
  exact ht.trans (le_csSup (bddAbove_cdf_sub_empirical Q _) ⟨t, rfl⟩)

/-- Two-sided DKWMR inequality for a mutually independent i.i.d. family `(X_i)_{i ∈ κ}` on an
arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_two_sided {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  dvoretzkyKieferWolfowitz_massart hX hindep hmap hε

/-- Strict-threshold two-sided DKWMR inequality for a mutually independent i.i.d. family
`(X_i)_{i ∈ κ}` on an arbitrary probability space `(Ω, μ)`. -/
theorem iIndepFun.dkw_two_sided_lt {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ] {Q : Measure ℝ}
    [IsProbabilityMeasure Q] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω : Ω | ε < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) :=
  PaperLib.ProbabilityTheory.measureReal_kolmogorovSmirnovDist_gt_le
    (fun i ↦ (hX i).aemeasurable) hindep hmap hε

-- Non-vacuity and exponent-sharpness witness on a single `Uniform(0, 1)` sample at `ε = 1 / 2`.
example :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ Q
    (0 : ℝ) < μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} ∧
      μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} ≤
        Real.exp (-2 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) ∧
      Real.exp (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) <
        μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} := by
  let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ Q
  have hcdf_half : cdf Q (1 / 2) = 1 / 2 := by
    have h := TauCeti.Probability.cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one (1 / 2)
    norm_num at h
    exact h
  have hsub : {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} ⊆
      {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} := by
    intro x hx
    refine ⟨1 / 2, ?_⟩
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin, Fin.sum_univ_one,
      Set.indicator_of_mem (by simpa using hx : x 0 ∈ Set.Iic (1 / 2)), Pi.one_apply, Nat.cast_one,
      inv_one, one_mul, hcdf_half]
    norm_num
  have hval : μ.real {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} = 1 / 2 := by
    have heq : {x : Fin 1 → ℝ | x 0 ≤ 1 / 2} = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Iic (1 / 2) := rfl
    have hIic : Q (Set.Iic (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have h := (ofReal_cdf Q (1 / 2)).symm
      rwa [hcdf_half] at h
    rw [heq, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
      (measurePreserving_eval (fun _ : Fin 1 ↦ Q) 0).map_eq, hIic,
      ENNReal.toReal_ofReal (by norm_num)]
  have hge : (1 / 2 : ℝ) ≤
      μ.real {x : Fin 1 → ℝ | ∃ t : ℝ, (1 / 2 : ℝ) ≤ empiricalCdfOfFintype x t - cdf Q t} :=
    hval.symm.trans_le (measureReal_mono hsub)
  have hdkw := dkw_one_sided_empirical_sub_cdf_ge (κ := Fin 1) Q (ε := 1 / 2) (by norm_num)
  have hexp_lt : Real.exp (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) < 1 / 2 := by
    rw [show (-4 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) = -1 by norm_num, Real.exp_neg,
      inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith
    linarith
  exact ⟨lt_of_lt_of_le (by norm_num) hge, by simpa using hdkw, hexp_lt.trans_le hge⟩

end ProbabilityTheory
