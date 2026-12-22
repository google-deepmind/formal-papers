/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.Calibration
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.Auerbach
import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.SupNormRate

/-!
# Norm-Independent Fournier–Guillin Empirical $1$-Wasserstein Concentration Rates

This module proves the norm-independent non-asymptotic concentration theorem of Fournier and
Guillin (2015) for the $1$-Wasserstein distance between a Borel probability measure $\mu$ on a
finite-dimensional real normed space $(E, \lVert \cdot \rVert)$ ($\dim_{\mathbb{R}} E \ne 2$) with
finite stretched-exponential moments $\int \exp(\lVert x \rVert^a)\,d\mu(x) \le A$ ($a > 1$,
$A \ge 1$) and its empirical measure $\hat{\mu}_\omega$ of $K \ge 1$ i.i.d. samples, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Norm-independent concentration on any finite-dimensional real normed space**:
   `MeasureTheory.exists_fournierGuillin_concentration` combines Auerbach sup-norm coordinates and
   inverse-Lipschitz Wasserstein stability with the sup-norm concentration bound to deduce both the
   upper tail bound
   $$(\mu^{\otimes K})\bigl\{\omega : W_1(\mu, \hat{\mu}_\omega) > \varepsilon\bigr\}
     \le \Phi_{c, q, \dim_{\mathbb{R}} E, a}(K, \varepsilon)$$
   and the complementary lower ball bound
   $$1 - \Phi_{c, q, \dim_{\mathbb{R}} E, a}(K, \varepsilon)
     \le (\mu^{\otimes K})\bigl\{\omega : W_1(\mu, \hat{\mu}_\omega) \le \varepsilon\bigr\}$$
   on every finite-dimensional real normed space $E$ with $\dim_{\mathbb{R}} E \ne 2$.
2. **Concrete three-dimensional Euclidean witness**: `MeasureTheory.fournierGuillin_rate_r3_witness`
   instantiates `MeasureTheory.exists_fournierGuillin_concentration` on $\mathbb{R}^3$
   ($p = 3 \ne 2$, $a = 2$, $A = 1$) at $\delta_0$.

## Main results

- `MeasureTheory.exists_fournierGuillin_concentration`: non-asymptotic two-sided empirical
  $1$-Wasserstein concentration inequality on any finite-dimensional real normed space with
  $\dim_{\mathbb{R}} E \ne 2$.
- `MeasureTheory.fournierGuillin_rate_r3_witness`: concrete three-dimensional Euclidean Dirac
  instantiation.

## References

* N. Fournier and A. Guillin, *On the rate of convergence in Wasserstein distance of the empirical
  measure*, Probab. Theory Relat. Fields **162** (2015), 707–738, Theorem 2,
  doi:10.1007/s00440-014-0583-7.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, Ch. 6, doi:10.1007/978-3-540-71050-9,
  ISBN 978-3-540-71049-3.
* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).

## Tags

optimal transport, Wasserstein distance, empirical measure, concentration inequality, Auerbach basis
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Norm-Independent Concentration on Finite-Dimensional Normed Spaces -/

section NormIndependentMain

private lemma fournierGuillinTailBound_div_le
    {c₁ q₁ : ℝ} {p K : ℕ} {a M ε : ℝ}
    (hq₁ : 0 < q₁) (ha : 0 < a) (hc₁ : 0 ≤ c₁) (hM : 1 ≤ M) (hε : 0 < ε) :
    fournierGuillinTailBound c₁ q₁ p a K (ε / M) ≤
      fournierGuillinTailBound c₁ (q₁ / (M ^ max p 2 * M ^ a)) p a K ε := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let q : ℝ := q₁ / (M ^ max p 2 * M ^ a)
  let ε' : ℝ := ε / M
  by_cases hε'1 : ε' ≤ 1
  · rw [fournierGuillinTailBound_of_le_one hε'1]
    by_cases hε1 : ε ≤ 1
    · rw [fournierGuillinTailBound_of_le_one hε1]
      have hq_le : q ≤ q₁ / M ^ max p 2 := by
        dsimp only [q]
        exact div_le_div_of_nonneg_left hq₁.le (by positivity)
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hM ha.le))
      have hexp_le : -q₁ * (K : ℝ) * ε' ^ max p 2 ≤ -q * (K : ℝ) * ε ^ max p 2 := by
        dsimp only [ε']
        rw [div_pow]
        have h1 : q * M ^ max p 2 ≤ q₁ :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < M ^ max p 2)).1 hq_le
        have h2 : q * ε ^ max p 2 ≤ q₁ * (ε ^ max p 2 / M ^ max p 2) := by
          have hM2_ne : M ^ max p 2 ≠ 0 := by positivity
          calc q * ε ^ max p 2
              = (q * M ^ max p 2) * (ε ^ max p 2 / M ^ max p 2) := by field_simp [hM2_ne]
            _ ≤ q₁ * (ε ^ max p 2 / M ^ max p 2) := by gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) hc₁
    · push Not at hε1
      rw [fournierGuillinTailBound_of_one_lt hε1]
      have hε_le_M : ε ≤ M := (div_le_one hM_pos).1 hε'1
      have hpow_low : (1 / M) ^ max p 2 ≤ ε' ^ max p 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hε1.le hM_pos.le) _
      have hpow_high : ε ^ a ≤ M ^ a := Real.rpow_le_rpow hε.le hε_le_M ha.le
      have hqε_le : q * ε ^ a ≤ q₁ * ε' ^ max p 2 := by
        have h1 : q * M ^ a ≤ q₁ / M ^ max p 2 := by
          dsimp only [q]
          have hM_ne : M ^ a ≠ 0 := by positivity
          have hM2_ne : M ^ max p 2 ≠ 0 := by positivity
          field_simp [hM_ne, hM2_ne]
          exact le_rfl
        have h2 : q₁ / M ^ max p 2 = q₁ * (1 / M) ^ max p 2 := by
          rw [one_div, inv_pow, div_eq_mul_inv]
        calc q * ε ^ a ≤ q * M ^ a := by gcongr
          _ ≤ q₁ / M ^ max p 2 := h1
          _ = q₁ * (1 / M) ^ max p 2 := h2
          _ ≤ q₁ * ε' ^ max p 2 := by gcongr
      have hexp_le : -q₁ * (K : ℝ) * ε' ^ max p 2 ≤ -q * (K : ℝ) * ε ^ a := by
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) hc₁
  · push Not at hε'1
    have hε1 : 1 < ε := by
      have := (one_lt_div hM_pos).1 hε'1
      linarith
    rw [fournierGuillinTailBound_of_one_lt hε'1, fournierGuillinTailBound_of_one_lt hε1]
    have hq_le : q ≤ q₁ / M ^ a := by
      dsimp only [q]
      exact div_le_div_of_nonneg_left hq₁.le (by positivity)
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))
    have hexp_le : -q₁ * (K : ℝ) * ε' ^ a ≤ -q * (K : ℝ) * ε ^ a := by
      dsimp only [ε']
      rw [Real.div_rpow hε.le hM_pos.le]
      have h1 : q * M ^ a ≤ q₁ := (le_div_iff₀ (by positivity : (0 : ℝ) < M ^ a)).1 hq_le
      have h2 : q * ε ^ a ≤ q₁ * (ε ^ a / M ^ a) := by
        have hMa_ne : M ^ a ≠ 0 := by positivity
        calc q * ε ^ a = (q * M ^ a) * (ε ^ a / M ^ a) := by field_simp [hMa_ne]
          _ ≤ q₁ * (ε ^ a / M ^ a) := by gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) K]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) hc₁

/-- **Norm-independent Fournier–Guillin empirical $1$-Wasserstein concentration.**
For every finite-dimensional real normed space $E$ with $\dim_{\mathbb{R}} E \ne 2$,
stretched-exponential exponent $a > 1$, and moment bound $A \ge 1$, there exist constants
$c > 1$ and $q > 0$ depending only on $(E, a, A)$ (constructed solely from
$(\dim_{\mathbb{R}} E, a, A)$, independent of $\mu, K, \varepsilon$) such that for every Borel
probability measure $\mu$ on $E$ satisfying $\int \exp(\lVert x \rVert^a)\,d\mu(x) \le A$,
every nonempty sample size $K \ge 1$, and every deviation level $\varepsilon > 0$,
$$(\mu^{\otimes K})\bigl\{\omega : W_1(\mu, \hat{\mu}_\omega) > \varepsilon\bigr\}
  \le \Phi_{c, q, \dim_{\mathbb{R}} E, a}(K, \varepsilon)$$
and, complementarily,
$$1 - \Phi_{c, q, \dim_{\mathbb{R}} E, a}(K, \varepsilon)
  \le (\mu^{\otimes K})\bigl\{\omega : W_1(\mu, \hat{\mu}_\omega) \le \varepsilon\bigr\}.$$ -/
theorem exists_fournierGuillin_concentration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hp : Module.finrank ℝ E ≠ 2) {a A : ℝ} (ha : 1 < a) (hA : 1 ≤ A) :
    ∃ c q : ℝ, 1 < c ∧ 0 < q ∧
      ∀ (μ : Measure E) [IsProbabilityMeasure μ],
        Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ →
        (∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) →
        ∀ {K : ℕ} [NeZero K], ∀ {ε : ℝ}, 0 < ε →
          (Measure.pi fun _ : Fin K ↦ μ).real
            {ω | ENNReal.ofReal ε <
              TauCeti.wassersteinEDist 1 μ
                (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
            fournierGuillinTailBound c q (Module.finrank ℝ E) a K ε ∧
          1 - fournierGuillinTailBound c q (Module.finrank ℝ E) a K ε ≤
            (Measure.pi fun _ : Fin K ↦ μ).real
              {ω | TauCeti.wassersteinEDist 1 μ
                (TauCeti.Probability.empiricalMeasureOfFintype ω) ≤ ENNReal.ofReal ε} := by
  let p : ℕ := Module.finrank ℝ E
  obtain ⟨c₁, q₁, hc₁, hq₁, hsup⟩ := exists_fournierGuillin_supNorm_concentration hp ha hA
  obtain ⟨T, hT_norm, hT_w1⟩ := toReal_wassersteinEDist_one_empirical_le_finrank_mul_map (E := E)
  have hT_cont : Continuous T :=
    AddMonoidHomClass.continuous_of_bound T 1 (fun x ↦ by simpa only [one_mul] using hT_norm x)
  have hT_meas : Measurable T := hT_cont.measurable
  have ha0 : 0 < a := zero_lt_one.trans ha
  let M : ℝ := max (p : ℝ) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let q : ℝ := q₁ / (M ^ max p 2 * M ^ a)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  refine ⟨c₁, q, hc₁, hq_pos, fun μ _ hint hA_int {K} _ {ε} hε0 ↦ ?_⟩
  -- Step 1: Push forward μ along the Auerbach coordinate map T and check moments.
  let P : Measure (Fin K → E) := Measure.pi fun _ : Fin K ↦ μ
  let μ_sup : Measure (Fin p → ℝ) := μ.map T
  have : IsProbabilityMeasure μ_sup :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨hint_sup, hA_sup_le⟩ := integrable_exp_rpow_norm_map hT_meas ha0.le hT_norm hint
  have hA_sup : ∫ y, Real.exp (‖y‖ ^ a) ∂μ_sup ≤ A := hA_sup_le.trans hA_int
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_exp_rpow ha hint
  have hμ_sup_mom : TauCeti.HasFiniteMoment 1 μ_sup :=
    hasFiniteMoment_one_of_exp_rpow ha hint_sup
  -- Step 2: Rescale ε' = ε / M and reduce the empirical deviation event along Φ ω = T ∘ ω.
  let ε' : ℝ := ε / M
  have hε'_pos : 0 < ε' := div_pos hε0 hM_pos
  let Φ : (Fin K → E) → (Fin K → (Fin p → ℝ)) := fun ω k ↦ T (ω k)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.2 fun k ↦ hT_meas.comp (measurable_pi_apply k)
  let S_sup : Set (Fin K → (Fin p → ℝ)) :=
    {η | ENNReal.ofReal ε' <
      TauCeti.wassersteinEDist 1 μ_sup
        (TauCeti.Probability.empiricalMeasureOfFintype η)}
  have hS_sup_meas : MeasurableSet S_sup := by
    have heq : S_sup = {η | TauCeti.wassersteinEDist 1 μ_sup
        (TauCeti.Probability.empiricalMeasureOfFintype η) ≤ ENNReal.ofReal ε'}ᶜ := by
      ext η
      simp only [S_sup, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [heq]
    exact (measurableSet_wassersteinEDist_empirical_le hμ_sup_mom hε'_pos.le).compl
  have hsub_ev : {ω : Fin K → E | ENNReal.ofReal ε <
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω)} ⊆ Φ ⁻¹' S_sup := by
    intro ω hω
    simp only [Set.mem_preimage, S_sup, Set.mem_ofPred_eq] at hω ⊢
    let ν : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure E)
    have hfin_W : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ_mom).1 (hasFiniteMoment_one_empirical measurable_edist ω)
    have hW_gt : ε < (TauCeti.wassersteinEDist 1 μ ν).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hε0.le hfin_W).1 hω
    have hstab : (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
        M * (TauCeti.wassersteinEDist 1 μ_sup
          (TauCeti.Probability.empiricalMeasureOfFintype (T ∘ ω))).toReal :=
      (hT_w1 hμ_sup_mom ω).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
    have hgt' : ε' < (TauCeti.wassersteinEDist 1 μ_sup
        (TauCeti.Probability.empiricalMeasureOfFintype (Φ ω))).toReal := by
      dsimp only [ε', Φ, Function.comp_def] at hstab ⊢
      rw [div_lt_iff₀ hM_pos]
      linarith
    exact (ENNReal.ofReal_lt_iff_lt_toReal hε'_pos.le
      ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hμ_sup_mom).1
        (hasFiniteMoment_one_empirical measurable_edist (Φ ω)))).2 hgt'
  -- Step 3: Apply sup-norm concentration to μ_sup at scale ε' and absorb M into q.
  have hpi_map : P.map Φ = Measure.pi fun _ : Fin K ↦ μ_sup := by
    dsimp only [P, μ_sup, Φ, p]
    exact Measure.pi_map_pi (μ := fun _ : Fin K ↦ μ) fun _ ↦ hT_meas.aemeasurable
  have hbound_eps' : fournierGuillinTailBound c₁ q₁ p a K ε' ≤
      fournierGuillinTailBound c₁ q p a K ε :=
    fournierGuillinTailBound_div_le hq₁ ha0 (zero_le_one.trans hc₁.le) hM_ge1 hε0
  have hupper : P.real {ω | ENNReal.ofReal ε <
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
      fournierGuillinTailBound c₁ q p a K ε := by
    calc P.real {ω | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype ω)}
        ≤ P.real (Φ ⁻¹' S_sup) := measureReal_mono hsub_ev
      _ = (P.map Φ).real S_sup := by simp only [Measure.real, Measure.map_apply hΦ_meas hS_sup_meas]
      _ = (Measure.pi fun _ : Fin K ↦ μ_sup).real S_sup := by rw [hpi_map]
      _ ≤ fournierGuillinTailBound c₁ q₁ p a K ε' := hsup μ_sup hint_sup hA_sup hε'_pos
      _ ≤ fournierGuillinTailBound c₁ q p a K ε := hbound_eps'
  -- Step 4: Take complements in the product probability space for the lower ball bound.
  refine ⟨hupper, ?_⟩
  let B : Set (Fin K → E) :=
    {ω | TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype ω) ≤ ENNReal.ofReal ε}
  have hB_meas : MeasurableSet B := measurableSet_wassersteinEDist_empirical_le hμ_mom hε0.le
  have hBc_eq : Bᶜ = {ω | ENNReal.ofReal ε <
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω)} := by
    ext ω
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hcompl : P.real B + P.real Bᶜ = 1 :=
    (measureReal_add_measureReal_compl (μ := P) hB_meas).trans probReal_univ
  rw [hBc_eq] at hcompl
  linarith

/-- Concrete three-dimensional Euclidean witness ($\mathbb{R}^3$, $p = 3 \ne 2$, $a = 2$,
$A = 1$, $\mu = \delta_0$): `Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3`,
$\int \exp(\lVert x \rVert_2^2)\,d\delta_0(x) \le 1$, and `exists_fournierGuillin_concentration`
produces constants $c > 1$ and $q > 0$ bounding the empirical $1$-Wasserstein deviation
probability on $\mathbb{R}^3$ for every nonempty sample size $K \ge 1$ and every
$\varepsilon > 0$. -/
theorem fournierGuillin_rate_r3_witness :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (‖x‖ ^ (2 : ℝ)))
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) ∧
      (∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (‖x‖ ^ (2 : ℝ))
        ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) ≤ 1) ∧
      ∃ c q : ℝ, 1 < c ∧ 0 < q ∧
        ∀ {K : ℕ} [NeZero K], ∀ {ε : ℝ}, 0 < ε →
          (Measure.pi fun _ : Fin K ↦ Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))).real
            {ω | ENNReal.ofReal ε <
              TauCeti.wassersteinEDist 1 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)))
                (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
            fournierGuillinTailBound c q 3 2 K ε := by
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (‖x‖ ^ (2 : ℝ)))
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) := integrable_dirac (by simp)
  have hA : ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (‖x‖ ^ (2 : ℝ))
      ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) ≤ 1 := by simp
  obtain ⟨c, q, hc, hq, hconc⟩ :=
    exists_fournierGuillin_concentration (E := EuclideanSpace ℝ (Fin 3))
      (by omega) (by norm_num : (1 : ℝ) < 2) le_rfl
  refine ⟨hfin, hint, hA, c, q, hc, hq, fun {K} _ {ε} hε ↦ ?_⟩
  have h := (hconc (Measure.dirac 0) hint hA (K := K) hε).1
  rw [hfin] at h
  exact h

end NormIndependentMain

end MeasureTheory
