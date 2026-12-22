module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multivariate Gaussian Mechanism for Differential Privacy

This module extends the scalar Gaussian mechanism of
`PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism` to finite product spaces,
arbitrary finite-dimensional real inner product spaces, and `EuclideanSpace ℝ ι` in the
small-privacy-budget regime $0 < \varepsilon \le 1$:

1. **Single-coordinate product indistinguishability**: if two finite product probability
   measures differ in at most one coordinate $i_0$, where their marginals are
   $(\varepsilon, \delta)$-indistinguishable ($\varepsilon, \delta \ge 0$), then the full product
   measures are $(\varepsilon, \delta)$-indistinguishable.
2. **Isotropic Gaussian mechanism on finite-dimensional inner product spaces**: rotational
   invariance of `ProbabilityTheory.stdGaussian` aligns the mean shift $\mu_1 - \mu_2$ with the
   first vector of an orthonormal basis (`OrthonormalBasis.fromOrthogonalSpanSingleton`),
   reducing $(\varepsilon, \delta)$-indistinguishability of
   $(\mu_1 + \sigma Z)_* \gamma_E$ and $(\mu_2 + \sigma Z)_* \gamma_E$ to the one-dimensional
   Gaussian mechanism.
3. **Multivariate Gaussian mechanism on `EuclideanSpace ℝ ι`**: characterizing
   `ProbabilityTheory.multivariateGaussian μ (σ ^ 2 • 1)` via `ProbabilityTheory.IsGaussian.ext`
   as $(\mu + \sigma Z)_* \gamma_{\mathbb{R}^\iota}$ yields $(\varepsilon, \delta)$-differential
   privacy for queries of $\ell_2$-sensitivity at most $\Delta$ when
   $\sigma \ge \kappa \Delta / \varepsilon$ and $2 \ln(1.25 / \delta) \le \kappa^2$.
4. **High-probability sensitivity conditioning**: if two random vectors $X_1, X_2 : \Omega \to E$
   satisfy $\mathbb{P}(\|X_1 - X_2\| > \Delta) \le \beta$, then adding independent isotropic
   Gaussian noise $\sigma Z$ yields $(\varepsilon, \delta + \beta)$-indistinguishability (and
   $(\varepsilon, \delta + \beta)$-seed differential privacy for randomized queries).
5. **Witnesses**: positive $(\varepsilon, 1/4)$-privacy witness for $\varepsilon \in (0, 1]$ and
   sharpness counterexample for $\varepsilon = 16 > 1$ on `EuclideanSpace ℝ (Fin 2)`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `InformationTheory.isApproxIndistinguishable_pi_single`:
  $(\varepsilon, \delta)$-indistinguishability of finite product probability measures differing in a
  single coordinate.
- `InformationTheory.isApproxIndistinguishable_stdGaussian_add`: $(\varepsilon, \delta)$-approximate
  indistinguishability of shifted isotropic standard Gaussian laws on finite-dimensional real
  inner product spaces.
- `InformationTheory.isDifferentiallyPrivate_stdGaussian_add`: $(\varepsilon, \delta)$-differential
  privacy of the additive standard Gaussian mechanism on finite-dimensional real inner product
  spaces.
- `InformationTheory.multivariateGaussian_smul_one_eq_map_stdGaussian`: equality
  $\mathcal{N}(\mu, \sigma^2 I) = (\mu + \sigma \cdot \_)_* \gamma_{\mathbb{R}^\iota}$ on
  `EuclideanSpace ℝ ι`.
- `InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one`:
  $(\varepsilon, \delta)$-indistinguishability for `ProbabilityTheory.multivariateGaussian` with
  isotropic covariance $\sigma^2 I$.
- `InformationTheory.isDifferentiallyPrivate_gaussianEuclidean`:
  $(\varepsilon, \delta)$-differential privacy of the multivariate Gaussian mechanism on
  `EuclideanSpace ℝ ι`.
- `InformationTheory.isApproxIndistinguishable_add_stdGaussian_of_prob_le`,
  `InformationTheory.isSeedDifferentiallyPrivate_add_stdGaussian_of_prob_le`: high-probability
  $\ell_2$-sensitivity conditioning for additive isotropic Gaussian noise.
- `InformationTheory.isDifferentiallyPrivate_finTwo_gaussianEuclidean`,
  `InformationTheory.not_isDifferentiallyPrivate_finTwo_gaussianEuclidean_gt_one`: positive
  witness for $\varepsilon \in (0, 1]$ and sharpness counterexample for $\varepsilon > 1$ on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Kennon Stewart, *Form and Function: Machine Unlearning as a Problem of Misaligned States*,
  arXiv:2605.17590 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace InformationTheory

/-! ### Single-coordinate product indistinguishability -/

private lemma measureReal_prod_le_exp_mul_add_of_left {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {P₁ P₂ : Measure X} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Q : Measure Y) [IsProbabilityMeasure Q] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hP : ∀ A : Set X, MeasurableSet A → P₁.real A ≤ Real.exp ε * P₂.real A + δ)
    {S : Set (X × Y)} (hS : MeasurableSet S) :
    (P₁.prod Q).real S ≤ Real.exp ε * (P₂.prod Q).real S + δ := by
  have h1 : (P₁.prod Q) S ≤
      ENNReal.ofReal (Real.exp ε) * (P₂.prod Q) S + ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
    have hpt : ∀ y : Y, P₁ ((fun x ↦ (x, y)) ⁻¹' S) ≤
        ENNReal.ofReal (Real.exp ε) * P₂ ((fun x ↦ (x, y)) ⁻¹' S) + ENNReal.ofReal δ := by
      intro y
      have hSy : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' S) := hS.preimage (by fun_prop)
      rw [← ofReal_measureReal, ← ofReal_measureReal,
        ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ]
      exact ENNReal.ofReal_le_ofReal (hP _ hSy)
    calc
      ∫⁻ y, P₁ ((fun x ↦ (x, y)) ⁻¹' S) ∂Q
          ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp ε) * P₂ ((fun x ↦ (x, y)) ⁻¹' S) +
              ENNReal.ofReal δ) ∂Q :=
        lintegral_mono hpt
      _ = (∫⁻ y, ENNReal.ofReal (Real.exp ε) * P₂ ((fun x ↦ (x, y)) ⁻¹' S) ∂Q) +
            ∫⁻ _, ENNReal.ofReal δ ∂Q :=
        lintegral_add_right _ measurable_const
      _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ y, P₂ ((fun x ↦ (x, y)) ⁻¹' S) ∂Q) +
            ENNReal.ofReal δ * Q Set.univ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
      _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ y, P₂ ((fun x ↦ (x, y)) ⁻¹' S) ∂Q) +
            ENNReal.ofReal δ := by
        simp
  have hfin : ENNReal.ofReal (Real.exp ε) * (P₂.prod Q) S + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal hδ] at hreal
  exact hreal

private lemma isApproxIndistinguishable_prod_left {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {P₁ P₂ : Measure X} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Q : Measure Y) [IsProbabilityMeasure Q] {ε δ : ℝ}
    (hP : IsApproxIndistinguishable ε δ P₁ P₂) (hδ : 0 ≤ δ) :
    IsApproxIndistinguishable ε δ (P₁.prod Q) (P₂.prod Q) := by
  rw [isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [approxIndistinguishableReal_iff]
  refine ⟨measureReal_prod_le_exp_mul_add_of_left Q hδ
      (fun A hA ↦ (hP.approxIndistinguishableReal hA).le_exp_mul_add_left) hS,
    measureReal_prod_le_exp_mul_add_of_left Q hδ
      (fun A hA ↦ (hP.approxIndistinguishableReal hA).le_exp_mul_add_right) hS⟩

/-- Single-coordinate approximate indistinguishability on finite product spaces: if two finite
product probability measures agree on all coordinates $i \ne i_0$ and their marginals at $i_0$
are $(\varepsilon, \delta)$-indistinguishable ($\varepsilon, \delta \ge 0$), then the full
product measures are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_pi_single {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {ε δ : ℝ} (i₀ : ι) (h_eq : ∀ i, i ≠ i₀ → μ i = ν i)
    (h0 : IsApproxIndistinguishable ε δ (μ i₀) (ν i₀)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxIndistinguishable ε δ (Measure.pi μ) (Measure.pi ν) := by
  let _ := hε
  classical
  let p : ι → Prop := fun i ↦ i = i₀
  let instUniq : Unique (Subtype p) :=
    { default := ⟨i₀, rfl⟩
      uniq := fun ⟨i, hi⟩ ↦ Subtype.ext hi }
  let u : MeasurableEquiv (∀ i : Subtype p, α i) (α i₀) :=
    @MeasurableEquiv.piUnique (Subtype p) (fun i : Subtype p ↦ α i) _ instUniq
  let e₁ : (∀ i, α i) ≃ᵐ (∀ i : Subtype p, α i) × (∀ i : {i // ¬ p i}, α i) :=
    MeasurableEquiv.piEquivPiSubtypeProd α p
  let e₂ : (∀ i : Subtype p, α i) × (∀ i : {i // ¬ p i}, α i) ≃ᵐ
      α i₀ × (∀ i : {i // ¬ p i}, α i) :=
    MeasurableEquiv.prodCongr u (MeasurableEquiv.refl _)
  let e : (∀ i, α i) ≃ᵐ α i₀ × (∀ i : {i // ¬ p i}, α i) := e₁.trans e₂
  have hmap_eq : ∀ ρ : ∀ i, Measure (α i), [∀ i, IsProbabilityMeasure (ρ i)] →
      (Measure.pi ρ).map e =
        (ρ i₀).prod (Measure.pi fun i : {i // ¬ p i} ↦ ρ i) := by
    intro ρ _
    have he_comp : (e : (∀ i, α i) → α i₀ × (∀ i : {i // ¬ p i}, α i)) =
        Prod.map u id ∘ e₁ := rfl
    have hmp := @measurePreserving_piUnique (Subtype p) (Subtype.fintype p)
      (fun i : Subtype p ↦ α i) instUniq _ (fun i : Subtype p ↦ ρ i)
    rw [he_comp, ← Measure.map_map (u.measurable.prodMap measurable_id) e₁.measurable,
      (measurePreserving_piEquivPiSubtypeProd ρ p).map_eq,
      ← Measure.map_prod_map _ _ u.measurable measurable_id]
    congr 1
    · exact hmp.map_eq
    · exact Measure.map_id
  have hrest : (fun i : {i // ¬ p i} ↦ μ i) = (fun i : {i // ¬ p i} ↦ ν i) :=
    funext fun j ↦ h_eq j.val j.property
  have hprod : IsApproxIndistinguishable ε δ
      ((μ i₀).prod (Measure.pi fun i : {i // ¬ p i} ↦ μ i))
      ((ν i₀).prod (Measure.pi fun i : {i // ¬ p i} ↦ ν i)) := by
    rw [← hrest]
    exact isApproxIndistinguishable_prod_left _ h0 hδ
  have hmapped : IsApproxIndistinguishable ε δ ((Measure.pi μ).map e) ((Measure.pi ν).map e) := by
    rw [hmap_eq μ, hmap_eq ν]
    exact hprod
  have hback := hmapped.map e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, MeasurableEquiv.symm_comp_self,
    Measure.map_id, Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id] at hback

/-! ### Isotropic Gaussian mechanism on finite-dimensional inner product spaces -/

private lemma exists_orthonormalBasis_zero_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) {v : E} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ E, b 0 = v := by
  have hv_ne : v ≠ 0 := by
    intro h0
    simp [h0] at hv
  have : Fact (Module.finrank ℝ E = m + 1) := ⟨hm⟩
  let b_perp : OrthonormalBasis (Fin m) ℝ (ℝ ∙ v)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton m hv_ne
  let f : Fin (m + 1) → E := Fin.cases v (fun j ↦ (b_perp j : E))
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · simp [f, hv]
    · intro j'
      have horth : inner ℝ v (b_perp j' : E) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v)
          (b_perp j').property
      simp [f, horth, ne_comm.mp (Fin.succ_ne_zero j')]
    · intro i'
      have horth : inner ℝ (b_perp i' : E) v = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v)
          (b_perp i').property
      simp [f, horth]
    · intro j' i'
      simp only [f, Fin.cases_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp b_perp.orthonormal i' j'
  have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℝ E := by
    simp [hm]
  let B : Module.Basis (Fin (m + 1)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hf_orth.linearIndependent hcard
  have hB_eq : (B : Fin (m + 1) → E) = f :=
    coe_basisOfLinearIndependentOfCardEqFinrank hf_orth.linearIndependent hcard
  refine ⟨B.toOrthonormalBasis (hB_eq.symm ▸ hf_orth), ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, hB_eq]
  simp [f]

private lemma gaussianReal_map_add_const_mul (a σ : ℝ) :
    (gaussianReal 0 1).map (fun u : ℝ ↦ a + σ * u) =
      gaussianReal a ⟨σ ^ 2, sq_nonneg σ⟩ := by
  have hcomp : (fun u : ℝ ↦ a + σ * u) = (fun u : ℝ ↦ a + u) ∘ (fun u : ℝ ↦ σ * u) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add a) (measurable_const_mul σ),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp [mul_zero]
  rfl

private lemma stdGaussian_add_smul_eq_map_pi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (μ₀ : E) (c σ : ℝ) :
    (stdGaussian E).map (fun z ↦ (μ₀ + c • b 0) + σ • z) =
      (Measure.pi fun i : Fin (m + 1) ↦
        gaussianReal (if i = 0 then c else 0) ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x ↦ μ₀ + ∑ i, x i • b i) := by
  let a : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then c else 0
  have hpi : (Measure.pi fun i : Fin (m + 1) ↦ gaussianReal (a i) ⟨σ ^ 2, sq_nonneg σ⟩) =
      (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map
        (fun y i ↦ a i + σ * y i) := by
    have hfun : (fun i : Fin (m + 1) ↦ gaussianReal (a i) ⟨σ ^ 2, sq_nonneg σ⟩) =
        (fun i : Fin (m + 1) ↦ (gaussianReal 0 1).map (fun u ↦ a i + σ * u)) :=
      funext fun i ↦ (gaussianReal_map_add_const_mul (a i) σ).symm
    rw [hfun, ← Measure.pi_map_pi (f := fun i u ↦ a i + σ * u)
      (fun i ↦ ((measurable_const_add (a i)).comp (measurable_const_mul σ)).aemeasurable)]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, hpi,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext y
  have hsum : (∑ i : Fin (m + 1), (a i + σ * y i) • b i) =
      c • b 0 + σ • ∑ i : Fin (m + 1), y i • b i := by
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    congr 1
    simp [a]
  simp only [Function.comp_apply, hsum]
  abel

/-- Multivariate Gaussian $(\varepsilon, \delta)$-indistinguishability on any finite-dimensional
real inner product space $E$: if $\|\mu_1 - \mu_2\| \le \Delta$ with $\Delta > 0$,
$0 < \varepsilon \le 1$, $\delta > 0$, $\kappa > 0$ satisfies $2 \ln(1.25 / \delta) \le \kappa^2$,
and $\sigma \ge \kappa \Delta / \varepsilon$, then $(\mu_1 + \sigma Z)_* \gamma_E$ and
$(\mu_2 + \sigma Z)_* \gamma_E$ are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_stdGaussian_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ₁ μ₂ : E} {Δ ε δ κ σ : ℝ} (hμ : ‖μ₁ - μ₂‖ ≤ Δ) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2)
    (hσ : κ * Δ / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      ((stdGaussian E).map (fun z ↦ μ₁ + σ • z))
      ((stdGaussian E).map (fun z ↦ μ₂ + σ • z)) := by
  by_cases heq : μ₁ = μ₂
  · subst heq
    have : IsProbabilityMeasure ((stdGaussian E).map (fun z ↦ μ₁ + σ • z)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    exact isApproxIndistinguishable_refl _ hε.le hδ.le
  · have hd_ne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr heq
    have hd_pos : 0 < ‖μ₁ - μ₂‖ := norm_pos_iff.mpr hd_ne
    have : Nontrivial E := ⟨⟨μ₁ - μ₂, 0, hd_ne⟩⟩
    have hrank_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
    let m : ℕ := Module.finrank ℝ E - 1
    have hm : Module.finrank ℝ E = m + 1 := (Nat.sub_add_cancel hrank_pos).symm
    let v : E := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hd_pos.ne']
    obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq hm hv_norm
    have hμ₁_eq : μ₁ = μ₂ + ‖μ₁ - μ₂‖ • b 0 := by
      rw [hb0]
      simp [v, smul_smul, mul_inv_cancel₀ hd_pos.ne']
    have hμ₂_eq : μ₂ = μ₂ + (0 : ℝ) • b 0 := by simp
    have h0_ind : IsApproxIndistinguishable ε δ
        (gaussianReal ‖μ₁ - μ₂‖ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
      refine isApproxIndistinguishable_gaussianReal ?_ hΔ hε hε1 hδ hκ hκ2 hσ
      simpa [abs_norm] using hμ
    have hprob1 : ∀ i : Fin (m + 1), IsProbabilityMeasure
        (gaussianReal (if i = 0 then ‖μ₁ - μ₂‖ else 0) ⟨σ ^ 2, sq_nonneg σ⟩) :=
      fun _ ↦ instIsProbabilityMeasureGaussianReal _ _
    have hprob2 : ∀ i : Fin (m + 1), IsProbabilityMeasure
        (gaussianReal (if i = 0 then (0 : ℝ) else 0) ⟨σ ^ 2, sq_nonneg σ⟩) :=
      fun _ ↦ instIsProbabilityMeasureGaussianReal _ _
    have hpi_ind : IsApproxIndistinguishable ε δ
        (Measure.pi fun i : Fin (m + 1) ↦
          gaussianReal (if i = 0 then ‖μ₁ - μ₂‖ else 0) ⟨σ ^ 2, sq_nonneg σ⟩)
        (Measure.pi fun i : Fin (m + 1) ↦
          gaussianReal (if i = 0 then (0 : ℝ) else 0) ⟨σ ^ 2, sq_nonneg σ⟩) := by
      refine isApproxIndistinguishable_pi_single (0 : Fin (m + 1)) ?_ ?_ hε.le hδ.le
      · intro i hi
        simp [hi]
      · simpa using h0_ind
    have hmap := hpi_ind.map (f := fun x : Fin (m + 1) → ℝ ↦ μ₂ + ∑ i, x i • b i) (by fun_prop)
    rwa [← stdGaussian_add_smul_eq_map_pi b μ₂ ‖μ₁ - μ₂‖ σ,
      ← stdGaussian_add_smul_eq_map_pi b μ₂ 0 σ, ← hμ₁_eq, ← hμ₂_eq] at hmap

/-- Additive isotropic Gaussian mechanism on any finite-dimensional real inner product space $E$:
if $q : (\mathrm{Fin}\,n \to Z) \to E$ has global sensitivity at most $\Delta > 0$,
$0 < \varepsilon \le 1$, $\delta > 0$, $\kappa > 0$ satisfies $2 \ln(1.25 / \delta) \le \kappa^2$,
and $\sigma \ge \kappa \Delta / \varepsilon$, then $x \mapsto (q(x) + \sigma Z)_* \gamma_E$ is
$(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_stdGaussian_add {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {q : (Fin n → Z) → E} {Δ ε δ κ σ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → ‖q x - q x'‖ ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ (stdGaussian E).map (fun z ↦ q x + σ • z)) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_stdGaussian_add (hq x x' hAdj) hΔ hε hε1 hδ hκ hκ2 hσ

/-! ### Multivariate Gaussian mechanism on `EuclideanSpace ℝ ι` -/

/-- On `EuclideanSpace ℝ ι`, the multivariate Gaussian measure
`multivariateGaussian μ ((σ ^ 2) • 1)` coincides with the pushforward of `stdGaussian` under
$z \mapsto \mu + \sigma z$. -/
theorem multivariateGaussian_smul_one_eq_map_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ μ + σ • z) := by
  have hcomp : (fun z : EuclideanSpace ℝ ι ↦ μ + σ • z) =
      (fun z ↦ μ + z) ∘ (σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) := rfl
  have hgaussian : IsGaussian ((stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ μ + σ • z)) := by
    rw [hcomp, ← Measure.map_map (measurable_const_add μ) (by fun_prop)]
    infer_instance
  apply ProbabilityTheory.IsGaussian.ext
  · simp only [id_eq]
    have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ x)
        (stdGaussian (EuclideanSpace ℝ ι)) := IsGaussian.integrable_id
    have hint_smul : Integrable (fun x : EuclideanSpace ℝ ι ↦ σ • x)
        (stdGaussian (EuclideanSpace ℝ ι)) := Integrable.smul σ hint
    rw [integral_id_multivariateGaussian, integral_map (by fun_prop) (by fun_prop),
      integral_add (integrable_const μ) hint_smul,
      integral_const, probReal_univ, one_smul, integral_smul, integral_id_stdGaussian,
      smul_zero, add_zero]
  · ext x y
    have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ)
    rw [covarianceBilin_multivariateGaussian hS x y, hcomp,
      ← Measure.map_map (measurable_const_add μ) (by fun_prop),
      covarianceBilin_map_const_add,
      covarianceBilin_map IsGaussian.memLp_two_id
        (σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x y,
      covarianceBilin_stdGaussian, innerSL_apply_apply]
    simp [Matrix.smul_mulVec, inner_smul_left, inner_smul_right, sq, mul_assoc,
      EuclideanSpace.inner_eq_star_dotProduct, ContinuousLinearMap.adjoint_id, dotProduct_comm]

/-- Multivariate Gaussian $(\varepsilon, \delta)$-indistinguishability on `EuclideanSpace ℝ ι`:
for $\|\mu_1 - \mu_2\| \le \Delta$ with $\Delta > 0$, $0 < \varepsilon \le 1$, $\delta > 0$,
$\kappa > 0$ satisfying $2 \ln(1.25 / \delta) \le \kappa^2$, and
$\sigma \ge \kappa \Delta / \varepsilon$, the laws $\mathcal{N}(\mu_1, \sigma^2 I)$ and
$\mathcal{N}(\mu_2, \sigma^2 I)$ are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_multivariateGaussian_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ₁ μ₂ : EuclideanSpace ℝ ι} {Δ ε δ κ σ : ℝ}
    (hμ : ‖μ₁ - μ₂‖ ≤ Δ) (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian μ₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rw [multivariateGaussian_smul_one_eq_map_stdGaussian,
    multivariateGaussian_smul_one_eq_map_stdGaussian]
  exact isApproxIndistinguishable_stdGaussian_add hμ hΔ hε hε1 hδ hκ hκ2 hσ

/-- Multivariate Gaussian mechanism on `EuclideanSpace ℝ ι`: if
$q : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has global
$\ell_2$-sensitivity at most $\Delta > 0$, $0 < \varepsilon \le 1$, $\delta > 0$, $\kappa > 0$
satisfies $2 \ln(1.25 / \delta) \le \kappa^2$, and $\sigma \ge \kappa \Delta / \varepsilon$, then
$x \mapsto \mathcal{N}(q(x), \sigma^2 I)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_gaussianEuclidean {Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ ε δ κ σ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → ‖q x - q x'‖ ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ multivariateGaussian (q x) ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_multivariateGaussian_smul_one
    (hq x x' hAdj) hΔ hε hε1 hδ hκ hκ2 hσ

/-! ### High-probability sensitivity conditioning -/

private lemma measureReal_add_stdGaussian_le_of_prob_le {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X₁ X₂ : Ω → E}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) {Δ β ε δ κ σ : ℝ} (hβ : 0 ≤ β)
    (hprob : P.real {ω | Δ < ‖X₁ ω - X₂ ω‖} ≤ β) (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ)
    {S : Set E} (hS : MeasurableSet S) :
    ((P.prod (stdGaussian E)).map (fun p ↦ X₁ p.1 + σ • p.2)).real S ≤
      Real.exp ε * ((P.prod (stdGaussian E)).map (fun p ↦ X₂ p.1 + σ • p.2)).real S +
        (δ + β) := by
  let G : Measure E := stdGaussian E
  let f₁ : Ω × E → E := fun p ↦ X₁ p.1 + σ • p.2
  let f₂ : Ω × E → E := fun p ↦ X₂ p.1 + σ • p.2
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  let B : Set Ω := {ω | Δ < ‖X₁ ω - X₂ ω‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  have h1 : ((P.prod G).map f₁) S ≤
      ENNReal.ofReal (Real.exp ε) * ((P.prod G).map f₂) S + ENNReal.ofReal (δ + β) := by
    rw [Measure.map_apply hf₁ hS, Measure.prod_apply (hf₁ hS),
      Measure.map_apply hf₂ hS, Measure.prod_apply (hf₂ hS)]
    have hpt : ∀ ω : Ω, G (Prod.mk ω ⁻¹' (f₁ ⁻¹' S)) ≤
        ENNReal.ofReal (Real.exp ε) * G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) +
          ENNReal.ofReal δ + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hω : ω ∈ B
      · simp only [hω, Set.indicator_of_mem]
        calc
          G (Prod.mk ω ⁻¹' (f₁ ⁻¹' S)) ≤ 1 := prob_le_one
          _ ≤ ENNReal.ofReal (Real.exp ε) * G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) +
                ENNReal.ofReal δ + 1 :=
            le_add_self
      · simp only [hω, not_false_eq_true, Set.indicator_of_notMem, add_zero]
        have hleΔ : ‖X₁ ω - X₂ ω‖ ≤ Δ := not_lt.mp hω
        have hind := (isApproxIndistinguishable_stdGaussian_add hleΔ hΔ hε hε1 hδ hκ hκ2
          hσ).approxIndistinguishableReal hS
        have hbound := hind.le_exp_mul_add_left
        rw [map_measureReal_apply (by fun_prop) hS,
          map_measureReal_apply (by fun_prop) hS] at hbound
        have hsub₁ : Prod.mk ω ⁻¹' (f₁ ⁻¹' S) = (fun z ↦ X₁ ω + σ • z) ⁻¹' S := rfl
        have hsub₂ : Prod.mk ω ⁻¹' (f₂ ⁻¹' S) = (fun z ↦ X₂ ω + σ • z) ⁻¹' S := rfl
        rw [hsub₁, hsub₂, ← ofReal_measureReal, ← ofReal_measureReal,
          ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
          ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ.le]
        exact ENNReal.ofReal_le_ofReal hbound
    calc
      ∫⁻ ω, G (Prod.mk ω ⁻¹' (f₁ ⁻¹' S)) ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp ε) * G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) +
              ENNReal.ofReal δ + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P :=
        lintegral_mono hpt
      _ = (∫⁻ ω, (ENNReal.ofReal (Real.exp ε) * G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) +
              ENNReal.ofReal δ) ∂P) +
            ∫⁻ ω, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P :=
        lintegral_add_right _ (measurable_const.indicator hB)
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp ε) * G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) ∂P) +
            (∫⁻ _, ENNReal.ofReal δ ∂P) + P B := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hB, one_mul]
      _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ ω, G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) ∂P) +
            ENNReal.ofReal δ * P Set.univ + ENNReal.ofReal (P.real B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
          ofReal_measureReal]
      _ ≤ ENNReal.ofReal (Real.exp ε) * (∫⁻ ω, G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) ∂P) +
            ENNReal.ofReal δ + ENNReal.ofReal β := by
        simp only [measure_univ, mul_one]
        gcongr
      _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ ω, G (Prod.mk ω ⁻¹' (f₂ ⁻¹' S)) ∂P) +
            ENNReal.ofReal (δ + β) := by
        rw [add_assoc, ← ENNReal.ofReal_add hδ.le hβ]
  have hfin : ENNReal.ofReal (Real.exp ε) * ((P.prod G).map f₂) S +
      ENNReal.ofReal (δ + β) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal (add_nonneg hδ.le hβ)] at hreal
  exact hreal

/-- High-probability sensitivity conditioning for additive isotropic Gaussian noise: if
$X_1, X_2 : \Omega \to E$ are measurable random vectors in a finite-dimensional real inner
product space $E$ with $P(\|X_1 - X_2\| > \Delta) \le \beta$, and $\sigma \ge \kappa \Delta /
\varepsilon$ where $0 < \varepsilon \le 1$, $\delta > 0$, and $2 \ln(1.25 / \delta) \le \kappa^2$,
then $(X_1(\omega) + \sigma Z)_* (P \otimes \gamma_E)$ and
$(X_2(\omega) + \sigma Z)_* (P \otimes \gamma_E)$ are
$(\varepsilon, \delta + \beta)$-indistinguishable. -/
theorem isApproxIndistinguishable_add_stdGaussian_of_prob_le {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X₁ X₂ : Ω → E}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) {Δ β ε δ κ σ : ℝ} (hβ : 0 ≤ β)
    (hprob : P.real {ω | Δ < ‖X₁ ω - X₂ ω‖} ≤ β) (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ) :
    IsApproxIndistinguishable ε (δ + β)
      ((P.prod (stdGaussian E)).map (fun p ↦ X₁ p.1 + σ • p.2))
      ((P.prod (stdGaussian E)).map (fun p ↦ X₂ p.1 + σ • p.2)) := by
  have : IsProbabilityMeasure ((P.prod (stdGaussian E)).map (fun p ↦ X₁ p.1 + σ • p.2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure ((P.prod (stdGaussian E)).map (fun p ↦ X₂ p.1 + σ • p.2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [isApproxIndistinguishable_iff_forall]
  intro S hS
  rw [approxIndistinguishableReal_iff]
  have hprob' : P.real {ω | Δ < ‖X₂ ω - X₁ ω‖} ≤ β := by
    simpa only [norm_sub_rev] using hprob
  exact ⟨measureReal_add_stdGaussian_le_of_prob_le P hX₁ hX₂ hβ hprob hΔ hε hε1 hδ hκ hκ2 hσ hS,
    measureReal_add_stdGaussian_le_of_prob_le P hX₂ hX₁ hβ hprob' hΔ hε hε1 hδ hκ hκ2 hσ hS⟩

/-- Randomized Gaussian mechanism with high-probability sensitivity bound: if
$Q : (\mathrm{Fin}\,n \to Z) \to \Omega \to E$ satisfies
$P(\|Q(x, \omega) - Q(x', \omega)\| > \Delta) \le \beta$ on adjacent datasets, then
$(x, (\omega, z)) \mapsto Q(x, \omega) + \sigma z$ under $P \otimes \gamma_E$ is
$(\varepsilon, \delta + \beta)$-seed differentially private. -/
theorem isSeedDifferentiallyPrivate_add_stdGaussian_of_prob_le {Z Ω E : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {Q : (Fin n → Z) → Ω → E} (hQ : ∀ x, Measurable (Q x)) {Δ β ε δ κ σ : ℝ}
    (hβ : 0 ≤ β) (hprob : ∀ x x' : Fin n → Z, AdjacentDatasets x x' →
      P.real {ω | Δ < ‖Q x ω - Q x' ω‖} ≤ β)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hσ : κ * Δ / ε ≤ σ) :
    IsSeedDifferentiallyPrivate (fun x (p : Ω × E) ↦ Q x p.1 + σ • p.2)
      (P.prod (stdGaussian E)) ε (δ + β) := by
  rw [isSeedDifferentiallyPrivate_iff, isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact isApproxIndistinguishable_add_stdGaussian_of_prob_le P (hQ x) (hQ x')
    hβ (hprob x x' hAdj) hΔ hε hε1 hδ hκ hκ2 hσ

/-! ### Positive and negative multivariate Gaussian witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Positive witness: on `Fin 2 → Bool`, embedding the first-coordinate indicator into
`EuclideanSpace ℝ (Fin 2)` along $e_0$ and adding isotropic Gaussian noise with
$\sigma = 2 / \varepsilon$ ($0 < \varepsilon \le 1$) is $(\varepsilon, 1 / 4)$-differentially
private. -/
lemma isDifferentiallyPrivate_finTwo_gaussianEuclidean {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsDifferentiallyPrivate
      (fun x : Fin 2 → Bool ↦
        multivariateGaussian
          (EuclideanSpace.single (0 : Fin 2) (if x 0 then (1 : ℝ) else 0))
          (((2 / ε) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      ε (1 / 4) := by
  rcases not_isDifferentiallyPrivate_bool_gaussianScalar_gt_one with ⟨hδ, _, hκ, hκ2, _⟩
  refine isDifferentiallyPrivate_gaussianEuclidean zero_lt_one hε hε1 hδ hκ hκ2.le
    (by rw [mul_one]) fun x x' _ ↦ ?_
  have hdiff :
      EuclideanSpace.single (0 : Fin 2) (if x 0 then (1 : ℝ) else 0) -
        EuclideanSpace.single (0 : Fin 2) (if x' 0 then (1 : ℝ) else 0) =
      EuclideanSpace.single (0 : Fin 2)
        ((if x 0 then (1 : ℝ) else 0) - (if x' 0 then (1 : ℝ) else 0)) := by
    ext i
    fin_cases i <;> simp
  rw [hdiff, PiLp.norm_single, Real.norm_eq_abs]
  cases x 0 <;> cases x' 0 <;> norm_num

/-- Negative sharpness witness: when $\varepsilon > 1$, the multivariate Dwork--Roth noise
calibration $\sigma = \kappa \Delta / \varepsilon$ with $2 \ln(1.25 / \delta) < \kappa^2$ can
fail $(\varepsilon, \delta)$-differential privacy. On `Fin 2 → Bool` with output space
`EuclideanSpace ℝ (Fin 2)` and $\Delta = 1$, $\delta = 1 / 4$, $\kappa = 2$,
$\varepsilon = 16 > 1$, and $\sigma = 1 / 8$, the multivariate Gaussian mechanism fails
$(16, 1 / 4)$-differential privacy. -/
lemma not_isDifferentiallyPrivate_finTwo_gaussianEuclidean_gt_one :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      2 * Real.log (1.25 / (1 / 4 : ℝ)) < (2 : ℝ) ^ 2 ∧
      ¬ IsDifferentiallyPrivate
        (fun x : Fin 2 → Bool ↦
          multivariateGaussian
            (EuclideanSpace.single (0 : Fin 2) (if x 0 then (1 : ℝ) else 0))
            (((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        16 (1 / 4) := by
  rcases not_isDifferentiallyPrivate_bool_gaussianScalar_gt_one with ⟨h1, h2, h3, h4, hnot⟩
  refine ⟨h1, h2, h3, h4, fun hDP ↦ hnot ?_⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 8 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hproj : ∀ x : Fin 2 → Bool,
      (multivariateGaussian
        (EuclideanSpace.single (0 : Fin 2) (if x 0 then (1 : ℝ) else 0)) S).map
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
      gaussianReal (if x 0 then (1 : ℝ) else 0) ⟨(1 / 8 : ℝ) ^ 2, sq_nonneg _⟩ := by
    intro x
    rw [(measurePreserving_eval_multivariateGaussian hS (i := (0 : Fin 2))).map_eq]
    congr 1
    dsimp only [S]
    ext
    simp
    rfl
  rw [isDifferentiallyPrivate_iff] at hDP ⊢
  intro x x' hAdj
  have hmap := (hDP x x' hAdj).map (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (by fun_prop)
  rwa [hproj x, hproj x'] at hmap

end InformationTheory
