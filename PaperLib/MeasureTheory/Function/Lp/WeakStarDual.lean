/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.Lp.WeakStarBochner

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PaperLib.MeasureTheory.Function.Lp.Dual

/-!
# Dual Isometric Equivalence for Bochner $L^p$ Spaces

Establishes the Dinculeanu--Blasco isometric dual characterization of Bochner $L^p(\mu; E)$ spaces
in terms of weak-$*$ Bochner spaces `MeasureTheory.WeakStarBochnerLp`:

For any $\sigma$-finite measure space $(\alpha, \mu)$, any scalar field `𝕜` with `[RCLike 𝕜]`,
any separable normed `𝕜`-space `E`, and Hölder conjugate exponents `1 ≤ p < ∞` and `q`, the
integral pairing
$$
  (G, f) \longmapsto \int_\alpha G(\omega)(f(\omega))\,d\mu(\omega)
$$
induces a `𝕜`-linear isometric equivalence
`WeakStarBochnerLp 𝕜 E q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp E p μ)`.
All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `MeasureTheory.WeakStarBochnerLp.integrable_eval`,
  `MeasureTheory.WeakStarBochnerLp.enorm_integral_eval_le`,
  `MeasureTheory.WeakStarBochnerLp.norm_integral_eval_le`.
* `MeasureTheory.WeakStarBochnerLp.toDual`,
  `MeasureTheory.WeakStarBochnerLp.toDual_apply`,
  `MeasureTheory.WeakStarBochnerLp.toDual_indicatorConstLp`,
  `MeasureTheory.WeakStarBochnerLp.toDual_surjective`.
* `MeasureTheory.WeakStarBochnerLp.dualEquiv`,
  `MeasureTheory.WeakStarBochnerLp.coe_dualEquiv`,
  `MeasureTheory.WeakStarBochnerLp.dualEquiv_apply`,
  `MeasureTheory.WeakStarBochnerLp.dualEquiv_apply_indicatorConstLp`,
  `MeasureTheory.WeakStarBochnerLp.dualEquiv_symm_toDual`,
  `MeasureTheory.WeakStarBochnerLp.toDual_dualEquiv_symm`,
  `MeasureTheory.WeakStarBochnerLp.dualEquiv_symm_apply`,
  `MeasureTheory.WeakStarBochnerLp.setIntegral_dualEquiv_symm_apply`.

## References

* N. Dinculeanu, *Vector Measures*, Pergamon Press, 1967.
* O. Blasco, *Boundary values of vector-valued functions in $L^p(\mu)$*, Studia Math. 86
  (1987), 19–33.
* J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, AMS, 1977.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*,
  Springer, 2016.
* Mohammad Daher, *Caracterisation of Frechet differentiability norm for dual complex Banach
  spaces*, arXiv:2403.16213 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.WeakStarBochnerLp

section DualEquivHelpers

variable {α 𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞}

/-- Pairing `ω ↦ G ω (f ω)` for `G : WeakStarBochnerLp 𝕜 E q μ` and `f : Lp E p μ` is
`μ`-integrable whenever `p` and `q` are Hölder conjugates. -/
theorem integrable_eval [p.HolderConjugate q] (G : WeakStarBochnerLp 𝕜 E q μ)
    (f : Lp E p μ) : Integrable (fun ω ↦ G ω (f ω)) μ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have haesm : AEStronglyMeasurable (fun ω ↦ G ω (f ω)) μ :=
    G.isWeakStarMeasurable.aestronglyMeasurable_eval (Lp.aestronglyMeasurable f)
  have hmul : Integrable (fun ω ↦ ‖G ω‖ * ‖f ω‖) μ :=
    G.memLp_norm.integrable_mul (Lp.memLp f).norm
  exact hmul.mono' haesm (ae_of_all _ fun ω ↦ (G ω).le_opNorm (f ω))

/-- Extended-norm Hölder bound for the pairing between `WeakStarBochnerLp 𝕜 E q μ` and
`Lp E p μ`. -/
theorem enorm_integral_eval_le [p.HolderConjugate q] (G : WeakStarBochnerLp 𝕜 E q μ)
    (f : Lp E p μ) :
    ‖∫ ω, G ω (f ω) ∂μ‖ₑ ≤ eLpNorm (fun ω ↦ ‖G ω‖) q μ * eLpNorm (f : α → E) p μ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hint_mul : ‖∫ ω, ‖G ω‖ * ‖f ω‖ ∂μ‖ₑ ≤
      eLpNorm (fun ω ↦ ‖G ω‖) q μ * eLpNorm (fun ω ↦ ‖f ω‖) p μ :=
    TauCeti.enorm_integral_mul_le
  have h_nn : 0 ≤ ∫ ω, ‖G ω‖ * ‖f ω‖ ∂μ :=
    integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_int_norm : ‖∫ ω, G ω (f ω) ∂μ‖ ≤ ∫ ω, ‖G ω‖ * ‖f ω‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono (integrable_eval G f).norm
        (G.memLp_norm.integrable_mul (Lp.memLp f).norm)
        fun ω ↦ (G ω).le_opNorm (f ω)
  have h_enorm : ‖∫ ω, G ω (f ω) ∂μ‖ₑ ≤ ‖∫ ω, ‖G ω‖ * ‖f ω‖ ∂μ‖ₑ := by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by
      simpa [abs_of_nonneg h_nn] using h_int_norm))
  have heq : eLpNorm (fun ω ↦ ‖f ω‖) p μ = eLpNorm (f : α → E) p μ :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f).norm
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun ω ↦ norm_norm (f ω))
  exact h_enorm.trans (heq ▸ hint_mul)

/-- Norm Hölder bound for the pairing between `WeakStarBochnerLp 𝕜 E q μ` and `Lp E p μ`. -/
theorem norm_integral_eval_le [p.HolderConjugate q] (G : WeakStarBochnerLp 𝕜 E q μ)
    (f : Lp E p μ) : ‖∫ ω, G ω (f ω) ∂μ‖ ≤ ‖G‖ * ‖f‖ := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top G.eLpNorm_norm_ne_top (Lp.eLpNorm_ne_top f))
    (enorm_integral_eval_le G f)
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ← norm_def, ← Lp.norm_def] using h1

private theorem memLp_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) q μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        funext ω; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem coeFn_finset_sum_lp {ι F : Type*} [NormedAddCommGroup F]
    (s : Finset ι) (f : ι → Lp F p μ) :
    ((∑ i ∈ s, f i : Lp F p μ) : α → F) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (f i : α → F) ω := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero F p μ] with ω hω
      simp only [Finset.sum_empty]
      simpa [Pi.zero_apply] using hω
  | @insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hsum
      simp only [Finset.sum_insert ha, Pi.add_apply] at hadd ⊢
      rw [hadd, hsum]

private theorem toSpanSingleton_compLpL_add [Fact (1 ≤ p)] (x y : E) (φ : Lp 𝕜 p μ) :
    (ContinuousLinearMap.toSpanSingleton 𝕜 (x + y)).compLpL p μ φ =
      (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ φ +
        (ContinuousLinearMap.toSpanSingleton 𝕜 y).compLpL p μ φ := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (ContinuousLinearMap.toSpanSingleton 𝕜 (x + y)) φ,
    Lp.coeFn_add ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ φ)
      ((ContinuousLinearMap.toSpanSingleton 𝕜 y).compLpL p μ φ),
    ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton 𝕜 x) φ,
    ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton 𝕜 y) φ]
    with ω h1 h2 h3 h4
  simp only [h1, h2, Pi.add_apply, h3, h4, ContinuousLinearMap.toSpanSingleton_apply, smul_add]

private theorem toSpanSingleton_compLpL_smul [Fact (1 ≤ p)] (c : 𝕜) (x : E) (φ : Lp 𝕜 p μ) :
    (ContinuousLinearMap.toSpanSingleton 𝕜 (c • x)).compLpL p μ φ =
      c • (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ φ := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (ContinuousLinearMap.toSpanSingleton 𝕜 (c • x)) φ,
    Lp.coeFn_smul c ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ φ),
    ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton 𝕜 x) φ]
    with ω h1 h2 h3
  simp only [h1, h2, Pi.smul_apply, h3, ContinuousLinearMap.toSpanSingleton_apply]
  rw [smul_smul, mul_comm, ← smul_smul]

private theorem toSpanSingleton_compLpL_indicatorConstLp [Fact (1 ≤ p)] (x : E)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ
        (indicatorConstLp p hs hμs (1 : 𝕜)) =
      indicatorConstLp p hs hμs x := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (ContinuousLinearMap.toSpanSingleton 𝕜 x) (indicatorConstLp p hs hμs (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs) (hμs := hμs) (c := (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs) (hμs := hμs) (c := x)]
    with ω h1 h2 h3
  rw [h1, h2, h3]
  by_cases hω : ω ∈ s <;> simp [hω]

private theorem integral_finset_sum_eq {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Finset ι} {F' : ι → α → F} (hF : ∀ i ∈ s, Integrable (F' i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, F' i ω) μ ∧
      ∫ ω, ∑ i ∈ s, F' i ω ∂μ = ∑ i ∈ s, ∫ ω, F' i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      have hsum : (fun ω ↦ ∑ i ∈ insert a t, F' i ω) = fun ω ↦ F' a ω + ∑ i ∈ t, F' i ω :=
        funext fun ω ↦ Finset.sum_insert ha
      obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have ha_int := hF a (Finset.mem_insert_self a t)
      rw [hsum, Finset.sum_insert ha]
      exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

private theorem eLpNorm_iSup_fin_le_opENorm [SigmaFinite μ] [Fact (1 ≤ p)]
    [p.HolderConjugate q] (Λ : StrongDual 𝕜 (Lp E p μ)) {n : ℕ} (u : Fin (n + 1) → E)
    (h : Fin (n + 1) → α → 𝕜) (hh : ∀ i, MemLp (h i) q μ)
    (hΛ : ∀ (i : Fin (n + 1)) (φ : Lp 𝕜 p μ),
      Λ ((ContinuousLinearMap.toSpanSingleton 𝕜 (u i)).compLpL p μ φ) = ∫ ω, h i ω * φ ω ∂μ) :
    eLpNorm (fun ω ↦ ⨆ i : Fin (n + 1), ‖h i ω‖ / ‖u i‖) q μ ≤ ‖Λ‖ₑ := by
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  -- Step 1: Replace each `h i` by a measurable representative and form `g = ⨆ i, r i` in `L^q(μ)`.
  let h' : Fin (n + 1) → α → 𝕜 := fun i ↦ (hh i).aestronglyMeasurable.mk (h i)
  have hh'_ae : ∀ i, h' i =ᵐ[μ] h i := fun i ↦ (hh i).aestronglyMeasurable.ae_eq_mk.symm
  have hh'_meas : ∀ i, Measurable (h' i) :=
    fun i ↦ (hh i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let r : Fin (n + 1) → α → ℝ := fun i ω ↦ ‖h' i ω‖ / ‖u i‖
  have hr_meas : ∀ i, Measurable (r i) := fun i ↦ (hh'_meas i).norm.div_const ‖u i‖
  let g : α → ℝ := fun ω ↦ ⨆ i : Fin (n + 1), r i ω
  have hg_meas : Measurable g := Measurable.iSup hr_meas
  have hg_nn : ∀ ω, 0 ≤ g ω := fun ω ↦ le_ciSup_of_le (Finite.bddAbove_range _) 0
    (div_nonneg (norm_nonneg (h' 0 ω)) (norm_nonneg (u 0)))
  have hg_mem : MemLp g q μ := by
    refine (memLp_finset_sum_real Finset.univ r fun i _ ↦ ?_).mono'
      hg_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    · simpa [r, div_eq_mul_inv] using ((hh i).ae_eq (hh'_ae i).symm).norm.mul_const ‖u i‖⁻¹
    · rw [Real.norm_of_nonneg (hg_nn ω)]
      exact ciSup_le fun i ↦ Finset.single_le_sum
        (fun j _ ↦ div_nonneg (norm_nonneg (h' j ω)) (norm_nonneg (u j))) (Finset.mem_univ i)
  have hg_ae : g =ᵐ[μ] fun ω ↦ ⨆ i : Fin (n + 1), ‖h i ω‖ / ‖u i‖ := by
    filter_upwards [ae_all_iff.mpr hh'_ae] with ω hω
    exact iSup_congr fun i ↦ by dsimp only [r]; rw [hω i]
  rw [← eLpNorm_congr_ae hg_ae]
  -- Step 2: Partition `{g > 0}` into disjoint sets `B i` where index `i` first attains `g`.
  let B : Fin (n + 1) → Set α :=
    fun i ↦ {ω | r i ω = g ω ∧ ∀ j : Fin (n + 1), j < i → r j ω < g ω} ∩ {ω | 0 < r i ω}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    have h1 : MeasurableSet {ω | r i ω = g ω ∧ ∀ j : Fin (n + 1), j < i → r j ω < g ω} := by
      have heq : {ω | r i ω = g ω ∧ ∀ j : Fin (n + 1), j < i → r j ω < g ω} =
          {ω | r i ω = g ω} ∩ ⋂ j : Fin (n + 1), ⋂ (_ : j < i), {ω | r j ω < g ω} := by
        ext ω; simp
      rw [heq]
      exact (measurableSet_eq_fun (hr_meas i) hg_meas).inter <|
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (hr_meas j) hg_meas
    exact h1.inter (measurableSet_lt measurable_const (hr_meas i))
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij; rw [Set.disjoint_left]; intro ω hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact absurd hi.1.1 (hj.1.2 i hlt).ne
    · exact absurd hj.1.1 (hi.1.2 j hlt).ne
  have hB_cover : ∀ ω, g ω ≠ 0 → ∃ i, ω ∈ B i := fun ω hg0 ↦ by
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ r i ω)
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ r i ω = g ω
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let i := S.min' hSne
    have hi_eq : r i ω = g ω := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hri_pos : 0 < r i ω := by rw [hi_eq]; exact lt_of_le_of_ne (hg_nn ω) hg0.symm
    refine ⟨i, ⟨hi_eq, fun j hj ↦ ?_⟩, hri_pos⟩
    have hle : r j ω ≤ g ω := le_ciSup (f := fun k ↦ r k ω) (Finite.bddAbove_range _) j
    exact lt_of_le_of_ne hle fun heq ↦
      (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)).not_gt hj
  -- Step 3: Reduce to duality against simple functions `σ ∈ L^p(μ; ℝ)` via `ψ = ∑ φ_i • u_i`.
  refine hg_mem.eLpNorm_le_of_forall_enorm_integral_mul_le (q' := p) fun σ hσ ↦ ?_
  let φfun : Fin (n + 1) → α → 𝕜 :=
    fun i ω ↦ if ω ∈ B i then (σ ω * ‖h' i ω‖ / ‖u i‖) • (h' i ω)⁻¹ else 0
  have hφ_meas : ∀ i, Measurable (φfun i) := fun i ↦
    Measurable.ite (hB_meas i)
      (((σ.measurable.mul (hh'_meas i).norm).div_const ‖u i‖).smul (hh'_meas i).inv)
      measurable_const
  have hφ_mem_norm : ∀ i ω, ω ∈ B i → ‖φfun i ω‖ = ‖u i‖⁻¹ * ‖σ ω‖ := fun i ω hω ↦ by
    have h_pos : 0 < ‖h' i ω‖ := pos_of_mul_pos_left
      (by simpa [r, div_eq_mul_inv] using hω.2) (inv_nonneg.mpr (norm_nonneg _))
    simp only [φfun, hω, ↓reduceIte, norm_smul, Real.norm_eq_abs, norm_inv]
    rw [abs_div, abs_mul, abs_of_nonneg (norm_nonneg (h' i ω)), abs_of_nonneg (norm_nonneg (u i))]
    calc (|σ ω| * ‖h' i ω‖ / ‖u i‖) * ‖h' i ω‖⁻¹
        = |σ ω| / ‖u i‖ * (‖h' i ω‖ * ‖h' i ω‖⁻¹) := by ring
      _ = ‖u i‖⁻¹ * ‖σ ω‖ := by
          rw [mul_inv_cancel₀ h_pos.ne', mul_one, div_eq_mul_inv, mul_comm, Real.norm_eq_abs]
  have hφ_mem : ∀ i, MemLp (φfun i) p μ := fun i ↦ by
    refine (hσ.norm.const_mul ‖u i‖⁻¹).mono' (hφ_meas i).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ B i
    · simp [hφ_mem_norm i ω hω]
    · simp only [φfun, hω, ↓reduceIte, _root_.norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg (u i))) (norm_nonneg (σ ω))
  let φ : Fin (n + 1) → Lp 𝕜 p μ := fun i ↦ (hφ_mem i).toLp (φfun i)
  let ψ : Lp E p μ :=
    ∑ i : Fin (n + 1), (ContinuousLinearMap.toSpanSingleton 𝕜 (u i)).compLpL p μ (φ i)
  have hψ_norm : eLpNorm (ψ : α → E) p μ ≤ eLpNorm (σ : α → ℝ) p μ := by
    have hψ_ae : (ψ : α → E) =ᵐ[μ] fun ω ↦ ∑ i : Fin (n + 1), φfun i ω • u i := by
      have hcomp : ∀ i : Fin (n + 1),
          (((ContinuousLinearMap.toSpanSingleton 𝕜 (u i)).compLpL p μ (φ i) : Lp E p μ) : α → E)
            =ᵐ[μ] fun ω ↦ φfun i ω • u i := fun i ↦ by
        filter_upwards [ContinuousLinearMap.coeFn_compLpL
            (ContinuousLinearMap.toSpanSingleton 𝕜 (u i)) (φ i),
          (hφ_mem i).coeFn_toLp] with ω h1 h2
        rw [h1, h2, ContinuousLinearMap.toSpanSingleton_apply]
      filter_upwards [coeFn_finset_sum_lp Finset.univ
          (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (u i)).compLpL p μ (φ i)),
        ae_all_iff.mpr hcomp] with ω hsum hterm
      exact hsum.trans (Finset.sum_congr rfl fun i _ ↦ hterm i)
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable ψ) ?_
    filter_upwards [hψ_ae] with ω hω
    rw [hω]
    by_cases hex : ∃ i₀ : Fin (n + 1), ω ∈ B i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsingle : ∑ i : Fin (n + 1), φfun i ω • u i = φfun i₀ ω • u i₀ :=
        Finset.sum_eq_single i₀
          (fun j _ hne ↦ by simp [φfun, Set.disjoint_right.mp (hB_disj hne) hi₀])
          (fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim)
      have hu_pos : 0 < ‖u i₀‖ := by
        by_contra hle
        have hbad : 0 < r i₀ ω := hi₀.2
        dsimp only [r] at hbad
        rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), div_zero] at hbad
        exact lt_irrefl 0 hbad
      rw [hsingle, norm_smul, hφ_mem_norm i₀ ω hi₀, mul_assoc, mul_comm ‖σ ω‖ ‖u i₀‖,
        ← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
    · push Not at hex
      rw [Finset.sum_eq_zero fun i _ ↦ by simp [φfun, hex i]]; simp
  -- Step 4: Evaluate `Λ ψ` by linearity and sum over the partition `B i`.
  have h_prod_ae : ∀ i : Fin (n + 1),
      (fun ω ↦ h i ω * (φ i : α → 𝕜) ω) =ᵐ[μ]
        fun ω ↦ (B i).indicator (fun ω ↦ (g ω * σ ω) • (1 : 𝕜)) ω := fun i ↦ by
    filter_upwards [(hh'_ae i).symm, (hφ_mem i).coeFn_toLp] with ω hω1 hω2
    rw [hω1, hω2]
    by_cases hω : ω ∈ B i
    · have h_pos : 0 < ‖h' i ω‖ := pos_of_mul_pos_left
        (by simpa [r, div_eq_mul_inv] using hω.2) (inv_nonneg.mpr (norm_nonneg _))
      simp only [φfun, hω, ↓reduceIte, indicator_of_mem hω]
      rw [mul_smul_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mp h_pos.ne'), ← hω.1.1]
      dsimp only [r]; ring_nf
    · simp [φfun, hω]
  have hΛ_eq : Λ ψ = (∫ ω, g ω * σ ω ∂μ) • (1 : 𝕜) := by
    calc Λ ψ
        = ∑ i : Fin (n + 1),
            Λ ((ContinuousLinearMap.toSpanSingleton 𝕜 (u i)).compLpL p μ (φ i)) :=
          map_sum Λ _ Finset.univ
      _ = ∑ i : Fin (n + 1), ∫ ω, (B i).indicator (fun ω ↦ (g ω * σ ω) • (1 : 𝕜)) ω ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hΛ i (φ i)]; exact integral_congr_ae (h_prod_ae i)
      _ = ∫ ω, ∑ i : Fin (n + 1), (B i).indicator (fun ω ↦ (g ω * σ ω) • (1 : 𝕜)) ω ∂μ :=
          (integral_finset_sum_eq fun i _ ↦
            ((hh i).integrable_mul (Lp.memLp (φ i))).congr (h_prod_ae i)).2.symm
      _ = ∫ ω, (g ω * σ ω) • (1 : 𝕜) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          by_cases hg0 : g ω = 0
          · rw [Finset.sum_eq_zero fun i _ ↦ by by_cases h : ω ∈ B i <;> simp [h, hg0]]; simp [hg0]
          · obtain ⟨i₀, hi₀⟩ := hB_cover ω hg0
            exact (Finset.sum_eq_single i₀
              (fun j _ hne ↦ by simp [Set.disjoint_right.mp (hB_disj hne) hi₀])
              (fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim)).trans (by simp [hi₀])
      _ = (∫ ω, g ω * σ ω ∂μ) • (1 : 𝕜) := integral_smul_const (fun ω ↦ g ω * σ ω) (1 : 𝕜)
  calc ‖∫ ω, g ω * σ ω ∂μ‖ₑ = ‖Λ ψ‖ₑ := by rw [hΛ_eq, eNorm_smul, eNorm_one, mul_one]
    _ ≤ ‖Λ‖ₑ * ‖ψ‖ₑ := ContinuousLinearMap.le_opENorm Λ ψ
    _ ≤ ‖Λ‖ₑ * eLpNorm (σ : α → ℝ) p μ := by gcongr; rw [Lp.eNorm_def]; exact hψ_norm

private def toDualCLM [Fact (1 ≤ p)] [p.HolderConjugate q] (G : WeakStarBochnerLp 𝕜 E q μ) :
    StrongDual 𝕜 (Lp E p μ) :=
  LinearMap.mkContinuous
    { toFun := fun (f : Lp E p μ) ↦ ∫ ω, G ω (f ω) ∂μ
      map_add' := fun (f g : Lp E p μ) ↦ by
        have hae : (fun ω ↦ G ω ((f + g) ω)) =ᵐ[μ] fun ω ↦ G ω (f ω) + G ω (g ω) :=
          (Lp.coeFn_add f g).mono fun ω hω ↦ by dsimp only; rw [hω, Pi.add_apply, map_add]
        rw [integral_congr_ae hae, integral_add (integrable_eval G f) (integrable_eval G g)]
      map_smul' := fun (c : 𝕜) (f : Lp E p μ) ↦ by
        have hae : (fun ω ↦ G ω ((c • f) ω)) =ᵐ[μ] fun ω ↦ c • G ω (f ω) :=
          (Lp.coeFn_smul c f).mono fun ω hω ↦ by dsimp only; rw [hω, Pi.smul_apply, map_smul]
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply] }
    ‖G‖ (norm_integral_eval_le G)

private theorem toDualCLM_apply [Fact (1 ≤ p)] [p.HolderConjugate q]
    (G : WeakStarBochnerLp 𝕜 E q μ) (f : Lp E p μ) : toDualCLM G f = ∫ ω, G ω (f ω) ∂μ := rfl

end DualEquivHelpers

/-- On a `σ`-finite measure space `(α, μ)` with separable `E`, the integral pairing embeds
`WeakStarBochnerLp 𝕜 E q μ` linearly and isometrically into `StrongDual 𝕜 (Lp E p μ)`. -/
def toDual (𝕜 E : Type*) {α : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E]
    (q p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    WeakStarBochnerLp 𝕜 E q μ →ₗᵢ[𝕜] StrongDual 𝕜 (Lp E p μ) where
  toFun := toDualCLM
  map_add' G₁ G₂ := ContinuousLinearMap.ext fun f ↦ by
    change toDualCLM (G₁ + G₂) f = toDualCLM G₁ f + toDualCLM G₂ f
    simp only [toDualCLM_apply]
    have hae : (fun ω ↦ (G₁ + G₂) ω (f ω)) =ᵐ[μ] fun ω ↦ G₁ ω (f ω) + G₂ ω (f ω) :=
      (coeFn_add G₁ G₂).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae, integral_add (integrable_eval G₁ f) (integrable_eval G₂ f)]
  map_smul' c G := ContinuousLinearMap.ext fun f ↦ by
    change toDualCLM (c • G) f = c • toDualCLM G f
    simp only [toDualCLM_apply]
    have hae : (fun ω ↦ (c • G) ω (f ω)) =ᵐ[μ] fun ω ↦ c • G ω (f ω) :=
      (coeFn_smul c G).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae, integral_smul]
  norm_map' G := by
    let Λ := toDualCLM (p := p) G
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg G)
      (norm_integral_eval_le G)) ?_
    let d : ℕ → E := denseSeq E
    have h_mem : ∀ k : ℕ, MemLp (fun ω ↦ G ω (d k)) q μ := fun k ↦
      (G.memLp_norm.const_mul ‖d k‖).mono'
        (isWeakStarMeasurable_iff.mp G.isWeakStarMeasurable (d k))
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_comm] using
            (G ω).le_opNorm (d k))
    have hΛ_apply : ∀ (k : ℕ) (φ : Lp 𝕜 p μ),
        Λ ((ContinuousLinearMap.toSpanSingleton 𝕜 (d k)).compLpL p μ φ) =
          ∫ ω, G ω (d k) * φ ω ∂μ := fun k φ ↦ by
      rw [toDualCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL
          (ContinuousLinearMap.toSpanSingleton 𝕜 (d k)) φ] with ω hω
      rw [hω, ContinuousLinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul, mul_comm]
    let gseq : ℕ → α → ℝ := fun n ω ↦ ⨆ i : Fin (n + 1), ‖G ω (d i.val)‖ / ‖d i.val‖
    have hgseq_bound : ∀ n : ℕ, eLpNorm (gseq n) q μ ≤ ‖Λ‖ₑ := fun n ↦
      eLpNorm_iSup_fin_le_opENorm Λ (fun i : Fin (n + 1) ↦ d i.val) (fun i ω ↦ G ω (d i.val))
        (fun i ↦ h_mem i.val) (fun i ↦ hΛ_apply i.val)
    have hgseq_meas : ∀ n : ℕ, AEStronglyMeasurable (gseq n) μ := fun n ↦ by
      have haesm : ∀ i : Fin (n +
          1), AEStronglyMeasurable (fun ω ↦ ‖G ω (d i.val)‖ / ‖d i.val‖) μ :=
        fun i ↦ by
          simpa only [div_eq_mul_inv] using
            (isWeakStarMeasurable_iff.mp G.isWeakStarMeasurable
                (d i.val)).norm.mul_const ‖d i.val‖⁻¹
      have hr'_ae : (fun ω ↦ ⨆ i : Fin (n + 1), (haesm i).mk _ ω) =ᵐ[μ] gseq n :=
        (ae_all_iff.mpr fun i ↦ (haesm i).ae_eq_mk).mono fun ω hω ↦ iSup_congr fun i ↦ (hω i).symm
      exact (Measurable.iSup fun i ↦
        (haesm i).stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr hr'_ae
    have hg_tendsto : ∀ ω : α, Tendsto (fun n ↦ gseq n ω) atTop (𝓝 ‖G ω‖) := fun ω ↦ by
      rw [opNorm_eq_iSup_denseSeq (G ω)]
      have h_mono : Monotone (fun n ↦ gseq n ω) := fun m n hmn ↦
        ciSup_le fun i ↦ le_ciSup (f := fun j : Fin (n + 1) ↦ ‖G ω (d j.val)‖ / ‖d j.val‖)
          (Finite.bddAbove_range _) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hmn 1)⟩
      have h_bdd : BddAbove (range fun n ↦ gseq n ω) :=
        ⟨‖G ω‖, forall_mem_range.mpr fun n ↦ ciSup_le fun i ↦
          div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ((G ω).le_opNorm (d i.val))⟩
      have h_sup : (⨆ n, gseq n ω) = ⨆ k : ℕ, ‖G ω (d k)‖ / ‖d k‖ := le_antisymm
        (ciSup_le fun n ↦ ciSup_le fun i ↦ le_ciSup ⟨‖G ω‖, forall_mem_range.mpr fun k ↦
          div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ((G ω).le_opNorm (d k))⟩ i.val)
        (ciSup_le fun k ↦ le_trans
          (le_ciSup (f := fun i : Fin (k + 1) ↦ ‖G ω (d i.val)‖ / ‖d i.val‖)
            (Finite.bddAbove_range _) ⟨k, Nat.lt_succ_self k⟩)
          (le_ciSup h_bdd k))
      exact h_sup ▸ tendsto_atTop_ciSup h_mono h_bdd
    have he_le : eLpNorm (fun ω ↦ ‖G ω‖) q μ ≤ ‖Λ‖ₑ :=
      Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hgseq_bound) hgseq_meas
        G.aestronglyMeasurable_norm (ae_of_all _ hg_tendsto)
    have h_real : ‖G‖ ≤ ‖Λ‖ := by
      simpa only [toReal_eNorm, ← norm_def] using ENNReal.toReal_mono eNorm_ne_top he_le
    exact h_real

private noncomputable def rationalSubring (𝕜 : Type*) [RCLike 𝕜] : Subring 𝕜 where
  carrier := Set.range fun p : ℚ × ℚ ↦ (p.1 : 𝕜) + RCLike.I * (p.2 : 𝕜)
  zero_mem' := ⟨(0, 0), by simp⟩
  one_mem' := ⟨(1, 0), by simp⟩
  add_mem' := by
    rintro _ _ ⟨⟨a₁, a₂⟩, rfl⟩ ⟨⟨b₁, b₂⟩, rfl⟩
    exact ⟨(a₁ + b₁, a₂ + b₂), by push_cast; ring⟩
  neg_mem' := by rintro _ ⟨⟨a₁, a₂⟩, rfl⟩; exact ⟨(-a₁, -a₂), by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a₁, a₂⟩, rfl⟩ ⟨⟨b₁, b₂⟩, rfl⟩
    rcases RCLike.I_mul_I (K := 𝕜) with hI | hI
    · exact ⟨(a₁ * b₁, 0), by simp [hI]⟩
    · refine ⟨(a₁ * b₁ - a₂ * b₂, a₁ * b₂ + a₂ * b₁), ?_⟩
      push_cast
      rw [show ((a₁ : 𝕜) + RCLike.I * (a₂ : 𝕜)) * ((b₁ : 𝕜) + RCLike.I * (b₂ : 𝕜)) =
          (a₁ : 𝕜) * b₁ + RCLike.I * RCLike.I * ((a₂ : 𝕜) * b₂) +
            RCLike.I * ((a₁ : 𝕜) * b₂ + (a₂ : 𝕜) * b₁) by ring, hI]; ring

private theorem dense_rationalSubring (𝕜 : Type*) [RCLike 𝕜] :
    Dense (rationalSubring 𝕜 : Set 𝕜) := by
  rw [Metric.dense_iff]
  intro z r hr
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  obtain ⟨q₁, hq₁⟩ := Metric.mem_closure_range_iff.mp (hd.closure_range ▸ mem_univ (RCLike.re z))
    (r / 2) (half_pos hr)
  obtain ⟨q₂, hq₂⟩ := Metric.mem_closure_range_iff.mp (hd.closure_range ▸ mem_univ (RCLike.im z))
    (r / 2) (half_pos hr)
  have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rcases RCLike.I_mul_I (K := 𝕜) with hI | hI
    · simp [hI]
    · have hsq : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by
        simpa [sq, norm_mul] using congrArg norm hI
      nlinarith [norm_nonneg (RCLike.I : 𝕜)]
  refine ⟨(q₁ : 𝕜) + RCLike.I * (q₂ : 𝕜), ?_, ⟨(q₁, q₂), rfl⟩⟩
  simp only [Metric.mem_ball, dist_eq_norm]
  have hdecomp : z = (RCLike.re z : 𝕜) + RCLike.I * (RCLike.im z : 𝕜) := by
    simpa [mul_comm] using (RCLike.re_add_im z).symm
  rw [hdecomp, show ((q₁ : 𝕜) + RCLike.I * (q₂ : 𝕜)) -
      ((RCLike.re z : 𝕜) + RCLike.I * (RCLike.im z : 𝕜)) =
      (((q₁ : ℝ) - RCLike.re z : ℝ) : 𝕜) + RCLike.I * (((q₂ : ℝ) - RCLike.im z : ℝ) : 𝕜) by
    push_cast; ring]
  calc ‖(((q₁ : ℝ) - RCLike.re z : ℝ) : 𝕜) + RCLike.I * (((q₂ : ℝ) - RCLike.im z : ℝ) : 𝕜)‖
      ≤ ‖(((q₁ : ℝ) - RCLike.re z : ℝ) : 𝕜)‖ +
          ‖RCLike.I * (((q₂ : ℝ) - RCLike.im z : ℝ) : 𝕜)‖ := norm_add_le _ _
    _ ≤ |(q₁ : ℝ) - RCLike.re z| + 1 * |(q₂ : ℝ) - RCLike.im z| := by
        rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]; gcongr
    _ < r / 2 + 1 * (r / 2) := by
        rw [← Real.dist_eq, ← Real.dist_eq, dist_comm, dist_comm (q₂ : ℝ)]; gcongr
    _ = r := by ring

section DualEquivSurjective

variable {α 𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞}

/-- Pointwise evaluation of `WeakStarBochnerLp.toDual`. -/
theorem toDual_apply [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (G : WeakStarBochnerLp 𝕜 E q μ) (f : Lp E p μ) :
    toDual 𝕜 E μ q p G f = ∫ ω, G ω (f ω) ∂μ := by
  exact toDualCLM_apply G f

/-- Evaluation of `WeakStarBochnerLp.toDual` on an indicator function `indicatorConstLp`. -/
@[simp]
theorem toDual_indicatorConstLp [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (G : WeakStarBochnerLp 𝕜 E q μ) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : E) :
    toDual 𝕜 E μ q p G (indicatorConstLp p hs hμs x) = ∫ ω in s, G ω x ∂μ := by
  rw [toDual_apply, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn
      (p := p) (μ := μ) (s := s) (hs := hs) (hμs := hμs) (c := x)] with ω hω
  rw [hω]; by_cases hωs : ω ∈ s <;> simp [hωs]

private theorem eq_of_eqOn_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} (hs : Dense s) {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (heq : EqOn f g s) : ∀ x : X, f x = g x := fun x ↦
  (isClosed_eq hf hg).closure_subset_iff.mpr heq (hs.closure_eq ▸ mem_univ x)

private theorem extendDenseK₀Linear {E₀ : Set E} (hE₀_dense : Dense E₀)
    (hadd : ∀ x ∈ E₀, ∀ y ∈ E₀, x + y ∈ E₀)
    (hsmul : ∀ c ∈ (rationalSubring 𝕜 : Set 𝕜), ∀ x ∈ E₀, c • x ∈ E₀)
    (f₀ : E₀ → 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hf_add : ∀ x y : E₀, f₀ ⟨x.val + y.val, hadd x.val x.property y.val y.property⟩ = f₀ x + f₀ y)
    (hf_smul : ∀ (c : 𝕜) (hc : c ∈ (rationalSubring 𝕜 : Set 𝕜)) (x : E₀),
      f₀ ⟨c • x.val, hsmul c hc x.val x.property⟩ = c * f₀ x)
    (hf_bound : ∀ x : E₀, ‖f₀ x‖ ≤ C * ‖x.val‖) :
    ∃ φ : StrongDual 𝕜 E, ‖φ‖ ≤ C ∧ ∀ x : E₀, φ x.val = f₀ x := by
  have hf_sub : ∀ x y : E₀, ∃ hxy : x.val - y.val ∈ E₀, f₀ x - f₀ y = f₀ ⟨x.val - y.val, hxy⟩ := by
    intro x y
    have hxy : x.val - y.val ∈ E₀ := by
      simpa [sub_eq_add_neg] using hadd x.val x.property ((-1 : 𝕜) • y.val)
        (hsmul (-1) (neg_mem (one_mem _)) y.val y.property)
    refine ⟨hxy, ?_⟩
    have h := hf_add ⟨x.val - y.val, hxy⟩ y
    have hx_eq : (⟨(x.val - y.val) + y.val, hadd (x.val - y.val) hxy y.val y.property⟩ : E₀) = x :=
      Subtype.ext (sub_add_cancel x.val y.val)
    rw [hx_eq] at h
    exact (eq_sub_of_add_eq h.symm).symm
  let f := hE₀_dense.extend f₀
  have hf_cauchy : ∀ a : E, ∃ b : 𝕜, Tendsto f₀ (comap Subtype.val (𝓝 a)) (𝓝 b) := fun a ↦ by
    have : NeBot (comap (Subtype.val : E₀ → E) (𝓝 a)) := hE₀_dense.comap_val_nhds_neBot a
    refine CompleteSpace.complete <| Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
    let δ : ℝ := ε / (2 * (C + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    refine ⟨f₀ '' (Subtype.val ⁻¹' Metric.ball a δ), Filter.image_mem_map
      (Filter.mem_comap.mpr ⟨Metric.ball a δ, Metric.ball_mem_nhds a hδ, Subset.rfl⟩), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨hxy, hsub⟩ := hf_sub x y
    rw [dist_eq_norm, hsub]
    have hdist_xy : ‖x.val - y.val‖ < 2 * δ := by
      rw [← dist_eq_norm]
      calc dist x.val y.val ≤ dist x.val a + dist a y.val := dist_triangle _ _ _
        _ < δ + δ := add_lt_add (Metric.mem_ball.mp hx) (dist_comm y.val a ▸ Metric.mem_ball.mp hy)
        _ = 2 * δ := by ring
    calc ‖f₀ ⟨x.val - y.val, hxy⟩‖ ≤ C * ‖x.val - y.val‖ := hf_bound _
      _ ≤ (C + 1) * ‖x.val - y.val‖ := by gcongr; linarith
      _ < (C + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist_xy (by linarith)
      _ = ε := by dsimp only [δ]; field_simp
  have hf_cont : Continuous f := hE₀_dense.continuous_extend hf_cauchy
  have hf_cont_sub : Continuous f₀ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    obtain ⟨hyx, hsub⟩ := hf_sub y x
    rw [dist_eq_norm, hsub]
    calc ‖f₀ ⟨y.val - x.val, hyx⟩‖ ≤ C * ‖y.val - x.val‖ := hf_bound _
      _ ≤ (C + 1) * dist y.val x.val := by rw [dist_eq_norm]; gcongr; linarith
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := by field_simp
  have hf_eq : ∀ x : E₀, f x.val = f₀ x := fun x ↦ hE₀_dense.extend_eq hf_cont_sub x
  have hf_add_all : ∀ x y : E, f (x + y) = f x + f y := fun x y ↦
    eq_of_eqOn_dense (hE₀_dense.prod hE₀_dense) (hf_cont.comp continuous_add)
      ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd))
      (fun ⟨x₀, y₀⟩ ⟨hx, hy⟩ ↦ by
        change f (x₀ + y₀) = f x₀ + f y₀
        rw [hf_eq ⟨x₀ + y₀, hadd x₀ hx y₀ hy⟩, hf_eq ⟨x₀, hx⟩, hf_eq ⟨y₀, hy⟩]
        exact hf_add ⟨x₀, hx⟩ ⟨y₀, hy⟩) (x, y)
  have hf_smul_all : ∀ (c : 𝕜) (x : E), f (c • x) = c * f x := fun c x ↦
    eq_of_eqOn_dense ((dense_rationalSubring 𝕜).prod hE₀_dense) (hf_cont.comp continuous_smul)
      (continuous_fst.mul (hf_cont.comp continuous_snd))
      (fun ⟨c₀, x₀⟩ ⟨hc₀, hx₀⟩ ↦ by
        change f (c₀ • x₀) = c₀ * f x₀
        rw [hf_eq ⟨c₀ • x₀, hsmul c₀ hc₀ x₀ hx₀⟩, hf_eq ⟨x₀, hx₀⟩]
        exact hf_smul c₀ hc₀ ⟨x₀, hx₀⟩) (c, x)
  have hf_bound_all : ∀ x : E, ‖f x‖ ≤ C * ‖x‖ := fun x ↦
    (isClosed_le hf_cont.norm (continuous_const.mul continuous_norm)).closure_subset_iff.mpr
      (fun y hy ↦ by change ‖f y‖ ≤ C * ‖y‖; rw [hf_eq ⟨y, hy⟩]; exact hf_bound ⟨y, hy⟩)
      (hE₀_dense.closure_eq ▸ mem_univ x)
  let φ : StrongDual 𝕜 E :=
    LinearMap.mkContinuous
      { toFun := f
        map_add' := hf_add_all
        map_smul' := fun c x ↦ by simpa using hf_smul_all c x }
      C hf_bound_all
  exact ⟨φ, ContinuousLinearMap.opNorm_le_bound φ hC hf_bound_all, hf_eq⟩

private theorem continuous_indicatorConstLp [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    Continuous fun x : E ↦ indicatorConstLp p hs hμs x := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [Metric.continuous_iff]
  intro x ε hε
  let K : ℝ := (μ s).toReal ^ (1 / p.toReal)
  have hK : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  have hind_sub : indicatorConstLp p hs hμs y - indicatorConstLp p hs hμs x =
      indicatorConstLp p hs hμs (y - x) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (indicatorConstLp p hs hμs y) (indicatorConstLp p hs hμs x),
      indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs) (hμs := hμs) (c := y),
      indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs) (hμs := hμs) (c := x),
      indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs) (hμs := hμs) (c := y - x)]
      with ω hsub hy' hx' hxy'
    rw [hsub, Pi.sub_apply, hy', hx', hxy']; by_cases hω : ω ∈ s <;> simp [hω]
  rw [dist_eq_norm, hind_sub, norm_indicatorConstLp hp0 hp]
  calc ‖y - x‖ * (μ s).toReal ^ (1 / p.toReal)
      ≤ dist y x * (K + 1) := by rw [dist_eq_norm]; gcongr; linarith
    _ < (ε / (K + 1)) * (K + 1) := mul_lt_mul_of_pos_right hy (by linarith)
    _ = ε := by field_simp

/-- On a `σ`-finite measure space `(α, μ)` with separable `E`, `WeakStarBochnerLp.toDual` is
surjective whenever `1 ≤ p < ∞` (`p ≠ ∞`). -/
theorem toDual_surjective [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) :
    Function.Surjective (toDual 𝕜 E μ q p) := by
  intro Λ
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  -- Step 1: Build a countable dense `(rationalSubring 𝕜)`-submodule `E₀ ⊆ E` with surjection `e`.
  let d : ℕ → E := denseSeq E
  let evalList : List (rationalSubring 𝕜 × ℕ) → E :=
    fun l ↦ (l.map fun r ↦ (r.1 : 𝕜) • d r.2).sum
  let E₀ : Set E := Set.range evalList
  have : Countable (rationalSubring 𝕜) := Set.Countable.to_subtype (Set.countable_range _)
  have hE₀_zero : (0 : E) ∈ E₀ := ⟨[], by simp [evalList]⟩
  have hE₀_add : ∀ x ∈ E₀, ∀ y ∈ E₀, x + y ∈ E₀ := by
    rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp [evalList]⟩
  have hE₀_smul : ∀ c ∈ (rationalSubring 𝕜 : Set 𝕜), ∀ x ∈ E₀, c • x ∈ E₀ := by
    rintro c hc _ ⟨l, rfl⟩
    refine ⟨l.map fun r ↦ (⟨c, hc⟩ * r.1, r.2), ?_⟩
    simp only [evalList, List.map_map, Function.comp_def]
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, ih]
        congr 1; rw [Subring.coe_mul, smul_smul]
  have hE₀_dense : Dense E₀ :=
    (denseRange_denseSeq E).mono (range_subset_iff.mpr fun k ↦ ⟨[(1, k)], by simp [evalList, d]⟩)
  have : Countable E₀ := (Set.countable_range evalList).to_subtype
  have : Nonempty E₀ := ⟨⟨0, hE₀_zero⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat E₀
  let idx : E₀ → ℕ := fun x ↦ Classical.choose (he x)
  have h_idx : ∀ x : E₀, e (idx x) = x := fun x ↦ Classical.choose_spec (he x)
  -- Step 2: Represent each scalar slice `φ ↦ Λ (φ • x)` by `H x ∈ L^q(μ; 𝕜)`.
  let Λvec : E → StrongDual 𝕜 (Lp 𝕜 p μ) :=
    fun x ↦ Λ.comp ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ)
  let H : E → Lp 𝕜 q μ := fun x ↦ (Lp.dualEquivOfHolderConjugate 𝕜 μ q p hp).symm (Λvec x)
  have hH_add : ∀ x y : E, H (x + y) = H x + H y := fun x y ↦ by
    apply (Lp.dualEquivOfHolderConjugate 𝕜 μ q p hp).injective
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
    ext φ; simp [Λvec, toSpanSingleton_compLpL_add]
  have hH_smul : ∀ (c : 𝕜) (x : E), H (c • x) = c • H x := fun c x ↦ by
    apply (Lp.dualEquivOfHolderConjugate 𝕜 μ q p hp).injective
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    ext φ; simp [Λvec, toSpanSingleton_compLpL_smul]
  have hH_pair : ∀ (x : E) (φ : Lp 𝕜 p μ),
      Λ ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ φ) =
        ∫ ω, (H x : α → 𝕜) ω * φ ω ∂μ := fun x φ ↦ by
    simpa [Λvec] using (Lp.integral_dualEquivOfHolderConjugate_symm_mul hp (Λvec x) φ).symm
  -- Step 3: Bound the monotone supremum `g_sup` of `‖H (e i) ω‖ / ‖e i‖` in `L^q(μ)`.
  let h : ℕ → α → 𝕜 := fun n ↦ (H (e n).val : α → 𝕜)
  let h' : ℕ → α → 𝕜 := fun n ↦ (Lp.aestronglyMeasurable (H (e n).val)).mk (h n)
  have hh'_ae : ∀ n, h' n =ᵐ[μ] h n :=
    fun n ↦ (Lp.aestronglyMeasurable (H (e n).val)).ae_eq_mk.symm
  have hh'_meas : ∀ n, Measurable (h' n) :=
    fun n ↦ (Lp.aestronglyMeasurable (H (e n).val)).stronglyMeasurable_mk.measurable
  let g_n : ℕ → α → ℝ := fun n ω ↦ ⨆ i : Fin (n + 1), ‖h' i.val ω‖ / ‖(e i.val).val‖
  have hg_n_nn : ∀ n ω, 0 ≤ g_n n ω := fun n ω ↦
    le_ciSup_of_le (Finite.bddAbove_range _) 0 (div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hg_n_meas : ∀ n, Measurable (g_n n) := fun n ↦
    Measurable.iSup fun i ↦ (hh'_meas i.val).norm.div_const ‖(e i.val).val‖
  have hg_n_mono : Monotone g_n := fun m n hmn ω ↦ ciSup_le fun i ↦
    le_ciSup (f := fun j : Fin (n + 1) ↦ ‖h' j.val ω‖ / ‖(e j.val).val‖)
      (Finite.bddAbove_range _) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hmn 1)⟩
  have hg_n_bound : ∀ n, eLpNorm (g_n n) q μ ≤ ‖Λ‖ₑ := fun n ↦ by
    have hae : g_n n =ᵐ[μ] fun ω ↦ ⨆ i : Fin (n + 1), ‖h i.val ω‖ / ‖(e i.val).val‖ := by
      filter_upwards [ae_all_iff.mpr fun i : Fin (n + 1) ↦ hh'_ae i.val] with ω hω
      exact iSup_congr fun i ↦ by rw [hω i]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_iSup_fin_le_opENorm Λ (fun i : Fin (n + 1) ↦ (e i.val).val)
      (fun i ω ↦ h i.val ω) (fun i ↦ Lp.memLp (H (e i.val).val)) (fun i ↦ hH_pair (e i.val).val)
  let G_enn : α → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (g_n n ω)
  have hG_enn_meas : Measurable G_enn :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp (hg_n_meas n)
  let g_sup : α → ℝ := fun ω ↦ (G_enn ω).toReal
  have hg_sup_meas : Measurable g_sup := ENNReal.measurable_toReal.comp hG_enn_meas
  have hg_n_le_gsup : ∀ (ω : α), G_enn ω < ∞ → ∀ n : ℕ, g_n n ω ≤ g_sup ω := fun ω hω n ↦ by
    simpa [ENNReal.toReal_ofReal (hg_n_nn n ω)] using
      ENNReal.toReal_mono hω.ne (le_iSup (fun k ↦ ENNReal.ofReal (g_n k ω)) n)
  have hg_sup_ae_lt : ∀ᵐ ω ∂μ, G_enn ω < ∞ := by
    by_cases hq_top : q = ∞
    · subst hq_top
      have h_le : ∀ n : ℕ, ∀ᵐ ω ∂μ, ENNReal.ofReal (g_n n ω) ≤ ‖Λ‖ₑ := fun n ↦ by
        have h_ess : eLpNormEssSup (g_n n) μ ≤ ‖Λ‖ₑ := by
          simpa [eLpNorm_exponent_top (hg_n_meas n).aestronglyMeasurable] using hg_n_bound n
        filter_upwards [ae_le_eLpNormEssSup (f := g_n n) (μ := μ)] with ω hω
        exact (Real.eNorm_of_nonneg (hg_n_nn n ω)).symm.trans_le (hω.trans h_ess)
      filter_upwards [ae_all_iff.mpr h_le] with ω hω
      exact (iSup_le hω).trans_lt eNorm_lt_top
    · have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top
      have h_lint : ∫⁻ ω, G_enn ω ^ q.toReal ∂μ ≤ ‖Λ‖ₑ ^ q.toReal := by
        let F : ℕ → α → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (g_n n ω) ^ q.toReal
        have hF_meas : ∀ n, Measurable (F n) := fun n ↦
          (ENNReal.measurable_ofReal.comp (hg_n_meas n)).pow_const _
        have hF_mono : Monotone F := fun m n hmn ω ↦
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hg_n_mono hmn ω)) hq_pos.le
        rw [show (fun ω ↦ G_enn ω ^ q.toReal) = fun ω ↦ ⨆ n : ℕ, F n ω from
          funext fun ω ↦ ENNReal.iSup_rpow_of_pos hq_pos _,
          lintegral_iSup hF_meas hF_mono]
        refine iSup_le fun n ↦ ?_
        rw [show ∫⁻ ω, F n ω ∂μ = ∫⁻ ω, ‖g_n n ω‖ₑ ^ q.toReal ∂μ from
          lintegral_congr fun ω ↦ by dsimp only [F]; rw [Real.eNorm_of_nonneg (hg_n_nn n ω)]]
        have heq_lp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ)
          (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top (hg_n_meas n).aestronglyMeasurable
        rw [show ∫⁻ ω, ‖g_n n ω‖ₑ ^ q.toReal ∂μ = eLpNorm (g_n n) q μ ^ q.toReal by
          rw [heq_lp, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq_pos.ne', ENNReal.rpow_one]]
        exact ENNReal.rpow_le_rpow (hg_n_bound n) hq_pos.le
      have h_lt_top : ∫⁻ ω, G_enn ω ^ q.toReal ∂μ < ∞ :=
        h_lint.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq_pos.le eNorm_ne_top)
      filter_upwards [ae_lt_top (hG_enn_meas.pow_const _) h_lt_top.ne] with ω hω
      by_contra! hinf
      rw [top_le_iff.mp hinf, ENNReal.top_rpow_of_pos hq_pos] at hω; exact lt_irrefl ∞ hω
  have hg_sup_mem : MemLp g_sup q μ := by
    have h_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g_n n ω) atTop (𝓝 (g_sup ω)) := by
      filter_upwards [hg_sup_ae_lt] with ω hω
      have h_bdd : BddAbove (range fun n ↦ g_n n ω) :=
        ⟨g_sup ω, forall_mem_range.mpr fun n ↦ hg_n_le_gsup ω hω n⟩
      have h_sup : (⨆ n, g_n n ω) = g_sup ω := le_antisymm
        (ciSup_le fun n ↦ hg_n_le_gsup ω hω n) (by
          have h_to := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup h_bdd n) :
              G_enn ω ≤ ENNReal.ofReal (⨆ n, g_n n ω))
          rwa [ENNReal.toReal_ofReal (le_trans (hg_n_nn 0 ω) (le_ciSup h_bdd 0))] at h_to)
      exact h_sup ▸ tendsto_atTop_ciSup (fun m n hmn ↦ hg_n_mono hmn ω) h_bdd
    exact (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q))).mpr
      ((Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hg_n_bound)
        (fun n ↦ (hg_n_meas n).aestronglyMeasurable) hg_sup_meas.aestronglyMeasurable
        h_tendsto).trans_lt eNorm_lt_top)
  -- Step 4: Extend `x ↦ h (idx x) ω` pointwise on full-measure points to `Gfun ω ∈ E*`.
  have h_ae_add : ∀ x y : E₀,
      (fun ω ↦ h (idx ⟨x.val + y.val, hE₀_add x.val x.property y.val y.property⟩) ω) =ᵐ[μ]
        fun ω ↦ h (idx x) ω + h (idx y) ω := fun x y ↦ by
    filter_upwards [Lp.coeFn_add (H x.val) (H y.val)] with ω hω
    change (H (e (idx ⟨x.val + y.val, hE₀_add x.val x.property y.val y.property⟩)).val : α → 𝕜) ω =
      (H (e (idx x)).val : α → 𝕜) ω + (H (e (idx y)).val : α → 𝕜) ω
    rw [h_idx, h_idx, h_idx, hH_add x.val y.val]; exact hω
  have h_ae_smul : ∀ (c : rationalSubring 𝕜) (x : E₀),
      (fun ω ↦ h (idx ⟨(c : 𝕜) • x.val, hE₀_smul c c.property x.val x.property⟩) ω) =ᵐ[μ]
        fun ω ↦ (c : 𝕜) * h (idx x) ω := fun c x ↦ by
    filter_upwards [Lp.coeFn_smul (c : 𝕜) (H x.val)] with ω hω
    change (H (e (idx ⟨(c : 𝕜) • x.val, hE₀_smul c c.property x.val x.property⟩)).val : α → 𝕜) ω =
      (c : 𝕜) * (H (e (idx x)).val : α → 𝕜) ω
    rw [h_idx, h_idx, hH_smul (c : 𝕜) x.val]; simpa [smul_eq_mul] using hω
  have h_ae_zero : ∀ᵐ ω ∂μ, h (idx ⟨0, hE₀_zero⟩) ω = 0 := by
    have hH0 : H 0 = 0 := by
      have h0 : H ((0 : 𝕜) • (0 : E)) = (0 : 𝕜) • H 0 := hH_smul 0 0
      simpa using h0
    filter_upwards [Lp.coeFn_zero 𝕜 q μ] with ω hω
    change (H (e (idx ⟨0, hE₀_zero⟩)).val : α → 𝕜) ω = 0; rw [h_idx, hH0]; exact hω
  have h_ae_good : ∀ᵐ ω ∂μ,
      G_enn ω < ∞ ∧ (∀ n : ℕ, h' n ω = h n ω) ∧
      (∀ x y : E₀, h (idx ⟨x.val + y.val, hE₀_add x.val x.property y.val y.property⟩) ω =
        h (idx x) ω + h (idx y) ω) ∧
      (∀ (c : rationalSubring 𝕜) (x : E₀),
        h (idx ⟨(c : 𝕜) • x.val, hE₀_smul c c.property x.val x.property⟩) ω =
            (c : 𝕜) * h (idx x) ω) ∧
      h (idx ⟨0, hE₀_zero⟩) ω = 0 :=
    hg_sup_ae_lt.and <| (ae_all_iff.mpr hh'_ae).and <|
      (ae_all_iff.mpr fun x : E₀ ↦ ae_all_iff.mpr fun y : E₀ ↦ h_ae_add x y).and <|
      (ae_all_iff.mpr fun c : rationalSubring 𝕜 ↦
        ae_all_iff.mpr fun x : E₀ ↦ h_ae_smul c x).and h_ae_zero
  classical
  have h_bound : ∀ ω : α,
      (G_enn ω < ∞ ∧ (∀ n : ℕ, h' n ω = h n ω) ∧
        (∀ x y : E₀, h (idx ⟨x.val + y.val, hE₀_add x.val x.property y.val y.property⟩) ω =
          h (idx x) ω + h (idx y) ω) ∧
        (∀ (c : rationalSubring 𝕜) (x : E₀),
          h (idx ⟨(c : 𝕜) • x.val, hE₀_smul c c.property x.val x.property⟩) ω =
              (c : 𝕜) * h (idx x) ω) ∧
        h (idx ⟨0, hE₀_zero⟩) ω = 0) →
      ∀ x : E₀, ‖h (idx x) ω‖ ≤ g_sup ω * ‖x.val‖ := by
    rintro ω ⟨hG_lt, hh'_eq, _, _, hzero⟩ x
    by_cases hx0 : x.val = 0
    · have hx_sub : x = ⟨0, hE₀_zero⟩ := Subtype.ext hx0
      rw [hx_sub, hzero]; simp
    · let k := idx x
      have h1 : ‖h' k ω‖ / ‖(e k).val‖ ≤ g_n k ω :=
        le_ciSup (f := fun i : Fin (k + 1) ↦ ‖h' i.val ω‖ / ‖(e i.val).val‖)
          (Finite.bddAbove_range _) ⟨k, Nat.lt_succ_self k⟩
      have h3 : g_n k ω ≤ g_sup ω := hg_n_le_gsup ω hG_lt k
      rw [hh'_eq k, h_idx] at h1
      exact (div_le_iff₀ (norm_pos_iff.mpr hx0)).mp (h1.trans h3)
  let Gfun : α → StrongDual 𝕜 E := fun ω ↦
    if hω : G_enn ω < ∞ ∧ (∀ n : ℕ, h' n ω = h n ω) ∧
      (∀ x y : E₀, h (idx ⟨x.val + y.val, hE₀_add x.val x.property y.val y.property⟩) ω =
        h (idx x) ω + h (idx y) ω) ∧
      (∀ (c : rationalSubring 𝕜) (x : E₀),
        h (idx ⟨(c : 𝕜) • x.val, hE₀_smul c c.property x.val x.property⟩) ω =
            (c : 𝕜) * h (idx x) ω) ∧
      h (idx ⟨0, hE₀_zero⟩) ω = 0
    then
      Classical.choose <| extendDenseK₀Linear (𝕜 := 𝕜) hE₀_dense hE₀_add hE₀_smul
        (fun x : E₀ ↦ h (idx x) ω) (g_sup ω) ENNReal.toReal_nonneg hω.2.2.1
        (fun c hc x ↦ hω.2.2.2.1 ⟨c, hc⟩ x) (h_bound ω hω)
    else 0
  have hGfun_spec : ∀ᵐ ω ∂μ, ‖Gfun ω‖ ≤ g_sup ω ∧ ∀ x : E₀, Gfun ω x.val = h (idx x) ω := by
    filter_upwards [h_ae_good] with ω hω
    dsimp only [Gfun]
    split_ifs
    exact Classical.choose_spec (extendDenseK₀Linear (𝕜 := 𝕜) hE₀_dense hE₀_add hE₀_smul
      (fun x : E₀ ↦ h (idx x) ω) (g_sup ω) ENNReal.toReal_nonneg hω.2.2.1
      (fun c hc x ↦ hω.2.2.2.1 ⟨c, hc⟩ x) (h_bound ω hω))
  have hGfun_eval_ae : ∀ x : E₀, (fun ω ↦ Gfun ω x.val) =ᵐ[μ] fun ω ↦ (H x.val : α → 𝕜) ω :=
    fun x ↦ by
      filter_upwards [hGfun_spec] with ω hω
      rw [hω.2 x]; change (H (e (idx x)).val : α → 𝕜) ω = (H x.val : α → 𝕜) ω; rw [h_idx x]
  have hGfun_wsm : IsWeakStarMeasurable μ Gfun := isWeakStarMeasurable_iff.mpr fun x ↦ by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hE₀_dense x)
    have hterm : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ Gfun ω (u n)) μ := fun n ↦
      (Lp.aestronglyMeasurable (H (u n))).congr (hGfun_eval_ae ⟨u n, hu_mem n⟩).symm
    exact aestronglyMeasurable_of_tendsto_ae atTop hterm
      (Eventually.of_forall fun ω ↦ ((Gfun ω).continuous.tendsto x).comp hu_lim)
  have hGfun_mem : MemWeakStarBochnerLp q μ Gfun := memWeakStarBochnerLp_iff.mpr <| by
    refine ⟨hGfun_wsm, hg_sup_mem.mono' hGfun_wsm.aestronglyMeasurable_norm ?_⟩
    filter_upwards [hGfun_spec] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg ENNReal.toReal_nonneg] using hω.1
  let G : WeakStarBochnerLp 𝕜 E q μ := mk Gfun hGfun_mem
  -- Step 5: Verify `toDual G = Λ` via `Lp.induction` and density of `E₀`.
  refine ⟨G, ContinuousLinearMap.ext fun f ↦ ?_⟩
  refine Lp.induction hp (fun f ↦ toDual 𝕜 E μ q p G f = Λ f) ?_ ?_ ?_ f
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    let T₁ : E → 𝕜 := fun x ↦ toDual 𝕜 E μ q p G (indicatorConstLp p hs hμs.ne x)
    let T₂ : E → 𝕜 := fun x ↦ Λ (indicatorConstLp p hs hμs.ne x)
    have h_ind_cont : Continuous fun x : E ↦ indicatorConstLp p hs hμs.ne x :=
      continuous_indicatorConstLp hp hs hμs.ne
    have heq_on : EqOn T₁ T₂ E₀ := fun x hx ↦ by
      dsimp only [T₁, T₂]
      have hG_ae : (fun ω ↦ G ω x) =ᵐ[μ] fun ω ↦ (H x : α → 𝕜) ω := by
        filter_upwards [coeFn_mk Gfun hGfun_mem, hGfun_eval_ae ⟨x, hx⟩] with ω h1 h2; rw [h1, h2]
      rw [toDual_indicatorConstLp G hs hμs.ne x,
        setIntegral_congr_ae hs (hG_ae.mono fun ω hω _ ↦ hω)]
      have h_ind_pair : ∫ ω in s, (H x : α → 𝕜) ω ∂μ =
          ∫ ω, (H x : α → 𝕜) ω * (indicatorConstLp p hs hμs.ne (1 : 𝕜) : α → 𝕜) ω ∂μ := by
        rw [← integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := p) (μ := μ) (s := s) (hs := hs)
          (hμs := hμs.ne) (c := (1 : 𝕜))] with ω hω
        rw [hω]; by_cases hωs : ω ∈ s <;> simp [hωs]
      rw [h_ind_pair, ← hH_pair x (indicatorConstLp p hs hμs.ne (1 : 𝕜)),
        toSpanSingleton_compLpL_indicatorConstLp x hs hμs.ne]
    exact eq_of_eqOn_dense hE₀_dense ((toDual 𝕜 E μ q p G).continuous.comp h_ind_cont)
      (Λ.continuous.comp h_ind_cont) heq_on c
  · intro f g _ _ _ hf hg; rw [map_add, map_add, hf, hg]
  · exact isClosed_eq (toDual 𝕜 E μ q p G).continuous Λ.continuous

end DualEquivSurjective

/-- On a `σ`-finite measure space `(α, μ)` with separable `E`, `WeakStarBochnerLp 𝕜 E q μ` is
linearly isometrically equivalent to `StrongDual 𝕜 (Lp E p μ)` for all Hölder conjugate
exponents `p, q` with `1 ≤ p < ∞` (`p ≠ ∞`). -/
def dualEquiv (𝕜 E : Type*) {α : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparableSpace E]
    (q p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) :
    WeakStarBochnerLp 𝕜 E q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp E p μ) :=
  LinearIsometryEquiv.ofSurjective (toDual 𝕜 E μ q p) (toDual_surjective hp)

section DualEquivAPI

variable {α 𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞}

/-- The underlying function of `WeakStarBochnerLp.dualEquiv` coincides with
`WeakStarBochnerLp.toDual`. -/
theorem coe_dualEquiv [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) :
    ⇑(dualEquiv 𝕜 E μ q p hp) = toDual 𝕜 E μ q p :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- Pointwise evaluation of `WeakStarBochnerLp.dualEquiv`. -/
theorem dualEquiv_apply [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (G : WeakStarBochnerLp 𝕜 E q μ) (f : Lp E p μ) :
    dualEquiv 𝕜 E μ q p hp G f = ∫ ω, G ω (f ω) ∂μ := by
  rw [coe_dualEquiv, toDual_apply]

/-- Evaluation of `WeakStarBochnerLp.dualEquiv` on an indicator function `indicatorConstLp`. -/
theorem dualEquiv_apply_indicatorConstLp [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (G : WeakStarBochnerLp 𝕜 E q μ)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : E) :
    dualEquiv 𝕜 E μ q p hp G (indicatorConstLp p hs hμs x) = ∫ ω in s, G ω x ∂μ := by
  rw [coe_dualEquiv, toDual_indicatorConstLp]

/-- Left inverse identity relating `dualEquiv.symm` and `toDual`. -/
@[simp]
theorem dualEquiv_symm_toDual [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (G : WeakStarBochnerLp 𝕜 E q μ) :
    (dualEquiv 𝕜 E μ q p hp).symm (toDual 𝕜 E μ q p G) = G := by
  rw [← coe_dualEquiv hp, LinearIsometryEquiv.symm_apply_apply]

/-- Right inverse identity relating `toDual` and `dualEquiv.symm`. -/
@[simp]
theorem toDual_dualEquiv_symm [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (Λ : StrongDual 𝕜 (Lp E p μ)) :
    toDual 𝕜 E μ q p ((dualEquiv 𝕜 E μ q p hp).symm Λ) = Λ := by
  rw [← coe_dualEquiv hp, LinearIsometryEquiv.apply_symm_apply]

/-- Every continuous linear functional `Λ` on `Lp E p μ` (`1 ≤ p < ∞`, separable `E`,
`σ`-finite `μ`) is given by integration against `(dualEquiv 𝕜 E μ q p hp).symm Λ`. -/
@[simp]
theorem dualEquiv_symm_apply [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (Λ : StrongDual 𝕜 (Lp E p μ)) (f : Lp E p μ) :
    ∫ ω, ((dualEquiv 𝕜 E μ q p hp).symm Λ) ω (f ω) ∂μ = Λ f := by
  rw [← dualEquiv_apply hp, LinearIsometryEquiv.apply_symm_apply]

/-- Set-integral representation of `(dualEquiv 𝕜 E μ q p hp).symm Λ` on indicator functions
`indicatorConstLp`. -/
@[simp]
theorem setIntegral_dualEquiv_symm_apply [SigmaFinite μ] [SeparableSpace E] [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞) (Λ : StrongDual 𝕜 (Lp E p μ))
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : E) :
    ∫ ω in s, ((dualEquiv 𝕜 E μ q p hp).symm Λ) ω x ∂μ = Λ (indicatorConstLp p hs hμs x) := by
  rw [← dualEquiv_apply_indicatorConstLp hp _ hs hμs x, LinearIsometryEquiv.apply_symm_apply]

end DualEquivAPI

/-! ### `[Nontrivial]` Probability-Measure Witnesses -/

section Witnesses

private theorem norm_mk_const_prob {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ≥0∞} (hq : q ≠ 0)
    (φ : StrongDual 𝕜 E) (hφ : ‖φ‖ = 1) :
    ‖WeakStarBochnerLp.mk (fun _ ↦ φ) (memWeakStarBochnerLp_const (μ := μ) q φ)‖ = 1 := by
  rw [norm_mk, show (fun _ : ℝ ↦ ‖φ‖) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ hφ,
    eLpNorm_const (c := (1 : ℝ)) hq (IsProbabilityMeasure.ne_zero μ)]
  simp [IsProbabilityMeasure.measure_univ]

private theorem dualEquiv_mk_const_prob_univ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeparableSpace E] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : p ≠ ∞)
    (φ : StrongDual 𝕜 E) (x : E) (hx : φ x = 1) :
    dualEquiv 𝕜 E μ q p hp
        (WeakStarBochnerLp.mk (fun _ ↦ φ) (memWeakStarBochnerLp_const (μ := μ) q φ))
      (indicatorConstLp p MeasurableSet.univ (by simp) x) = 1 := by
  let G := WeakStarBochnerLp.mk (fun _ ↦ φ) (memWeakStarBochnerLp_const (μ := μ) q φ)
  have h_ae : (fun ω : ℝ ↦ G ω x) =ᵐ[μ] fun _ ↦ (1 : 𝕜) :=
    (coeFn_mk (μ := μ) (q := q) (fun _ ↦ φ) (memWeakStarBochnerLp_const (μ := μ) q φ)).mono
      fun ω hω ↦ by dsimp only [G]; rw [hω, hx]
  rw [dualEquiv_apply_indicatorConstLp, setIntegral_univ,
    integral_congr_ae h_ae, integral_const, probReal_univ, one_smul]

/-- `[Nontrivial]` probability-measure witness over `ℝ`: on `(Icc 0 1, volume)`,
`WeakStarBochnerLp.dualEquiv` identifies the constant identity functional with the norm-`1`
evaluation functional `f ↦ ∫ f dμ` on `L²(μ; ℝ)`. -/
theorem dualEquiv_prob_real_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let idF : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    let G : WeakStarBochnerLp ℝ ℝ 2 μ :=
      WeakStarBochnerLp.mk (fun _ ↦ idF) (memWeakStarBochnerLp_const 2 idF)
    IsProbabilityMeasure μ ∧ G ≠ 0 ∧ ‖G‖ = 1 ∧
      ‖dualEquiv ℝ ℝ μ 2 2 (by norm_num) G‖ = 1 ∧
      (dualEquiv ℝ ℝ μ 2 2 (by norm_num)).symm
        (dualEquiv ℝ ℝ μ 2 2 (by norm_num) G) = G ∧
      dualEquiv ℝ ℝ μ 2 2 (by norm_num) G
        (indicatorConstLp 2 MeasurableSet.univ (by simp [μ]) (1 : ℝ)) = 1 := by
  intro μ idF G
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hnorm : ‖G‖ = 1 := norm_mk_const_prob (by norm_num) idF (by simp [idF])
  have hpair : dualEquiv ℝ ℝ μ 2 2 (by norm_num) G
      (indicatorConstLp 2 MeasurableSet.univ (by simp [μ]) (1 : ℝ)) = 1 := by
    simpa [G] using dualEquiv_mk_const_prob_univ (μ := μ) (p := 2) (q := 2) (by norm_num)
      idF (1 : ℝ) (by simp [idF])
  exact ⟨hprob, fun h ↦ by simp [h] at hnorm, hnorm, by rw [LinearIsometryEquiv.norm_map, hnorm],
    LinearIsometryEquiv.symm_apply_apply _ _, hpair⟩

/-- `[Nontrivial]` probability-measure witness over `ℂ` (`StrongDual ℂ ℂ`, `p = 1`, `q = ∞`):
on `(Icc 0 1, volume)`, `WeakStarBochnerLp.dualEquiv` represents the integration functional
on `L¹(μ; ℂ)` by the constant `id : StrongDual ℂ ℂ` in `L^∞_{w*}(μ; ℂ*)`. -/
theorem dualEquiv_prob_complex_one_top_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let idF : StrongDual ℂ ℂ := ContinuousLinearMap.id ℂ ℂ
    let G : WeakStarBochnerLp ℂ ℂ ∞ μ :=
      WeakStarBochnerLp.mk (fun _ ↦ idF) (memWeakStarBochnerLp_const ∞ idF)
    IsProbabilityMeasure μ ∧ G ≠ 0 ∧ ‖G‖ = 1 ∧
      ‖dualEquiv ℂ ℂ μ ∞ 1 ENNReal.one_ne_top G‖ = 1 ∧
      dualEquiv ℂ ℂ μ ∞ 1 ENNReal.one_ne_top G
        (indicatorConstLp 1 MeasurableSet.univ (by simp [μ]) (1 : ℂ)) = 1 := by
  intro μ idF G
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hnorm : ‖G‖ = 1 := norm_mk_const_prob ENNReal.top_ne_zero idF (by simp [idF])
  have hpair : dualEquiv ℂ ℂ μ ∞ 1 ENNReal.one_ne_top G
      (indicatorConstLp 1 MeasurableSet.univ (by simp [μ]) (1 : ℂ)) = 1 := by
    simpa [G] using dualEquiv_mk_const_prob_univ (μ := μ) (p := 1) (q := ∞) ENNReal.one_ne_top
      idF (1 : ℂ) (by simp [idF])
  exact ⟨hprob, fun h ↦ by simp [h] at hnorm, hnorm, by rw [LinearIsometryEquiv.norm_map, hnorm],
    hpair⟩

/-- `[Nontrivial]` infinite-dimensional separable Hilbert-space witness over `ℂ`
(`StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`): on `(Icc 0 1, volume)`, `WeakStarBochnerLp.dualEquiv`
isometrically pairs the constant `0`-th coordinate functional in `L²_{w*}(μ; ℓ²(ℕ, ℂ)*)` against
`L²(μ; ℓ²(ℕ, ℂ))`. -/
theorem dualEquiv_prob_complex_lp2_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let E := lp (fun _ : ℕ ↦ ℂ) 2
    let φ₀ : StrongDual ℂ E := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
    let G : WeakStarBochnerLp ℂ E 2 μ :=
      WeakStarBochnerLp.mk (fun _ ↦ φ₀) (memWeakStarBochnerLp_const 2 φ₀)
    IsProbabilityMeasure μ ∧ G ≠ 0 ∧ ‖G‖ = 1 ∧
      have : SeparableSpace E := lp.separableSpace (by norm_num)
      ‖dualEquiv ℂ E μ 2 2 (by norm_num) G‖ = 1 ∧
      dualEquiv ℂ E μ 2 2 (by norm_num) G
        (indicatorConstLp 2 MeasurableSet.univ (by simp [μ])
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))) = 1 := by
  intro μ E φ₀ G
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have : SeparableSpace E := lp.separableSpace (by norm_num)
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound φ₀ zero_le_one fun x ↦ by
      rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x 0) ?_
    have h_eval : φ₀ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) = 1 := by
      rw [lp.evalCLM_apply]; simp
    have h_s_norm : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have h_le := φ₀.le_opNorm (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
    rwa [h_eval, h_s_norm, norm_one, mul_one] at h_le
  have hnorm : ‖G‖ = 1 := norm_mk_const_prob (by norm_num) φ₀ hφ₀_norm
  have hpair : dualEquiv ℂ E μ 2 2 (by norm_num) G
      (indicatorConstLp 2 MeasurableSet.univ (by simp [μ])
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))) = 1 := by
    simpa [G] using dualEquiv_mk_const_prob_univ (μ := μ) (p := 2) (q := 2) (by norm_num)
      φ₀ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) (by rw [lp.evalCLM_apply]; simp)
  exact ⟨hprob, fun h ↦ by simp [h] at hnorm, hnorm, by rw [LinearIsometryEquiv.norm_map, hnorm],
    hpair⟩

end Witnesses

end MeasureTheory.WeakStarBochnerLp

end
