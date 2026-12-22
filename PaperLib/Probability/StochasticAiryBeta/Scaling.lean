module

public import PaperLib.Probability.StochasticAiryBeta.Spectrum

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spatial Rescaling, Generalized Airy Forms, and Loewner Comparison

Develops the deterministic generalized Airy bilinear form `generalizedAiryForm a b` (`A_{a,b}`),
its positivity criteria, the spatial dilation equivalence `airySpatialDilate hs`
(`(S_s f)(y) = f(y / s)`), noise admissibility under spatial rescaling
(`IsAdmissibleNoise.spatialScale`), the rescaled stochastic Airy form `rescaledBetaAiryForm`
(`H_β^s(B)`), its Gårding bound and pathwise scaling identity `betaAiryForm_spatialScale_eq`,
its spectrum `rescaledBetaAiryEigenvalue` (`Λ_r^{β,s}(B)`) with compact-support Courant--Fischer
formulas, and the Loewner difference identity `γ H_{β'}(B) - H_β^s(B) = A_{γ - s, γ - s⁻²}`
yielding `(β / β')^{1/3} ≤ s ≤ (β' / β)^{1/3}` and spectral comparison.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Real

namespace ProbabilityTheory

/-! ### Generalized deterministic Airy bilinear forms `A_{a,b}` -/

private lemma l2_inner_eq_mul_integral (f g : AiryL2) :
    ⟪f, g⟫_ℝ = ∫ x, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂airyMeasure := by
  rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma integrable_airyL2_mul (f g : AiryL2) :
    Integrable (fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) airyMeasure :=
  (L2.integrable_inner f g).congr (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_le_mul_of_ae_abs_le {f g : AiryL2} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ᵐ x ∂airyMeasure, |(f : ℝ → ℝ) x| ≤ c * |(g : ℝ → ℝ) x|) : ‖f‖ ≤ c * ‖g‖ := by
  have hrhs : eLpNorm (fun x ↦ c * (g : ℝ → ℝ) x) 2 airyMeasure =
      ENNReal.ofReal c * eLpNorm (g : ℝ → ℝ) 2 airyMeasure := by
    change eLpNorm (c • (g : ℝ → ℝ)) 2 airyMeasure = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  have h1 := (eLpNorm_mono_ae (Lp.aestronglyMeasurable f) (hle.mono fun _ hx ↦ by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc] using hx)).trans_eq hrhs
  calc ‖f‖ = (eLpNorm (f : ℝ → ℝ) 2 airyMeasure).toReal := Lp.norm_def _
    _ ≤ (ENNReal.ofReal c * eLpNorm (g : ℝ → ℝ) 2 airyMeasure).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) h1
    _ = c * ‖g‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← Lp.norm_def]

private lemma aestronglyMeasurable_x_div_one_add :
    AEStronglyMeasurable (fun x : ℝ ↦ x / (1 + x)) airyMeasure :=
  aestronglyMeasurable_airyMeasure_of_continuousOn
    (continuousOn_id.div (Continuous.continuousOn (by fun_prop))
      fun _ (hx : _ ∈ Ioi 0) ↦ by linarith [mem_Ioi.mp hx])

private lemma ae_abs_x_div_one_add_le_one : ∀ᵐ x ∂airyMeasure, |x / (1 + x)| ≤ (1 : ℝ) := by
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  rw [abs_of_nonneg (div_nonneg hx.le (by linarith)), div_le_one (by linarith)]; linarith

private def airyWeightedPotMul : AiryL2 →L[ℝ] AiryL2 :=
  mulBoundedL2 (fun x : ℝ ↦ x / (1 + x)) zero_le_one
    aestronglyMeasurable_x_div_one_add ae_abs_x_div_one_add_le_one

private lemma ae_airyWeightedPotMul_inner (u v : AiryFormSpace) :
    (fun x ↦ ⟪(airyWeightedPotMul (airyWeight u) : ℝ → ℝ) x,
      (airyWeight v : ℝ → ℝ) x⟫_ℝ) =ᵐ[airyMeasure]
      fun x ↦ x * airyEval u x * airyEval v x := by
  filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u, airyWeight_ae_eq v,
    mulBoundedL2_ae_eq _ zero_le_one aestronglyMeasurable_x_div_one_add
      ae_abs_x_div_one_add_le_one (airyWeight u)] with x (hx : 0 < x) hwu hwv hmp
  change (airyWeightedPotMul (airyWeight u) : ℝ → ℝ) x = _ at hmp
  rw [RCLike.inner_apply, conj_trivial, hmp, hwu, hwv]
  have h1x : 1 + x ≠ 0 := by linarith
  calc (Real.sqrt (1 + x) * airyEval v x) * (x / (1 + x) * (Real.sqrt (1 + x) * airyEval u x))
      = (x / (1 + x)) * Real.sqrt (1 + x) ^ 2 * airyEval u x * airyEval v x := by ring
    _ = x * airyEval u x * airyEval v x := by rw [Real.sq_sqrt (by linarith)]; field_simp [h1x]

/-- Integrability of `x ↦ x * airyEval u x * airyEval v x` on `airyMeasure`. -/
theorem integrable_mul_airyEval_mul (u v : AiryFormSpace) :
    Integrable (fun x : ℝ ↦ x * airyEval u x * airyEval v x) airyMeasure :=
  (L2.integrable_inner (airyWeightedPotMul (airyWeight u)) (airyWeight v)).congr
    (ae_airyWeightedPotMul_inner u v)

/-- The generalized deterministic Airy symmetric bilinear form `A_{a,b}` on `AiryFormSpace`,
sending `(u, v)` to `a ⟪u', v'⟫_{L²} + b ∫_0^∞ x u(x) v(x) dx`. -/
def generalizedAiryForm (a b : ℝ) : AiryFormSpace →L[ℝ] AiryFormSpace →L[ℝ] ℝ :=
  a • ((innerSL ℝ).bilinearComp airyDerivCLM airyDerivCLM) +
    b • ((innerSL ℝ).bilinearComp (airyWeightedPotMul.comp airyWeightCLM) airyWeightCLM)

/-- Integral expansion of `generalizedAiryForm a b u v`. -/
theorem generalizedAiryForm_apply (a b : ℝ) (u v : AiryFormSpace) :
    generalizedAiryForm a b u v =
      a * ⟪airyDeriv u, airyDeriv v⟫_ℝ +
        b * ∫ x, x * airyEval u x * airyEval v x ∂airyMeasure := by
  have hpot : ⟪airyWeightedPotMul (airyWeight u), airyWeight v⟫_ℝ =
      ∫ x, x * airyEval u x * airyEval v x ∂airyMeasure := by
    rw [L2.inner_def]; exact integral_congr_ae (ae_airyWeightedPotMul_inner u v)
  change (a • ((innerSL ℝ).bilinearComp airyDerivCLM airyDerivCLM) +
    b • ((innerSL ℝ).bilinearComp (airyWeightedPotMul.comp airyWeightCLM) airyWeightCLM)) u v = _
  simp only [add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, airyDerivCLM_apply, airyWeightCLM_apply,
    smul_eq_mul, hpot]

/-- Symmetry of `generalizedAiryForm a b`. -/
theorem generalizedAiryForm_symm (a b : ℝ) (u v : AiryFormSpace) :
    generalizedAiryForm a b u v = generalizedAiryForm a b v u := by
  rw [generalizedAiryForm_apply, generalizedAiryForm_apply, real_inner_comm]
  congr 2; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- `generalizedAiryForm 0 0 = 0`. -/
@[simp] theorem generalizedAiryForm_zero : generalizedAiryForm 0 0 = 0 := by
  ext u v; simp [generalizedAiryForm_apply]

/-- Additivity of `generalizedAiryForm` in its parameters `(a, b)`. -/
theorem generalizedAiryForm_add (a₁ b₁ a₂ b₂ : ℝ) (u v : AiryFormSpace) :
    generalizedAiryForm (a₁ + a₂) (b₁ + b₂) u v =
      generalizedAiryForm a₁ b₁ u v + generalizedAiryForm a₂ b₂ u v := by
  simp only [generalizedAiryForm_apply]; ring

/-- Scalar homogeneity of `generalizedAiryForm` in its parameters `(a, b)`. -/
theorem generalizedAiryForm_smul (c a b : ℝ) (u v : AiryFormSpace) :
    generalizedAiryForm (c * a) (c * b) u v = c * generalizedAiryForm a b u v := by
  simp only [generalizedAiryForm_apply]; ring

/-- Subtraction of `generalizedAiryForm` in its parameters `(a, b)`. -/
theorem generalizedAiryForm_sub (a₁ b₁ a₂ b₂ : ℝ) (u v : AiryFormSpace) :
    generalizedAiryForm (a₁ - a₂) (b₁ - b₂) u v =
      generalizedAiryForm a₁ b₁ u v - generalizedAiryForm a₂ b₂ u v := by
  simp only [generalizedAiryForm_apply]; ring

/-- Negation of `generalizedAiryForm` in its parameters `(a, b)`. -/
theorem generalizedAiryForm_neg (a b : ℝ) (u v : AiryFormSpace) :
    generalizedAiryForm (-a) (-b) u v = -generalizedAiryForm a b u v := by
  simp only [generalizedAiryForm_apply]; ring

/-- Operator-norm bound `|generalizedAiryForm a b u v| ≤ max |a| |b| * ‖u‖ * ‖v‖`. -/
theorem abs_generalizedAiryForm_apply_le (a b : ℝ) (u v : AiryFormSpace) :
    |generalizedAiryForm a b u v| ≤ max |a| |b| * ‖u‖ * ‖v‖ := by
  rw [generalizedAiryForm_apply]
  have hw_int : |∫ x, x * airyEval u x * airyEval v x ∂airyMeasure| ≤
      ‖airyWeight u‖ * ‖airyWeight v‖ := by
    rw [show ∫ x, x * airyEval u x * airyEval v x ∂airyMeasure =
        ⟪airyWeightedPotMul (airyWeight u), airyWeight v⟫_ℝ by
      rw [L2.inner_def]; exact (integral_congr_ae (ae_airyWeightedPotMul_inner u v)).symm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mulBoundedL2_le _ zero_le_one _ _ _).trans_eq (one_mul _)) (norm_nonneg _))
  have hdiag : ‖airyDeriv u‖ * ‖airyDeriv v‖ + ‖airyWeight u‖ * ‖airyWeight v‖ ≤ ‖u‖ * ‖v‖ := by
    have hsq : (‖airyDeriv u‖ * ‖airyDeriv v‖ + ‖airyWeight u‖ * ‖airyWeight v‖) ^ 2 ≤
        (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, airyFormSpace_norm_sq_eq u, airyFormSpace_norm_sq_eq v]
      nlinarith [sq_nonneg (‖airyDeriv u‖ * ‖airyWeight v‖ - ‖airyWeight u‖ * ‖airyDeriv v‖)]
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  have hm : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  have hab : |a * ⟪airyDeriv u, airyDeriv v⟫_ℝ +
        b * ∫ x, x * airyEval u x * airyEval v x ∂airyMeasure| ≤
      |a| * |⟪airyDeriv u, airyDeriv v⟫_ℝ| +
        |b| * |∫ x, x * airyEval u x * airyEval v x ∂airyMeasure| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  refine hab.trans (le_trans (add_le_add
    (mul_le_mul (le_max_left _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hm)
    (mul_le_mul (le_max_right _ _) hw_int (abs_nonneg _) hm)) ?_)
  rw [← mul_add, mul_assoc]; exact mul_le_mul_of_nonneg_left hdiag hm

private lemma integral_airyMeasure_eq_Ioc {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : Integrable f airyMeasure) (hz : ∀ᵐ x ∂volume.restrict (Ioi L), f x = 0) :
    ∫ x, f x ∂airyMeasure = ∫ x in Ioc (0 : ℝ) L, f x := by
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) L ∪ Ioi L := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x L).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left (lt_of_le_of_lt hL)⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioi L) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  rw [airyMeasure_def, hunion, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_measure (restrict_le_airyMeasure fun _ hx ↦ hx.1))
    (hf.mono_measure (restrict_le_airyMeasure (Ioi_subset_Ioi hL))),
    integral_eq_zero_of_ae hz, add_zero]

/-- Compact-support representation of `generalizedAiryForm a b u v` when `airyEval u` and
`airyEval v` vanish on `[L, ∞)` (`0 ≤ L`). -/
theorem generalizedAiryForm_compactSupport_eq (a b : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (u v : AiryFormSpace) (hu : ∀ x ≥ L, airyEval u x = 0) (hv : ∀ x ≥ L, airyEval v x = 0) :
    generalizedAiryForm a b u v =
      ∫ x in Ioc (0 : ℝ) L, (a * (airyDeriv u x * airyDeriv v x) +
        b * (x * airyEval u x * airyEval v x)) := by
  have hd_eq : ⟪airyDeriv u, airyDeriv v⟫_ℝ =
      ∫ x in Ioc (0 : ℝ) L, airyDeriv u x * airyDeriv v x := by
    rw [l2_inner_eq_mul_integral]
    exact integral_airyMeasure_eq_Ioc hL (integrable_airyL2_mul _ _) (by
      filter_upwards [airyDeriv_ae_zero_Ioi_of_airyEval_eq_zero u hL hu,
        airyDeriv_ae_zero_Ioi_of_airyEval_eq_zero v hL hv] with x h1 h2; simp [h1, h2])
  have hp_eq : (∫ x, x * airyEval u x * airyEval v x ∂airyMeasure) =
      ∫ x in Ioc (0 : ℝ) L, x * airyEval u x * airyEval v x :=
    integral_airyMeasure_eq_Ioc hL (integrable_mul_airyEval_mul u v) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : L < x)
      simp [hu x hx.le, hv x hx.le])
  have hsubL : Ioc (0 : ℝ) L ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  rw [generalizedAiryForm_apply, hd_eq, hp_eq, ← integral_const_mul, ← integral_const_mul]
  exact (integral_add (((integrable_airyL2_mul _ _).mono_measure
    (restrict_le_airyMeasure hsubL)).const_mul a) (((integrable_mul_airyEval_mul u v).mono_measure
    (restrict_le_airyMeasure hsubL)).const_mul b)).symm

/-- `0 < ‖airyDeriv u‖` if and only if `u ≠ 0`. -/
theorem norm_airyDeriv_pos_iff {u : AiryFormSpace} : 0 < ‖airyDeriv u‖ ↔ u ≠ 0 := by
  rw [norm_pos_iff, Ne]
  refine ⟨fun h hu ↦ h (by rw [hu, airyDeriv_zero]), fun hu hd0 ↦ hu ?_⟩
  apply airyFormInclusion_injective; rw [map_zero]; apply Lp.ext
  filter_upwards [airyFormInclusion_ae_eq u, Lp.coeFn_zero ℝ 2 airyMeasure,
    ae_pos_airyMeasure] with x h1 h2 (hx : 0 < x)
  have heval0 : airyEval u x = 0 := by
    rw [airyEval_def, hd0, intervalIntegral.integral_of_le hx.le, integral_congr_ae
      (ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc 0 x) ↦ ht.1)
        (Lp.coeFn_zero ℝ 2 airyMeasure))]; simp
  rw [h1, heval0, h2]; rfl

/-- Nonnegativity of `∫ x, x * airyEval u x * airyEval u x ∂airyMeasure`. -/
theorem integral_mul_airyEval_sq_nonneg (u : AiryFormSpace) :
    0 ≤ ∫ x, x * airyEval u x * airyEval u x ∂airyMeasure := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  rw [mul_assoc]; exact mul_nonneg hx.le (mul_self_nonneg _)

/-- Strict positivity `0 < ∫ x, x * airyEval u x * airyEval u x ∂airyMeasure` iff `u ≠ 0`. -/
theorem integral_mul_airyEval_sq_pos_iff {u : AiryFormSpace} :
    0 < ∫ x, x * airyEval u x * airyEval u x ∂airyMeasure ↔ u ≠ 0 := by
  refine ⟨fun h hu ↦ ?_, fun hu ↦ ?_⟩
  · subst hu; linarith [show ∫ x, x * airyEval 0 x * airyEval 0 x ∂airyMeasure = 0 from
      integral_eq_zero_of_ae (by
        filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
        simp [airyEval_zero_of_nonneg hx.le])]
  · obtain ⟨x₀, hx₀, hne⟩ : ∃ x : ℝ, 0 < x ∧ airyEval u x ≠ 0 := by
      by_contra! hall
      exact hu (airyFormInclusion_eq_zero_iff.mp (Lp.ext (by
        filter_upwards [airyFormInclusion_ae_eq u, Lp.coeFn_zero ℝ 2 airyMeasure,
          ae_pos_airyMeasure] with x h1 h2 (hx : 0 < x)
        rw [h1, hall x hx, h2]; rfl)))
    let m : ℝ := |airyEval u x₀| / 2
    have hm_pos : 0 < m := half_pos (abs_pos.mpr hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      ((continuousOn_airyEval u).continuousAt (Ici_mem_nhds hx₀)) m hm_pos
    let a : ℝ := max (x₀ / 2) (x₀ - δ / 2); let b : ℝ := x₀ + δ / 2
    have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hx₀)
    have hab : a < b := by dsimp only [a, b]; exact max_lt (by linarith) (by linarith)
    have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha_pos.trans hx.1
    let g := Set.indicator (Ioo a b) (fun _ : ℝ ↦ a * m ^ 2)
    have hg_int : Integrable g airyMeasure := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, airyMeasure_def,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
      exact integrableOn_const (hs := by simp [Real.volume_Ioo])
    have hg_le : ∀ᵐ x ∂airyMeasure, g x ≤ x * airyEval u x * airyEval u x := by
      filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
      dsimp only [g]
      by_cases hmem : x ∈ Ioo a b
      · rw [Set.indicator_of_mem hmem, mul_assoc]
        have h1 := hball (by
          dsimp only [a, b] at hmem; rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (x₀ / 2) (x₀ - δ / 2), hmem.1], by linarith [hmem.2]⟩)
        rw [Real.dist_eq, abs_sub_comm] at h1
        have hm_le : m ≤ |airyEval u x| := by
          have := abs_sub_abs_le_abs_sub (airyEval u x₀) (airyEval u x)
          dsimp only [m] at h1 ⊢; linarith
        exact mul_le_mul hmem.1.le ((pow_le_pow_left₀ hm_pos.le hm_le 2).trans_eq
          (by rw [sq_abs, sq])) (sq_nonneg m) hx.le
      · rw [Set.indicator_of_notMem hmem, mul_assoc]
        exact mul_nonneg hx.le (mul_self_nonneg _)
    have hg_eq : ∫ x, g x ∂airyMeasure = (b - a) * (a * m ^ 2) := by
      rw [integral_indicator measurableSet_Ioo, airyMeasure_def,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub, setIntegral_const,
        smul_eq_mul, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
    exact (mul_pos (sub_pos.mpr hab) (mul_pos ha_pos (sq_pos_of_pos hm_pos))).trans_le
      (hg_eq ▸ integral_mono_ae hg_int (integrable_mul_airyEval_mul u u) hg_le)

/-! ### Spatial dilation `S_s : AiryFormSpace ≃L[ℝ] AiryFormSpace` -/

private lemma airyMeasure_map_div {s : ℝ} (hs : 0 < s) :
    Measure.map (fun y : ℝ ↦ y / s) airyMeasure = ENNReal.ofReal s • airyMeasure := by
  ext A hA
  have hm : Measurable (fun y : ℝ ↦ y / s) := measurable_id.div_const s
  have hpre : (fun y : ℝ ↦ y / s) ⁻¹' A ∩ Ioi (0 : ℝ) =
      (fun y : ℝ ↦ y / s) ⁻¹' (A ∩ Ioi (0 : ℝ)) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioi, div_pos_iff_of_pos_right hs]
  have heq : (fun y : ℝ ↦ y / s) = fun y : ℝ ↦ s⁻¹ • y := by ext y; simp [div_eq_inv_mul]
  rw [Measure.map_apply hm hA, smul_apply, smul_eq_mul, airyMeasure_def,
    Measure.restrict_apply (hm hA), Measure.restrict_apply hA, hpre,
    ← Measure.map_apply hm (hA.inter measurableSet_Ioi), heq,
    Measure.map_addHaar_smul volume (inv_ne_zero hs.ne'), Module.finrank_self, pow_one,
    inv_inv, abs_of_pos hs, smul_apply, smul_eq_mul]

private lemma ae_comp_div_airyMeasure {s : ℝ} (hs : 0 < s) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂airyMeasure, p x) : ∀ᵐ y ∂airyMeasure, p (y / s) := by
  rw [ae_iff] at hp ⊢
  obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null hp
  have hm : Measurable (fun y : ℝ ↦ y / s) := measurable_id.div_const s
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ S) (airyMeasure_map_div hs)
  rw [Measure.map_apply hm hS_meas, smul_apply, smul_eq_mul, hS_null, mul_zero] at hmap
  exact measure_mono_null (show {y | ¬p (y / s)} ⊆ (fun y : ℝ ↦ y / s) ⁻¹' S from
    fun _ hy ↦ hS_sub hy) hmap

private lemma ae_comp_mul_left_airyMeasure {s : ℝ} (hs : 0 < s) {p : ℝ → Prop}
    (hp : ∀ᵐ y ∂airyMeasure, p y) : ∀ᵐ x ∂airyMeasure, p (s * x) := by
  simpa only [div_inv_eq_mul, mul_comm] using ae_comp_div_airyMeasure (inv_pos.mpr hs) hp

private lemma integral_comp_div_airyMeasure (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ y, f (y / s) ∂airyMeasure = s * ∫ x, f x ∂airyMeasure := by
  rw [airyMeasure_def]
  have h := integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hs)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h; simpa only [div_eq_inv_mul] using h

private lemma memLp_comp_div_airyMeasure {f : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : MemLp f 2 airyMeasure) : MemLp (fun y ↦ f (y / s)) 2 airyMeasure :=
  (by rw [airyMeasure_map_div hs]; exact hf.smul_measure ENNReal.ofReal_ne_top :
    MemLp f 2 (Measure.map (fun y : ℝ ↦ y / s) airyMeasure)).comp_of_map
    (measurable_id.div_const s).aemeasurable

private def dilateToLp {s : ℝ} (hs : 0 < s) (g : AiryL2) : AiryL2 :=
  (memLp_comp_div_airyMeasure hs (Lp.memLp g)).toLp (fun y ↦ (g : ℝ → ℝ) (y / s))

private lemma dilateToLp_ae_eq {s : ℝ} (hs : 0 < s) (g : AiryL2) :
    (dilateToLp hs g : ℝ → ℝ) =ᵐ[airyMeasure] fun y ↦ (g : ℝ → ℝ) (y / s) :=
  MemLp.coeFn_toLp _

private def airyL2Dilate {s : ℝ} (hs : 0 < s) : AiryL2 →L[ℝ] AiryL2 :=
  LinearMap.mkContinuous
    { toFun := dilateToLp hs
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [dilateToLp_ae_eq hs (f + g), dilateToLp_ae_eq hs f,
          dilateToLp_ae_eq hs g, ae_comp_div_airyMeasure hs (Lp.coeFn_add f g),
          Lp.coeFn_add (dilateToLp hs f) (dilateToLp hs g)] with y h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢; rw [h1, h5, h2, h3, h4])
      map_smul' := fun c g ↦ Lp.ext (by
        filter_upwards [dilateToLp_ae_eq hs (c • g), dilateToLp_ae_eq hs g,
          ae_comp_div_airyMeasure hs (Lp.coeFn_smul c g),
          Lp.coeFn_smul c (dilateToLp hs g)] with y h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
        rw [h1, h4, h2, h3]) }
    (Real.sqrt s)
    (fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖dilateToLp hs g‖ ^ 2 = s * ‖g‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          l2_inner_eq_mul_integral, l2_inner_eq_mul_integral,
          integral_congr_ae (by filter_upwards [dilateToLp_ae_eq hs g] with y hy; rw [hy]),
          integral_comp_div_airyMeasure (fun x ↦ (g : ℝ → ℝ) x * (g : ℝ → ℝ) x) hs]
      have hsq2 : (Real.sqrt s * ‖g‖) ^ 2 = s * ‖g‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le]
      nlinarith [norm_nonneg (dilateToLp hs g), mul_nonneg (Real.sqrt_nonneg s) (norm_nonneg g)])

private lemma airyL2Dilate_ae_eq {s : ℝ} (hs : 0 < s) (g : AiryL2) :
    (airyL2Dilate hs g : ℝ → ℝ) =ᵐ[airyMeasure] fun y ↦ (g : ℝ → ℝ) (y / s) :=
  dilateToLp_ae_eq hs g

private lemma inner_airyL2Dilate {s : ℝ} (hs : 0 < s) (f g : AiryL2) :
    ⟪airyL2Dilate hs f, airyL2Dilate hs g⟫_ℝ = s * ⟪f, g⟫_ℝ := by
  rw [l2_inner_eq_mul_integral, l2_inner_eq_mul_integral, integral_congr_ae (by
    filter_upwards [airyL2Dilate_ae_eq hs f, airyL2Dilate_ae_eq hs g] with y hf hg; rw [hf, hg]),
    integral_comp_div_airyMeasure (fun x ↦ (f : ℝ → ℝ) x * (g : ℝ → ℝ) x) hs]

private lemma airyL2Dilate_comp {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (g : AiryL2) :
    airyL2Dilate hs₁ (airyL2Dilate hs₂ g) = airyL2Dilate (mul_pos hs₁ hs₂) g := by
  apply Lp.ext; filter_upwards [airyL2Dilate_ae_eq hs₁ (airyL2Dilate hs₂ g),
    ae_comp_div_airyMeasure hs₁ (airyL2Dilate_ae_eq hs₂ g),
    airyL2Dilate_ae_eq (mul_pos hs₁ hs₂) g] with y h1 h2 h3; rw [h1, h2, h3, div_div]

private lemma airyL2Dilate_inv_mul_self {s : ℝ} (hs : 0 < s) (g : AiryL2) :
    airyL2Dilate (inv_pos.mpr hs) (airyL2Dilate hs g) = g := by
  rw [airyL2Dilate_comp]; apply Lp.ext
  filter_upwards [airyL2Dilate_ae_eq (mul_pos (inv_pos.mpr hs) hs) g] with z hz
  rw [hz, inv_mul_cancel₀ hs.ne', div_one]

private lemma airyFormSpace_ext_deriv {u v : AiryFormSpace} (hd : airyDeriv u = airyDeriv v) :
    u = v := by
  have hw : airyWeight u = airyWeight v := Lp.ext (by
    filter_upwards [airyWeight_ae_eq u, airyWeight_ae_eq v] with x hu hv
    rw [hu, hv, airyEval_def, airyEval_def, hd])
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (by simpa [airyDeriv_def] using hd) (by simpa [airyWeight_def] using hw)))

private lemma intervalIntegral_dilate_airyDeriv {s : ℝ} (hs : 0 < s) (f : AiryFormSpace)
    {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in (0 : ℝ)..y, ((s⁻¹ • airyL2Dilate hs (airyDeriv f) : AiryL2) : ℝ → ℝ) t =
      airyEval f (y / s) := by
  have hae : ((s⁻¹ • airyL2Dilate hs (airyDeriv f) : AiryL2) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioc 0 y)] fun t ↦ s⁻¹ * (airyDeriv f : ℝ → ℝ) (t / s) :=
    ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc 0 y) ↦ ht.1) (by
      filter_upwards [Lp.coeFn_smul s⁻¹ (airyL2Dilate hs (airyDeriv f)),
        airyL2Dilate_ae_eq hs (airyDeriv f)] with t h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2])
  rw [intervalIntegral.integral_of_le hy, integral_congr_ae hae,
    ← intervalIntegral.integral_of_le hy, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (airyDeriv f : ℝ → ℝ) hs.ne', zero_div, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, airyEval_def]

private lemma abs_sqrt_one_add_mul_dilate_le {s : ℝ} (hs : 0 < s) (f : AiryFormSpace) :
    ∀ᵐ y ∂airyMeasure, ‖Real.sqrt (1 + y) * airyEval f (y / s)‖ ≤
      ‖Real.sqrt (max 1 s) * (airyL2Dilate hs (airyWeight f) : ℝ → ℝ) y‖ := by
  filter_upwards [ae_pos_airyMeasure, airyL2Dilate_ae_eq hs (airyWeight f),
    ae_comp_div_airyMeasure hs (airyWeight_ae_eq f)] with y (hy : 0 < y) hdil hwt
  have h1y : 1 + y ≤ max 1 s * (1 + y / s) := by
    rw [show 1 + y = 1 + s * (y / s) by field_simp [hs.ne']]
    nlinarith [le_max_left 1 s, le_max_right 1 s, div_nonneg hy.le hs.le]
  have hrt : Real.sqrt (1 + y) ≤ Real.sqrt (max 1 s) * Real.sqrt (1 + y / s) := by
    rw [← Real.sqrt_mul (le_max_of_le_left zero_le_one)]; exact Real.sqrt_le_sqrt h1y
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hdil, hwt]
  exact (mul_le_mul_of_nonneg_right hrt (abs_nonneg _)).trans_eq (by ring)

private lemma memLp_dilate_airyWeight {s : ℝ} (hs : 0 < s) (f : AiryFormSpace) :
    MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) *
      ∫ t in (0 : ℝ)..x, ((s⁻¹ • airyL2Dilate hs (airyDeriv f) : AiryL2) : ℝ → ℝ) t)
      2 airyMeasure := by
  have hcont : ContinuousOn (fun y : ℝ ↦
      ∫ t in (0 : ℝ)..y, ((s⁻¹ • airyL2Dilate hs (airyDeriv f) : AiryL2) : ℝ → ℝ) t)
      (Ici (0 : ℝ)) :=
    ((continuousOn_airyEval f).comp (Continuous.continuousOn (by fun_prop))
      fun y (hy : y ∈ Ici (0 : ℝ)) ↦ div_nonneg hy hs.le).congr
      fun y hy ↦ intervalIntegral_dilate_airyDeriv hs f hy
  refine ((Lp.memLp (airyL2Dilate hs (airyWeight f))).const_mul (Real.sqrt (max 1 s))).mono
    (aestronglyMeasurable_airyMeasure_of_continuousOn
      ((Continuous.continuousOn (by fun_prop)).mul (hcont.mono Ioi_subset_Ici_self))) ?_
  filter_upwards [ae_pos_airyMeasure, abs_sqrt_one_add_mul_dilate_le hs f] with y (hy : 0 < y) hle
  rwa [intervalIntegral_dilate_airyDeriv hs f hy.le]

private def airySpatialDilateCLM {s : ℝ} (hs : 0 < s) : AiryFormSpace →L[ℝ] AiryFormSpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkAiryFormSpace (s⁻¹ • airyL2Dilate hs (airyDeriv f))
        (memLp_dilate_airyWeight hs f)
      map_add' := fun f g ↦ airyFormSpace_ext_deriv (by
        simp only [airyDeriv_mkAiryFormSpace, airyDeriv_add, map_add, smul_add])
      map_smul' := fun c f ↦ airyFormSpace_ext_deriv (by
        simp only [airyDeriv_mkAiryFormSpace, airyDeriv_smul, map_smul, RingHom.id_apply,
          smul_comm s⁻¹ c]) }
    (Real.sqrt (s⁻¹ + max 1 s * s))
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      let u := mkAiryFormSpace (s⁻¹ • airyL2Dilate hs (airyDeriv f))
        (memLp_dilate_airyWeight hs f)
      have hd_norm : ‖airyDeriv u‖ ^ 2 = s⁻¹ * ‖airyDeriv f‖ ^ 2 := by
        dsimp only [u]; rw [airyDeriv_mkAiryFormSpace, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hs), mul_pow, ← real_inner_self_eq_norm_sq,
          inner_airyL2Dilate hs, real_inner_self_eq_norm_sq]; field_simp [hs.ne']
      have hw_le1 : ‖airyWeight u‖ ≤
          Real.sqrt (max 1 s) * ‖airyL2Dilate hs (airyWeight f)‖ := by
        refine norm_le_mul_of_ae_abs_le (Real.sqrt_nonneg _) ?_
        filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u,
          abs_sqrt_one_add_mul_dilate_le hs f] with y (hy : 0 < y) hwu hle
        rw [hwu, show airyEval u y = airyEval f (y / s) by
          dsimp only [u]; rw [airyEval_def, airyDeriv_mkAiryFormSpace,
            intervalIntegral_dilate_airyDeriv hs f hy.le]]
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hle
      have hw_norm : ‖airyWeight u‖ ^ 2 ≤ (max 1 s * s) * ‖airyWeight f‖ ^ 2 := by
        have h2 : ‖airyL2Dilate hs (airyWeight f)‖ ^ 2 = s * ‖airyWeight f‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_airyL2Dilate hs, real_inner_self_eq_norm_sq]
        have h1sq := pow_le_pow_left₀ (norm_nonneg _) hw_le1 2
        rw [mul_pow, Real.sq_sqrt (le_max_of_le_left zero_le_one), h2] at h1sq; linarith
      have hd_le : ‖airyDeriv u‖ ^ 2 ≤ s⁻¹ * ‖f‖ ^ 2 := hd_norm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_airyDeriv_le f) 2)
          (inv_pos.mpr hs).le)
      have hw_le : ‖airyWeight u‖ ^ 2 ≤ (max 1 s * s) * ‖f‖ ^ 2 := hw_norm.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_airyWeight_le f) 2)
          (by positivity))
      have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (s⁻¹ + max 1 s * s) * ‖f‖) ^ 2 := by
        rw [airyFormSpace_norm_sq_eq u, mul_pow, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [norm_nonneg u,
        mul_nonneg (Real.sqrt_nonneg (s⁻¹ + max 1 s * s)) (norm_nonneg f)])

/-- Spatial dilation operator `S_s : AiryFormSpace ≃L[ℝ] AiryFormSpace` (`s > 0`), given by
`(S_s f)(y) = f(y / s)`. -/
def airySpatialDilate {s : ℝ} (hs : 0 < s) : AiryFormSpace ≃L[ℝ] AiryFormSpace :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (airySpatialDilateCLM hs) (airySpatialDilateCLM (inv_pos.mpr hs))
    (ContinuousLinearMap.ext fun f ↦ airyFormSpace_ext_deriv (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        airySpatialDilateCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        airyDeriv_mkAiryFormSpace, map_smul, inv_inv, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      simpa only [inv_inv] using airyL2Dilate_inv_mul_self (inv_pos.mpr hs) (airyDeriv f)))
    (ContinuousLinearMap.ext fun f ↦ airyFormSpace_ext_deriv (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        airySpatialDilateCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        airyDeriv_mkAiryFormSpace, map_smul, inv_inv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      exact airyL2Dilate_inv_mul_self hs (airyDeriv f)))

private lemma airyDeriv_airySpatialDilate {s : ℝ} (hs : 0 < s) (f : AiryFormSpace) :
    airyDeriv (airySpatialDilate hs f) = s⁻¹ • airyL2Dilate hs (airyDeriv f) := by
  change airyDeriv (airySpatialDilateCLM hs f) = _; dsimp only [airySpatialDilateCLM]; simp

/-- Pointwise evaluation of `airySpatialDilate hs f` for `y ≥ 0`: `(S_s f)(y) = f(y / s)`. -/
@[simp] theorem airyEval_airySpatialDilate {s : ℝ} (hs : 0 < s) (f : AiryFormSpace) {y : ℝ}
    (hy : 0 ≤ y) : airyEval (airySpatialDilate hs f) y = airyEval f (y / s) := by
  rw [airyEval_def, airyDeriv_airySpatialDilate hs]
  exact intervalIntegral_dilate_airyDeriv hs f hy

/-- Derivative scaling `(S_s f)'(y) = s⁻¹ f'(y / s)` almost everywhere under `airyMeasure`. -/
theorem airyDeriv_airySpatialDilate_ae {s : ℝ} (hs : 0 < s) (f : AiryFormSpace) :
    (airyDeriv (airySpatialDilate hs f) : ℝ → ℝ) =ᵐ[airyMeasure]
      fun y ↦ s⁻¹ * (airyDeriv f : ℝ → ℝ) (y / s) := by
  rw [airyDeriv_airySpatialDilate hs]
  filter_upwards [Lp.coeFn_smul s⁻¹ (airyL2Dilate hs (airyDeriv f)),
    airyL2Dilate_ae_eq hs (airyDeriv f)] with y h1 h2
  simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]

/-- Inverse of `airySpatialDilate hs` is `airySpatialDilate (inv_pos.mpr hs)`. -/
theorem airySpatialDilate_symm {s : ℝ} (hs : 0 < s) :
    (airySpatialDilate hs).symm = airySpatialDilate (inv_pos.mpr hs) :=
  ContinuousLinearEquiv.ext rfl

/-- `airySpatialDilate` at `s = 1` is the identity equivalence. -/
@[simp] theorem airySpatialDilate_one :
    airySpatialDilate one_pos = ContinuousLinearEquiv.refl ℝ AiryFormSpace :=
  ContinuousLinearEquiv.ext (funext fun f ↦ airyFormSpace_ext_deriv (by
    rw [airyDeriv_airySpatialDilate one_pos, inv_one, one_smul]
    apply Lp.ext; filter_upwards [airyL2Dilate_ae_eq one_pos (airyDeriv f)] with y hy
    simpa using hy))

/-- Composition law for `airySpatialDilate`. -/
theorem airySpatialDilate_comp_airySpatialDilate {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (f : AiryFormSpace) :
    airySpatialDilate hs₁ (airySpatialDilate hs₂ f) = airySpatialDilate (mul_pos hs₁ hs₂) f := by
  apply airyFormSpace_ext_deriv
  rw [airyDeriv_airySpatialDilate hs₁, airyDeriv_airySpatialDilate hs₂,
    airyDeriv_airySpatialDilate (mul_pos hs₁ hs₂), map_smul, smul_smul,
    airyL2Dilate_comp hs₁ hs₂ (airyDeriv f), mul_inv_rev, mul_comm s₂⁻¹ s₁⁻¹]

/-- Inner product scaling of `airyDeriv` under `airySpatialDilate`. -/
theorem inner_airyDeriv_airySpatialDilate {s : ℝ} (hs : 0 < s) (f g : AiryFormSpace) :
    ⟪airyDeriv (airySpatialDilate hs f), airyDeriv (airySpatialDilate hs g)⟫_ℝ =
      s⁻¹ * ⟪airyDeriv f, airyDeriv g⟫_ℝ := by
  rw [airyDeriv_airySpatialDilate hs f, airyDeriv_airySpatialDilate hs g,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_airyL2Dilate hs]
  field_simp [hs.ne']

/-- Squared `L²`-norm scaling of `airyDeriv` under `airySpatialDilate`. -/
theorem norm_airyDeriv_airySpatialDilate_sq {s : ℝ} (hs : 0 < s) (f : AiryFormSpace) :
    ‖airyDeriv (airySpatialDilate hs f)‖ ^ 2 = s⁻¹ * ‖airyDeriv f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_airyDeriv_airySpatialDilate hs,
    real_inner_self_eq_norm_sq]

private lemma inner_airyFormInclusion_dilate_left {s : ℝ} (hs : 0 < s) (w : AiryFormSpace)
    (f : AiryL2) :
    ⟪airyFormInclusion (airySpatialDilate hs w), f⟫_ℝ =
      s * ⟪airyFormInclusion w, airyL2Dilate (inv_pos.mpr hs) f⟫_ℝ := by
  have hL : ⟪airyFormInclusion (airySpatialDilate hs w), f⟫_ℝ =
      ∫ y, airyEval w (y / s) * (f : ℝ → ℝ) (s * (y / s)) ∂airyMeasure := by
    rw [l2_inner_eq_mul_integral]; refine integral_congr_ae ?_
    filter_upwards [ae_pos_airyMeasure, airyFormInclusion_ae_eq (airySpatialDilate hs w)]
      with y (hy : 0 < y) hw'
    rw [hw', airyEval_airySpatialDilate hs w hy.le, mul_div_cancel₀ y hs.ne']
  have hR : ⟪airyFormInclusion w, airyL2Dilate (inv_pos.mpr hs) f⟫_ℝ =
      ∫ x, airyEval w x * (f : ℝ → ℝ) (s * x) ∂airyMeasure := by
    rw [l2_inner_eq_mul_integral]; refine integral_congr_ae ?_
    filter_upwards [airyL2Dilate_ae_eq (inv_pos.mpr hs) f, airyFormInclusion_ae_eq w]
      with x hf hw'; rw [hf, div_inv_eq_mul, mul_comm x s, hw']
  rw [hL, hR, integral_comp_div_airyMeasure (fun x ↦ airyEval w x * (f : ℝ → ℝ) (s * x)) hs]

/-- `L²`-inner product scaling under `airySpatialDilate`. -/
theorem inner_airyFormInclusion_airySpatialDilate {s : ℝ} (hs : 0 < s) (f g : AiryFormSpace) :
    ⟪airyFormInclusion (airySpatialDilate hs f), airyFormInclusion (airySpatialDilate hs g)⟫_ℝ =
      s * ⟪airyFormInclusion f, airyFormInclusion g⟫_ℝ := by
  have heq : airyL2Dilate (inv_pos.mpr hs) (airyFormInclusion (airySpatialDilate hs g)) =
      airyFormInclusion g := Lp.ext (by
    filter_upwards [ae_pos_airyMeasure,
      airyL2Dilate_ae_eq (inv_pos.mpr hs) (airyFormInclusion (airySpatialDilate hs g)),
      ae_comp_mul_left_airyMeasure hs (airyFormInclusion_ae_eq (airySpatialDilate hs g)),
      airyFormInclusion_ae_eq g] with x (hx : 0 < x) h1 h2 h3
    rw [h1, div_inv_eq_mul, mul_comm x s, h2,
      airyEval_airySpatialDilate hs g (mul_nonneg hs.le hx.le),
      mul_div_cancel_left₀ _ hs.ne', h3])
  rw [inner_airyFormInclusion_dilate_left hs f, heq]

/-- `L²`-norm squared scaling under `airySpatialDilate`: `‖J(S_s f)‖² = s ‖J f‖²`. -/
theorem norm_airyFormInclusion_airySpatialDilate_sq {s : ℝ} (hs : 0 < s) (f : AiryFormSpace) :
    ‖airyFormInclusion (airySpatialDilate hs f)‖ ^ 2 = s * ‖airyFormInclusion f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_airyFormInclusion_airySpatialDilate hs,
    real_inner_self_eq_norm_sq]

/-- `airySpatialDilate hs` preserves `airyCompactSubspace`. -/
theorem airySpatialDilate_mem_airyCompactSubspace {s : ℝ} (hs : 0 < s) {f : AiryFormSpace}
    (hf : f ∈ airyCompactSubspace) : airySpatialDilate hs f ∈ airyCompactSubspace := by
  rw [mem_airyCompactSubspace_iff, hasAiryCompactSupport_iff] at hf ⊢
  obtain ⟨L, hL, hzero⟩ := hf
  refine ⟨s * L, mul_nonneg hs.le hL, fun y hy ↦ ?_⟩
  rw [airyEval_airySpatialDilate hs f ((mul_nonneg hs.le hL).trans hy)]
  exact hzero (y / s) ((le_div_iff₀ hs).mpr (by linarith))

/-- Membership in `airyCompactSubspace` is preserved in both directions by `airySpatialDilate`. -/
theorem airySpatialDilate_mem_airyCompactSubspace_iff {s : ℝ} (hs : 0 < s) {f : AiryFormSpace} :
    airySpatialDilate hs f ∈ airyCompactSubspace ↔ f ∈ airyCompactSubspace :=
  ⟨fun h ↦ by simpa only [← airySpatialDilate_symm hs, ContinuousLinearEquiv.symm_apply_apply]
    using airySpatialDilate_mem_airyCompactSubspace (inv_pos.mpr hs) h,
    airySpatialDilate_mem_airyCompactSubspace hs⟩

/-- Scaling identity for `generalizedAiryForm` under `airySpatialDilate`. -/
theorem generalizedAiryForm_airySpatialDilate (a b : ℝ) {s : ℝ} (hs : 0 < s)
    (u v : AiryFormSpace) :
    generalizedAiryForm a b (airySpatialDilate hs u) (airySpatialDilate hs v) =
      generalizedAiryForm (a * s⁻¹) (b * s ^ 2) u v := by
  rw [generalizedAiryForm_apply, generalizedAiryForm_apply, inner_airyDeriv_airySpatialDilate hs,
    show (∫ y, y * airyEval (airySpatialDilate hs u) y *
        airyEval (airySpatialDilate hs v) y ∂airyMeasure) =
      ∫ y, (s * ((y / s) * airyEval u (y / s) * airyEval v (y / s))) ∂airyMeasure from
      integral_congr_ae (by
        filter_upwards [ae_pos_airyMeasure] with y (hy : 0 < y)
        rw [airyEval_airySpatialDilate hs u hy.le, airyEval_airySpatialDilate hs v hy.le]
        field_simp [hs.ne']),
    integral_const_mul,
    integral_comp_div_airyMeasure (fun x ↦ x * airyEval u x * airyEval v x) hs]
  ring

/-! ### Positivity criteria for `generalizedAiryForm` -/

/-- Positivity criterion for `generalizedAiryForm`:
`A_{a,b}(u, u) ≥ 0` for all `u ∈ AiryFormSpace` iff `0 ≤ a ∧ 0 ≤ b`. -/
theorem generalizedAiryForm_nonneg_iff (a b : ℝ) :
    (∀ u : AiryFormSpace, 0 ≤ generalizedAiryForm a b u u) ↔ 0 ≤ a ∧ 0 ≤ b := by
  constructor
  · intro hnn
    obtain ⟨u₀, _, hu₀⟩ := nonempty_airyCompactSubspace_ne_zero
    let I₁ : ℝ := ‖airyDeriv u₀‖ ^ 2
    let I₂ : ℝ := ∫ x, x * airyEval u₀ x * airyEval u₀ x ∂airyMeasure
    have hI₁ : 0 < I₁ := sq_pos_of_pos (norm_airyDeriv_pos_iff.mpr hu₀)
    have hI₂ : 0 < I₂ := integral_mul_airyEval_sq_pos_iff.mpr hu₀
    have hscale {ε : ℝ} (hε : 0 < ε) : 0 ≤ a * ε⁻¹ * I₁ + b * ε ^ 2 * I₂ := by
      have h := hnn (airySpatialDilate hε u₀)
      rwa [generalizedAiryForm_airySpatialDilate a b hε u₀ u₀, generalizedAiryForm_apply,
        real_inner_self_eq_norm_sq] at h
    have ha : 0 ≤ a := by
      by_contra ha_lt; push Not at ha_lt
      let ε : ℝ := min 1 ((-a * I₁) / (2 * (|b| + 1) * I₂))
      have hε : 0 < ε :=
        lt_min zero_lt_one (div_pos (mul_pos (neg_pos.mpr ha_lt) hI₁) (by positivity))
      have hmul : ε * (2 * (|b| + 1) * I₂) ≤ -(a * I₁) := by
        rw [← neg_mul]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hsq : ε ^ 2 ≤ ε := by nlinarith [min_le_left 1 ((-a * I₁) / (2 * (|b| + 1) * I₂))]
      have hb_bd : b * (ε ^ 2 * I₂) ≤ |b| * (ε * I₂) :=
        (mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hI₂.le) (abs_nonneg b))
      have ha_bd : a * ε⁻¹ * I₁ ≤ a * I₁ := by
        nlinarith [mul_le_mul_of_nonneg_right ((one_le_inv₀ hε).mpr (min_le_left _ _))
          (mul_pos (neg_pos.mpr ha_lt) hI₁).le]
      nlinarith [hscale hε, mul_nonneg hε.le hI₂.le, mul_neg_of_neg_of_pos ha_lt hI₁]
    have hb : 0 ≤ b := by
      by_contra hb_lt; push Not at hb_lt
      let ε : ℝ := max 1 ((|a| * I₁ + 1) / (-b * I₂))
      have hε : 0 < ε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1ε : (1 : ℝ) ≤ ε := le_max_left _ _
      have ha_bd : a * ε⁻¹ * I₁ ≤ |a| * I₁ := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)).trans
          (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
            (inv_le_one_of_one_le₀ h1ε) hI₁.le).trans_eq (one_mul _)) (abs_nonneg a))
      have hmul := (div_le_iff₀ (mul_pos (neg_pos.mpr hb_lt) hI₂)).mp
        (le_max_right 1 ((|a| * I₁ + 1) / (-b * I₂)))
      have hsq : ε ≤ ε ^ 2 := by nlinarith [le_max_left 1 ((|a| * I₁ + 1) / (-b * I₂))]
      nlinarith [hscale hε, mul_pos (neg_pos.mpr hb_lt) hI₂]
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩ u; rw [generalizedAiryForm_apply, real_inner_self_eq_norm_sq]
    exact add_nonneg (mul_nonneg ha (sq_nonneg _))
      (mul_nonneg hb (integral_mul_airyEval_sq_nonneg u))

/-- Strict positivity criterion for `generalizedAiryForm`:
`A_{a,b}(u, u) > 0` for all `u ≠ 0` iff `0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0)`. -/
theorem generalizedAiryForm_pos_iff (a b : ℝ) :
    (∀ u : AiryFormSpace, u ≠ 0 → 0 < generalizedAiryForm a b u u) ↔
      0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) := by
  constructor
  · intro hpos
    obtain ⟨ha, hb⟩ := (generalizedAiryForm_nonneg_iff a b).mp fun u ↦ by
      by_cases hu : u = 0; · subst hu; simp [map_zero]
      · exact (hpos u hu).le
    obtain ⟨u₀, _, hu₀⟩ := nonempty_airyCompactSubspace_ne_zero
    have h0 := hpos u₀ hu₀
    refine ⟨ha, hb, ?_⟩; by_contra hzero; push Not at hzero
    rw [hzero.1, hzero.2, generalizedAiryForm_zero] at h0; simp at h0
  · rintro ⟨ha, hb, hab⟩ u hu
    rw [generalizedAiryForm_apply, real_inner_self_eq_norm_sq]
    have hI₁ : 0 < ‖airyDeriv u‖ ^ 2 := sq_pos_of_pos (norm_airyDeriv_pos_iff.mpr hu)
    have hI₂ : 0 < ∫ x, x * airyEval u x * airyEval u x ∂airyMeasure :=
      integral_mul_airyEval_sq_pos_iff.mpr hu
    rcases hab with ha0 | hb0
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hI₁)
        (mul_nonneg hb hI₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hI₁.le)
        (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hI₂)

/-! ### Admissibility under spatial scaling, `rescaledBetaAiryForm`, and exact scaling -/

/-- Spatial rescaling preserves noise admissibility: for `s > 0`, `x ↦ s^{-1/2} B(s x)` is
admissible with constant `s^{-1/2} ⌈s⌉₊ (1 + s)^{1/4} C`. -/
theorem IsAdmissibleNoise.spatialScale {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    {s : ℝ} (hs : 0 < s) :
    IsAdmissibleNoise (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x))
      ((Real.sqrt s)⁻¹ * (⌈s⌉₊ : ℝ) * (1 + s) ^ ((1 : ℝ) / 4) * C) := by
  refine ⟨continuousOn_const.mul (hB.continuousOn.comp
      (continuous_const.mul continuous_id).continuousOn fun _ (hx : 0 ≤ _) ↦ mul_nonneg hs.le hx),
    by have hC := hB.nonneg; positivity, fun x hx y hy ↦ ?_⟩
  let N : ℕ := ⌈s⌉₊
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (Nat.one_le_ceil_iff.mpr hs))
  let h : ℝ := (s * y - s * x) / (N : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg (by nlinarith [hy.1]) hN_pos.le
  have hh_le_one : h ≤ 1 := (div_le_one hN_pos).mpr (by nlinarith [Nat.le_ceil s, hy.2])
  let t : ℕ → ℝ := fun k ↦ s * x + (k : ℝ) * h
  have htele : B (s * y) - B (s * x) = ∑ k ∈ Finset.range N, (B (t (k + 1)) - B (t k)) := by
    have htN : t N = s * y := by dsimp only [t, h]; field_simp [hN_pos.ne']; ring
    rw [← htN, ← show t 0 = s * x by simp [t]]
    exact (Finset.sum_range_sub (fun k ↦ B (t k)) N).symm
  have hstep (k : ℕ) (hk : k ∈ Finset.range N) :
      |B (t (k + 1)) - B (t k)| ≤ C * (1 + s) ^ ((1 : ℝ) / 4) * (1 + x) ^ ((1 : ℝ) / 4) := by
    have htk_nn : 0 ≤ t k :=
      add_nonneg (mul_nonneg hs.le hx) (mul_nonneg (Nat.cast_nonneg k) hh_nn)
    have hmem : t (k + 1) ∈ Icc (t k) (t k + 1) := by
      rw [show t (k + 1) = t k + h by dsimp only [t]; push_cast; ring]
      exact ⟨by linarith, by linarith⟩
    have htk_le : t k ≤ s * x + s := by
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      have hNh : (N : ℝ) * h = s * (y - x) := by dsimp only [h]; field_simp [hN_pos.ne']
      calc t k ≤ s * x + (N : ℝ) * h := add_le_add le_rfl (mul_le_mul_of_nonneg_right hk_le hh_nn)
        _ ≤ s * x + s := by rw [hNh]; nlinarith [hy.2]
    have hpow : (1 + t k) ^ ((1 : ℝ) / 4) ≤ (1 + s) ^ ((1 : ℝ) / 4) * (1 + x) ^ ((1 : ℝ) / 4) := by
      rw [← Real.mul_rpow (by linarith [hs.le]) (by linarith [hx])]
      exact Real.rpow_le_rpow (by linarith [htk_nn]) (by nlinarith [hs.le, hx, htk_le])
        (by positivity)
    exact (hB.osc_le (t k) htk_nn (t (k + 1)) hmem).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hB.nonneg)
  have hsum_le : |B (s * y) - B (s * x)| ≤
      (N : ℝ) * (C * (1 + s) ^ ((1 : ℝ) / 4) * (1 + x) ^ ((1 : ℝ) / 4)) := by
    rw [htele]; exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs))]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.sqrt_nonneg s))).trans_eq
    (by ring)

/-- The spatially rescaled general-`β` stochastic Airy symmetric bilinear form `H_β^s(B)` on
`AiryFormSpace`, formally `-s d²/dx² + s⁻² x + 2 (s β)^{-1/2} B'(x)`. -/
def rescaledBetaAiryForm (s β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    AiryFormSpace →L[ℝ] AiryFormSpace →L[ℝ] ℝ :=
  betaAiryForm (s * β) B hB + generalizedAiryForm (s - 1) (s⁻¹ ^ 2 - 1)

/-- Decomposition of `rescaledBetaAiryForm` into `betaAiryForm (s * β)` plus
`generalizedAiryForm (s - 1) (s⁻¹ ^ 2 - 1)`. -/
theorem rescaledBetaAiryForm_def (s β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    rescaledBetaAiryForm s β B hB =
      betaAiryForm (s * β) B hB + generalizedAiryForm (s - 1) (s⁻¹ ^ 2 - 1) := by rfl

/-- Integral expansion of `rescaledBetaAiryForm s β B hB u v`. -/
theorem rescaledBetaAiryForm_apply_eq_integral (s β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u v : AiryFormSpace) :
    rescaledBetaAiryForm s β B hB u v =
      ∫ x, (s * airyDeriv u x * airyDeriv v x +
        (s⁻¹ ^ 2 * x + 2 * (Real.sqrt (s * β))⁻¹ * airyNoiseDeriv B x) *
          airyEval u x * airyEval v x -
        2 * (Real.sqrt (s * β))⁻¹ * airyNoiseOsc B x *
          (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) ∂airyMeasure := by
  have h1 := integrable_betaAiryForm_integrand (s * β) B hB u v
  have h2 := (integrable_airyL2_mul (airyDeriv u) (airyDeriv v)).const_mul (s - 1)
  have h3 := (integrable_mul_airyEval_mul u v).const_mul (s⁻¹ ^ 2 - 1)
  have h23 : Integrable (fun x ↦ (s - 1) * (airyDeriv u x * airyDeriv v x) +
      (s⁻¹ ^ 2 - 1) * (x * airyEval u x * airyEval v x)) airyMeasure := h2.add h3
  simp only [rescaledBetaAiryForm_def, add_apply, betaAiryForm_apply_eq_integral,
    generalizedAiryForm_apply, l2_inner_eq_mul_integral]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h2 h3, ← integral_add h1 h23]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Integrability of the `rescaledBetaAiryForm` integrand on `airyMeasure`. -/
theorem integrable_rescaledBetaAiryForm_integrand (s β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u v : AiryFormSpace) :
    Integrable (fun x ↦ s * airyDeriv u x * airyDeriv v x +
      (s⁻¹ ^ 2 * x + 2 * (Real.sqrt (s * β))⁻¹ * airyNoiseDeriv B x) *
        airyEval u x * airyEval v x -
      2 * (Real.sqrt (s * β))⁻¹ * airyNoiseOsc B x *
        (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) airyMeasure :=
  (((integrable_betaAiryForm_integrand (s * β) B hB u v).add
    ((integrable_airyL2_mul (airyDeriv u) (airyDeriv v)).const_mul (s - 1))).add
    ((integrable_mul_airyEval_mul u v).const_mul (s⁻¹ ^ 2 - 1))).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Symmetry of `rescaledBetaAiryForm`. -/
theorem rescaledBetaAiryForm_symm (s β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    rescaledBetaAiryForm s β B hB u v = rescaledBetaAiryForm s β B hB v u := by
  simp only [rescaledBetaAiryForm_def, add_apply]
  rw [betaAiryForm_symm, generalizedAiryForm_symm]

/-- `rescaledBetaAiryForm` depends only on `B` on `[0, ∞)` and is independent of `C`. -/
theorem rescaledBetaAiryForm_congr_Ici (s β : ℝ) {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (heq : EqOn B₁ B₂ (Ici 0)) (u v : AiryFormSpace) :
    rescaledBetaAiryForm s β B₁ h₁ u v = rescaledBetaAiryForm s β B₂ h₂ u v := by
  simp only [rescaledBetaAiryForm_def, add_apply]; rw [betaAiryForm_congr_Ici (s * β) h₁ h₂ heq]

/-- `rescaledBetaAiryForm` is independent of the admissibility constant `C`. -/
theorem rescaledBetaAiryForm_congr_C (s β : ℝ) (B : ℝ → ℝ) {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B C₁) (h₂ : IsAdmissibleNoise B C₂) (u v : AiryFormSpace) :
    rescaledBetaAiryForm s β B h₁ u v = rescaledBetaAiryForm s β B h₂ u v :=
  rescaledBetaAiryForm_congr_Ici s β h₁ h₂ (fun _ _ ↦ rfl) u v

/-- `rescaledBetaAiryForm` is invariant under adding a constant `c₀` to `B`. -/
theorem rescaledBetaAiryForm_add_const (s β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (c₀ : ℝ) (u v : AiryFormSpace) :
    rescaledBetaAiryForm s β (fun x ↦ B x + c₀) (hB.add_const c₀) u v =
      rescaledBetaAiryForm s β B hB u v := by
  simp only [rescaledBetaAiryForm_def, add_apply]; rw [betaAiryForm_add_const (s * β) B hB c₀]

private lemma integrableOn_airyL2_mul_continuousOn {f : AiryL2} {g : ℝ → ℝ} {L : ℝ}
    (hg : ContinuousOn g (Ici 0)) :
    IntegrableOn (fun x ↦ (f : ℝ → ℝ) x * g x) (Ioc 0 L) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono fun _ (hx : _ ∈ Icc 0 L) ↦ hx.1)
  exact (integrableOn_Ioc_of_airyL2 f le_rfl).mul_bdd
    ((hg.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono (fun _ (hx : _ ∈ Ioc 0 L) ↦ hx.1.le) le_rfl))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM x (Ioc_subset_Icc_self hx))

/-- Compact-support integration-by-parts formula for `rescaledBetaAiryForm s β B hB u v` when
`airyEval u` and `airyEval v` vanish on `[L, ∞)` (`0 ≤ L`). -/
theorem rescaledBetaAiryForm_compactSupport_eq (s β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) {L : ℝ} (hL : 0 ≤ L) (u v : AiryFormSpace)
    (hu : ∀ x ≥ L, airyEval u x = 0) (hv : ∀ x ≥ L, airyEval v x = 0) :
    rescaledBetaAiryForm s β B hB u v = ∫ x in Ioc (0 : ℝ) L,
      (s * airyDeriv u x * airyDeriv v x + s⁻¹ ^ 2 * x * airyEval u x * airyEval v x -
        2 * (Real.sqrt (s * β))⁻¹ * B x *
          (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) := by
  simp only [rescaledBetaAiryForm_def, add_apply]
  rw [betaAiryForm_compactSupport_eq (s * β) B hB hL u v hu hv,
    generalizedAiryForm_compactSupport_eq (s - 1) (s⁻¹ ^ 2 - 1) hL u v hu hv]
  have hsubL : Ioc (0 : ℝ) L ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  have ha := (integrable_airyL2_mul (airyDeriv u) (airyDeriv v)).mono_measure
    (restrict_le_airyMeasure hsubL)
  have hb := (integrable_mul_airyEval_mul u v).mono_measure (restrict_le_airyMeasure hsubL)
  have hc : IntegrableOn (fun x ↦ 2 * (Real.sqrt (s * β))⁻¹ * B x *
      (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) (Ioc 0 L) volume :=
    IntegrableOn.congr_fun
      (((integrableOn_airyL2_mul_continuousOn (f := airyDeriv u) (L := L)
        (hB.continuousOn.mul (continuousOn_airyEval v))).const_mul
          (2 * (Real.sqrt (s * β))⁻¹)).add
        ((integrableOn_airyL2_mul_continuousOn (f := airyDeriv v) (L := L)
          (hB.continuousOn.mul (continuousOn_airyEval u))).const_mul
            (2 * (Real.sqrt (s * β))⁻¹)))
      (fun _ _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; ring) measurableSet_Ioc
  exact (integral_add ((ha.add hb).sub hc) ((ha.const_mul _).add (hb.const_mul _))).symm.trans
    (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply]; ring)

/-- **Explicit Gårding inequality for `rescaledBetaAiryForm`**: for `0 < s` and `0 < β`,
`(min s (s⁻¹ ^ 2) / 2) * ‖u‖ ^ 2 ≤ H_β^s(B)(u, u) + K ‖J u‖²` with
`K = s⁻¹ ^ 2 + 8 * s * C ^ 2 / β + 512 * C ^ 4 / (s ^ 2 * β ^ 2)`. -/
theorem rescaledBetaAiryForm_garding {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    (min s (s⁻¹ ^ 2) / 2) * ‖u‖ ^ 2 ≤
      rescaledBetaAiryForm s β B hB u u +
        (s⁻¹ ^ 2 + 8 * s * C ^ 2 / β + 512 * C ^ 4 / (s ^ 2 * β ^ 2)) *
          ‖airyFormInclusion u‖ ^ 2 := by
  let β₁ : ℝ := s ^ 3 * β / 4; let δ₁ : ℝ := s⁻¹ ^ 3
  have hβ₁ : 0 < β₁ := by positivity
  have hδ₁ : 0 < δ₁ := by positivity
  have hinvβ₁ : (Real.sqrt β₁)⁻¹ = 2 * s⁻¹ * (Real.sqrt (s * β))⁻¹ := by
    have hsq : Real.sqrt β₁ = s * Real.sqrt (s * β) / 2 := by
      rw [show β₁ = (s / 2) ^ 2 * (s * β) by dsimp only [β₁]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    rw [hsq]; field_simp [hs.ne', (Real.sqrt_pos.mpr (mul_pos hs hβ)).ne']
  have hdiff : rescaledBetaAiryForm s β B hB u u - (s / 2) * betaAiryForm β₁ B hB u u =
      (s / 2) * ‖airyDeriv u‖ ^ 2 +
        (s⁻¹ ^ 2 - s / 2) * ∫ x, x * (airyEval u x) ^ 2 ∂airyMeasure := by
    rw [show (∫ x, x * (airyEval u x) ^ 2 ∂airyMeasure) =
        ∫ x, x * airyEval u x * airyEval u x ∂airyMeasure from
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
      ← real_inner_self_eq_norm_sq, ← generalizedAiryForm_apply,
      rescaledBetaAiryForm_apply_eq_integral, betaAiryForm_apply_eq_integral,
      generalizedAiryForm_apply, l2_inner_eq_mul_integral, ← integral_const_mul,
      ← integral_sub (integrable_rescaledBetaAiryForm_integrand s β B hB u u)
        ((integrable_betaAiryForm_integrand β₁ B hB u u).const_mul (s / 2)),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_airyL2_mul (airyDeriv u) (airyDeriv u)).const_mul (s / 2))
        ((integrable_mul_airyEval_mul u u).const_mul (s⁻¹ ^ 2 - s / 2))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply]; rw [hinvβ₁]; field_simp [hs.ne']; ring
  have hwt_split : ‖airyWeight u‖ ^ 2 =
      ‖airyFormInclusion u‖ ^ 2 + ∫ x, x * (airyEval u x) ^ 2 ∂airyMeasure := by
    have hj_int : Integrable (fun x ↦ (airyEval u x) ^ 2) airyMeasure :=
      (Lp.memLp (airyFormInclusion u)).integrable_sq.congr
        (by filter_upwards [airyFormInclusion_ae_eq u] with x hj; rw [hj])
    have hj_eq : ‖airyFormInclusion u‖ ^ 2 = ∫ x, airyEval u x ^ 2 ∂airyMeasure := by
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq_mul_integral]
      exact integral_congr_ae (by filter_upwards [airyFormInclusion_ae_eq u] with x hj; rw [hj, sq])
    rw [← real_inner_self_eq_norm_sq, l2_inner_eq_mul_integral, hj_eq,
      ← integral_add hj_int (integrable_mul_airyEval_sq u)]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u] with x (hx : 0 < x) hwu
    rw [hwu, ← sq, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hgd := mul_le_mul_of_nonneg_left (le_betaAiryForm_of_garding_delta hβ₁ hδ₁ B hB u)
    (half_pos hs).le
  have hcoeff : (s / 2) * (1 - δ₁) + (s⁻¹ ^ 2 - s / 2) = s⁻¹ ^ 2 / 2 := by
    dsimp only [δ₁]; field_simp [hs.ne']; ring
  have hshift : (s / 2) * (δ₁ + 4 * C ^ 2 / (β₁ * δ₁) + 64 * C ^ 4 / (β₁ ^ 2 * δ₁)) +
      s⁻¹ ^ 2 / 2 = s⁻¹ ^ 2 + 8 * s * C ^ 2 / β + 512 * C ^ 4 / (s ^ 2 * β ^ 2) := by
    dsimp only [β₁, δ₁]; field_simp [hs.ne', hβ.ne']; ring
  have hnorm_le : (min s (s⁻¹ ^ 2) / 2) * ‖u‖ ^ 2 ≤
      (s / 2) * ‖airyDeriv u‖ ^ 2 + (s⁻¹ ^ 2 / 2) * ‖airyWeight u‖ ^ 2 := by
    rw [airyFormSpace_norm_sq_eq u, mul_add]; exact add_le_add
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
        (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
        (sq_nonneg _))
  nlinarith

/-- **Exact pathwise spatial rescaling identity**:
`H_β(s^{-1/2} B(s ·))(f, g) = H_β^s(B)(S_s f, S_s g)`. -/
theorem betaAiryForm_spatialScale_eq {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (f g : AiryFormSpace) :
    betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) f g =
      rescaledBetaAiryForm s β B hB (airySpatialDilate hs f) (airySpatialDilate hs g) := by
  have h_compact : ∀ u ∈ airyCompactSubspace, ∀ v ∈ airyCompactSubspace,
      betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) u v =
        rescaledBetaAiryForm s β B hB (airySpatialDilate hs u) (airySpatialDilate hs v) := by
    intro u hu v hv
    rw [mem_airyCompactSubspace_iff, hasAiryCompactSupport_iff] at hu hv
    obtain ⟨L₁, hL₁, hu_zero⟩ := hu; obtain ⟨L₂, hL₂, hv_zero⟩ := hv
    let L : ℝ := max L₁ L₂
    have hL : 0 ≤ L := le_max_of_le_left hL₁
    have hzero (w : AiryFormSpace) {L₀ : ℝ} (hL₀ : L₀ ≤ L) (hw : ∀ x ≥ L₀, airyEval w x = 0) :
        (∀ x ≥ L, airyEval w x = 0) ∧
          (∀ y ≥ s * L, airyEval (airySpatialDilate hs w) y = 0) :=
      ⟨fun x hx ↦ hw x (hL₀.trans hx), fun y hy ↦ by
        rw [airyEval_airySpatialDilate hs w ((mul_nonneg hs.le hL).trans hy)]
        exact hw (y / s) (hL₀.trans ((le_div_iff₀ hs).mpr (by linarith)))⟩
    have hu' := hzero u (le_max_left _ _) hu_zero; have hv' := hzero v (le_max_right _ _) hv_zero
    rw [betaAiryForm_compactSupport_eq β _ (hB.spatialScale hs) hL u v hu'.1 hv'.1,
      rescaledBetaAiryForm_compactSupport_eq s β B hB (mul_nonneg hs.le hL)
        (airySpatialDilate hs u) (airySpatialDilate hs v) hu'.2 hv'.2,
      ← intervalIntegral.integral_of_le hL,
      ← intervalIntegral.integral_of_le (mul_nonneg hs.le hL)]
    let φ : ℝ → ℝ := fun y ↦
      s * airyDeriv (airySpatialDilate hs u) y * airyDeriv (airySpatialDilate hs v) y +
        s⁻¹ ^ 2 * y * airyEval (airySpatialDilate hs u) y * airyEval (airySpatialDilate hs v) y -
        2 * (Real.sqrt (s * β))⁻¹ * B y *
          (airyDeriv (airySpatialDilate hs u) y * airyEval (airySpatialDilate hs v) y +
            airyEval (airySpatialDilate hs u) y * airyDeriv (airySpatialDilate hs v) y)
    have hcov : ∫ y in (0 : ℝ)..(s * L), φ y = s * ∫ x in (0 : ℝ)..L, φ (s * x) := by
      have h := intervalIntegral.integral_comp_mul_left φ hs.ne' (a := (0 : ℝ)) (b := L)
      simp only [mul_zero, smul_eq_mul] at h; rw [h, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    change _ = ∫ y in (0 : ℝ)..(s * L), φ y
    rw [hcov, intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL,
      ← integral_const_mul]
    have hae_dil (w : AiryFormSpace) :
        (fun x ↦ (airyDeriv (airySpatialDilate hs w) : ℝ → ℝ) (s * x)) =ᵐ[
          volume.restrict (Ioc 0 L)] fun x ↦ s⁻¹ * (airyDeriv w : ℝ → ℝ) x :=
      ae_restrict_of_airyMeasure (fun _ (hx : _ ∈ Ioc 0 L) ↦ hx.1) (by
        filter_upwards [ae_comp_mul_left_airyMeasure hs (airyDeriv_airySpatialDilate_ae hs w)]
          with x hx; simpa only [mul_div_cancel_left₀ _ hs.ne'] using hx)
    have hsβ_inv : (Real.sqrt β)⁻¹ * (Real.sqrt s)⁻¹ = (Real.sqrt (s * β))⁻¹ := by
      rw [Real.sqrt_mul hs.le β, mul_inv, mul_comm (Real.sqrt s)⁻¹]
    refine integral_congr_ae ?_
    filter_upwards [hae_dil u, hae_dil v, ae_restrict_mem measurableSet_Ioc]
      with x hdu hdv (hx : x ∈ Ioc 0 L)
    dsimp only [φ]
    rw [hdu, hdv, airyEval_airySpatialDilate hs u (mul_nonneg hs.le hx.1.le),
      airyEval_airySpatialDilate hs v (mul_nonneg hs.le hx.1.le), mul_div_cancel_left₀ _ hs.ne',
      show 2 * (Real.sqrt β)⁻¹ * ((Real.sqrt s)⁻¹ * B (s * x)) =
        2 * ((Real.sqrt β)⁻¹ * (Real.sqrt s)⁻¹) * B (s * x) by ring, hsβ_inv]
    field_simp [hs.ne']
  have h_right : ∀ u ∈ airyCompactSubspace, ∀ v : AiryFormSpace,
      betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) u v =
        rescaledBetaAiryForm s β B hB (airySpatialDilate hs u) (airySpatialDilate hs v) :=
    fun u hu v ↦ congrFun (Continuous.ext_on dense_airyCompactSubspace
      (betaAiryForm β _ (hB.spatialScale hs) u).continuous
      ((rescaledBetaAiryForm s β B hB (airySpatialDilate hs u)).continuous.comp
        (airySpatialDilate hs).continuous) (fun w hw ↦ h_compact u hu w hw)) v
  exact congrFun (Continuous.ext_on dense_airyCompactSubspace
    ((betaAiryForm β _ (hB.spatialScale hs)).continuous.clm_apply continuous_const)
    (((rescaledBetaAiryForm s β B hB).continuous.comp
      (airySpatialDilate hs).continuous).clm_apply continuous_const)
    fun u hu ↦ h_right u hu g) f

/-! ### Rescaled spectrum `Λ_r^{β,s}(B)` and Courant--Fischer characterizations -/

/-- The `r`-th (`0`-indexed) eigenvalue `Λ_r^{β,s}(B)` of `H_β^s(B)`. -/
def rescaledBetaAiryEigenvalue (s β : ℝ) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (r : ℕ) : ℝ :=
  sInf ((fun V : Submodule ℝ AiryFormSpace ↦
    sSup ((fun u : AiryFormSpace ↦
      rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
      ((V : Set AiryFormSpace) \ {0}))) ''
    {V : Submodule ℝ AiryFormSpace | V ≤ airyCompactSubspace ∧ Module.finrank ℝ V = r + 1})

/-- Compact-support min-max Courant--Fischer characterization for `rescaledBetaAiryEigenvalue`. -/
theorem rescaledBetaAiryEigenvalue_eq_csInf_compactSupport_finrank (s β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (r : ℕ) :
    rescaledBetaAiryEigenvalue s β B hB r =
      sInf ((fun V : Submodule ℝ AiryFormSpace ↦
        sSup ((fun u : AiryFormSpace ↦
          rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
          ((V : Set AiryFormSpace) \ {0}))) ''
        {V : Submodule ℝ AiryFormSpace |
          V ≤ airyCompactSubspace ∧ Module.finrank ℝ V = r + 1}) := by rfl

private lemma sSup_mul_image_of_nonneg {c : ℝ} (hc : 0 ≤ c) (s : Set ℝ) :
    sSup ((fun y ↦ c * y) '' s) = c * sSup s := by
  simp only [← smul_eq_mul (a := c), Set.image_smul]; exact Real.sSup_smul_of_nonneg hc s

private lemma sInf_mul_image_of_nonneg {c : ℝ} (hc : 0 ≤ c) (s : Set ℝ) :
    sInf ((fun y ↦ c * y) '' s) = c * sInf s := by
  simp only [← smul_eq_mul (a := c), Set.image_smul]; exact Real.sInf_smul_of_nonneg hc s

private lemma rayleigh_image_dilate {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (T : Set AiryFormSpace) :
    (fun u : AiryFormSpace ↦
      rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
      ((airySpatialDilate hs '' T) \ {0}) =
      (fun y ↦ s⁻¹ * y) '' ((fun f : AiryFormSpace ↦
        betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) f f /
          ‖airyFormInclusion f‖ ^ 2) '' (T \ {0})) := by
  ext y; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]; constructor
  · rintro ⟨_, ⟨⟨f, hf, rfl⟩, hne⟩, rfl⟩
    refine ⟨_, ⟨f, ⟨hf, fun h0 ↦ hne (by rw [h0, map_zero])⟩, rfl⟩, ?_⟩
    rw [← betaAiryForm_spatialScale_eq hs β B hB f f,
      norm_airyFormInclusion_airySpatialDilate_sq hs]; ring
  · rintro ⟨_, ⟨f, ⟨hf, hf0⟩, rfl⟩, rfl⟩
    refine ⟨airySpatialDilate hs f, ⟨⟨f, hf, rfl⟩, fun h0 ↦
      hf0 ((airySpatialDilate hs).injective (h0.trans (map_zero _).symm))⟩, ?_⟩
    rw [← betaAiryForm_spatialScale_eq hs β B hB f f,
      norm_airyFormInclusion_airySpatialDilate_sq hs]; ring

/-- Defining scaling formula `Λ_r^{β,s}(B) = s⁻¹ Λ_r^β(s^{-1/2} B(s ·))`. -/
theorem rescaledBetaAiryEigenvalue_def {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (r : ℕ) :
    rescaledBetaAiryEigenvalue s β B hB r =
      s⁻¹ * betaAiryEigenvalue β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x))
        (hB.spatialScale hs) r := by
  let S : AiryFormSpace ≃ₗ[ℝ] AiryFormSpace := (airySpatialDilate hs).toLinearEquiv
  let S_sub : Set (Submodule ℝ AiryFormSpace) :=
    {V : Submodule ℝ AiryFormSpace | V ≤ airyCompactSubspace ∧ Module.finrank ℝ V = r + 1}
  have hcoe_S (f : AiryFormSpace) : (S : AiryFormSpace →ₗ[ℝ] AiryFormSpace) f =
      airySpatialDilate hs f := rfl
  have hcoe_Sinv (u : AiryFormSpace) : (S.symm : AiryFormSpace →ₗ[ℝ] AiryFormSpace) u =
      airySpatialDilate (inv_pos.mpr hs) u := rfl
  have hset_eq : ((fun V : Submodule ℝ AiryFormSpace ↦ sSup ((fun u : AiryFormSpace ↦
          rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
          ((V : Set AiryFormSpace) \ {0}))) '' S_sub) =
      (fun y ↦ s⁻¹ * y) '' ((fun W : Submodule ℝ AiryFormSpace ↦
        sSup ((fun f : AiryFormSpace ↦
          betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) f f /
            ‖airyFormInclusion f‖ ^ 2) '' ((W : Set AiryFormSpace) \ {0}))) '' S_sub) := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨V, hV, rfl⟩
      let W := V.map (S.symm : AiryFormSpace →ₗ[ℝ] AiryFormSpace)
      have hW : W ∈ S_sub := by
        refine ⟨?_, (S.symm.finrank_map_eq V).trans hV.2⟩
        rintro _ ⟨u, hu, rfl⟩; rw [hcoe_Sinv]
        exact airySpatialDilate_mem_airyCompactSubspace (inv_pos.mpr hs) (hV.1 hu)
      have hV_eq : (V : Set AiryFormSpace) = airySpatialDilate hs '' (W : Set AiryFormSpace) := by
        ext u; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, W]
        exact ⟨fun hu ↦ ⟨S.symm u, ⟨u, hu, rfl⟩, S.apply_symm_apply u⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦
          by rw [← h, ← hcoe_S]; change S (S.symm x) ∈ V; rw [S.apply_symm_apply x]; exact hx⟩
      refine ⟨_, ⟨W, hW, rfl⟩, ?_⟩
      rw [hV_eq, rayleigh_image_dilate hs β B hB (W : Set AiryFormSpace),
        sSup_mul_image_of_nonneg (inv_pos.mpr hs).le]
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      let V := W.map (S : AiryFormSpace →ₗ[ℝ] AiryFormSpace)
      have hV : V ∈ S_sub := by
        refine ⟨?_, (S.finrank_map_eq W).trans hW.2⟩
        rintro _ ⟨f, hf, rfl⟩; rw [hcoe_S]
        exact airySpatialDilate_mem_airyCompactSubspace hs (hW.1 hf)
      have hV_eq : (V : Set AiryFormSpace) = airySpatialDilate hs '' (W : Set AiryFormSpace) := by
        ext u; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, V]; rfl
      refine ⟨V, hV, ?_⟩
      rw [hV_eq, rayleigh_image_dilate hs β B hB (W : Set AiryFormSpace),
        sSup_mul_image_of_nonneg (inv_pos.mpr hs).le]
  rw [rescaledBetaAiryEigenvalue_eq_csInf_compactSupport_finrank,
    betaAiryEigenvalue_eq_csInf_compactSupport_finrank]
  change sInf _ = s⁻¹ * sInf _
  rw [hset_eq, sInf_mul_image_of_nonneg (inv_pos.mpr hs).le]

/-- Multiplication relation `s * Λ_r^{β,s}(B) = Λ_r^β(s^{-1/2} B(s ·))`. -/
theorem rescaledBetaAiryEigenvalue_mul_eq {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (r : ℕ) :
    s * rescaledBetaAiryEigenvalue s β B hB r =
      betaAiryEigenvalue β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) r := by
  rw [rescaledBetaAiryEigenvalue_def hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- Monotonicity `r₁ ≤ r₂ → Λ_{r₁}^{β,s}(B) ≤ Λ_{r₂}^{β,s}(B)`. -/
theorem rescaledBetaAiryEigenvalue_mono {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) :
    Monotone (rescaledBetaAiryEigenvalue s β B hB) := fun _ _ h ↦ by
  rw [rescaledBetaAiryEigenvalue_def hs, rescaledBetaAiryEigenvalue_def hs]
  exact mul_le_mul_of_nonneg_left (betaAiryEigenvalue_mono β _ (hB.spatialScale hs) h)
    (inv_pos.mpr hs).le

/-- Divergence `Λ_r^{β,s}(B) → +∞` as `r → ∞`. -/
theorem rescaledBetaAiryEigenvalue_tendsto_atTop {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) :
    Tendsto (rescaledBetaAiryEigenvalue s β B hB) atTop atTop := by
  rw [show rescaledBetaAiryEigenvalue s β B hB = fun r ↦
      s⁻¹ * betaAiryEigenvalue β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) r
    from funext (rescaledBetaAiryEigenvalue_def hs β B hB)]
  exact (betaAiryEigenvalue_tendsto_atTop β _ (hB.spatialScale hs)).const_mul_atTop
    (inv_pos.mpr hs)

/-- `rescaledBetaAiryEigenvalue` depends only on `B` on `[0, ∞)` and is independent of `C`. -/
theorem rescaledBetaAiryEigenvalue_congr_Ici {s : ℝ} (hs : 0 < s) (β : ℝ)
    {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ} (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (heq : EqOn B₁ B₂ (Ici 0)) (r : ℕ) :
    rescaledBetaAiryEigenvalue s β B₁ h₁ r = rescaledBetaAiryEigenvalue s β B₂ h₂ r := by
  rw [rescaledBetaAiryEigenvalue_def hs, rescaledBetaAiryEigenvalue_def hs]; congr 1
  exact betaAiryEigenvalue_congr_Ici β (h₁.spatialScale hs) (h₂.spatialScale hs)
    (fun x (hx : 0 ≤ x) ↦ by dsimp only; rw [heq (mul_nonneg hs.le hx)]) r

/-- `rescaledBetaAiryEigenvalue` is independent of the admissibility constant `C`. -/
theorem rescaledBetaAiryEigenvalue_congr_C {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ)
    {C₁ C₂ : ℝ} (h₁ : IsAdmissibleNoise B C₁) (h₂ : IsAdmissibleNoise B C₂) (r : ℕ) :
    rescaledBetaAiryEigenvalue s β B h₁ r = rescaledBetaAiryEigenvalue s β B h₂ r :=
  rescaledBetaAiryEigenvalue_congr_Ici hs β h₁ h₂ (fun _ _ ↦ rfl) r

/-- `rescaledBetaAiryEigenvalue` is invariant under adding a constant `c₀` to `B`. -/
theorem rescaledBetaAiryEigenvalue_add_const {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (c₀ : ℝ) (r : ℕ) :
    rescaledBetaAiryEigenvalue s β (fun x ↦ B x + c₀) (hB.add_const c₀) r =
      rescaledBetaAiryEigenvalue s β B hB r := by
  rw [rescaledBetaAiryEigenvalue_def hs, rescaledBetaAiryEigenvalue_def hs]; congr 1
  rw [betaAiryEigenvalue_congr_Ici β ((hB.add_const c₀).spatialScale hs)
    ((hB.spatialScale hs).add_const ((Real.sqrt s)⁻¹ * c₀)) (fun _ _ ↦ mul_add _ _ _) r]
  exact betaAiryEigenvalue_add_const β _ (hB.spatialScale hs) ((Real.sqrt s)⁻¹ * c₀) r

/-- Existence of an `AiryL2`-orthonormal eigenbasis for `rescaledBetaAiryForm s β B hB`. -/
theorem exists_rescaledBetaAiryEigenbasis {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) :
    ∃ e : ℕ → AiryFormSpace,
      Orthonormal ℝ (fun r ↦ airyFormInclusion (e r)) ∧
      (∀ u : AiryFormSpace,
        HasSum (fun r ↦ ⟪airyFormInclusion (e r), airyFormInclusion u⟫_ℝ ^ 2)
          (‖airyFormInclusion u‖ ^ 2)) ∧
      ∀ (r : ℕ) (v : AiryFormSpace),
        rescaledBetaAiryForm s β B hB (e r) v =
          rescaledBetaAiryEigenvalue s β B hB r *
            ⟪airyFormInclusion (e r), airyFormInclusion v⟫_ℝ := by
  obtain ⟨e₀, horth₀, hsum₀, heig₀⟩ :=
    exists_betaAiryEigenbasis β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs)
  let e : ℕ → AiryFormSpace := fun r ↦ (Real.sqrt s)⁻¹ • airySpatialDilate hs (e₀ r)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsqrt_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hJ_inner (i : ℕ) (w : AiryFormSpace) :
      ⟪airyFormInclusion (e i), airyFormInclusion w⟫_ℝ =
        Real.sqrt s * ⟪airyFormInclusion (e₀ i),
          airyFormInclusion ((airySpatialDilate hs).symm w)⟫_ℝ := by
    conv_lhs => rw [((airySpatialDilate hs).apply_symm_apply w).symm]
    rw [map_smul, inner_smul_left, RCLike.conj_to_real,
      inner_airyFormInclusion_airySpatialDilate hs, ← mul_assoc,
      show (Real.sqrt s)⁻¹ * s = Real.sqrt s by field_simp [hsqrt_pos.ne']; exact hsqrt_sq.symm]
  refine ⟨e, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun u ↦ ?_, fun r v ↦ ?_⟩
  · have hsq : ‖airyFormInclusion (e i)‖ ^ 2 = 1 := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow,
        inv_pow, hsqrt_sq, norm_airyFormInclusion_airySpatialDilate_sq hs, horth₀.1 i, one_pow,
        mul_one, inv_mul_cancel₀ hs.ne']
    nlinarith [norm_nonneg (airyFormInclusion (e i))]
  · dsimp only; rw [map_smul, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_airyFormInclusion_airySpatialDilate hs, horth₀.2 hij, mul_zero, mul_zero, mul_zero]
  · have hnorm : s * ‖airyFormInclusion ((airySpatialDilate hs).symm u)‖ ^ 2 =
        ‖airyFormInclusion u‖ ^ 2 := by
      conv_rhs => rw [← (airySpatialDilate hs).apply_symm_apply u]
      rw [norm_airyFormInclusion_airySpatialDilate_sq hs]
    exact hnorm ▸ ((hsum₀ ((airySpatialDilate hs).symm u)).mul_left s).congr_fun
      fun r ↦ by rw [hJ_inner r u, mul_pow, hsqrt_sq]
  · conv_lhs => rw [← (airySpatialDilate hs).apply_symm_apply v]
    rw [map_smul, smul_apply, smul_eq_mul,
      ← betaAiryForm_spatialScale_eq hs β B hB (e₀ r) ((airySpatialDilate hs).symm v),
      heig₀ r ((airySpatialDilate hs).symm v), rescaledBetaAiryEigenvalue_def hs, hJ_inner r v]
    have hinv : (Real.sqrt s)⁻¹ = s⁻¹ * Real.sqrt s := by
      field_simp [hs.ne', hsqrt_pos.ne']; exact hsqrt_sq.symm
    linear_combination
      (betaAiryEigenvalue β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) r *
        ⟪airyFormInclusion (e₀ r), airyFormInclusion ((airySpatialDilate hs).symm v)⟫_ℝ) * hinv

/-- Courant--Fischer span upper bound for `rescaledBetaAiryEigenvalue`. -/
theorem rescaledBetaAiryEigenvalue_le_of_span {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) {r : ℕ} {M : ℝ} (v : Fin (r + 1) → AiryFormSpace)
    (hli : LinearIndependent ℝ v)
    (hbd : ∀ a : Fin (r + 1) → ℝ,
      rescaledBetaAiryForm s β B hB (∑ i, a i • v i) (∑ i, a i • v i) ≤
        M * ‖airyFormInclusion (∑ i, a i • v i)‖ ^ 2) :
    rescaledBetaAiryEigenvalue s β B hB r ≤ M := by
  let w : Fin (r + 1) → AiryFormSpace := fun i ↦ (airySpatialDilate hs).symm (v i)
  have hbd_w : ∀ a : Fin (r + 1) → ℝ,
      betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs)
        (∑ i, a i • w i) (∑ i, a i • w i) ≤
        (s * M) * ‖airyFormInclusion (∑ i, a i • w i)‖ ^ 2 := fun a ↦ by
    have hsum_eq : airySpatialDilate hs (∑ i, a i • w i) = ∑ i, a i • v i := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    have hnorm : ‖airyFormInclusion (∑ i, a i • v i)‖ ^ 2 =
        s * ‖airyFormInclusion (∑ i, a i • w i)‖ ^ 2 := by
      rw [← hsum_eq, norm_airyFormInclusion_airySpatialDilate_sq hs]
    rw [betaAiryForm_spatialScale_eq hs β B hB, hsum_eq]
    exact (hbd a).trans_eq (by rw [hnorm]; ring)
  rw [rescaledBetaAiryEigenvalue_def hs]
  exact (mul_le_mul_of_nonneg_left (betaAiryEigenvalue_le_of_span β _ (hB.spatialScale hs) w
    (hli.map' (airySpatialDilate hs).symm.toLinearMap (airySpatialDilate hs).symm.ker) hbd_w)
    (inv_pos.mpr hs).le).trans_eq (by field_simp [hs.ne'])

/-- Courant--Fischer orthogonality lower bound for `rescaledBetaAiryEigenvalue`. -/
theorem le_rescaledBetaAiryEigenvalue_of_orth {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) {r : ℕ} {M : ℝ} (f : Fin r → AiryL2)
    (hbd : ∀ u : AiryFormSpace, (∀ j : Fin r, ⟪f j, airyFormInclusion u⟫_ℝ = 0) →
      M * ‖airyFormInclusion u‖ ^ 2 ≤ rescaledBetaAiryForm s β B hB u u) :
    M ≤ rescaledBetaAiryEigenvalue s β B hB r := by
  let g : Fin r → AiryL2 := fun j ↦ airyL2Dilate (inv_pos.mpr hs) (f j)
  have hbd_g : ∀ w : AiryFormSpace, (∀ j : Fin r, ⟪g j, airyFormInclusion w⟫_ℝ = 0) →
      (s * M) * ‖airyFormInclusion w‖ ^ 2 ≤
        betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) w w := by
    intro w hw
    have h1 := hbd (airySpatialDilate hs w) fun j ↦ by
      rw [real_inner_comm, inner_airyFormInclusion_dilate_left hs w (f j)]
      change s * ⟪airyFormInclusion w, g j⟫_ℝ = 0; rw [real_inner_comm, hw j, mul_zero]
    rw [norm_airyFormInclusion_airySpatialDilate_sq hs,
      ← betaAiryForm_spatialScale_eq hs β B hB w w] at h1; linarith
  rw [rescaledBetaAiryEigenvalue_def hs]
  exact (show M = s⁻¹ * (s * M) by field_simp [hs.ne']).trans_le (mul_le_mul_of_nonneg_left
    (le_betaAiryEigenvalue_of_orth β _ (hB.spatialScale hs) g hbd_g) (inv_pos.mpr hs).le)

private lemma orthonormal_span_rayleigh_le {r : ℕ}
    (Q : AiryFormSpace →L[ℝ] AiryFormSpace →L[ℝ] ℝ) (e : ℕ → AiryFormSpace) (ev : ℕ → ℝ)
    (hmono : Monotone ev) (horth : Orthonormal ℝ (fun k ↦ airyFormInclusion (e k)))
    (heig : ∀ (k : ℕ) (v : AiryFormSpace),
      Q (e k) v = ev k * ⟪airyFormInclusion (e k), airyFormInclusion v⟫_ℝ) :
    LinearIndependent ℝ (fun i : Fin (r + 1) ↦ e i.val) ∧
      ∀ a : Fin (r + 1) → ℝ,
        Q (∑ i, a i • e i.val) (∑ i, a i • e i.val) ≤
          ev r * ‖airyFormInclusion (∑ i, a i • e i.val)‖ ^ 2 := by
  have hli : LinearIndependent ℝ (fun i : Fin (r + 1) ↦ e i.val) := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    refine Fintype.linearIndependent_iff.mp
      (horth.comp _ Fin.val_injective).linearIndependent a ?_
    dsimp only [Function.comp_apply]
    rw [show (∑ i : Fin (r + 1), a i • airyFormInclusion (e i.val)) =
        airyFormInclusion (∑ i : Fin (r + 1), a i • e i.val) by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm, ha, map_zero]
  refine ⟨hli, fun a ↦ ?_⟩
  have hQ : Q (∑ i, a i • e i.val) (∑ i, a i • e i.val) =
      ∑ i : Fin (r + 1), ev i.val * (a i) ^ 2 := by
    rw [map_sum Q, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, heig i.val, map_sum, inner_sum, Finset.sum_eq_single i]
    · rw [map_smul, inner_smul_right, real_inner_self_eq_norm_sq, horth.1 i.val, one_pow, mul_one]
      ring
    · intro j _ hji
      rw [map_smul, inner_smul_right, horth.2 (Fin.val_ne_of_ne (Ne.symm hji)), mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hJ : ‖airyFormInclusion (∑ i, a i • e i.val)‖ ^ 2 = ∑ i : Fin (r + 1), (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, horth.1 i.val, one_pow, mul_one, sq]
    · intro j _ hji; rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
        horth.2 (Fin.val_ne_of_ne hji), mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hQ, hJ, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hmono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)

/-- Quadratic-form comparison between two `rescaledBetaAiryForm`s implies eigenvalue
comparison. -/
theorem rescaledBetaAiryEigenvalue_le_of_form_le {s₁ s₂ β₁ β₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ} (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (hle : ∀ u : AiryFormSpace,
      rescaledBetaAiryForm s₁ β₁ B₁ h₁ u u ≤ rescaledBetaAiryForm s₂ β₂ B₂ h₂ u u)
    (r : ℕ) :
    rescaledBetaAiryEigenvalue s₁ β₁ B₁ h₁ r ≤ rescaledBetaAiryEigenvalue s₂ β₂ B₂ h₂ r := by
  obtain ⟨e, horth, _, heig⟩ := exists_rescaledBetaAiryEigenbasis hs₂ β₂ B₂ h₂
  obtain ⟨hli, hspan⟩ := orthonormal_span_rayleigh_le (r := r)
    (rescaledBetaAiryForm s₂ β₂ B₂ h₂) e (rescaledBetaAiryEigenvalue s₂ β₂ B₂ h₂)
    (rescaledBetaAiryEigenvalue_mono hs₂ β₂ B₂ h₂) horth heig
  exact rescaledBetaAiryEigenvalue_le_of_span hs₁ β₁ B₁ h₁ (fun i ↦ e i.val) hli
    fun a ↦ (hle _).trans (hspan a)

/-- Quadratic-form dominance
`rescaledBetaAiryForm s β₁ B₁ h₁ u u ≤ γ * betaAiryForm β₂ B₂ h₂ u u` (`0 ≤ γ`) implies
`rescaledBetaAiryEigenvalue s β₁ B₁ h₁ r ≤ γ * betaAiryEigenvalue β₂ B₂ h₂ r`. -/
theorem rescaledBetaAiryEigenvalue_le_mul_betaAiryEigenvalue_of_form_le {s β₁ β₂ γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ) {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (hle : ∀ u : AiryFormSpace,
      rescaledBetaAiryForm s β₁ B₁ h₁ u u ≤ γ * betaAiryForm β₂ B₂ h₂ u u)
    (r : ℕ) :
    rescaledBetaAiryEigenvalue s β₁ B₁ h₁ r ≤ γ * betaAiryEigenvalue β₂ B₂ h₂ r := by
  obtain ⟨e, horth, _, heig⟩ := exists_betaAiryEigenbasis β₂ B₂ h₂
  obtain ⟨hli, hspan⟩ := orthonormal_span_rayleigh_le (r := r) (betaAiryForm β₂ B₂ h₂) e
    (betaAiryEigenvalue β₂ B₂ h₂) (betaAiryEigenvalue_mono β₂ B₂ h₂) horth heig
  exact rescaledBetaAiryEigenvalue_le_of_span hs β₁ B₁ h₁ (fun i ↦ e i.val) hli fun a ↦
    (hle _).trans ((mul_le_mul_of_nonneg_left (hspan a) hγ).trans_eq (by ring))

/-- Quadratic-form lower bound
`γ * betaAiryForm β₁ B₁ h₁ u u ≤ rescaledBetaAiryForm s β₂ B₂ h₂ u u` (`0 ≤ γ`) implies
`γ * betaAiryEigenvalue β₁ B₁ h₁ r ≤ rescaledBetaAiryEigenvalue s β₂ B₂ h₂ r`. -/
theorem mul_betaAiryEigenvalue_le_rescaledBetaAiryEigenvalue_of_form_le {s β₁ β₂ γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ) {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : IsAdmissibleNoise B₁ C₁) (h₂ : IsAdmissibleNoise B₂ C₂)
    (hle : ∀ u : AiryFormSpace,
      γ * betaAiryForm β₁ B₁ h₁ u u ≤ rescaledBetaAiryForm s β₂ B₂ h₂ u u)
    (r : ℕ) :
    γ * betaAiryEigenvalue β₁ B₁ h₁ r ≤ rescaledBetaAiryEigenvalue s β₂ B₂ h₂ r := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [zero_mul]; exact le_rescaledBetaAiryEigenvalue_of_orth hs β₂ B₂ h₂ (fun _ ↦ 0)
      fun u _ ↦ by simpa only [zero_mul] using hle u
  · obtain ⟨e, horth, _, heig⟩ := exists_rescaledBetaAiryEigenbasis hs β₂ B₂ h₂
    obtain ⟨hli, hspan⟩ := orthonormal_span_rayleigh_le (r := r)
      (rescaledBetaAiryForm s β₂ B₂ h₂) e (rescaledBetaAiryEigenvalue s β₂ B₂ h₂)
      (rescaledBetaAiryEigenvalue_mono hs β₂ B₂ h₂) horth heig
    refine (le_div_iff₀' hγ_pos).mp (betaAiryEigenvalue_le_of_span β₁ B₁ h₁ (fun i ↦ e i.val) hli
      fun a ↦ ?_)
    have h1 := div_le_div_of_nonneg_right ((hle _).trans (hspan a)) hγ_pos.le
    rw [mul_div_cancel_left₀ _ hγ_pos.ne'] at h1; exact h1.trans_eq (by ring)

/-- Ground-state quadratic form lower bound for `rescaledBetaAiryForm`. -/
theorem rescaledBetaAiryEigenvalue_zero_mul_norm_sq_le {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ)
    {C : ℝ} (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    rescaledBetaAiryEigenvalue s β B hB 0 * ‖airyFormInclusion u‖ ^ 2 ≤
      rescaledBetaAiryForm s β B hB u u := by
  let f : AiryFormSpace := (airySpatialDilate hs).symm u
  have hu : u = airySpatialDilate hs f := ((airySpatialDilate hs).apply_symm_apply u).symm
  have h := betaAiryEigenvalue_zero_mul_norm_sq_le β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x))
    (hB.spatialScale hs) f
  rw [betaAiryForm_spatialScale_eq hs β B hB f f, ← hu] at h
  have hnorm : ‖airyFormInclusion u‖ ^ 2 = s * ‖airyFormInclusion f‖ ^ 2 := by
    rw [hu, norm_airyFormInclusion_airySpatialDilate_sq hs]
  rw [hnorm, rescaledBetaAiryEigenvalue_def hs]; exact h.trans_eq' (by field_simp [hs.ne'])

/-- Ground-state Rayleigh quotient lower bound for `rescaledBetaAiryEigenvalue`. -/
theorem rescaledBetaAiryEigenvalue_zero_le_rayleigh {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ)
    {C : ℝ} (hB : IsAdmissibleNoise B C) {u : AiryFormSpace} (hu : u ≠ 0) :
    rescaledBetaAiryEigenvalue s β B hB 0 ≤
      rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2 :=
  (le_div_iff₀ (sq_pos_of_pos (norm_airyFormInclusion_pos_iff.mpr hu))).mpr
    (rescaledBetaAiryEigenvalue_zero_mul_norm_sq_le hs β B hB u)

/-- On `s₀ \ {0}`, the Rayleigh quotient of `rescaledBetaAiryForm` is bounded below. -/
theorem bddBelow_rescaledBetaAiryForm_rayleigh {s : ℝ} (hs : 0 < s) (β : ℝ) (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (s₀ : Set AiryFormSpace) :
    BddBelow ((fun u : AiryFormSpace ↦
      rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2) '' (s₀ \ {0})) :=
  ⟨rescaledBetaAiryEigenvalue s β B hB 0, by
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩; exact rescaledBetaAiryEigenvalue_zero_le_rayleigh hs β B hB hu⟩

/-- Compact-support max-min Courant--Fischer characterization for `rescaledBetaAiryEigenvalue`. -/
theorem rescaledBetaAiryEigenvalue_eq_csSup_compactSupport_orth {s : ℝ} (hs : 0 < s) (β : ℝ)
    (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) (r : ℕ) :
    rescaledBetaAiryEigenvalue s β B hB r =
      sSup (Set.range fun h : Fin r → AiryL2 ↦
        sInf ((fun u : AiryFormSpace ↦
          rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
          (((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
            Set AiryFormSpace) \ {0}))) := by
  let I (h : Fin r → AiryL2) : ℝ := sInf ((fun u : AiryFormSpace ↦
    rescaledBetaAiryForm s β B hB u u / ‖airyFormInclusion u‖ ^ 2) ''
    (((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
      Set AiryFormSpace) \ {0}))
  let I₀ (g : Fin r → AiryL2) : ℝ := sInf ((fun f : AiryFormSpace ↦
    betaAiryForm β (fun x ↦ (Real.sqrt s)⁻¹ * B (s * x)) (hB.spatialScale hs) f f /
      ‖airyFormInclusion f‖ ^ 2) ''
    (((airyCompactSubspace ⊓ airyOrthSubspace g : Submodule ℝ AiryFormSpace) :
      Set AiryFormSpace) \ {0}))
  have hI_eq (h : Fin r → AiryL2) :
      I h = s⁻¹ * I₀ (fun j ↦ airyL2Dilate (inv_pos.mpr hs) (h j)) := by
    let g : Fin r → AiryL2 := fun j ↦ airyL2Dilate (inv_pos.mpr hs) (h j)
    have hmem (w : AiryFormSpace) :
        airySpatialDilate hs w ∈ airyCompactSubspace ⊓ airyOrthSubspace h ↔
          w ∈ airyCompactSubspace ⊓ airyOrthSubspace g := by
      simp only [Submodule.mem_inf, airySpatialDilate_mem_airyCompactSubspace_iff hs,
        mem_airyOrthSubspace_iff, inner_airyFormInclusion_dilate_left hs w, mul_eq_zero,
        hs.ne', false_or]; rfl
    have hset : ((airyCompactSubspace ⊓ airyOrthSubspace h : Submodule ℝ AiryFormSpace) :
        Set AiryFormSpace) = airySpatialDilate hs ''
        ((airyCompactSubspace ⊓ airyOrthSubspace g : Submodule ℝ AiryFormSpace) :
          Set AiryFormSpace) := by
      ext u; simp only [Set.mem_image, SetLike.mem_coe]
      exact ⟨fun hu ↦ ⟨(airySpatialDilate hs).symm u, (hmem _).mp (by
          simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu),
          (airySpatialDilate hs).apply_symm_apply u⟩,
        by rintro ⟨w, hw, rfl⟩; exact (hmem w).mpr hw⟩
    change sInf _ = s⁻¹ * I₀ g
    rw [hset, rayleigh_image_dilate hs β B hB, sInf_mul_image_of_nonneg (inv_pos.mpr hs).le]
  have hrange : Set.range I = (fun y ↦ s⁻¹ * y) '' Set.range I₀ := by
    ext y; simp only [Set.mem_image, Set.mem_range]; constructor
    · rintro ⟨h, rfl⟩
      exact ⟨I₀ (fun j ↦ airyL2Dilate (inv_pos.mpr hs) (h j)), ⟨_, rfl⟩, (hI_eq h).symm⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨fun j ↦ airyL2Dilate hs (g j), ?_⟩
      rw [hI_eq, show (fun j ↦ airyL2Dilate (inv_pos.mpr hs) (airyL2Dilate hs (g j))) = g from
        funext fun j ↦ airyL2Dilate_inv_mul_self hs (g j)]
  rw [rescaledBetaAiryEigenvalue_def hs, betaAiryEigenvalue_eq_csSup_compactSupport_orth]
  change s⁻¹ * sSup (Set.range I₀) = sSup (Set.range I)
  rw [hrange, sSup_mul_image_of_nonneg (inv_pos.mpr hs).le]

/-! ### Loewner difference identity and cube-root scaling equivalence -/

/-- **Loewner difference identity**: with `γ = √(β' / (s β))`,
`γ H_{β'}(B)(u, v) - H_β^s(B)(u, v) = A_{γ - s, γ - s⁻²}(u, v)`. -/
theorem loewner_diff_betaAiryForm_rescaled (s β : ℝ) {β' : ℝ} (hβ' : 0 < β') (B : ℝ → ℝ) {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u v : AiryFormSpace) :
    Real.sqrt (β' / (s * β)) * betaAiryForm β' B hB u v - rescaledBetaAiryForm s β B hB u v =
      generalizedAiryForm (Real.sqrt (β' / (s * β)) - s)
        (Real.sqrt (β' / (s * β)) - s⁻¹ ^ 2) u v := by
  let γ : ℝ := Real.sqrt (β' / (s * β))
  have hγ_coeff : γ * (Real.sqrt β')⁻¹ = (Real.sqrt (s * β))⁻¹ := by
    have hβ'_pos : 0 < Real.sqrt β' := Real.sqrt_pos.mpr hβ'
    dsimp only [γ]
    rw [Real.sqrt_div hβ'.le (s * β), div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ hβ'_pos.ne', one_mul]
  rw [betaAiryForm_apply_eq_integral, rescaledBetaAiryForm_apply_eq_integral,
    generalizedAiryForm_apply, l2_inner_eq_mul_integral, ← integral_const_mul,
    ← integral_sub ((integrable_betaAiryForm_integrand β' B hB u v).const_mul γ)
      (integrable_rescaledBetaAiryForm_integrand s β B hB u v),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_airyL2_mul (airyDeriv u) (airyDeriv v)).const_mul (γ - s))
      ((integrable_mul_airyEval_mul u v).const_mul (γ - s⁻¹ ^ 2))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  have h1 : γ * (Real.sqrt β')⁻¹ * airyNoiseDeriv B x =
      (Real.sqrt (s * β))⁻¹ * airyNoiseDeriv B x := by rw [hγ_coeff]
  have h2 : γ * (Real.sqrt β')⁻¹ * airyNoiseOsc B x =
      (Real.sqrt (s * β))⁻¹ * airyNoiseOsc B x := by rw [hγ_coeff]
  linear_combination (2 * airyEval u x * airyEval v x) * h1 -
    (2 * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) * h2

/-- **Cube-root scaling range equivalence**: `H_β^s(B) ≤ √(β' / (s β)) H_{β'}(B)` on
`AiryFormSpace` iff `(β / β')^{1/3} ≤ s ≤ (β' / β)^{1/3}`. -/
theorem rescaledBetaAiryForm_le_mul_betaAiryForm_iff {s β β' : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (hβ' : 0 < β') (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    (∀ u : AiryFormSpace,
      rescaledBetaAiryForm s β B hB u u ≤ Real.sqrt (β' / (s * β)) * betaAiryForm β' B hB u u) ↔
      (β / β') ^ ((1 : ℝ) / 3) ≤ s ∧ s ≤ (β' / β) ^ ((1 : ℝ) / 3) := by
  have heq : (∀ u : AiryFormSpace,
      rescaledBetaAiryForm s β B hB u u ≤
        Real.sqrt (β' / (s * β)) * betaAiryForm β' B hB u u) ↔
      0 ≤ Real.sqrt (β' / (s * β)) - s ∧ 0 ≤ Real.sqrt (β' / (s * β)) - s⁻¹ ^ 2 := by
    refine (forall_congr' fun u ↦ ?_).trans (generalizedAiryForm_nonneg_iff _ _)
    rw [← loewner_diff_betaAiryForm_rescaled s β hβ' B hB u u, sub_nonneg]
  rw [heq]
  have hsβ : 0 < s * β := mul_pos hs hβ
  have hrpow3 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ≤ b ↔ a ^ ((1 : ℝ) / 3) ≤ b ^ ((1 : ℝ) / 3) :=
    (Real.rpow_le_rpow_iff ha hb (by norm_num)).symm
  have hred (y : ℝ) (hy : 0 < y) : (y ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = y := by
    rw [← Real.rpow_mul hy.le, mul_one_div_cancel (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_one]
  have h1 : 0 ≤ Real.sqrt (β' / (s * β)) - s ↔ s ≤ (β' / β) ^ ((1 : ℝ) / 3) := by
    rw [sub_nonneg]
    calc s ≤ Real.sqrt (β' / (s * β)) ↔ s ^ 2 ≤ β' / (s * β) := Real.le_sqrt' hs
      _ ↔ s ^ 3 ≤ β' / β := by
          rw [le_div_iff₀ hsβ, show s ^ 2 * (s * β) = s ^ 3 * β by ring, le_div_iff₀ hβ]
      _ ↔ (s ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤ (β' / β) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast s 3, Nat.cast_ofNat]
          exact hrpow3 _ _ (by positivity) (div_pos hβ' hβ).le
      _ ↔ s ≤ (β' / β) ^ ((1 : ℝ) / 3) := by rw [hred s hs]
  have h2 : 0 ≤ Real.sqrt (β' / (s * β)) - s⁻¹ ^ 2 ↔ (β / β') ^ ((1 : ℝ) / 3) ≤ s := by
    rw [sub_nonneg]
    calc s⁻¹ ^ 2 ≤ Real.sqrt (β' / (s * β))
        ↔ (s⁻¹ ^ 2) ^ 2 ≤ β' / (s * β) := Real.le_sqrt' (sq_pos_of_pos (inv_pos.mpr hs))
      _ ↔ β / β' ≤ s ^ 3 := by
          rw [le_div_iff₀ hsβ, show (s⁻¹ ^ 2) ^ 2 * (s * β) = β / s ^ 3 by field_simp [hs.ne'],
            div_le_iff₀ (pow_pos hs 3), ← div_le_iff₀' hβ']
      _ ↔ (β / β') ^ ((1 : ℝ) / 3) ≤ (s ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast s 3, Nat.cast_ofNat]
          exact hrpow3 _ _ (div_pos hβ hβ').le (by positivity)
      _ ↔ (β / β') ^ ((1 : ℝ) / 3) ≤ s := by rw [hred s hs]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨h2.mp hb, h1.mp ha⟩, fun ⟨ha, hb⟩ ↦ ⟨h1.mpr hb, h2.mpr ha⟩⟩

/-- **Rescaled spectral comparison in the cube-root scaling range**: for `0 < s`, `0 < β`,
`0 < β'` with `(β / β')^{1/3} ≤ s ≤ (β' / β)^{1/3}`,
`Λ_r^{β,s}(B) ≤ √(β' / (s β)) Λ_r^{β'}(B)`. -/
theorem rescaledBetaAiryEigenvalue_le_mul_betaAiryEigenvalue {s β β' : ℝ} (hs : 0 < s)
    (hβ : 0 < β) (hβ' : 0 < β') (hlo : (β / β') ^ ((1 : ℝ) / 3) ≤ s)
    (hhi : s ≤ (β' / β) ^ ((1 : ℝ) / 3)) (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (r : ℕ) :
    rescaledBetaAiryEigenvalue s β B hB r ≤
      Real.sqrt (β' / (s * β)) * betaAiryEigenvalue β' B hB r :=
  rescaledBetaAiryEigenvalue_le_mul_betaAiryEigenvalue_of_form_le hs (Real.sqrt_nonneg _)
    hB hB ((rescaledBetaAiryForm_le_mul_betaAiryForm_iff hs hβ hβ' B hB).mpr ⟨hlo, hhi⟩) r

end ProbabilityTheory
