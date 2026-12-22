module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Orlicz Dual Norms, Time-Changed Super-Poincaré Inequalities, and Energy-Sublevel Compactness

Reusable Layer 3 infrastructure for Orlicz dual (Amemiya) norms, time-changed Dirichlet forms,
global/local super-Poincaré inequalities, generalized inverses with Wang's ultracontractivity
integral criterion and $L^1 \to L^2$ ultracontractivity, and compactness/obstruction criteria
for $L^2(\mu)$ energy sublevels and operators.

## Main declarations

* `MeasureTheory`: `youngOfReal`, `isYoungFunction_youngOfReal`, `eOrliczDualNorm`,
  `orliczDualNorm`, `eOrliczDualNorm_eq_zero_iff`, factor-1 Orlicz–Hölder
  (`lintegral_enorm_mul_le_eLuxemburgNorm_mul_eOrliczDualNorm`,
  `integral_abs_mul_le_luxemburg_mul_orliczDualNorm`),
  `eOrliczDualNorm_le_two_mul_eLuxemburgNorm_youngComplement`, and factor-1 sharpness
  (`not_factor_one_luxemburg_holder_powerYoung_two`).
* `ProbabilityTheory`: `timeChangedMeasure`, `integral_timeChangedGenerator_mul_eq_neg_form`,
  `SatisfiesSuperPoincare`, `SatisfiesLocalSuperPoincare`, time-change transfer theorems
  (`integral_sq_timeChangedMeasure_le_of_orlicz`,
  `integral_sq_timeChangedMeasure_le_of_orlicz_luxemburg`,
  `satisfiesSuperPoincare_timeChanged_of_orlicz`,
  `satisfiesSuperPoincare_timeChangedMeasure_of_orlicz_luxemburg`,
  `satisfiesSuperPoincare_timeChanged_of_hardy`), `genMonoInv`, `genAntiInv`,
  `SatisfiesUltracontractivityIntegral` (comparison, power-law, stretched-exponential, `q = 1`
  sharpness, and `exists_ultracontractive_l1_to_l2_of_superPoincare`), and energy-sublevel /
  `IsCompactOperator` compactness and obstruction criteria
  (`totallyBounded_energySublevel_of_satisfiesSuperPoincare`,
  `isCompactOperator_of_mapsTo_energySublevel`, `isCompactOperator_of_satisfiesSuperPoincare`,
  `not_satisfiesSuperPoincare_of_scaling_family`,
  `not_totallyBounded_energySublevel_of_orthogonal`,
  `not_isCompactOperator_of_orthogonal_dissipation`,
  `not_isCompactOperator_semigroup_of_disjoint`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory
section OrliczDualNorm
/-- Lift a real Young profile `N : ℝ → ℝ` on `[0, ∞)` to `ℝ≥0 → ℝ≥0∞` via `ENNReal.ofReal`. -/
def youngOfReal (N : ℝ → ℝ) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (N t)
theorem youngOfReal_def (N : ℝ → ℝ) : youngOfReal N = fun t : ℝ≥0 ↦ ENNReal.ofReal (N t) := rfl
@[simp, grind =] theorem youngOfReal_apply (N : ℝ → ℝ) (t : ℝ≥0) :
    youngOfReal N t = ENNReal.ofReal (N t) := rfl
/-- A real function `N` with `N 0 = 0`, convex, monotone, continuous on `[0, ∞)`, and tending to
`+∞` at `+∞` defines a `MeasureTheory.IsYoungFunction` via `youngOfReal`. -/
theorem isYoungFunction_youngOfReal {N : ℝ → ℝ} (h0 : N 0 = 0) (hconv : ConvexOn ℝ (Ici 0) N)
    (hmono : MonotoneOn N (Ici 0)) (htop : Tendsto N atTop atTop) (hcont : ContinuousOn N (Ici 0)) :
    IsYoungFunction (youngOfReal N) := by
  rw [isYoungFunction_iff]
  refine ⟨by simp [youngOfReal_apply, h0], ?_, fun x ↦ (ENNReal.continuous_ofReal.comp
      (hcont.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg)).continuousWithinAt,
      ⟨⟨1, zero_lt_one, by simp⟩, ?_⟩⟩
  · intro a b t₁ t₂ ht
    have ha0 : 0 ≤ N a := h0 ▸ hmono (mem_Ici.2 le_rfl) a.coe_nonneg a.coe_nonneg
    have hb0 : 0 ≤ N b := h0 ▸ hmono (mem_Ici.2 le_rfl) b.coe_nonneg b.coe_nonneg
    have hc := hconv.2 a.coe_nonneg b.coe_nonneg t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
    simp only [smul_eq_mul] at hc; simp only [youngOfReal_apply]
    refine (ENNReal.ofReal_le_ofReal (by push_cast; exact hc)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg ha0) (mul_nonneg t₂.coe_nonneg hb0),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · obtain ⟨t, htN, ht0⟩ :=
      ((htop.eventually (eventually_gt_atTop (0 : ℝ))).and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨⟨t, ht0⟩, ENNReal.ofReal_pos.2 htN⟩

variable {α : Type*} [MeasurableSpace α]
/-- The extended *Orlicz dual (Amemiya) seminorm* of `g : α → ℝ` relative to `Φ`. -/
def eOrliczDualNorm (Φ : ℝ≥0 → ℝ≥0∞) (g : α → ℝ) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ (f : α → ℝ) (_ : AEStronglyMeasurable f μ) (_ : orliczModular Φ f μ ≤ 1),
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ
/-- The real-valued *Orlicz dual (Amemiya) seminorm* `(eOrliczDualNorm Φ g μ).toReal`. -/
def orliczDualNorm (Φ : ℝ≥0 → ℝ≥0∞) (g : α → ℝ) (μ : Measure α) : ℝ :=
  (eOrliczDualNorm Φ g μ).toReal
section DualNormAPI
variable (Φ : ℝ≥0 → ℝ≥0∞) (g : α → ℝ) (μ : Measure α)
theorem eOrliczDualNorm_def : eOrliczDualNorm Φ g μ = ⨆ (f : α → ℝ) (_ : AEStronglyMeasurable f μ)
    (_ : orliczModular Φ f μ ≤ 1), ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := rfl
theorem orliczDualNorm_def : orliczDualNorm Φ g μ = (eOrliczDualNorm Φ g μ).toReal := rfl
theorem orliczDualNorm_nonneg : 0 ≤ orliczDualNorm Φ g μ := ENNReal.toReal_nonneg
@[simp, grind =] theorem eOrliczDualNorm_zero : eOrliczDualNorm Φ (0 : α → ℝ) μ = 0 := by
  simp [eOrliczDualNorm_def]
@[simp, grind =] theorem orliczDualNorm_zero : orliczDualNorm Φ (0 : α → ℝ) μ = 0 := by
  simp [orliczDualNorm_def]
@[simp, grind =] theorem eOrliczDualNorm_zero_measure : eOrliczDualNorm Φ g 0 = 0 := by
  simp [eOrliczDualNorm_def]
@[simp, grind =] theorem eOrliczDualNorm_neg : eOrliczDualNorm Φ (-g) μ = eOrliczDualNorm Φ g μ :=
  by simp [eOrliczDualNorm_def]
theorem eOrliczDualNorm_const_smul (c : ℝ) :
    eOrliczDualNorm Φ (c • g) μ = ‖c‖ₑ * eOrliczDualNorm Φ g μ := by
  simp only [eOrliczDualNorm_def, Pi.smul_apply, eNorm_smul, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]; exact lintegral_congr fun _ ↦ by ring
theorem orliczDualNorm_const_smul (c : ℝ) :
    orliczDualNorm Φ (c • g) μ = |c| * orliczDualNorm Φ g μ := by
  rw [orliczDualNorm_def, eOrliczDualNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs, orliczDualNorm_def]
end DualNormAPI
theorem eOrliczDualNorm_congr_ae {Φ : ℝ≥0 → ℝ≥0∞} {g₁ g₂ : α → ℝ} {μ : Measure α}
    (hg : g₁ =ᵐ[μ] g₂) : eOrliczDualNorm Φ g₁ μ = eOrliczDualNorm Φ g₂ μ :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    lintegral_congr_ae (hg.mono fun _ hx ↦ by dsimp only; rw [hx])
theorem eOrliczDualNorm_mono_ae {Φ : ℝ≥0 → ℝ≥0∞} {g₁ g₂ : α → ℝ} {μ : Measure α}
    (hg : ∀ᵐ x ∂μ, |g₁ x| ≤ |g₂ x|) : eOrliczDualNorm Φ g₁ μ ≤ eOrliczDualNorm Φ g₂ μ :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ lintegral_mono_ae (hg.mono fun _ hx ↦ by
    gcongr; simp only [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hx)
theorem eLuxemburgNorm_restrict_le {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) (s : Set α) :
    eLuxemburgNorm Φ f (μ.restrict s) ≤ eLuxemburgNorm Φ f μ := by
  simp only [eLuxemburgNorm_def]
  exact le_iInf₂ fun c hc ↦ le_iInf fun hmod ↦
    iInf₂_le_of_le c hc (iInf_le _ ((setLIntegral_le_lintegral s _).trans hmod))

/-- **Nullity characterization for `eOrliczDualNorm` on a `σ`-finite measure space**. -/
theorem eOrliczDualNorm_eq_zero_iff {μ : Measure α} [SigmaFinite μ] {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    eOrliczDualNorm Φ g μ = 0 ↔ g =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ (eOrliczDualNorm_congr_ae hae).trans (eOrliczDualNorm_zero Φ μ)⟩
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΦ.exists_lt_top
  lift Φ x₁ to ℝ≥0 using hx₁_lt.ne with M hM
  have hzero_on : ∀ n : ℕ, ∀ᵐ x ∂(μ.restrict (spanningSets μ n)), g x = 0 := fun n ↦ by
    set A : Set α := spanningSets μ n; have hA : MeasurableSet A := measurableSet_spanningSets μ n
    lift μ A to ℝ≥0 using (measure_spanningSets_lt_top μ n).ne with m hm
    set d : ℝ≥0 := max 1 (M * m); have hd1 : 1 ≤ d := le_max_left _ _
    have hd0 : 0 < d := zero_lt_one.trans_le hd1; set c : ℝ≥0 := x₁ / d
    set f : α → ℝ := A.indicator (fun _ ↦ (c : ℝ))
    have hmod : orliczModular Φ f μ ≤ 1 := by
      rw [orliczModular_def, show ∫⁻ x, Φ ‖f x‖₊ ∂μ = ∫⁻ _ in A, Φ c ∂μ by
        rw [← lintegral_indicator hA]
        exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx, hΦ.map_zero],
        setLIntegral_const, ← hm]
      have hΦc : Φ c ≤ ((d⁻¹ : ℝ≥0) : ℝ≥0∞) * (M : ℝ≥0∞) := by
        simpa [c, div_eq_inv_mul, hM] using hΦ.map_mul_le (inv_le_one_of_one_le₀ hd1) x₁
      exact (mul_le_mul_of_nonneg_right hΦc zero_le).trans <|
        (le_of_eq (by push_cast; ring : _ = ((d⁻¹ * (M * m) : ℝ≥0) : ℝ≥0∞))).trans <|
        ENNReal.coe_le_one_iff.2 <|
          (inv_mul_le_iff₀ hd0).2 ((le_max_right 1 (M * m)).trans_eq (mul_one d).symm)
    have hle0 : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ 0 := h0 ▸ le_iSup_of_le f (le_iSup_of_le
      (stronglyMeasurable_const.indicator hA).aestronglyMeasurable (le_iSup_of_le hmod le_rfl))
    have hlint : ∫⁻ x in A, (c : ℝ≥0∞) * ‖g x‖ₑ ∂μ = 0 := nonpos_iff_eq_zero.1 <| le_trans
      (by rw [← lintegral_indicator hA]; exact le_of_eq (lintegral_congr fun x ↦ by
        by_cases hx : x ∈ A <;> simp [f, hx, Real.eNorm_eq_ofReal (NNReal.coe_nonneg c)])) hle0
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hlint
    exact ((lintegral_eq_zero_iff' hg.restrict.eNorm).1 ((mul_eq_zero.1 hlint).resolve_left
      (ENNReal.coe_ne_zero.2 (div_pos hx₁_pos hd0).ne'))).mono fun _ ↦ eNorm_eq_zero.1
  exact ae_iff.2 (measure_mono_null (t := ⋃ n, ({x | g x ≠ 0} ∩ spanningSets μ n)) (fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.1 (iUnion_spanningSets μ ▸ mem_univ x); mem_iUnion.2 ⟨n, hx, hn⟩)
    (measure_iUnion_null fun n ↦ by
      have h1 := ae_iff.1 (hzero_on n)
      rwa [Measure.restrict_apply' (measurableSet_spanningSets μ n)] at h1))

private theorem lintegral_enorm_mul_le_of_eLuxemburgNorm_ne_top {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {f g : α → ℝ} {μ : Measure α} (hf : AEStronglyMeasurable f μ)
    (hf_top : eLuxemburgNorm Φ f μ ≠ ∞) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLuxemburgNorm Φ f μ * eOrliczDualNorm Φ g μ := by
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) 0 with hf0 | hf0
  · rw [lintegral_congr_ae (g := fun _ ↦ 0)
      (((eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ hf).1 hf0).mono fun _ hx ↦ by simp [hx]),
      lintegral_zero]; exact zero_le
  · lift eLuxemburgNorm Φ f μ to ℝ≥0 using hf_top with a ha
    have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0); set f' : α → ℝ := ((a : ℝ)⁻¹) • f
    have hmod : orliczModular Φ f' μ ≤ 1 := orliczModular_def Φ f' μ ▸
      (le_of_eq (lintegral_congr fun _ ↦ congrArg Φ (by simp [f', div_eq_inv_mul]))).trans
        ((eLuxemburgNorm_le_coe_iff hΦ hf ha0).1 ha.symm.le)
    have hscale : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ = (a : ℝ≥0∞) * ∫⁻ x, ‖f' x‖ₑ * ‖g x‖ₑ ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]; refine lintegral_congr fun _ ↦ ?_
      simp only [f', Pi.smul_apply, smul_eq_mul, eNorm_mul]
      rw [← mul_assoc, ← mul_assoc, Real.eNorm_eq_ofReal (inv_nonneg.2 a.coe_nonneg),
        ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 ha0), ENNReal.ofReal_coe_nnreal,
        ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 ha0.ne') ENNReal.coe_ne_top, one_mul]
    exact hscale ▸ mul_le_mul_of_nonneg_left
      (le_iSup_of_le f' (le_iSup_of_le (hf.const_smul _) (le_iSup_of_le hmod le_rfl))) zero_le

/-- **Factor-1 Orlicz–Hölder inequality**. -/
theorem lintegral_enorm_mul_le_eLuxemburgNorm_mul_eOrliczDualNorm {μ : Measure α} [SigmaFinite μ]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLuxemburgNorm Φ f μ * eOrliczDualNorm Φ g μ := by
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) ∞ with hftop | hffin
  · rcases eq_or_ne (eOrliczDualNorm Φ g μ) 0 with hg0 | hg0
    · rw [lintegral_congr_ae (g := fun _ ↦ 0)
        (((eOrliczDualNorm_eq_zero_iff hΦ hg).1 hg0).mono fun _ hx ↦ by simp [hx]),
        lintegral_zero]; exact zero_le
    · rw [hftop, ENNReal.top_mul hg0]; exact le_top
  · exact lintegral_enorm_mul_le_of_eLuxemburgNorm_ne_top hΦ hf hffin

/-- **Bochner factor-1 Orlicz–Hölder inequality** giving `Integrable (f * g)` and the real bound. -/
theorem integral_abs_mul_le_luxemburg_mul_orliczDualNorm {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {f g : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf_lt : eLuxemburgNorm Φ f μ < ∞) (hg_lt : eOrliczDualNorm Φ g μ < ∞) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ∫ x, |f x * g x| ∂μ ≤ (eLuxemburgNorm Φ f μ).toReal * orliczDualNorm Φ g μ := by
  have hle : ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤ eLuxemburgNorm Φ f μ * eOrliczDualNorm Φ g μ := by
    simpa only [eNorm_mul] using lintegral_enorm_mul_le_of_eLuxemburgNorm_ne_top hΦ hf hf_lt.ne
  refine ⟨⟨hf.mul hg, hle.trans_lt (ENNReal.mul_lt_top hf_lt hg_lt)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (by simpa only [Pi.mul_apply, Real.norm_eq_abs] using (hf.mul hg).norm),
    show ∫⁻ x, ENNReal.ofReal |f x * g x| ∂μ = ∫⁻ x, ‖f x * g x‖ₑ ∂μ from
      lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm,
    orliczDualNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf_lt.ne hg_lt.ne) hle

/-- **Comparison with the complementary Luxemburg norm**. -/
theorem eOrliczDualNorm_le_two_mul_eLuxemburgNorm_youngComplement {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {g : α → ℝ} {μ : Measure α} (hg : AEStronglyMeasurable g μ) :
    eOrliczDualNorm Φ g μ ≤ 2 * eLuxemburgNorm (youngComplement Φ) g μ :=
  iSup_le fun _ ↦ iSup_le fun hf ↦ iSup_le fun hmod ↦
    (lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ hf hg).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((eLuxemburgNorm_le_one_iff hΦ hf).2 hmod) zero_le) zero_le).trans_eq (by rw [mul_one])

/-- On `((0, 1), dx)`, the constant `1` has `powerYoung 1` Orlicz dual norm equal to `1`. -/
theorem eOrliczDualNorm_powerYoung_one_Ioo :
    eOrliczDualNorm (powerYoung 1) (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 1)) = 1 :=
  le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hmod ↦ by
    rw [orliczModular_def] at hmod; simpa [powerYoung_apply, eNorm_eq_nnNorm] using hmod)
    ((show ∫⁻ _ in Ioo (0 : ℝ) 1, ‖(1 : ℝ)‖ₑ * ‖(1 : ℝ)‖ₑ = 1 by simp [Real.volume_Ioo]) ▸
      le_iSup_of_le (fun _ : ℝ ↦ (1 : ℝ)) (le_iSup_of_le aestronglyMeasurable_const
        (le_iSup_of_le (by simp [orliczModular_def, powerYoung_apply, Real.volume_Ioo]) le_rfl)))

/-- On `(ℝ, dx)`, the identity function has infinite `powerYoung 1` Orlicz dual norm. -/
theorem eOrliczDualNorm_powerYoung_one_id_volume :
    eOrliczDualNorm (powerYoung 1) (fun x : ℝ ↦ x) volume = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_; obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
  set s : Set ℝ := Ioo (n : ℝ) ((n : ℝ) + 1); set f : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hmod : orliczModular (powerYoung 1) f volume ≤ 1 := by
    rw [orliczModular_def, show ∫⁻ x, powerYoung 1 ‖f x‖₊ = ∫⁻ _ in s, (1 : ℝ≥0∞) by
      rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [f, s, hx, powerYoung_apply],
      setLIntegral_const, one_mul, Real.volume_Ioo]; simp
  refine le_trans ?_ (le_iSup_of_le f (le_iSup_of_le
    (stronglyMeasurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
    (le_iSup_of_le hmod le_rfl)))
  rw [show ∫⁻ x, ‖f x‖ₑ * ‖x‖ₑ = ∫⁻ x in s, ‖x‖ₑ by
    rw [← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [f, s, hx]]
  exact (show ∫⁻ _ in s, (r : ℝ≥0∞) = r by rw [setLIntegral_const, Real.volume_Ioo]; simp) ▸
    setLIntegral_mono' measurableSet_Ioo fun x hx ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, Real.eNorm_eq_ofReal (r.coe_nonneg.trans (hn.trans hx.1.le))]
      exact ENNReal.ofReal_le_ofReal (hn.trans hx.1.le)

/-- **Sharpness counterexample to factor-1 Luxemburg–Luxemburg Orlicz–Hölder**: on `((0, 1), dx)`
with `Φ = powerYoung 2` and `f = g = 1`, `eLuxemburgNorm Φ 1 μ = 1` and
`eLuxemburgNorm (youngComplement Φ) 1 μ = ENNReal.ofReal (1 / 2)`, giving `1 / 2 < 1`. -/
theorem not_factor_one_luxemburg_holder_powerYoung_two :
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    IsYoungFunction (powerYoung 2) ∧ youngComplement (powerYoung 2) 2 = 1 ∧
      eLuxemburgNorm (powerYoung 2) (fun _ : ℝ ↦ (1 : ℝ)) μ = 1 ∧
      eLuxemburgNorm (youngComplement (powerYoung 2)) (fun _ : ℝ ↦ (1 : ℝ)) μ =
        ENNReal.ofReal (1 / 2) ∧
      eLuxemburgNorm (powerYoung 2) (fun _ : ℝ ↦ (1 : ℝ)) μ *
        eLuxemburgNorm (youngComplement (powerYoung 2)) (fun _ : ℝ ↦ (1 : ℝ)) μ <
          ∫⁻ _ in Ioo (0 : ℝ) 1, ‖(1 : ℝ)‖ₑ * ‖(1 : ℝ)‖ₑ := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hΦ : IsYoungFunction (powerYoung 2) := isYoungFunction_powerYoung (by norm_num)
  have hsq : ∀ x : ℝ≥0, (x : ℝ≥0∞) * 2 ≤ 1 + (x : ℝ≥0∞) ^ 2 := fun x ↦ by
    exact_mod_cast (show x * 2 ≤ 1 + x ^ 2 by
      exact_mod_cast (by nlinarith [sq_nonneg ((x : ℝ) - 1)] : (x : ℝ) * 2 ≤ 1 + (x : ℝ) ^ 2))
  have hcomp : youngComplement (powerYoung 2) 2 = 1 := le_antisymm
    (by
      rw [youngComplement_apply, iSup_le_iff]; intro x
      rw [powerYoung_apply, ENNReal.rpow_two, tsub_le_iff_right]; exact hsq x)
    (by
      rw [youngComplement_apply]
      refine le_trans ?_ (le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (2 : ℝ≥0) - powerYoung 2 t) 1)
      simp only [ENNReal.coe_one, one_mul, ENNReal.coe_ofNat, powerYoung_apply, ENNReal.one_rpow]
      exact ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top (by rw [one_add_one_eq_two]))
  have hnorm1 : eLuxemburgNorm (powerYoung 2) (fun _ : ℝ ↦ (1 : ℝ)) μ = 1 := le_antisymm
    ((eLuxemburgNorm_le_one_iff hΦ aestronglyMeasurable_const).2 (by
      simp [μ, orliczModular_def, powerYoung_apply, Real.volume_Ioo]))
    (by
      rw [eLuxemburgNorm_def]; refine le_iInf₂ fun k hk ↦ le_iInf fun hmod ↦ ?_
      by_contra! hlt
      have hmod' : ((k⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) ≤ 1 := by
        simpa [μ, powerYoung_apply, Real.volume_Ioo] using hmod
      have hk1 : (1 : ℝ) < (k⁻¹ : ℝ≥0) := by
        exact_mod_cast one_lt_inv_iff₀.2 ⟨hk, ENNReal.coe_lt_one_iff.1 hlt⟩
      have hgt : (1 : ℝ≥0∞) < ((k⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) := by
        exact_mod_cast (show (1 : ℝ≥0) < k⁻¹ ^ 2 by
          exact_mod_cast (by nlinarith : (1 : ℝ) < ((k⁻¹ : ℝ≥0) : ℝ) ^ 2))
      exact hgt.not_ge hmod')
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]; congr 1; norm_num
  have hnorm2 : eLuxemburgNorm (youngComplement (powerYoung 2)) (fun _ : ℝ ↦ (1 : ℝ)) μ =
      ENNReal.ofReal (1 / 2) := hhalf ▸ le_antisymm
    ((eLuxemburgNorm_le_coe_iff hΦ.youngComplement aestronglyMeasurable_const (by positivity)).2 <|
      by simpa [μ, Real.volume_Ioo] using hsq)
    (by
      rw [eLuxemburgNorm_def]; refine le_iInf₂ fun k hk ↦ le_iInf fun hmod ↦ ?_
      by_contra! hlt
      have hmod' : ∀ t : ℝ≥0, (t : ℝ≥0∞) * (k⁻¹ : ℝ≥0) ≤ 1 + (t : ℝ≥0∞) ^ (2 : ℕ) := by
        simpa [μ, Real.volume_Ioo] using hmod
      have h1 := hmod' 1; simp only [ENNReal.coe_one, one_mul, one_pow, one_add_one_eq_two] at h1
      have hkle : (k⁻¹ : ℝ≥0) ≤ 2 := by exact_mod_cast h1
      have hklt : (k : ℝ) < 2⁻¹ := by exact_mod_cast ENNReal.coe_lt_coe.1 hlt
      have hk0 : (0 : ℝ) < k := hk
      have hle' : (k : ℝ)⁻¹ ≤ 2 := by exact_mod_cast hkle
      have := mul_le_mul_of_nonneg_left hle' hk0.le; rw [mul_inv_cancel₀ hk0.ne'] at this
      linarith)
  refine ⟨hΦ, hcomp, hnorm1, hnorm2, ?_⟩
  rw [hnorm1, hnorm2, one_mul, show ∫⁻ _ in Ioo (0 : ℝ) 1, ‖(1 : ℝ)‖ₑ * ‖(1 : ℝ)‖ₑ =
    ENNReal.ofReal 1 by simp [Real.volume_Ioo]]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
end OrliczDualNorm
end MeasureTheory

namespace ProbabilityTheory
open MeasureTheory
section TimeChangedDirichlet
variable {E : Type*} [MeasurableSpace E]
/-- The *time-changed measure* `ν_κ(dx) = κ(x)⁻¹ ν(dx)`. -/
def timeChangedMeasure (ν : Measure E) (κ : E → ℝ) : Measure E :=
  ν.withDensity fun x ↦ ENNReal.ofReal (κ x)⁻¹
theorem timeChangedMeasure_def (ν : Measure E) (κ : E → ℝ) :
    timeChangedMeasure ν κ = ν.withDensity fun x ↦ ENNReal.ofReal (κ x)⁻¹ := rfl
theorem timeChangedMeasure_eq_withDensity (ν : Measure E) (κ : E → ℝ) :
    timeChangedMeasure ν κ = ν.withDensity fun x ↦ ENNReal.ofReal (κ x)⁻¹ := rfl
@[simp, grind =] theorem timeChangedMeasure_zero_measure (κ : E → ℝ) :
    timeChangedMeasure (0 : Measure E) κ = 0 := by simp [timeChangedMeasure_def]
@[simp, grind =] theorem timeChangedMeasure_one (ν : Measure E) :
    timeChangedMeasure ν (fun _ ↦ (1 : ℝ)) = ν := by simp [timeChangedMeasure_def]
theorem timeChangedMeasure_absolutelyContinuous (ν : Measure E) (κ : E → ℝ) :
    timeChangedMeasure ν κ ≪ ν := withDensity_absolutelyContinuous ν _
theorem restrict_timeChangedMeasure (ν : Measure E) (κ : E → ℝ) {U : Set E} (hU : MeasurableSet U) :
    (timeChangedMeasure ν κ).restrict U = timeChangedMeasure (ν.restrict U) κ :=
  restrict_withDensity hU _
theorem integrable_timeChangedMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure E} {κ : E → ℝ} {f : E → F} (hκm : AEMeasurable κ ν) (hκnn : ∀ᵐ x ∂ν, 0 ≤ κ x) :
    Integrable f (timeChangedMeasure ν κ) ↔ Integrable (fun x ↦ (κ x)⁻¹ • f x) ν :=
  TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hκm.inv (hκnn.mono fun _ ↦ inv_nonneg.2)
theorem integral_timeChangedMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure E} {κ : E → ℝ} (hκm : AEMeasurable κ ν) (hκnn : ∀ᵐ x ∂ν, 0 ≤ κ x) (f : E → F) :
    ∫ x, f x ∂(timeChangedMeasure ν κ) = ∫ x, (κ x)⁻¹ • f x ∂ν :=
  TauCeti.MeasureTheory.integral_withDensity_ofReal hκm.inv (hκnn.mono fun _ ↦ inv_nonneg.2) f
/-- **Time-change generator symmetry identity**: if `∫ (L f) g dν = -ℰ f g` and `κ > 0`
`ν`-a.e., then `∫ (κ · L f) g d(timeChangedMeasure ν κ) = -ℰ f g`. -/
theorem integral_timeChangedGenerator_mul_eq_neg_form {ν : Measure E} {κ : E → ℝ}
    (hκm : AEMeasurable κ ν) (hκpos : ∀ᵐ x ∂ν, 0 < κ x)
    {L : (E → ℝ) → (E → ℝ)} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {f g : E → ℝ}
    (hsym : ∫ x, L f x * g x ∂ν = -ℰ f g) :
    ∫ x, (κ x * L f x) * g x ∂(timeChangedMeasure ν κ) = -ℰ f g := by
  rw [integral_timeChangedMeasure hκm (hκpos.mono fun _ h ↦ h.le)]
  refine (integral_congr_ae (hκpos.mono fun _ hx ↦ ?_)).trans hsym
  simp only [smul_eq_mul]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
/-- Weighted *super-Poincaré inequality*: `∫ f² dμ ≤ r ℰ f f + β r (∫ |f| ψ dμ)²`. -/
def SatisfiesSuperPoincare (μ : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (𝒟 : Set (E → ℝ)) (ψ : E → ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ r > 0, ∀ f ∈ 𝒟, ∫ x, f x ^ 2 ∂μ ≤ r * ℰ f f + β r * (∫ x, |f x| * ψ x ∂μ) ^ 2
/-- Local *super-Poincaré inequality* on `U`: `∫_U f² dν ≤ r ℰ f f + β r (∫_U |f| dν)²`. -/
def SatisfiesLocalSuperPoincare (ν : Measure E) (ℰ : (E → ℝ) → (E → ℝ) → ℝ)
    (𝒟 : Set (E → ℝ)) (U : Set E) (β : ℝ → ℝ) : Prop :=
  ∀ r > 0, ∀ f ∈ 𝒟, ∫ x in U, f x ^ 2 ∂ν ≤ r * ℰ f f + β r * (∫ x in U, |f x| ∂ν) ^ 2
section SuperPoincareAPI
variable {μ ν : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {𝒟 𝒟₁ 𝒟₂ : Set (E → ℝ)}
  {U : Set E} {ψ : E → ℝ} {β β₁ β₂ : ℝ → ℝ}
@[simp, grind =] theorem satisfiesSuperPoincare_iff : SatisfiesSuperPoincare μ ℰ 𝒟 ψ β ↔
    ∀ r > 0, ∀ f ∈ 𝒟, ∫ x, f x ^ 2 ∂μ ≤ r * ℰ f f + β r * (∫ x, |f x| * ψ x ∂μ) ^ 2 := Iff.rfl
@[simp, grind =] theorem satisfiesLocalSuperPoincare_iff : SatisfiesLocalSuperPoincare ν ℰ 𝒟 U β ↔
    ∀ r > 0, ∀ f ∈ 𝒟, ∫ x in U, f x ^ 2 ∂ν ≤ r * ℰ f f + β r * (∫ x in U, |f x| ∂ν) ^ 2 := Iff.rfl
theorem satisfiesLocalSuperPoincare_iff_superPoincare_restrict :
    SatisfiesLocalSuperPoincare ν ℰ 𝒟 U β ↔
      SatisfiesSuperPoincare (ν.restrict U) ℰ 𝒟 (fun _ ↦ 1) β := by
  simp [satisfiesLocalSuperPoincare_iff, satisfiesSuperPoincare_iff]
theorem SatisfiesSuperPoincare.mono_beta (h : SatisfiesSuperPoincare μ ℰ 𝒟 ψ β₁)
    (hβ : ∀ r > 0, β₁ r ≤ β₂ r) : SatisfiesSuperPoincare μ ℰ 𝒟 ψ β₂ :=
  fun r hr f hf ↦ (h r hr f hf).trans (by gcongr; exact hβ r hr)
theorem SatisfiesSuperPoincare.mono_domain (h : SatisfiesSuperPoincare μ ℰ 𝒟₂ ψ β)
    (h𝒟 : 𝒟₁ ⊆ 𝒟₂) : SatisfiesSuperPoincare μ ℰ 𝒟₁ ψ β := fun r hr f hf ↦ h r hr f (h𝒟 hf)
end SuperPoincareAPI

private lemma setIntegral_abs_le_weighted_timeChanged {ν : Measure E} {κ ψ : E → ℝ} {U : Set E}
    {C : ℝ} (hU : MeasurableSet U) (hκm : AEMeasurable κ ν) (hκpos : ∀ᵐ x ∂ν, 0 < κ x)
    (hψnn : ∀ᵐ x ∂ν, 0 ≤ ψ x) (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂(ν.restrict U), κ x ≤ C * ψ x)
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f ν)
    (hfψ_int : Integrable (fun x ↦ |f x| * ψ x) (timeChangedMeasure ν κ)) :
    (∫ x in U, |f x| ∂ν) ^ 2 ≤ C ^ 2 * (∫ x, |f x| * ψ x ∂(timeChangedMeasure ν κ)) ^ 2 := by
  have hκnn := hκpos.mono fun _ h ↦ h.le
  have hψnn_tc : ∀ᵐ x ∂(timeChangedMeasure ν κ), 0 ≤ ψ x :=
    (timeChangedMeasure_absolutelyContinuous ν κ).ae_le hψnn
  have hfψ_int_ν := (integrable_timeChangedMeasure_iff hκm hκnn).1 hfψ_int
  have hpt : ∀ᵐ x ∂(ν.restrict U), |f x| ≤ C * ((κ x)⁻¹ * (|f x| * ψ x)) := by
    filter_upwards [ae_restrict_of_ae hκpos, hC] with x hxpos hxC
    have h1 := mul_le_mul_of_nonneg_left hxC (inv_nonneg.2 hxpos.le)
    rw [inv_mul_cancel₀ hxpos.ne'] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (f x))]
  have hle1 : ∫ x in U, |f x| ∂ν ≤ C * ∫ x in U, |f x| * ψ x ∂(timeChangedMeasure ν κ) := by
    rw [restrict_timeChangedMeasure ν κ hU,
      integral_timeChangedMeasure hκm.restrict (ae_restrict_of_ae hκnn)]
    simp only [smul_eq_mul, ← integral_const_mul]
    exact integral_mono_ae ((hfψ_int_ν.integrableOn.const_mul C).mono' hf_meas.restrict.norm
      (hpt.mono fun _ hx ↦ by simpa [Real.norm_eq_abs, abs_abs] using hx))
      (hfψ_int_ν.integrableOn.const_mul C) hpt
  have hle := hle1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := U) hfψ_int
    (hψnn_tc.mono fun _ hx ↦ mul_nonneg (abs_nonneg _) hx)) hC0)
  exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hle 2).trans_eq (by ring)

section SingleSetTransfer
variable {ν : Measure E} {κ ω : E → ℝ} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {𝒟 : Set (E → ℝ)}
  {U : Set E} {β_loc : ℝ → ℝ} {Φ : ℝ≥0 → ℝ≥0∞} {c M ε tail : ℝ}
  (hU : MeasurableSet U) (hκm : AEMeasurable κ ν) (hκnn : ∀ᵐ x ∂ν, 0 ≤ κ x) (hM0 : 0 ≤ M)
  (hM : ∀ᵐ x ∂(ν.restrict U), (κ x)⁻¹ ≤ M) (hloc : SatisfiesLocalSuperPoincare ν ℰ 𝒟 U β_loc)
include hU hκm hκnn hM0 hM hloc

private lemma integral_sq_timeChanged_le_of_tail {f : E → ℝ} (hf : f ∈ 𝒟)
    (hf_int : IntegrableOn (fun x ↦ f x ^ 2) U ν) {s : ℝ} (hs : 0 < s)
    (hint_Uc : IntegrableOn (fun x ↦ f x ^ 2) Uᶜ (timeChangedMeasure ν κ))
    (hUc : ∫ x in Uᶜ, f x ^ 2 ∂(timeChangedMeasure ν κ) ≤ tail * ℰ f f) :
    ∫ x, f x ^ 2 ∂(timeChangedMeasure ν κ) ≤
      (s * M + tail) * ℰ f f + (β_loc s * M) * (∫ x in U, |f x| ∂ν) ^ 2 := by
  have hκnn_U := ae_restrict_of_ae (s := U) hκnn
  have hdom : Integrable (fun x ↦ (κ x)⁻¹ * f x ^ 2) (ν.restrict U) :=
    (hf_int.const_mul M).mono'
      (hκm.restrict.inv.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (hκnn_U.and hM |>.mono fun _ ⟨hx0, hxM⟩ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hx0) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hxM (sq_nonneg _))
  have hint_U : IntegrableOn (fun x ↦ f x ^ 2) U (timeChangedMeasure ν κ) := by
    rwa [IntegrableOn, restrict_timeChangedMeasure ν κ hU,
      integrable_timeChangedMeasure_iff hκm.restrict hκnn_U]
  have hU_bound : ∫ x in U, f x ^ 2 ∂(timeChangedMeasure ν κ) ≤
      (s * M) * ℰ f f + (β_loc s * M) * (∫ x in U, |f x| ∂ν) ^ 2 := by
    rw [restrict_timeChangedMeasure ν κ hU, integral_timeChangedMeasure hκm.restrict hκnn_U]
    have h1 := (integral_mono_ae hdom (hf_int.const_mul M)
      (hM.mono fun _ hxM ↦ mul_le_mul_of_nonneg_right hxM (sq_nonneg _))).trans_eq
        (integral_const_mul M _)
    simp only [smul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left (hloc s hs f hf) hM0]
  linarith [integral_add_compl hU (by simpa [union_compl_self] using hint_U.union hint_Uc)]

/-- **Single-set Orlicz–Sobolev time-change bound**. -/
theorem integral_sq_timeChangedMeasure_le_of_orlicz (hΦ : IsYoungFunction Φ) (hc : 0 ≤ c)
    (hdual_lt : eOrliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict Uᶜ) < ∞) {f : E → ℝ} (hf : f ∈ 𝒟)
    (hf_meas : AEStronglyMeasurable f ν) (hf_int_U : IntegrableOn (fun x ↦ f x ^ 2) U ν)
    (hℰ0 : 0 ≤ ℰ f f) (hos : eLuxemburgNorm Φ (fun x ↦ f x ^ 2) ν ≤ ENNReal.ofReal (c * ℰ f f))
    {s : ℝ} (hs : 0 < s) :
    ∫ x, f x ^ 2 ∂(timeChangedMeasure ν κ) ≤
      (s * M + c * orliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict Uᶜ)) * ℰ f f +
        (β_loc s * M) * (∫ x in U, |f x| ∂ν) ^ 2 := by
  have hlux_Uc := (eLuxemburgNorm_restrict_le Φ (fun x ↦ f x ^ 2) ν Uᶜ).trans hos
  obtain ⟨hint_prod, hholder⟩ := integral_abs_mul_le_luxemburg_mul_orliczDualNorm hΦ
    (f := fun x ↦ f x ^ 2) (g := fun x ↦ (κ x)⁻¹) (hf_meas.pow 2).restrict
    hκm.inv.aestronglyMeasurable.restrict (hlux_Uc.trans_lt ENNReal.ofReal_lt_top) hdual_lt
  have hκnn_Uc := ae_restrict_of_ae (s := Uᶜ) hκnn
  refine integral_sq_timeChanged_le_of_tail hU hκm hκnn hM0 hM hloc hf hf_int_U hs
    (by rw [IntegrableOn, restrict_timeChangedMeasure ν κ hU.compl,
          integrable_timeChangedMeasure_iff hκm.restrict hκnn_Uc]
        exact hint_prod.congr (ae_of_all _ fun _ ↦ by simp only [smul_eq_mul]; ring)) ?_
  have heq : ∫ x in Uᶜ, f x ^ 2 ∂(timeChangedMeasure ν κ) =
      ∫ x in Uᶜ, |f x ^ 2 * (κ x)⁻¹| ∂ν := by
    rw [restrict_timeChangedMeasure ν κ hU.compl, integral_timeChangedMeasure hκm.restrict hκnn_Uc]
    exact integral_congr_ae (hκnn_Uc.mono fun _ hx ↦ by
      dsimp only
      rw [smul_eq_mul, mul_comm, abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hx))])
  exact (heq ▸ hholder.trans (mul_le_mul_of_nonneg_right
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hlux_Uc).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hc hℰ0)))
    (orliczDualNorm_nonneg _ _ _))).trans_eq (by ring)

/-- **Single-set factor-2 Luxemburg–Luxemburg Orlicz–Sobolev time-change bound**. -/
theorem integral_sq_timeChangedMeasure_le_of_orlicz_luxemburg (hΦ : IsYoungFunction Φ) (hc : 0 ≤ c)
    (hlux_lt : eLuxemburgNorm (youngComplement Φ) (fun x ↦ (κ x)⁻¹) (ν.restrict Uᶜ) < ∞)
    {f : E → ℝ} (hf : f ∈ 𝒟) (hf_meas : AEStronglyMeasurable f ν)
    (hf_int_U : IntegrableOn (fun x ↦ f x ^ 2) U ν) (hℰ0 : 0 ≤ ℰ f f)
    (hos : eLuxemburgNorm Φ (fun x ↦ f x ^ 2) ν ≤ ENNReal.ofReal (c * ℰ f f))
    {s : ℝ} (hs : 0 < s) :
    ∫ x, f x ^ 2 ∂(timeChangedMeasure ν κ) ≤
      (s * M + 2 * c *
        (eLuxemburgNorm (youngComplement Φ) (fun x ↦ (κ x)⁻¹) (ν.restrict Uᶜ)).toReal) * ℰ f f +
        (β_loc s * M) * (∫ x in U, |f x| ∂ν) ^ 2 := by
  have hcomp := eOrliczDualNorm_le_two_mul_eLuxemburgNorm_youngComplement (μ := ν.restrict Uᶜ)
    (g := fun x ↦ (κ x)⁻¹) hΦ (hκm.inv.aestronglyMeasurable.restrict (s := Uᶜ))
  have htwo_lt : 2 * eLuxemburgNorm (youngComplement Φ) (fun x ↦ (κ x)⁻¹) (ν.restrict Uᶜ) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top hlux_lt
  have hdual_le : orliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict Uᶜ) ≤
      2 * (eLuxemburgNorm (youngComplement Φ) (fun x ↦ (κ x)⁻¹) (ν.restrict Uᶜ)).toReal := by
    simpa [orliczDualNorm_def, ENNReal.toReal_mul] using ENNReal.toReal_mono htwo_lt.ne hcomp
  refine (integral_sq_timeChangedMeasure_le_of_orlicz hU hκm hκnn hM0 hM hloc hΦ hc
    (hcomp.trans_lt htwo_lt) hf hf_meas hf_int_U hℰ0 hos hs).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hdual_le hc]

/-- **Single-set Hardy-type time-change bound**. -/
theorem integral_sq_timeChangedMeasure_le_of_hardy (hωnn : ∀ᵐ x ∂ν, 0 ≤ ω x) (hε0 : 0 ≤ ε)
    (hε : ∀ᵐ x ∂(ν.restrict Uᶜ), (κ x)⁻¹ ≤ ε * ω x) {f : E → ℝ} (hf : f ∈ 𝒟)
    (hf_meas : AEStronglyMeasurable f ν) (hf_int_U : IntegrableOn (fun x ↦ f x ^ 2) U ν)
    (hfω_int : Integrable (fun x ↦ f x ^ 2 * ω x) ν)
    (hhardy : ∫ x, f x ^ 2 * ω x ∂ν ≤ c * ℰ f f) {s : ℝ} (hs : 0 < s) :
    ∫ x, f x ^ 2 ∂(timeChangedMeasure ν κ) ≤
      (s * M + c * ε) * ℰ f f + (β_loc s * M) * (∫ x in U, |f x| ∂ν) ^ 2 := by
  have hκnn_Uc := ae_restrict_of_ae (s := Uᶜ) hκnn
  have hpt : ∀ᵐ x ∂(ν.restrict Uᶜ), (κ x)⁻¹ * f x ^ 2 ≤ ε * (f x ^ 2 * ω x) :=
    hε.mono fun _ hxε ↦ (mul_le_mul_of_nonneg_right hxε (sq_nonneg _)).trans_eq (by ring)
  have hdom_Uc : Integrable (fun x ↦ (κ x)⁻¹ * f x ^ 2) (ν.restrict Uᶜ) :=
    (hfω_int.integrableOn.const_mul ε).mono'
      (hκm.restrict.inv.aestronglyMeasurable.mul (hf_meas.pow 2).restrict)
      (hκnn_Uc.and hpt |>.mono fun _ ⟨hx0, h⟩ ↦ by
        rwa [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hx0) (sq_nonneg _))])
  refine integral_sq_timeChanged_le_of_tail hU hκm hκnn hM0 hM hloc hf hf_int_U hs
    (by rwa [IntegrableOn, restrict_timeChangedMeasure ν κ hU.compl,
      integrable_timeChangedMeasure_iff hκm.restrict hκnn_Uc]) ?_
  rw [restrict_timeChangedMeasure ν κ hU.compl, integral_timeChangedMeasure hκm.restrict hκnn_Uc]
  have h1 := (integral_mono_ae hdom_Uc (hfω_int.integrableOn.const_mul ε) hpt).trans_eq
    (integral_const_mul ε _)
  have h2 := setIntegral_le_integral (s := Uᶜ) hfω_int
    (hωnn.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) hx)
  simp only [smul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left (h2.trans hhardy) hε0]
end SingleSetTransfer

section GlobalTransfer
variable {ν : Measure E} {κ ψ : E → ℝ} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {𝒟 : Set (E → ℝ)}
  {U : ℝ → Set E} {β_loc : ℝ → ℝ → ℝ} {M C : ℝ → ℝ} {c : ℝ}
  (hU : ∀ R, MeasurableSet (U R)) (hκm : AEMeasurable κ ν) (hκpos : ∀ᵐ x ∂ν, 0 < κ x)
  (hψnn : ∀ᵐ x ∂ν, 0 ≤ ψ x) (hM0 : ∀ R, 0 ≤ M R) (hC0 : ∀ R, 0 ≤ C R)
  (hC : ∀ R, ∀ᵐ x ∂(ν.restrict (U R)), κ x ≤ C R * ψ x) (hβ0 : ∀ R, ∀ s > 0, 0 ≤ β_loc s R)
include hU hκm hκpos hψnn hM0 hC0 hC hβ0

private lemma global_superPoincare_of_split {ρ : ℝ → ℝ}
    (hstep : ∀ r > 0, ∀ f ∈ 𝒟, AEStronglyMeasurable f ν ∧
      Integrable (fun x ↦ |f x| * ψ x) (timeChangedMeasure ν κ) ∧ 0 ≤ ℰ f f ∧
      ∃ tail ≤ r / 2, ∫ x, f x ^ 2 ∂(timeChangedMeasure ν κ) ≤
        (r / (2 * max (M (ρ r)) 1) * M (ρ r) + tail) * ℰ f f +
          (β_loc (r / (2 * max (M (ρ r)) 1)) (ρ r) * M (ρ r)) * (∫ x in U (ρ r), |f x| ∂ν) ^ 2) :
    SatisfiesSuperPoincare (timeChangedMeasure ν κ) ℰ 𝒟 ψ
      (fun r ↦ β_loc (r / (2 * max (M (ρ r)) 1)) (ρ r) * M (ρ r) * C (ρ r) ^ 2) := by
  intro r hr f hf; obtain ⟨hf_meas, hfψ_int, hℰ0, tail, htail, hbound⟩ := hstep r hr f hf
  set R : ℝ := ρ r; set M_R : ℝ := max (M R) 1; set s : ℝ := r / (2 * M_R)
  have hMR_pos : 0 < M_R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs : 0 < s := div_pos hr (by positivity)
  have hsM : s * M R ≤ r / 2 := (mul_le_mul_of_nonneg_left (show M R ≤ M_R from le_max_left _ _)
    hs.le).trans_eq (by dsimp only [s]; field_simp [hMR_pos.ne'])
  have hterm1 := mul_le_mul_of_nonneg_right (by linarith : s * M R + tail ≤ r) hℰ0
  have hterm2 := mul_le_mul_of_nonneg_left
    (setIntegral_abs_le_weighted_timeChanged (hU R) hκm hκpos hψnn (hC0 R) (hC R) hf_meas hfψ_int)
    (mul_nonneg (hβ0 R s hs) (hM0 R))
  linarith

variable (hM : ∀ R, ∀ᵐ x ∂(ν.restrict (U R)), (κ x)⁻¹ ≤ M R)
  (hloc : ∀ R, SatisfiesLocalSuperPoincare ν ℰ 𝒟 (U R) (fun s ↦ β_loc s R))
include hM hloc

section Orlicz
variable {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hc : 0 < c)
  (hdom : ∀ f ∈ 𝒟, AEStronglyMeasurable f ν ∧ (∀ R, IntegrableOn (fun x ↦ f x ^ 2) (U R) ν) ∧
    Integrable (fun x ↦ |f x| * ψ x) (timeChangedMeasure ν κ) ∧ 0 ≤ ℰ f f ∧
    eLuxemburgNorm Φ (fun x ↦ f x ^ 2) ν ≤ ENNReal.ofReal (c * ℰ f f))
include hΦ hc hdom

/-- **Global time-change super-Poincaré transfer via Orlicz–Sobolev inequalities**. -/
theorem satisfiesSuperPoincare_timeChanged_of_orlicz {ρ : ℝ → ℝ}
    (hρ : ∀ r > 0, eOrliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict (U (ρ r))ᶜ) ≤
      ENNReal.ofReal (r / (2 * c))) :
    SatisfiesSuperPoincare (timeChangedMeasure ν κ) ℰ 𝒟 ψ
      (fun r ↦ β_loc (r / (2 * max (M (ρ r)) 1)) (ρ r) * M (ρ r) * C (ρ r) ^ 2) := by
  refine global_superPoincare_of_split hU hκm hκpos hψnn hM0 hC0 hC hβ0 fun r hr f hf ↦ ?_
  obtain ⟨hf_meas, hf_int_U, hfψ_int, hℰ0, hos⟩ := hdom f hf
  have hMR_pos : 0 < max (M (ρ r)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdual_real : orliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict (U (ρ r))ᶜ) ≤ r / (2 * c) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hρ r hr)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hr.le (by positivity)))
  exact ⟨hf_meas, hfψ_int, hℰ0, c * orliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict (U (ρ r))ᶜ),
    (mul_le_mul_of_nonneg_left hdual_real hc.le).trans_eq (by field_simp [hc.ne']),
    integral_sq_timeChangedMeasure_le_of_orlicz (hU (ρ r)) hκm (hκpos.mono fun _ h ↦ h.le)
      (hM0 (ρ r)) (hM (ρ r)) (hloc (ρ r)) hΦ hc.le ((hρ r hr).trans_lt ENNReal.ofReal_lt_top)
      hf hf_meas (hf_int_U (ρ r)) hℰ0 hos (div_pos hr (by positivity))⟩

/-- **Global time-change super-Poincaré transfer via complementary Luxemburg norms**. -/
theorem satisfiesSuperPoincare_timeChangedMeasure_of_orlicz_luxemburg {ρ : ℝ → ℝ}
    (hρ_lt : ∀ r > 0, eLuxemburgNorm (youngComplement Φ) (fun x ↦ (κ x)⁻¹)
      (ν.restrict (U (ρ r))ᶜ) < ∞)
    (hρ : ∀ r > 0, 2 * c * (eLuxemburgNorm (youngComplement Φ) (fun x ↦ (κ x)⁻¹)
      (ν.restrict (U (ρ r))ᶜ)).toReal ≤ r / 2) :
    SatisfiesSuperPoincare (timeChangedMeasure ν κ) ℰ 𝒟 ψ
      (fun r ↦ β_loc (r / (2 * max (M (ρ r)) 1)) (ρ r) * M (ρ r) * C (ρ r) ^ 2) := by
  refine global_superPoincare_of_split hU hκm hκpos hψnn hM0 hC0 hC hβ0 fun r hr f hf ↦ ?_
  obtain ⟨hf_meas, hf_int_U, hfψ_int, hℰ0, hos⟩ := hdom f hf
  have hMR_pos : 0 < max (M (ρ r)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨hf_meas, hfψ_int, hℰ0,
    2 * c * (eLuxemburgNorm (youngComplement Φ) (fun x ↦ (κ x)⁻¹) (ν.restrict (U (ρ r))ᶜ)).toReal,
    hρ r hr, integral_sq_timeChangedMeasure_le_of_orlicz_luxemburg (hU (ρ r)) hκm
      (hκpos.mono fun _ h ↦ h.le) (hM0 (ρ r)) (hM (ρ r)) (hloc (ρ r)) hΦ hc.le (hρ_lt r hr)
      hf hf_meas (hf_int_U (ρ r)) hℰ0 hos (div_pos hr (by positivity))⟩

/-- Asymptotic existence form of `satisfiesSuperPoincare_timeChanged_of_orlicz`. -/
theorem exists_satisfiesSuperPoincare_timeChanged_of_orlicz_tendsto
    (htend : Tendsto (fun R ↦ eOrliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict (U R)ᶜ))
      atTop (𝓝 0)) :
    ∃ β : ℝ → ℝ, SatisfiesSuperPoincare (timeChangedMeasure ν κ) ℰ 𝒟 ψ β := by
  classical
  have hex : ∀ r > 0, ∃ R, eOrliczDualNorm Φ (fun x ↦ (κ x)⁻¹) (ν.restrict (U R)ᶜ) ≤
      ENNReal.ofReal (r / (2 * c)) := fun r hr ↦
    let ⟨R, hR⟩ := (htend.eventually (Iio_mem_nhds
      (ENNReal.ofReal_pos.2 (div_pos hr (mul_pos two_pos hc))))).exists; ⟨R, hR.le⟩
  exact ⟨_, satisfiesSuperPoincare_timeChanged_of_orlicz
    (ρ := fun r ↦ if hr : 0 < r then (hex r hr).choose else 0)
    hU hκm hκpos hψnn hM0 hC0 hC hβ0 hM hloc hΦ hc hdom fun r hr ↦ by
      simpa only [dite_eq_left hr] using (hex r hr).choose_spec⟩
end Orlicz

section Hardy
variable {ω : E → ℝ} {δ : ℝ → ℝ} (hωnn : ∀ᵐ x ∂ν, 0 ≤ ω x) (hδ0 : ∀ R, 0 ≤ δ R)
  (hδ : ∀ R, ∀ᵐ x ∂(ν.restrict (U R)ᶜ), (κ x)⁻¹ ≤ δ R * ω x)
  (hdom : ∀ f ∈ 𝒟, AEStronglyMeasurable f ν ∧ (∀ R, IntegrableOn (fun x ↦ f x ^ 2) (U R) ν) ∧
    Integrable (fun x ↦ |f x| * ψ x) (timeChangedMeasure ν κ) ∧
    Integrable (fun x ↦ f x ^ 2 * ω x) ν ∧ 0 ≤ ℰ f f ∧ ∫ x, f x ^ 2 * ω x ∂ν ≤ c * ℰ f f)
include hωnn hδ0 hδ hdom

/-- **Global time-change super-Poincaré transfer via Hardy-type inequalities**. -/
theorem satisfiesSuperPoincare_timeChanged_of_hardy {ρ : ℝ → ℝ}
    (hρ : ∀ r > 0, c * δ (ρ r) ≤ r / 2) :
    SatisfiesSuperPoincare (timeChangedMeasure ν κ) ℰ 𝒟 ψ
      (fun r ↦ β_loc (r / (2 * max (M (ρ r)) 1)) (ρ r) * M (ρ r) * C (ρ r) ^ 2) := by
  refine global_superPoincare_of_split hU hκm hκpos hψnn hM0 hC0 hC hβ0 fun r hr f hf ↦ ?_
  obtain ⟨hf_meas, hf_int_U, hfψ_int, hfω_int, hℰ0, hhardy⟩ := hdom f hf
  have hMR_pos : 0 < max (M (ρ r)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨hf_meas, hfψ_int, hℰ0, c * δ (ρ r), hρ r hr,
    integral_sq_timeChangedMeasure_le_of_hardy (hU (ρ r)) hκm (hκpos.mono fun _ h ↦ h.le)
      (hM0 (ρ r)) (hM (ρ r)) (hloc (ρ r)) hωnn (hδ0 (ρ r)) (hδ (ρ r))
      hf hf_meas (hf_int_U (ρ r)) hfω_int hhardy (div_pos hr (by positivity))⟩

/-- Asymptotic existence form of `satisfiesSuperPoincare_timeChanged_of_hardy`. -/
theorem exists_satisfiesSuperPoincare_timeChanged_of_hardy_tendsto (hc : 0 < c)
    (htend : Tendsto δ atTop (𝓝 0)) :
    ∃ β : ℝ → ℝ, SatisfiesSuperPoincare (timeChangedMeasure ν κ) ℰ 𝒟 ψ β := by
  classical
  have hex : ∀ r > 0, ∃ R, c * δ R ≤ r / 2 := fun r hr ↦
    let ⟨R, hR⟩ := (htend.eventually (Iio_mem_nhds (div_pos hr (mul_pos two_pos hc)))).exists
    ⟨R, (mul_le_mul_of_nonneg_left hR.le hc.le).trans_eq (by field_simp [hc.ne'])⟩
  exact ⟨_, satisfiesSuperPoincare_timeChanged_of_hardy
    (ρ := fun r ↦ if hr : 0 < r then (hex r hr).choose else 0)
    hU hκm hκpos hψnn hM0 hC0 hC hβ0 hM hloc hωnn hδ0 hδ hdom fun r hr ↦ by
      simpa only [dite_eq_left hr] using (hex r hr).choose_spec⟩
end Hardy
end GlobalTransfer
end TimeChangedDirichlet

section UltracontractivityIntegral
/-- Generalized inverse `sInf {s > 0 | r ≤ g s}` for monotone functions on `(0, ∞)`. -/
def genMonoInv (g : ℝ → ℝ) (r : ℝ) : ℝ := sInf {s : ℝ | 0 < s ∧ r ≤ g s}
/-- Generalized inverse `sInf {s > 0 | g s ≤ r}` for antitone functions on `(0, ∞)`. -/
def genAntiInv (g : ℝ → ℝ) (r : ℝ) : ℝ := sInf {s : ℝ | 0 < s ∧ g s ≤ r}
section GenInvAPI
section Explicit
variable (g : ℝ → ℝ) (r : ℝ)
theorem genMonoInv_def : genMonoInv g r = sInf {s : ℝ | 0 < s ∧ r ≤ g s} := rfl
theorem genAntiInv_def : genAntiInv g r = sInf {s : ℝ | 0 < s ∧ g s ≤ r} := rfl
theorem genMonoInv_nonneg : 0 ≤ genMonoInv g r := Real.sInf_nonneg fun _ h ↦ h.1.le
theorem genAntiInv_nonneg : 0 ≤ genAntiInv g r := Real.sInf_nonneg fun _ h ↦ h.1.le
end Explicit
variable {g g₁ g₂ : ℝ → ℝ} {r r₁ r₂ s t : ℝ}
theorem genMonoInv_le (hs : 0 < s) (h : r ≤ g s) : genMonoInv g r ≤ s :=
  csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨hs, h⟩
theorem genAntiInv_le (hs : 0 < s) (h : g s ≤ r) : genAntiInv g r ≤ s :=
  csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨hs, h⟩
theorem le_genMonoInv (hne : {s : ℝ | 0 < s ∧ r ≤ g s}.Nonempty) (h : ∀ s > 0, r ≤ g s → t ≤ s) :
    t ≤ genMonoInv g r := le_csInf hne fun s hs ↦ h s hs.1 hs.2
theorem le_genAntiInv (hne : {s : ℝ | 0 < s ∧ g s ≤ r}.Nonempty) (h : ∀ s > 0, g s ≤ r → t ≤ s) :
    t ≤ genAntiInv g r := le_csInf hne fun s hs ↦ h s hs.1 hs.2
theorem genMonoInv_mono (hr : r₁ ≤ r₂) (hne : {s : ℝ | 0 < s ∧ r₂ ≤ g s}.Nonempty) :
    genMonoInv g r₁ ≤ genMonoInv g r₂ :=
  csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ hne fun _ h ↦ ⟨h.1, hr.trans h.2⟩
theorem genAntiInv_anti (hr : r₁ ≤ r₂) (hne : {s : ℝ | 0 < s ∧ g s ≤ r₁}.Nonempty) :
    genAntiInv g r₂ ≤ genAntiInv g r₁ :=
  csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ hne fun _ h ↦ ⟨h.1, h.2.trans hr⟩
theorem genAntiInv_le_genAntiInv_of_le (hg : ∀ s > 0, g₁ s ≤ g₂ s)
    (hne : {s : ℝ | 0 < s ∧ g₂ s ≤ r}.Nonempty) : genAntiInv g₁ r ≤ genAntiInv g₂ r :=
  csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ hne fun s hs ↦ ⟨hs.1, (hg s hs.1).trans hs.2⟩
theorem genAntiInv_congr (hg : ∀ s > 0, g₁ s = g₂ s) : genAntiInv g₁ r = genAntiInv g₂ r := by
  simp only [genAntiInv_def]; congr 1; ext s; exact and_congr_right fun hs ↦ by rw [hg s hs]
theorem le_of_genMonoInv_lt (hg : MonotoneOn g (Ioi 0))
    (hne : {t : ℝ | 0 < t ∧ r ≤ g t}.Nonempty) (hlt : genMonoInv g r < s) : r ≤ g s :=
  let ⟨_, ⟨ht0, hrt⟩, hts⟩ := exists_lt_of_csInf_lt hne hlt
  hrt.trans (hg ht0 (ht0.trans hts) hts.le)
theorem le_of_genAntiInv_lt (hg : AntitoneOn g (Ioi 0))
    (hne : {t : ℝ | 0 < t ∧ g t ≤ r}.Nonempty) (hlt : genAntiInv g r < s) : g s ≤ r :=
  let ⟨_, ⟨ht0, htr⟩, hts⟩ := exists_lt_of_csInf_lt hne hlt
  (hg ht0 (ht0.trans hts) hts.le).trans htr
private lemma genAntiInv_eq_of_iff {v : ℝ} (hv : 0 < v) (hiff : ∀ s > 0, g s ≤ r ↔ v ≤ s) :
    genAntiInv g r = v :=
  le_antisymm (genAntiInv_le hv ((hiff v hv).2 le_rfl))
    (le_genAntiInv ⟨v, hv, (hiff v hv).2 le_rfl⟩ fun s hs hle ↦ (hiff s hs).1 hle)
end GenInvAPI

/-- **Wang's ultracontractivity integral criterion**: `∃ c > 0`, `genAntiInv β r / r` is integrable
on `(c, ∞)`. -/
def SatisfiesUltracontractivityIntegral (β : ℝ → ℝ) : Prop :=
  ∃ c > 0, IntegrableOn (fun r ↦ genAntiInv β r / r) (Ioi c) volume
@[simp, grind =] theorem satisfiesUltracontractivityIntegral_iff {β : ℝ → ℝ} :
    SatisfiesUltracontractivityIntegral β ↔
      ∃ c > 0, IntegrableOn (fun r ↦ genAntiInv β r / r) (Ioi c) volume := Iff.rfl

private lemma aestronglyMeasurable_genAntiInv_Ioi (β : ℝ → ℝ) {c : ℝ} (hc : β 1 ≤ c) :
    AEStronglyMeasurable (genAntiInv β) (volume.restrict (Ioi c)) :=
  (show Antitone (fun r ↦ genAntiInv β (max r c)) from fun _ _ hxy ↦
    genAntiInv_anti (max_le_max_right c hxy) ⟨1, zero_lt_one, hc.trans (le_max_right _ c)⟩
  ).measurable.aestronglyMeasurable.congr <|
    (ae_restrict_mem measurableSet_Ioi).mono fun _ (hr : c < _) ↦ by simp [max_eq_left hr.le]

/-- **Domination comparison for Wang's ultracontractivity integral**. -/
theorem satisfiesUltracontractivityIntegral_of_le {β₁ β₂ : ℝ → ℝ}
    (hβ : ∀ s > 0, β₁ s ≤ β₂ s) (h₂ : SatisfiesUltracontractivityIntegral β₂) :
    SatisfiesUltracontractivityIntegral β₁ := by
  obtain ⟨c, hc0, hint⟩ := h₂; set c' : ℝ := max c (β₂ 1)
  have hc'0 : 0 < c' := hc0.trans_le (le_max_left _ _)
  refine ⟨c', hc'0, (hint.mono_set (Ioi_subset_Ioi (le_max_left _ _))).mono'
    (((aestronglyMeasurable_genAntiInv_Ioi β₁
      ((hβ 1 zero_lt_one).trans (le_max_right _ _))).mul
      aestronglyMeasurable_id.aemeasurable.inv.aestronglyMeasurable).congr
      (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm))
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : c' < r) ↦ ?_)⟩
  rw [Real.norm_of_nonneg (div_nonneg (genAntiInv_nonneg β₁ r) (hc'0.trans hr).le)]
  exact div_le_div_of_nonneg_right (genAntiInv_le_genAntiInv_of_le hβ
    ⟨1, zero_lt_one, (le_max_right c (β₂ 1)).trans hr.le⟩) (hc'0.trans hr).le

/-- Exact evaluation of `genAntiInv` for a negative power law `s ↦ c * s ^ (-p)`. -/
theorem genAntiInv_rpow {c p r : ℝ} (hc : 0 < c) (hp : 0 < p) (hr : 0 < r) :
    genAntiInv (fun s ↦ c * s ^ (-p)) r = (c / r) ^ (1 / p) :=
  genAntiInv_eq_of_iff (Real.rpow_pos_of_pos (div_pos hc hr) _) fun s hs ↦ by
    rw [show c * s ^ (-p) ≤ r ↔ c / r ≤ s ^ p by
      rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hs p),
        div_le_iff₀ hr, mul_comm], one_div, Real.rpow_inv_le_iff_of_pos (div_pos hc hr).le hs.le hp]

/-- **Power-law ultracontractivity convergence**: `β(r) = c * r ^ (-p)` (`c, p > 0`). -/
theorem satisfiesUltracontractivityIntegral_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    SatisfiesUltracontractivityIntegral (fun r ↦ c * r ^ (-p)) :=
  ⟨1, zero_lt_one, ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 1 / p))
    (by linarith [div_pos zero_lt_one hp]) zero_lt_one).const_mul (c ^ (1 / p))).congr <|
    (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 1 < r) ↦ by
      have hr0 : 0 < r := zero_lt_one.trans hr; dsimp only
      rw [genAntiInv_rpow hc hp hr0, Real.div_rpow hc.le hr0.le, div_div,
        ← Real.rpow_add_one hr0.ne', Real.rpow_neg hr0.le, ← div_eq_mul_inv, add_comm]⟩

/-- Exact evaluation of `genAntiInv` for `s ↦ c * exp (c' * s ^ (-q))` (`c < r`). -/
theorem genAntiInv_exp_rpow {c c' q r : ℝ} (hc : 0 < c) (hc' : 0 < c') (hq : 0 < q) (hr : c < r) :
    genAntiInv (fun s ↦ c * Real.exp (c' * s ^ (-q))) r = (c' / Real.log (r / c)) ^ (1 / q) := by
  have hlog : 0 < Real.log (r / c) := Real.log_pos ((one_lt_div hc).2 hr)
  have hfrac : 0 < c' / Real.log (r / c) := div_pos hc' hlog
  refine genAntiInv_eq_of_iff (Real.rpow_pos_of_pos hfrac _) fun s hs ↦ ?_
  rw [show c * Real.exp (c' * s ^ (-q)) ≤ r ↔ c' * s ^ (-q) ≤ Real.log (r / c) by
    rw [← le_div_iff₀' hc, Real.le_log_iff_exp_le (div_pos (hc.trans hr) hc)],
    show c' * s ^ (-q) ≤ Real.log (r / c) ↔ c' / Real.log (r / c) ≤ s ^ q by
      rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hs q),
        div_le_iff₀ hlog, mul_comm], one_div, Real.rpow_inv_le_iff_of_pos hfrac.le hs.le hq]

/-- **Stretched-exponential ultracontractivity convergence**: `β(r) = c * exp (c' * r ^ (-q))`
(`c, c' > 0`, `0 < q < 1`). -/
theorem satisfiesUltracontractivityIntegral_exp_rpow {c c' q : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hq0 : 0 < q) (hq1 : q < 1) :
    SatisfiesUltracontractivityIntegral (fun r ↦ c * Real.exp (c' * r ^ (-q))) := by
  set a : ℝ := c * Real.exp 1; set α : ℝ := 1 / q
  have ha0 : 0 < a := mul_pos hc (Real.exp_pos 1)
  have hca : c < a := lt_mul_of_one_lt_right hc (Real.one_lt_exp_iff.2 zero_lt_one)
  have hαsub : 0 < α - 1 := sub_pos.2 ((one_lt_div hq0).2 hq1)
  set f : ℝ → ℝ := fun r ↦ (Real.log (r / c)) ^ (-α) / r
  set F : ℝ → ℝ := fun r ↦ -((Real.log (r / c)) ^ (1 - α) / (α - 1))
  have hlog_pos : ∀ {r}, a ≤ r → 0 < Real.log (r / c) := fun hr ↦
    Real.log_pos ((one_lt_div hc).2 (hca.trans_le hr))
  have hf_cont : ContinuousOn f (Ici a) := ContinuousOn.div
    (ContinuousOn.rpow_const (Real.continuousOn_log.comp (continuousOn_id.div_const c)
      fun _ hr ↦ (div_pos (ha0.trans_le hr) hc).ne') fun _ hr ↦ Or.inl (hlog_pos hr).ne')
    continuousOn_id fun _ hr ↦ (ha0.trans_le hr).ne'
  have hf_int : IntegrableOn f (Ioi a) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / (α - 1)) a (b := fun T : ℝ ↦ T)
      (fun _ ↦ (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop a] with T hT
    rw [intervalIntegral.integral_congr (fun r hr ↦ Real.norm_of_nonneg (div_nonneg
        (Real.rpow_nonneg (hlog_pos (Set.uIcc_of_le hT ▸ hr).1).le _)
        (ha0.trans_le (Set.uIcc_of_le hT ▸ hr).1).le)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun r hr ↦ by
        have hr' : a ≤ r := (Set.uIcc_of_le hT ▸ hr).1; have hr0 : 0 < r := ha0.trans_le hr'
        have h1 : HasDerivAt (fun t ↦ Real.log (t / c)) r⁻¹ r := by
          convert ((hasDerivAt_id' r).div_const c).log (div_pos hr0 hc).ne' using 1
          field_simp [hc.ne', hr0.ne']
        convert ((h1.rpow_const (p := 1 - α) (Or.inl (hlog_pos hr').ne')).div_const (α - 1)).neg
          using 1
        dsimp only [f]; rw [show 1 - α - 1 = -α by ring]; field_simp [hαsub.ne', hr0.ne']; ring)
      ((hf_cont.mono (by rw [Set.uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable)]
    have hFa : F a = -(1 / (α - 1)) := by simp [F, a, mul_div_cancel_left₀ _ hc.ne']
    have hFT : F T ≤ 0 := neg_nonpos.2 (div_nonneg (Real.rpow_nonneg (hlog_pos hT).le _) hαsub.le)
    linarith
  refine ⟨a, ha0, (hf_int.const_mul (c' ^ α)).congr <| (ae_restrict_mem measurableSet_Ioi).mono
    fun r (hr : a < r) ↦ ?_⟩
  have hlog := hlog_pos hr.le; dsimp only [f, α]
  rw [genAntiInv_exp_rpow hc hc' hq0 (hca.trans hr), Real.div_rpow hc'.le hlog.le,
    Real.rpow_neg hlog.le]; ring

/-- **Sharpness at `q = 1`**: `β(r) = exp (r⁻¹)` violates `SatisfiesUltracontractivityIntegral`. -/
theorem not_satisfiesUltracontractivityIntegral_exp_inv :
    ¬ SatisfiesUltracontractivityIntegral (fun r ↦ Real.exp r⁻¹) := by
  rintro ⟨c, _, hint⟩; set a : ℝ := max c (Real.exp 1)
  have ha1 : Real.exp 1 ≤ a := le_max_right _ _
  have ha_gt1 : 1 < a := lt_of_lt_of_le (Real.one_lt_exp_iff.2 zero_lt_one) ha1
  set f : ℝ → ℝ := fun r ↦ (Real.log r)⁻¹ / r
  have hcongr : IntegrableOn f (Ioi a) volume :=
    (hint.mono_set (Ioi_subset_Ioi (le_max_left _ _))).congr <|
      (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : a < r) ↦ by
        simpa [f, Real.rpow_neg_one] using congrArg (· / r)
          (genAntiInv_exp_rpow zero_lt_one zero_lt_one zero_lt_one (ha_gt1.trans hr))
  set I : ℝ := ∫ r in Ioi a, f r; set T : ℝ := Real.exp (Real.exp (Real.log (Real.log a) + |I| + 1))
  have hTa : a < T := (Real.exp_log (zero_lt_one.trans ha_gt1)).symm.trans_lt <|
    Real.exp_lt_exp.2 <| (Real.exp_log (lt_of_lt_of_le zero_lt_one
      (Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) ha1))).symm.trans_lt <|
      Real.exp_lt_exp.2 (by linarith [abs_nonneg I])
  have hf_cont : ContinuousOn f (Icc a T) := ContinuousOn.div
    ((Real.continuousOn_log.mono fun _ (hr : _ ∈ Icc a T) ↦
      (zero_lt_one.trans (ha_gt1.trans_le hr.1)).ne').inv₀
      fun _ hr ↦ (Real.log_pos (ha_gt1.trans_le hr.1)).ne')
    continuousOn_id fun _ hr ↦ (zero_lt_one.trans (ha_gt1.trans_le hr.1)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := T)
    (f := fun t ↦ Real.log (Real.log t)) (f' := f) (fun r hr ↦ by
      rw [Set.uIcc_of_le hTa.le] at hr
      convert (Real.hasDerivAt_log (zero_lt_one.trans (ha_gt1.trans_le hr.1)).ne').log
        (Real.log_pos (ha_gt1.trans_le hr.1)).ne' using 1
      simp [f, div_eq_mul_inv, mul_comm])
    (hf_cont.mono (by rw [Set.uIcc_of_le hTa.le])).intervalIntegrable
  have hle_I : ∫ r in a..T, f r ≤ I := by
    rw [intervalIntegral.integral_of_le hTa.le]
    exact setIntegral_mono_set hcongr ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr ↦
      div_nonneg (inv_nonneg.2 (Real.log_pos (ha_gt1.trans hr)).le)
        (zero_lt_one.trans (ha_gt1.trans hr)).le) (Eventually.of_forall Ioc_subset_Ioi_self)
  have hlogT : Real.log (Real.log T) = Real.log (Real.log a) + |I| + 1 := by simp [T]
  linarith [le_abs_self I]

/-- **Wang's ultracontractivity theorem**: an unweighted super-Poincaré inequality with an
antitone rate `β` on `(0, ∞)` satisfying `SatisfiesUltracontractivityIntegral β` implies an
`L¹(μ) → L²(μ)` ultracontractive bound at every time `t > 0` (valid equally for finite and
infinite measures, without requiring `β(r) → 0`). -/
theorem exists_ultracontractive_l1_to_l2_of_superPoincare {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {𝒟 : Set (E → ℝ)} {β : ℝ → ℝ}
    (hsp : SatisfiesSuperPoincare μ ℰ 𝒟 (fun _ ↦ 1) β) (hℰ_nn : ∀ g ∈ 𝒟, 0 ≤ ℰ g g)
    (hβ_anti : AntitoneOn β (Ioi 0))
    (hint : SatisfiesUltracontractivityIntegral β) {t : ℝ} (ht : 0 < t) :
    ∃ M_t > 0, ∀ (P : ℝ → (E → ℝ) → (E → ℝ)),
      (∀ s ∈ Ioc 0 t, ∀ f ∈ 𝒟, P s f ∈ 𝒟) →
      (∀ s ∈ Ioc 0 t, ∀ f ∈ 𝒟, Integrable (fun x ↦ |P s f x|) μ ∧
        ∫ x, |P s f x| ∂μ ≤ ∫ x, |f x| ∂μ) →
      (∀ f ∈ 𝒟, ContinuousOn (fun s ↦ ∫ x, P s f x ^ 2 ∂μ) (Icc 0 t)) →
      (∀ f ∈ 𝒟, ∀ s ∈ Ioo 0 t, ∃ d : ℝ,
        HasDerivAt (fun τ ↦ ∫ x, P τ f x ^ 2 ∂μ) d s ∧ d ≤ -2 * ℰ (P s f) (P s f)) →
      ∀ f ∈ 𝒟, ∫ x, P t f x ^ 2 ∂μ ≤ M_t * (∫ x, |f x| ∂μ) ^ 2 := by
  obtain ⟨c, hc0, hc_int⟩ := hint
  have htail : Tendsto (fun a : ℝ ↦ ∫ r in Ioi a, genAntiInv β r / r) atTop (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ ↦ ∫ r, (Ioi a).indicator (fun r ↦ genAntiInv β r / r) r)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence
        ((Ioi c).indicator (fun r ↦ ‖genAntiInv β r / r‖))
        (by filter_upwards [eventually_ge_atTop c] with a ha
            exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2
              (hc_int.mono_set (Ioi_subset_Ioi ha)).aestronglyMeasurable)
        (by filter_upwards [eventually_ge_atTop c] with a ha
            exact ae_of_all _ fun r ↦ (norm_indicator_eq_indicator_norm _ r).trans_le
              (indicator_le_indicator_of_subset (Ioi_subset_Ioi ha) (fun _ ↦ norm_nonneg _) r))
        ((integrable_indicator_iff measurableSet_Ioi).2 hc_int.norm)
        (ae_of_all _ fun r ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_ge_atTop r] with a ha
          simp [indicator_of_notMem (show r ∉ Ioi a from not_lt.2 ha)])
    simpa only [integral_indicator measurableSet_Ioi, integral_zero] using h0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨a₀, ha₀_ge, ha₀_lt⟩ := ((eventually_gt_atTop (max c (β 1))).and
    (htail.eventually (Iio_mem_nhds (mul_pos ht hlog2)))).exists
  have ha₀_c : c < a₀ := (le_max_left c (β 1)).trans_lt ha₀_ge
  have ha₀_β1 : β 1 < a₀ := (le_max_right c (β 1)).trans_lt ha₀_ge
  set W₀ : ℝ := 2 * a₀; have hW₀_pos : 0 < W₀ := by linarith
  refine ⟨2 * W₀, by positivity, fun P hP_mem hP_l1 hP_cont hP_deriv f hf ↦ ?_⟩
  set I₁ : ℝ := ∫ x, |f x| ∂μ
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hI₁_nn with hI₁_zero | hI₁_pos
  · obtain ⟨habs_int, habs_le⟩ := hP_l1 t ⟨ht, le_rfl⟩ f hf
    have hpt_zero : P t f =ᵐ[μ] 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) habs_int).1
        (le_antisymm (habs_le.trans (by linarith : I₁ ≤ 0))
          (integral_nonneg fun _ ↦ abs_nonneg _))).mono fun _ hx ↦ abs_eq_zero.1 hx
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hpt_zero.mono fun _ hx ↦ by simp [hx]),
      integral_zero, ← hI₁_zero]; simp
  · set u : ℝ → ℝ := fun s ↦ ∫ x, P s f x ^ 2 ∂μ
    set w : ℝ → ℝ := fun s ↦ u s / (2 * I₁ ^ 2)
    have hden_pos : 0 < 2 * I₁ ^ 2 := by positivity
    by_contra! hgt
    have hwt_gt : W₀ < w t := by dsimp only [w, u]; rw [lt_div_iff₀ hden_pos]; linarith
    have hw_cont : ContinuousOn w (Icc 0 t) := (hP_cont f hf).div_const _
    have hne_feas : ∀ v, a₀ ≤ v → {r : ℝ | 0 < r ∧ β r ≤ v}.Nonempty := fun v hv ↦
      ⟨1, zero_lt_one, ha₀_β1.le.trans hv⟩
    have hw_deriv : ∀ s ∈ Ioo 0 t, ∃ d : ℝ, HasDerivAt w d s ∧ d ≤ 0 ∧
        (a₀ ≤ w s → w s ≤ -d * genAntiInv β (w s)) := fun s hs ↦ by
      obtain ⟨du, hdu, hdu_le⟩ := hP_deriv f hf s hs
      have hℰ0 : 0 ≤ ℰ (P s f) (P s f) := hℰ_nn _ (hP_mem s ⟨hs.1, hs.2.le⟩ f hf)
      refine ⟨du / (2 * I₁ ^ 2), hdu.div_const _,
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le, fun hws ↦ ?_⟩
      have hl1_sq : (∫ x, |P s f x| * (1 : ℝ) ∂μ) ^ 2 ≤ I₁ ^ 2 := by
        simpa only [mul_one] using pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
          (hP_l1 s ⟨hs.1, hs.2.le⟩ f hf).2 2
      have hkey : ∀ η > 0, w s * I₁ ^ 2 ≤ (genAntiInv β (w s) + η) * ℰ (P s f) (P s f) := by
        intro η hη
        have hβr := le_of_genAntiInv_lt hβ_anti (hne_feas (w s) hws) (lt_add_of_pos_right _ hη)
        have hsp_s := hsp (genAntiInv β (w s) + η)
          (add_pos_of_nonneg_of_pos (genAntiInv_nonneg β _) hη)
          (P s f) (hP_mem s ⟨hs.1, hs.2.le⟩ f hf)
        have hu_eq : u s = 2 * w s * I₁ ^ 2 := by dsimp only [w]; field_simp [hI₁_pos.ne']
        have hterm2 := (mul_le_mul_of_nonneg_right hβr (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hl1_sq ((hc0.trans ha₀_c).le.trans hws))
        linarith
      have hkey0 : w s * I₁ ^ 2 ≤ genAntiInv β (w s) * ℰ (P s f) (P s f) := by
        by_contra! hlt; set ε : ℝ := w s * I₁ ^ 2 - genAntiInv β (w s) * ℰ (P s f) (P s f)
        have h1 := hkey (ε / (2 * (ℰ (P s f) (P s f) + 1))) (by positivity)
        have h2 : ε / (2 * (ℰ (P s f) (P s f) + 1)) * ℰ (P s f) (P s f) ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
        linarith
      have hℰ_le : ℰ (P s f) (P s f) ≤ -(du / (2 * I₁ ^ 2)) * I₁ ^ 2 := by
        have : -(du / (2 * I₁ ^ 2)) * I₁ ^ 2 = -du / 2 := by field_simp [hI₁_pos.ne']
        linarith
      have hprod := hkey0.trans (mul_le_mul_of_nonneg_left hℰ_le (genAntiInv_nonneg β (w s)))
      rw [show genAntiInv β (w s) * (-(du / (2 * I₁ ^ 2)) * I₁ ^ 2) =
          (-(du / (2 * I₁ ^ 2)) * genAntiInv β (w s)) * I₁ ^ 2 by ring] at hprod
      exact le_of_mul_le_mul_right hprod (sq_pos_of_pos hI₁_pos)
    have hw_anti : AntitoneOn w (Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hw_cont
        (fun s hs ↦ (hw_deriv s (by rwa [interior_Icc] at hs)).choose_spec.1.differentiableAt
          |>.differentiableWithinAt)
        (fun s hs ↦ by
          obtain ⟨d, hd, hd0, _⟩ := hw_deriv s (by rwa [interior_Icc] at hs); rwa [hd.deriv])
    have hw_le0 : w t ≤ w 0 := hw_anti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
    obtain ⟨K, hK⟩ : ∃ K : ℕ, w 0 ≤ 2 ^ (K + 1) * W₀ := by
      obtain ⟨N, hN⟩ := exists_nat_ge (w 0 / W₀)
      have hpow : (N : ℝ) ≤ 2 ^ (N + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := N)).le.trans
          (Nat.pow_le_pow_right two_pos (Nat.le_succ N))
      exact ⟨N, (div_le_iff₀ hW₀_pos).1 (hN.trans hpow)⟩
    set a : ℕ → ℝ := fun k ↦ min (w 0) (max (w t) (2 ^ k * W₀))
    have ha_mem : ∀ k, a k ∈ Icc (w t) (w 0) := fun k ↦
      ⟨le_min hw_le0 (le_max_left _ _), min_le_left _ _⟩
    have ha_mono : ∀ k, a k ≤ a (k + 1) := fun k ↦
      min_le_min_left _ (max_le_max_left _
        (by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_two (α := ℝ)) k]))
    have ha0 : a 0 = w t := by
      simp only [a, pow_zero, one_mul, max_eq_left hwt_gt.le, min_eq_right hw_le0]
    have haK : a (K + 1) = w 0 := by simp only [a, max_eq_right (hw_le0.trans hK), min_eq_left hK]
    have hrec : ∀ m ≤ K + 1, ∃ s : ℕ → ℝ, s 0 = t ∧
        (∀ k ≤ m, s k ∈ Icc 0 t ∧ w (s k) = a k) ∧
        (∀ k < m, s (k + 1) ≤ s k) ∧ (m = K + 1 → s (K + 1) = 0) := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ ⟨fun _ ↦ t, rfl,
          fun k hk ↦ by rw [Nat.le_zero.1 hk]; exact ⟨⟨ht.le, le_rfl⟩, ha0.symm⟩,
          fun _ hk ↦ absurd hk (Nat.not_lt_zero _), fun h ↦ by omega⟩
      | succ m ih =>
        intro hm; obtain ⟨s, hs0, hsm, hsanti, _⟩ := ih (Nat.le_of_succ_le hm)
        have hstep : ∃ s' ∈ Icc 0 (s m), w s' = a (m + 1) ∧ (m + 1 = K + 1 → s' = 0) := by
          by_cases hlast : m + 1 = K + 1
          · exact ⟨0, ⟨le_rfl, (hsm m le_rfl).1.1⟩, by rw [hlast, haK], fun _ ↦ rfl⟩
          · obtain ⟨s', hs'_in, hws'⟩ := intermediate_value_Icc' (hsm m le_rfl).1.1
              (hw_cont.mono (Icc_subset_Icc_right (hsm m le_rfl).1.2))
              ⟨(hsm m le_rfl).2 ▸ ha_mono m, (ha_mem (m + 1)).2⟩
            exact ⟨s', hs'_in, hws', fun h ↦ absurd h hlast⟩
        obtain ⟨s', hs'_in, hws', hs'_last⟩ := hstep
        refine ⟨fun k ↦ if k = m + 1 then s' else s k, by simp [hs0], fun k hk ↦ ?_,
          fun k hk ↦ ?_, fun h ↦ by simp [h, hs'_last h]⟩
        · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
          · simp [hlt.ne, hsm k (Nat.lt_succ_iff.1 hlt)]
          · simp [hs'_in.1, hs'_in.2.trans (hsm m le_rfl).1.2, hws']
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | hkm
          · have h1 : k ≠ m + 1 := (hlt.trans (Nat.lt_succ_self m)).ne
            have h2 : k + 1 ≠ m + 1 := (Nat.succ_lt_succ hlt).ne
            simp only [h1, h2, ↓reduceIte]; exact hsanti k hlt
          · subst hkm; simp only [↓reduceIte, (Nat.ne_of_lt (Nat.lt_succ_self k))]; exact hs'_in.2
    obtain ⟨s, hs0, hsm, hsanti', hsK'⟩ := hrec (K + 1) le_rfl
    have hsK : s (K + 1) = 0 := hsK' rfl
    have hstep_bound : ∀ k ≤ K, s k - s (k + 1) ≤ genAntiInv β (2 ^ k * W₀) := fun k hk ↦ by
      rcases eq_or_lt_of_le (hsanti' k (Nat.lt_succ_of_le hk)) with heq | hlt
      · rw [heq, sub_self]; exact genAntiInv_nonneg β _
      · have hsm1 := (hsm (k + 1) (Nat.succ_le_succ hk)).1
        have hsm0 := (hsm k (Nat.le_succ_of_le hk)).1
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope w (fun τ ↦ deriv w τ) hlt
          (hw_cont.mono (Icc_subset_Icc hsm1.1 hsm0.2))
          (fun τ hτ ↦ let ⟨_, hd, _⟩ := hw_deriv τ ⟨hsm1.1.trans_lt hτ.1, hτ.2.trans_le hsm0.2⟩
            hd.deriv ▸ hd)
        obtain ⟨d, hd, _, hbound⟩ := hw_deriv ξ ⟨hsm1.1.trans_lt hξ.1, hξ.2.trans_le hsm0.2⟩
        rw [hd.deriv] at hslope
        have hwξ_ge : a k ≤ w ξ :=
          (hsm k (Nat.le_succ_of_le hk)).2 ▸ hw_anti ⟨hsm1.1.trans hξ.1.le, hξ.2.le.trans hsm0.2⟩
            hsm0 hξ.2.le
        have ha₀_wξ : a₀ ≤ w ξ :=
          le_trans (by dsimp only [W₀]; linarith) ((hwt_gt.trans_le (ha_mem k).1).le.trans hwξ_ge)
        have hpos_wξ : 0 < w ξ := (hc0.trans ha₀_c).trans_le ha₀_wξ
        have hdiff_le : a (k + 1) - a k ≤ w ξ := by
          have h1 : a (k + 1) ≤ 2 * a k := by
            rcases le_or_gt (2 ^ k * W₀) (w t) with hle | hle
            · calc a (k + 1) ≤ max (w t) (2 ^ (k + 1) * W₀) := min_le_right _ _
                _ ≤ 2 * w t := max_le (by linarith) (by rw [pow_succ]; linarith)
                _ ≤ 2 * a k := by linarith [(ha_mem k).1]
            · have hak_eq : a k = min (w 0) (2 ^ k * W₀) := by simp [a, max_eq_right hle.le]
              rcases le_or_gt (w 0) (2 ^ k * W₀) with h0k | h0k
              · have := hak_eq.trans (min_eq_left h0k)
                linarith [min_le_left (w 0) (max (w t) (2 ^ (k + 1) * W₀))]
              · have hak2 : a k = 2 ^ k * W₀ := hak_eq.trans (min_eq_right h0k.le)
                have hmax : max (w t) (2 ^ (k + 1) * W₀) = 2 ^ (k + 1) * W₀ :=
                  max_eq_right (hle.le.trans
                    (by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_two (α := ℝ)) k]))
                calc a (k + 1) ≤ max (w t) (2 ^ (k + 1) * W₀) := min_le_right _ _
                  _ = 2 * a k := by rw [hmax, hak2, pow_succ]; ring
          linarith
        have hd_eq : -d = (a (k + 1) - a k) / (s k - s (k + 1)) := by
          rw [hslope, (hsm k (Nat.le_succ_of_le hk)).2, (hsm (k + 1) (Nat.succ_le_succ hk)).2]; ring
        have h_inv_le : genAntiInv β (w ξ) ≤ genAntiInv β (2 ^ k * W₀) := by
          refine genAntiInv_anti ?_ (hne_feas _ (by
            have h1 : W₀ ≤ 2 ^ k * W₀ := le_mul_of_one_le_left hW₀_pos.le (one_le_pow₀ one_le_two)
            dsimp only [W₀] at h1 ⊢; linarith))
          rcases le_or_gt (2 ^ k * W₀) (w 0) with h0k | h0k
          · exact (le_min h0k (le_max_right _ _)).trans hwξ_ge
          · have hak_eq : a k = w 0 := by
              simp only [a, max_eq_right (hw_le0.trans h0k.le), min_eq_left h0k.le]
            have ha1_eq : a (k + 1) = w 0 := by
              have hle1 : w 0 ≤ 2 ^ (k + 1) * W₀ :=
                h0k.le.trans (by rw [pow_succ]; nlinarith [pow_nonneg (zero_le_two (α := ℝ)) k])
              simp only [a, max_eq_right (hw_le0.trans hle1), min_eq_left hle1]
            have hd0 : d = 0 := by rw [← neg_eq_zero, hd_eq, hak_eq, ha1_eq, sub_self, zero_div]
            have := hbound ha₀_wξ; rw [hd0, neg_zero, zero_mul] at this; linarith
        have h_mvt := hbound ha₀_wξ
        rw [hd_eq, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hlt)] at h_mvt
        exact (le_of_mul_le_mul_left (h_mvt.trans
          (mul_le_mul_of_nonneg_right hdiff_le (genAntiInv_nonneg β _))) hpos_wξ).trans h_inv_le
    have hpiece : ∀ k ≤ K, (s k - s (k + 1)) * Real.log 2 ≤
        ∫ r in Ioc (2 ^ k * a₀) (2 ^ (k + 1) * a₀), genAntiInv β r / r := fun k hk ↦ by
      set L : ℝ := 2 ^ k * a₀
      have hL0 : 0 < L := mul_pos (pow_pos two_pos k) (hc0.trans ha₀_c)
      rw [show 2 ^ (k + 1) * a₀ = 2 * L by dsimp only [L]; rw [pow_succ]; ring]
      have hlog_eq : ∫ r in Ioc L (2 * L), (1 / r) = Real.log 2 := by
        rw [← intervalIntegral.integral_of_le (by linarith : L ≤ 2 * L),
          integral_one_div_of_pos hL0 (by positivity), mul_div_cancel_right₀ _ hL0.ne']
      have hle_int : genAntiInv β (2 * L) * Real.log 2 ≤
          ∫ r in Ioc L (2 * L), genAntiInv β r / r := by
        rw [← hlog_eq, ← integral_const_mul]
        refine setIntegral_mono_on
          (((continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc L (2 * L)) ↦
            (hL0.trans_le hr.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
          (hc_int.mono_set fun r hr ↦ ha₀_c.trans_le
            ((le_mul_of_one_le_left (hc0.trans ha₀_c).le (one_le_pow₀ one_le_two)).trans hr.1.le))
          measurableSet_Ioc fun r hr ↦ by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right
              (genAntiInv_anti hr.2 (hne_feas r
                ((le_mul_of_one_le_left (hc0.trans ha₀_c).le
                  (one_le_pow₀ one_le_two)).trans hr.1.le)))
              (hL0.trans hr.1).le
      exact (mul_le_mul_of_nonneg_right (hstep_bound k hk) hlog2.le).trans
        ((show 2 * L = 2 ^ k * W₀ by dsimp only [L, W₀]; ring) ▸ hle_int)
    have hsum_lhs :
        ∑ k ∈ Finset.range (K + 1), (s k - s (k + 1)) * Real.log 2 = t * Real.log 2 := by
      rw [← Finset.sum_mul, Finset.sum_range_sub' s (K + 1), hs0, hsK, sub_zero]
    have hsum_rhs : ∀ m : ℕ, ∑ k ∈ Finset.range m,
        ∫ r in Ioc (2 ^ k * a₀) (2 ^ (k + 1) * a₀), genAntiInv β r / r =
        ∫ r in Ioc a₀ (2 ^ m * a₀), genAntiInv β r / r := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, ← setIntegral_union
          (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hc_int.mono_set fun r hr ↦ ha₀_c.trans hr.1)
          (hc_int.mono_set fun r hr ↦ ha₀_c.trans_le
            ((le_mul_of_one_le_left (hc0.trans ha₀_c).le (one_le_pow₀ one_le_two)).trans hr.1.le)),
          Ioc_union_Ioc_eq_Ioc (le_mul_of_one_le_left (hc0.trans ha₀_c).le (one_le_pow₀ one_le_two))
            (by rw [pow_succ]; nlinarith [hc0.trans ha₀_c, pow_nonneg (zero_le_two (α := ℝ)) m])]
    have hsum_le : t * Real.log 2 ≤ ∫ r in Ioc a₀ (2 ^ (K + 1) * a₀), genAntiInv β r / r := by
      rw [← hsum_lhs, ← hsum_rhs (K + 1)]
      exact Finset.sum_le_sum fun k hk ↦ hpiece k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have hsub_tot : ∫ r in Ioc a₀ (2 ^ (K + 1) * a₀), genAntiInv β r / r ≤
        ∫ r in Ioi a₀, genAntiInv β r / r :=
      setIntegral_mono_set (hc_int.mono_set (Ioi_subset_Ioi ha₀_c.le))
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : a₀ < r) ↦
          div_nonneg (genAntiInv_nonneg β r) ((hc0.trans ha₀_c).trans hr).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    linarith
end UltracontractivityIntegral
section EnergySublevelCompactness
variable {E : Type*} [MeasurableSpace E]
private lemma dist_toLp_sq_eq_integral {μ : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae <| (Lp.coeFn_sub (hf.toLp f) (hg.toLp g)).and (hf.coeFn_toLp.and
    hg.coeFn_toLp) |>.mono fun _ ⟨hsub, hfx, hgx⟩ ↦ by
      dsimp only
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, hfx, hgx]

section Cover
variable {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {𝒟 : Set (E → ℝ)} {ψ : E → ℝ} {β : ℝ → ℝ}
  {M : ℝ} (hM : 0 < M) (hψnn : ∀ᵐ x ∂μ, 0 ≤ ψ x) (hsp : SatisfiesSuperPoincare μ ℰ 𝒟 ψ β)
  (hsub : ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, f - g ∈ 𝒟)
  (hquad : ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, ℰ (f - g) (f - g) ≤ 2 * (ℰ f f + ℰ g g))
  (hl1_tb : ∀ δ > 0, ∃ F : Finset (E → ℝ),
    (∀ g ∈ F, g ∈ 𝒟 ∧ ∫ x, g x ^ 2 ∂μ + ℰ g g ≤ M) ∧
    ∀ f ∈ 𝒟, ∫ x, f x ^ 2 ∂μ + ℰ f f ≤ M → ∃ g ∈ F, ∫ x, |f x - g x| * ψ x ∂μ < δ)
include hM hψnn hsp hsub hquad hl1_tb
/-- **Total boundedness (finite `L²(μ)` `ε`-nets) of energy sublevels from super-Poincaré**. -/
theorem exists_finset_l2_cover_of_satisfiesSuperPoincare :
    ∀ ε > 0, ∃ F : Finset (E → ℝ),
      (∀ g ∈ F, g ∈ 𝒟 ∧ ∫ x, g x ^ 2 ∂μ + ℰ g g ≤ M) ∧
      ∀ f ∈ 𝒟, ∫ x, f x ^ 2 ∂μ + ℰ f f ≤ M → ∃ g ∈ F, ∫ x, (f x - g x) ^ 2 ∂μ < ε ^ 2 := by
  intro ε hε
  set r : ℝ := ε ^ 2 / (8 * M); set B : ℝ := max (β r) 1; set δ : ℝ := ε / Real.sqrt (2 * B)
  have hr : 0 < r := by positivity
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨F, hF_mem, hF_cov⟩ := hl1_tb δ (by positivity)
  refine ⟨F, hF_mem, fun f hf hEf ↦ ?_⟩
  obtain ⟨g, hgF, hfg_l1⟩ := hF_cov f hf hEf; obtain ⟨hg, hEg⟩ := hF_mem g hgF
  have hℰ : ℰ (f - g) (f - g) ≤ 4 * M := by
    linarith [hquad f hf g hg, integral_nonneg (μ := μ) fun x ↦ sq_nonneg (f x),
      integral_nonneg (μ := μ) fun x ↦ sq_nonneg (g x)]
  have h1 : r * ℰ (f - g) (f - g) ≤ ε ^ 2 / 2 := (mul_le_mul_of_nonneg_left hℰ hr.le).trans_eq
    (by dsimp only [r]; field_simp [hM.ne']; ring)
  have hl1_nn : 0 ≤ ∫ x, |f x - g x| * ψ x ∂μ :=
    integral_nonneg_of_ae (hψnn.mono fun _ hx ↦ mul_nonneg (abs_nonneg _) hx)
  have h2 : β r * (∫ x, |f x - g x| * ψ x ∂μ) ^ 2 < ε ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans_lt <|
      (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hfg_l1) hB).trans_eq
        (by dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hB.ne'])
  have hsp_fg := hsp r hr (f - g) (hsub f hf g hg); simp only [Pi.sub_apply] at hsp_fg
  exact ⟨g, hgF, by linarith⟩
/-- **Total boundedness in `Lp ℝ 2 μ` of the Dirichlet energy sublevel**. -/
theorem totallyBounded_energySublevel_of_satisfiesSuperPoincare (hlp : ∀ f ∈ 𝒟, MemLp f 2 μ) :
    TotallyBounded {u : Lp ℝ 2 μ | ∃ f ∈ 𝒟, ∃ hf : MemLp f 2 μ,
      hf.toLp f = u ∧ ∫ x, f x ^ 2 ∂μ + ℰ f f ≤ M} := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨F, hF_mem, hF_cov⟩ :=
    exists_finset_l2_cover_of_satisfiesSuperPoincare hM hψnn hsp hsub hquad hl1_tb ε hε
  classical
  let toU : (E → ℝ) → Lp ℝ 2 μ := fun g ↦ if hg : g ∈ 𝒟 then (hlp g hg).toLp g else 0
  refine ⟨toU '' (F : Set (E → ℝ)), F.finite_toSet.image toU, ?_⟩
  rintro u ⟨f, hf, hf_lp, rfl, hEf⟩
  obtain ⟨g, hgF, hfg⟩ := hF_cov f hf hEf; have hg : g ∈ 𝒟 := (hF_mem g hgF).1
  refine mem_iUnion₂.2 ⟨toU g, ⟨g, hgF, rfl⟩, Metric.mem_ball.2 ?_⟩
  have hsq : dist (hf_lp.toLp f) (toU g) ^ 2 < ε ^ 2 := by
    simpa only [toU, dite_eq_left hg, dist_toLp_sq_eq_integral hf_lp (hlp g hg)] using hfg
  nlinarith [dist_nonneg (x := hf_lp.toLp f) (y := toU g)]
end Cover

section Obstructions
variable {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {𝒟 : Set (E → ℝ)} {ψ : E → ℝ}
  {f : ℕ → E → ℝ} {a : ℕ → ℝ} {c₀ C₁ M : ℝ}
/-- **Direct sequence obstruction to super-Poincaré inequalities**. -/
theorem not_satisfiesSuperPoincare_of_tendsto_zero (hc₀ : 0 < c₀) (hf : ∀ n, f n ∈ 𝒟)
    (hnorm : ∀ n, c₀ ≤ ∫ x, (f n x) ^ 2 ∂μ) (henergy : ∀ n, ℰ (f n) (f n) ≤ C₁)
    (htend : Tendsto (fun n ↦ ∫ x, |f n x| * ψ x ∂μ) atTop (𝓝 0))
    (β : ℝ → ℝ) : ¬ SatisfiesSuperPoincare μ ℰ 𝒟 ψ β := by
  intro hsp; set r : ℝ := c₀ / (2 * (max C₁ 0 + 1))
  have hden : 0 < max C₁ 0 + 1 := by positivity
  have hr : 0 < r := by positivity
  have hrC : r * C₁ ≤ c₀ / 2 := (mul_le_mul_of_nonneg_left
    ((le_max_left C₁ 0).trans (le_add_of_nonneg_right zero_le_one)) hr.le).trans_eq
      (by dsimp only [r]; field_simp [hden.ne'])
  have hbound : ∀ n, c₀ / 2 ≤ β r * (∫ x, |f n x| * ψ x ∂μ) ^ 2 := fun n ↦ by
    have := (mul_le_mul_of_nonneg_left (henergy n) hr.le).trans hrC
    linarith [hnorm n, hsp r hr (f n) (hf n)]
  have ht : Tendsto (fun n ↦ β r * (∫ x, |f n x| * ψ x ∂μ) ^ 2) atTop (𝓝 0) := by
    simpa using (htend.pow 2).const_mul (β r)
  linarith [ge_of_tendsto ht (Eventually.of_forall hbound)]
private lemma integral_const_smul_sq (μ : Measure E) (c : ℝ) (f : E → ℝ) :
    ∫ x, (c • f) x ^ 2 ∂μ = c ^ 2 * ∫ x, f x ^ 2 ∂μ := by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_pow] using integral_const_mul (c ^ 2) (f · ^ 2)
private lemma integral_abs_const_smul_mul (μ : Measure E) (c : ℝ) (f ψ : E → ℝ) :
    ∫ x, |(c • f) x| * ψ x ∂μ = |c| * ∫ x, |f x| * ψ x ∂μ := by
  simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc] using
    integral_const_mul |c| (fun x ↦ |f x| * ψ x)
/-- **Scaling-family obstruction to super-Poincaré inequalities**. -/
theorem not_satisfiesSuperPoincare_of_scaling_family (hc₀ : 0 < c₀) (ha : ∀ n, 0 < a n)
    (hsmul : ∀ c : ℝ, ∀ g ∈ 𝒟, c • g ∈ 𝒟)
    (hquad : ∀ c : ℝ, ∀ g ∈ 𝒟, ℰ (c • g) (c • g) = c ^ 2 * ℰ g g)
    (hf : ∀ n, f n ∈ 𝒟) (hnorm : ∀ n, c₀ * a n ≤ ∫ x, (f n x) ^ 2 ∂μ)
    (henergy : ∀ n, ℰ (f n) (f n) ≤ C₁ * a n)
    (htend : Tendsto (fun n ↦ (∫ x, |f n x| * ψ x ∂μ) / Real.sqrt (a n)) atTop (𝓝 0))
    (β : ℝ → ℝ) : ¬ SatisfiesSuperPoincare μ ℰ 𝒟 ψ β :=
  not_satisfiesSuperPoincare_of_tendsto_zero hc₀ (f := fun n ↦ (Real.sqrt (a n))⁻¹ • f n)
    (C₁ := C₁) (fun n ↦ hsmul _ (f n) (hf n))
    (fun n ↦ by
      rw [integral_const_smul_sq, inv_pow, Real.sq_sqrt (ha n).le]
      simpa [← mul_assoc, inv_mul_cancel_left₀ (ha n).ne', mul_comm c₀] using
        mul_le_mul_of_nonneg_left (hnorm n) (inv_nonneg.2 (ha n).le))
    (fun n ↦ by
      rw [hquad _ (f n) (hf n), inv_pow, Real.sq_sqrt (ha n).le]
      simpa [← mul_assoc, inv_mul_cancel_left₀ (ha n).ne', mul_comm C₁] using
        mul_le_mul_of_nonneg_left (henergy n) (inv_nonneg.2 (ha n).le))
    (htend.congr fun n ↦ by
      rw [integral_abs_const_smul_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
        div_eq_inv_mul]) β
/-- **Orthogonality obstruction to `L²(μ)` total boundedness** of Dirichlet energy sublevels. -/
theorem not_totallyBounded_energySublevel_of_orthogonal (hc₀ : 0 < c₀) (hf : ∀ n, f n ∈ 𝒟)
    (hf_lp : ∀ n, MemLp (f n) 2 μ) (hsub : ∀ n, ∫ x, (f n x) ^ 2 ∂μ + ℰ (f n) (f n) ≤ M)
    (hnorm : ∀ n, c₀ ≤ ∫ x, (f n x) ^ 2 ∂μ)
    (horth : ∀ m n, m ≠ n → ∫ x, f m x * f n x ∂μ = 0) :
    ¬ TotallyBounded {u : Lp ℝ 2 μ | ∃ g ∈ 𝒟, ∃ hg : MemLp g 2 μ,
      hg.toLp g = u ∧ ∫ x, g x ^ 2 ∂μ + ℰ g g ≤ M} := by
  intro htb; set ε : ℝ := Real.sqrt (c₀ / 2)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 htb ε (Real.sqrt_pos.2 (half_pos hc₀))
  have hmem : ∀ n, ∃ y ∈ t, dist ((hf_lp n).toLp (f n)) y < ε := fun n ↦
    let ⟨y, hy, hb⟩ := mem_iUnion₂.1 (ht_cov ⟨f n, hf n, hf_lp n, rfl, hsub n⟩)
    ⟨y, hy, Metric.mem_ball.1 hb⟩
  classical
  have : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (⟨(hmem k).choose, (hmem k).choose_spec.1⟩ : t))
  have hcm : (hmem m).choose = (hmem n).choose := congrArg Subtype.val heq
  have hdist_lt : dist ((hf_lp m).toLp (f m)) ((hf_lp n).toLp (f n)) < 2 * ε := by
    have h2 : dist (hmem m).choose ((hf_lp n).toLp (f n)) < ε := by
      rw [hcm, dist_comm]; exact (hmem n).choose_spec.2
    linarith [dist_triangle ((hf_lp m).toLp (f m)) (hmem m).choose ((hf_lp n).toLp (f n)),
      (hmem m).choose_spec.2]
  have hsq_lt : dist ((hf_lp m).toLp (f m)) ((hf_lp n).toLp (f n)) ^ 2 < 2 * c₀ := by
    have hnn := dist_nonneg (x := (hf_lp m).toLp (f m)) (y := (hf_lp n).toLp (f n))
    have h2 : (2 * ε) ^ 2 = 2 * c₀ := by rw [mul_pow, Real.sq_sqrt (half_pos hc₀).le]; ring
    linarith [sq_lt_sq' (by linarith) hdist_lt]
  have hsq_eq : dist ((hf_lp m).toLp (f m)) ((hf_lp n).toLp (f n)) ^ 2 =
      ∫ x, (f m x) ^ 2 ∂μ + ∫ x, (f n x) ^ 2 ∂μ := by
    rw [dist_toLp_sq_eq_integral (hf_lp m) (hf_lp n)]
    have hm2 : Integrable (fun x ↦ (f m x) ^ 2) μ := (hf_lp m).integrable_sq
    have hn2 : Integrable (fun x ↦ (f n x) ^ 2) μ := (hf_lp n).integrable_sq
    have hmn_int : Integrable (fun x ↦ f m x * f n x) μ := (hf_lp m).integrable_mul (hf_lp n)
    have h12 : Integrable (fun x ↦ (f m x) ^ 2 - 2 * (f m x * f n x)) μ :=
      hm2.sub (hmn_int.const_mul 2)
    rw [show (fun x ↦ (f m x - f n x) ^ 2) =
        fun x ↦ ((f m x) ^ 2 - 2 * (f m x * f n x)) + (f n x) ^ 2 by ext x; ring,
      integral_add h12 hn2, integral_sub hm2 (hmn_int.const_mul 2),
      integral_const_mul, horth m n hmn]; ring
  linarith [hnorm m, hnorm n]
/-- **Disjoint-support obstruction to `L²(μ)` total boundedness** of energy sublevels. -/
theorem not_totallyBounded_energySublevel_of_disjoint (hc₀ : 0 < c₀) (hf : ∀ n, f n ∈ 𝒟)
    (hf_lp : ∀ n, MemLp (f n) 2 μ) (hsub : ∀ n, ∫ x, (f n x) ^ 2 ∂μ + ℰ (f n) (f n) ≤ M)
    (hnorm : ∀ n, c₀ ≤ ∫ x, (f n x) ^ 2 ∂μ)
    (hdisj : Pairwise (Function.onFun Disjoint fun n ↦ Function.support (f n))) :
    ¬ TotallyBounded {u : Lp ℝ 2 μ | ∃ g ∈ 𝒟, ∃ hg : MemLp g 2 μ,
      hg.toLp g = u ∧ ∫ x, g x ^ 2 ∂μ + ℰ g g ≤ M} :=
  not_totallyBounded_energySublevel_of_orthogonal hc₀ hf hf_lp hsub hnorm fun m n hmn ↦ by
    rw [show (fun x ↦ f m x * f n x) = 0 from funext fun x ↦ by
      by_contra h
      exact Set.disjoint_left.1 (hdisj hmn) (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    simp
end Obstructions

private def unitIntervalBump (n : ℕ) : ℝ → ℝ :=
  (Ioo (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ))
private lemma unitIntervalBump_sq (n : ℕ) :
    (fun x ↦ unitIntervalBump n x ^ 2) = unitIntervalBump n := by
  ext x; by_cases hx : x ∈ Ioo (n : ℝ) ((n : ℝ) + 1) <;> simp [unitIntervalBump, hx]
private lemma integral_sq_unitIntervalBump (n : ℕ) : ∫ x, unitIntervalBump n x ^ 2 = 1 := by
  rw [unitIntervalBump_sq, unitIntervalBump, integral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]; simp
/-- Non-vacuity witness: a nonzero measure and form satisfying `SatisfiesSuperPoincare`. -/
theorem exists_satisfiesSuperPoincare :
    ∃ (μ : Measure ℝ) (ℰ : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (𝒟 : Set (ℝ → ℝ)) (ψ β : ℝ → ℝ),
      μ ≠ 0 ∧ SatisfiesSuperPoincare μ ℰ 𝒟 ψ β := by
  refine ⟨Measure.dirac 0 + Measure.dirac 1, fun f g ↦ (f 0 - f 1) * (g 0 - g 1), Set.univ,
    fun _ ↦ 1, fun _ ↦ 1, fun h0 ↦ by simpa using congrArg (fun m : Measure ℝ ↦ m Set.univ) h0,
    fun r hr f _ ↦ ?_⟩
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp only [integral_dirac, mul_one]
  nlinarith [mul_nonneg hr.le (mul_self_nonneg (f 0 - f 1)), abs_nonneg (f 0), abs_nonneg (f 1),
    sq_abs (f 0), sq_abs (f 1)]
/-- Negative witness: Lebesgue measure with zero form fails `SatisfiesSuperPoincare`. -/
theorem exists_not_satisfiesSuperPoincare :
    ∀ β : ℝ → ℝ, ¬ SatisfiesSuperPoincare (volume : Measure ℝ) (fun _ _ ↦ 0) Set.univ
      (fun x ↦ Real.exp (-|x|)) β := by
  refine not_satisfiesSuperPoincare_of_tendsto_zero (f := unitIntervalBump) (c₀ := 1) (C₁ := 0)
    zero_lt_one (fun _ ↦ mem_univ _) (fun n ↦ (integral_sq_unitIntervalBump n).ge) (fun _ ↦ le_rfl)
    (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (fun n ↦ ?_)
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
  rw [show (fun x ↦ |unitIntervalBump n x| * Real.exp (-|x|)) =
      (Ioo (n : ℝ) ((n : ℝ) + 1)).indicator (fun x ↦ Real.exp (-|x|)) by
        ext x; by_cases hx : x ∈ Ioo (n : ℝ) ((n : ℝ) + 1) <;> simp [unitIntervalBump, hx],
    integral_indicator measurableSet_Ioo]
  refine (setIntegral_mono_on
    ((Real.continuous_exp.comp continuous_abs.neg).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
    fun x hx ↦ Real.exp_le_exp.2 (neg_le_neg (hx.1.le.trans (le_abs_self x)))).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]; simp
/-- Negative witness: the unit `L²(ℝ)` ball is not totally bounded. -/
theorem not_totallyBounded_volume_zero_energySublevel :
    ¬ TotallyBounded {u : Lp ℝ 2 (volume : Measure ℝ) | ∃ g ∈ (Set.univ : Set (ℝ → ℝ)),
      ∃ hg : MemLp g 2 volume, hg.toLp g = u ∧ ∫ x, g x ^ 2 ≤ 1} := by
  have hlp : ∀ n, MemLp (unitIntervalBump n) 2 (volume : Measure ℝ) := fun n ↦ by
    have hm : AEStronglyMeasurable (unitIntervalBump n) (volume : Measure ℝ) :=
      (stronglyMeasurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm, unitIntervalBump_sq n]
    exact (integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator measurableSet_Ioo
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ Function.support (unitIntervalBump n)) :=
    fun m n hmn ↦ Set.disjoint_left.2 fun x hmx hnx ↦ by
      have hmem : ∀ k, unitIntervalBump k x ≠ 0 → x ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := fun k hk ↦ by
        by_contra h; exact hk (by simp [unitIntervalBump, h])
      rcases lt_or_gt_of_ne hmn with h | h
      · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
        linarith [(hmem m hmx).2, (hmem n hnx).1]
      · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
        linarith [(hmem n hnx).2, (hmem m hmx).1]
  simpa only [add_zero] using not_totallyBounded_energySublevel_of_disjoint
    (μ := (volume : Measure ℝ)) (ℰ := fun _ _ ↦ 0) (𝒟 := Set.univ) (f := unitIntervalBump)
    (c₀ := 1) (M := 1) zero_lt_one (fun _ ↦ mem_univ _) hlp
    (fun n ↦ by simp [integral_sq_unitIntervalBump n])
    (fun n ↦ (integral_sq_unitIntervalBump n).ge) hdisj

section CompactOperatorBridges
variable {μ : Measure E} {ℰ : (E → ℝ) → (E → ℝ) → ℝ} {𝒟 : Set (E → ℝ)} {M : ℝ}

/-- **`IsCompactOperator` from total boundedness of an energy sublevel**: if a bounded linear
operator `T` on `L²(μ)` maps the unit ball into a totally bounded energy sublevel, then `T` is
compact. -/
theorem isCompactOperator_of_mapsTo_energySublevel (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hS_tb : TotallyBounded {u : Lp ℝ 2 μ | ∃ f ∈ 𝒟, ∃ hf : MemLp f 2 μ,
      hf.toLp f = u ∧ ∫ x, f x ^ 2 ∂μ + ℰ f f ≤ M})
    (hmaps : T '' Metric.ball 0 1 ⊆ {u : Lp ℝ 2 μ | ∃ f ∈ 𝒟, ∃ hf : MemLp f 2 μ,
      hf.toLp f = u ∧ ∫ x, f x ^ 2 ∂μ + ℰ f f ≤ M}) : IsCompactOperator T :=
  (isCompactOperator_iff_isCompact_closure_image_ball (T : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) zero_lt_one).2
    ((hS_tb.subset hmaps).closure.isCompact_of_isClosed isClosed_closure)

/-- **`IsCompactOperator` from a weighted super-Poincaré inequality**. -/
theorem isCompactOperator_of_satisfiesSuperPoincare {ψ : E → ℝ} {β : ℝ → ℝ}
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hM : 0 < M) (hψnn : ∀ᵐ x ∂μ, 0 ≤ ψ x)
    (hsp : SatisfiesSuperPoincare μ ℰ 𝒟 ψ β) (hsub : ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, f - g ∈ 𝒟)
    (hquad : ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, ℰ (f - g) (f - g) ≤ 2 * (ℰ f f + ℰ g g))
    (hl1_tb : ∀ δ > 0, ∃ F : Finset (E → ℝ),
      (∀ g ∈ F, g ∈ 𝒟 ∧ ∫ x, g x ^ 2 ∂μ + ℰ g g ≤ M) ∧
      ∀ f ∈ 𝒟, ∫ x, f x ^ 2 ∂μ + ℰ f f ≤ M → ∃ g ∈ F, ∫ x, |f x - g x| * ψ x ∂μ < δ)
    (hlp : ∀ f ∈ 𝒟, MemLp f 2 μ)
    (hmaps : T '' Metric.ball 0 1 ⊆ {u : Lp ℝ 2 μ | ∃ f ∈ 𝒟, ∃ hf : MemLp f 2 μ,
      hf.toLp f = u ∧ ∫ x, f x ^ 2 ∂μ + ℰ f f ≤ M}) : IsCompactOperator T :=
  isCompactOperator_of_mapsTo_energySublevel T
    (totallyBounded_energySublevel_of_satisfiesSuperPoincare hM hψnn hsp hsub hquad hl1_tb hlp)
    hmaps

private lemma norm_toLp_le_sqrt {f : E → ℝ} (hf : MemLp f 2 μ) {B : ℝ}
    (h : ∫ x, f x ^ 2 ∂μ ≤ B) : ‖hf.toLp f‖ ≤ Real.sqrt B := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx ↦ by
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx])
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]; exact Real.sqrt_le_sqrt h

private lemma integral_sq_sub_eq_add_of_orth {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (horth : ∫ x, f x * g x ∂μ = 0) :
    ∫ x, (f x - g x) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ + ∫ x, g x ^ 2 ∂μ := by
  have hm2 : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have hn2 : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have hmn : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have h12 : Integrable (fun x ↦ f x ^ 2 - 2 * (f x * g x)) μ := hm2.sub (hmn.const_mul 2)
  rw [show (fun x ↦ (f x - g x) ^ 2) = fun x ↦ (f x ^ 2 - 2 * (f x * g x)) + g x ^ 2 by ext; ring,
    integral_add h12 hn2, integral_sub hm2 (hmn.const_mul 2), integral_const_mul, horth]; ring

private lemma not_isCompactOperator_of_separated_image {S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {u : ℕ → Lp ℝ 2 μ} {R δ : ℝ} (hδ : 0 < δ) (hbd : ∀ n, ‖u n‖ ≤ R)
    (hsep : ∀ m n, m ≠ n → δ ≤ ‖S (u m - u n)‖) : ¬ IsCompactOperator S := by
  intro hcomp
  have htb : TotallyBounded (S '' Metric.closedBall 0 R) :=
    (hcomp.isCompact_closure_image_closedBall
      (f := (S : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)) R).totallyBounded.subset subset_closure
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 htb (δ / 2) (half_pos hδ)
  have hmem : ∀ n, ∃ y ∈ t, dist (S (u n)) y < δ / 2 := fun n ↦
    let ⟨y, hy, hb⟩ := mem_iUnion₂.1
      (ht_cov ⟨u n, by simpa [Metric.mem_closedBall] using hbd n, rfl⟩)
    ⟨y, hy, Metric.mem_ball.1 hb⟩
  classical
  have : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (⟨(hmem k).choose, (hmem k).choose_spec.1⟩ : t))
  have hcm : (hmem m).choose = (hmem n).choose := congrArg Subtype.val heq
  have hlt : ‖S (u m - u n)‖ < δ := by
    rw [map_sub, ← dist_eq_norm]
    have h2 : dist (hmem m).choose (S (u n)) < δ / 2 := by
      rw [hcm, dist_comm]; exact (hmem n).choose_spec.2
    linarith [dist_triangle (S (u m)) (hmem m).choose (S (u n)), (hmem m).choose_spec.2]
  linarith [hsep m n hmn]

/-- **Non-compactness from orthogonal bounded-energy sequences and small-time dissipation**. -/
theorem not_isCompactOperator_of_orthogonal_dissipation {f : ℕ → E → ℝ} {c₀ C₁ : ℝ}
    (hc₀ : 0 < c₀) (hf : ∀ n, f n ∈ 𝒟) (hf_lp : ∀ n, MemLp (f n) 2 μ)
    (hnorm_ub : ∀ n, ∫ x, f n x ^ 2 ∂μ ≤ M) (hnorm_lb : ∀ n, c₀ ≤ ∫ x, f n x ^ 2 ∂μ)
    (henergy : ∀ n, ℰ (f n) (f n) ≤ C₁)
    (horth : ∀ m n, m ≠ n → ∫ x, f m x * f n x ∂μ = 0)
    (hquad : ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, ℰ (f - g) (f - g) ≤ 2 * (ℰ f f + ℰ g g))
    (S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hdiss : ∃ t > 0, 8 * t * C₁ ≤ c₀ ∧ ∀ m n,
      ∫ x, (f m x - f n x) ^ 2 ∂μ - ‖S ((hf_lp m).toLp (f m) - (hf_lp n).toLp (f n))‖ ^ 2 ≤
        2 * t * ℰ (f m - f n) (f m - f n)) : ¬ IsCompactOperator S := by
  obtain ⟨t, ht, htC, hbd_diss⟩ := hdiss
  refine not_isCompactOperator_of_separated_image (u := fun n ↦ (hf_lp n).toLp (f n))
    (R := Real.sqrt M) (δ := Real.sqrt c₀) (Real.sqrt_pos.2 hc₀)
    (fun n ↦ norm_toLp_le_sqrt (hf_lp n) (hnorm_ub n)) fun m n hmn ↦ ?_
  have hsq : c₀ ≤ ‖S ((hf_lp m).toLp (f m) - (hf_lp n).toLp (f n))‖ ^ 2 := by
    have hE : 2 * t * ℰ (f m - f n) (f m - f n) ≤ 8 * t * C₁ := by
      nlinarith [hquad (f m) (hf m) (f n) (hf n), henergy m, henergy n]
    have horth_eq := integral_sq_sub_eq_add_of_orth (hf_lp m) (hf_lp n) (horth m n hmn)
    linarith [hbd_diss m n, hnorm_lb m, hnorm_lb n]
  rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

private lemma norm_dyadic_pow_le_of_symmetric_semigroup (P : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (hsemi : ∀ s > 0, P (2 * s) = (P s).comp (P s))
    (hsym : ∀ s > 0, (P s : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric) :
    ∀ k : ℕ, ∀ {t : ℝ}, 0 < t → ∀ w : Lp ℝ 2 μ,
      ‖P (t / 2 ^ k) w‖ ^ (2 ^ k) ≤ ‖w‖ ^ (2 ^ k - 1) * ‖P t w‖ := by
  intro k; induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro t ht w
    have hstep : ‖P (t / 2 ^ (k + 1)) w‖ ^ 2 ≤ ‖w‖ * ‖P (t / 2 ^ k) w‖ := by
      set s : ℝ := t / 2 ^ (k + 1)
      have hs : 0 < s := by positivity
      have hinner : ‖P s w‖ ^ 2 = ⟪w, P (2 * s) w⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, hsemi s hs, ContinuousLinearMap.comp_apply]
        exact hsym s hs w (P s w)
      rw [hinner, show 2 * s = t / 2 ^ k by dsimp only [s]; rw [pow_succ]; ring]
      exact real_inner_le_norm w _
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hstep (2 ^ k)
    rw [← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ, mul_pow] at hpow
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine hpow.trans ((mul_le_mul_of_nonneg_left (ih ht w)
      (pow_nonneg (norm_nonneg w) _)).trans_eq ?_)
    rw [← mul_assoc, ← pow_add]; congr 2; omega

/-- **All-time semigroup non-compactness from disjoint-support bounded-energy sequences**. -/
theorem not_isCompactOperator_semigroup_of_disjoint {f : ℕ → E → ℝ} {c₀ C₁ : ℝ}
    (hM : 0 < M) (hc₀ : 0 < c₀) (hf : ∀ n, f n ∈ 𝒟) (hf_lp : ∀ n, MemLp (f n) 2 μ)
    (hnorm_ub : ∀ n, ∫ x, f n x ^ 2 ∂μ ≤ M) (hnorm_lb : ∀ n, c₀ ≤ ∫ x, f n x ^ 2 ∂μ)
    (henergy : ∀ n, ℰ (f n) (f n) ≤ C₁)
    (hdisj : Pairwise (Function.onFun Disjoint fun n ↦ Function.support (f n)))
    (hquad : ∀ f ∈ 𝒟, ∀ g ∈ 𝒟, ℰ (f - g) (f - g) ≤ 2 * (ℰ f f + ℰ g g))
    (P : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (hsemi : ∀ s > 0, P (2 * s) = (P s).comp (P s))
    (hsym : ∀ s > 0, (P s : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ).IsSymmetric)
    (hdiss : ∀ s > 0, ∀ m n,
      ∫ x, (f m x - f n x) ^ 2 ∂μ - ‖P s ((hf_lp m).toLp (f m) - (hf_lp n).toLp (f n))‖ ^ 2 ≤
        2 * s * ℰ (f m - f n) (f m - f n))
    {t : ℝ} (ht : 0 < t) : ¬ IsCompactOperator (P t) := by
  have horth : ∀ m n, m ≠ n → ∫ x, f m x * f n x ∂μ = 0 := fun m n hmn ↦ by
    rw [show (fun x ↦ f m x * f n x) = 0 from funext fun x ↦ by
      by_contra h
      exact Set.disjoint_left.1 (hdisj hmn) (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]; simp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 8 * (t / 2 ^ k) * C₁ ≤ c₀ := by
    obtain ⟨N, hN⟩ := exists_nat_ge (8 * t * C₁ / c₀)
    have hpow : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    refine ⟨N, ?_⟩
    rw [show 8 * (t / 2 ^ N) * C₁ = 8 * t * C₁ / 2 ^ N by ring, div_le_iff₀ (pow_pos two_pos N)]
    exact ((div_le_iff₀ hc₀).1 (hN.trans hpow)).trans_eq (mul_comm _ _)
  set s : ℝ := t / 2 ^ k; have hs : 0 < s := by positivity
  have hR_pos : 0 < 2 * Real.sqrt M := by positivity
  refine not_isCompactOperator_of_separated_image (u := fun n ↦ (hf_lp n).toLp (f n))
    (R := Real.sqrt M) (δ := (Real.sqrt c₀) ^ (2 ^ k) / (2 * Real.sqrt M) ^ (2 ^ k - 1))
    (by positivity) (fun n ↦ norm_toLp_le_sqrt (hf_lp n) (hnorm_ub n)) fun m n hmn ↦ ?_
  set w : Lp ℝ 2 μ := (hf_lp m).toLp (f m) - (hf_lp n).toLp (f n)
  have hlow_s : Real.sqrt c₀ ≤ ‖P s w‖ := by
    have hsq : c₀ ≤ ‖P s w‖ ^ 2 := by
      have hE : 2 * s * ℰ (f m - f n) (f m - f n) ≤ 8 * s * C₁ := by
        nlinarith [hquad (f m) (hf m) (f n) (hf n), henergy m, henergy n]
      have horth_eq := integral_sq_sub_eq_add_of_orth (hf_lp m) (hf_lp n) (horth m n hmn)
      linarith [hdiss s hs m n, hnorm_lb m, hnorm_lb n]
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
  have hw_le : ‖w‖ ≤ 2 * Real.sqrt M := by
    linarith [norm_sub_le ((hf_lp m).toLp (f m)) ((hf_lp n).toLp (f n)),
      norm_toLp_le_sqrt (hf_lp m) (hnorm_ub m), norm_toLp_le_sqrt (hf_lp n) (hnorm_ub n)]
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlow_s (2 ^ k)
  have h2 := norm_dyadic_pow_le_of_symmetric_semigroup P hsemi hsym k ht w
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw_le (2 ^ k - 1))
    (norm_nonneg (P t w))
  exact (div_le_iff₀' (pow_pos hR_pos _)).2 (h1.trans (h2.trans h3))
end CompactOperatorBridges
end EnergySublevelCompactness
end ProbabilityTheory
