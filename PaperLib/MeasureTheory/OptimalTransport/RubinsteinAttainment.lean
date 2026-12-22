module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.Duality.BoundedAbove

/-!
# Metric $c$-Concavity, Kantorovich–Rubinstein Attainment, and Support-Restricted Duality

This module characterizes metric $c$-concavity via $1$-Lipschitz potentials, proves attainment of
the supremum in Polish Kantorovich–Rubinstein duality (including basepoint-normalized maximizers),
develops the extended and real-valued subset Lipschitz seminorms `lipOnENorm` and `lipOnNorm` with
bounded product and exponential composition laws, and establishes support-restricted
Kantorovich–Rubinstein duality on Polish pseudometric spaces.

## Main declarations

- `MeasureTheory.cTransform_dist_coe_apply_of_lipschitzWith_one`,
  `MeasureTheory.cTransform_dist_coe_of_lipschitzWith_one`,
  `MeasureTheory.cTransformSymm_dist_coe_apply_of_lipschitzWith_one`,
  `MeasureTheory.cTransformSymm_dist_coe_of_lipschitzWith_one`,
  `MeasureTheory.lipschitzWith_one_iff_isCConcave_dist`,
  `MeasureTheory.lipschitzWith_one_iff_isCConcaveSymm_dist`:
  metric $c$-concavity equivalence with $1$-Lipschitzness and involution identity
  $\varphi^c = -\varphi$.
- `MeasureTheory.exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one`,
  `MeasureTheory.exists_lipschitzWith_one_ofReal_integral_sub_eq_wassersteinEDist_one`,
  `MeasureTheory.exists_lipschitzWith_one_abs_integral_sub_eq_wassersteinEDist_one`,
  `MeasureTheory.isGreatest_ofReal_integral_sub_integral_lipschitzWith_one`,
  `MeasureTheory.isGreatest_integral_sub_integral_lipschitzWith_one`,
  `MeasureTheory.isGreatest_abs_integral_sub_integral_lipschitzWith_one`,
  `MeasureTheory.wassersteinEDist_one_toReal_eq_sSup_lipschitzWith_one`,
  `MeasureTheory.wassersteinEDist_one_toReal_eq_sSup_abs_lipschitzWith_one`,
  `MeasureTheory.exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq_wassersteinEDist_one`,
  `MeasureTheory.isGreatest_integral_sub_integral_lipschitzWith_one_apply_eq_zero`,
  `MeasureTheory.wassersteinEDist_one_toReal_eq_sSup_lipschitzWith_one_apply_eq_zero`:
  attainment of the Polish Kantorovich–Rubinstein supremum and basepoint-normalized maximizers.
- `MeasureTheory.lipOnENorm`, `MeasureTheory.lipOnNorm`,
  `MeasureTheory.lipOnENorm_eq_iSup_edist`,
  `MeasureTheory.lipOnENorm_eq_iSup_of_eq_of_dist_eq_zero`,
  `MeasureTheory.lipOnENorm_eq_iSup`, `MeasureTheory.lipOnENorm_eq_iSup_ne`,
  `MeasureTheory.lipOnENorm_eq_zero_iff`, `MeasureTheory.lipOnENorm_eq_zero_iff_dist_ne_zero`,
  `MeasureTheory.lipOnNorm_eq_sSup_of_ne_top`,
  `MeasureTheory.lipOnENorm_mul_ne_top`, `MeasureTheory.lipOnNorm_mul_le`,
  `MeasureTheory.iInf_exp_mul_lipOnENorm_exp_neg_le`,
  `MeasureTheory.lipOnENorm_le_lipOnENorm_exp_neg_mul_iSup_exp`,
  `MeasureTheory.lipOnENorm_exp_neg_ne_top_iff`,
  `MeasureTheory.sInf_exp_mul_lipOnNorm_exp_neg_le`,
  `MeasureTheory.lipOnNorm_le_lipOnNorm_exp_neg_mul_sSup`:
  minimal subset Lipschitz seminorm, difference-quotient supremum formulas, bounded product rule,
  and two-sided local Lipschitz bounds for $\exp(-\Phi)$.
- `MeasureTheory.integrable_of_lipOnENorm_support_ne_top`,
  `MeasureTheory.ofReal_integral_sub_le_wassersteinEDist_one_of_lipschitzOnWith_support`,
  `MeasureTheory.abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one`,
  `MeasureTheory.wassersteinEDist_one_eq_iSup_lipschitzOnWith_support`,
  `MeasureTheory.wassersteinEDist_one_eq_iSup_lipschitzOnWith_support_apply_eq_zero`,
  `MeasureTheory.exists_lipschitzOnWith_one_support_integral_sub_eq_wassersteinEDist_one`,
  `MeasureTheory.isGreatest_ofReal_integral_sub_integral_lipschitzOnWith_support`,
  `MeasureTheory.isGreatest_integral_sub_integral_lipschitzOnWith_support`,
  `MeasureTheory.isGreatest_abs_integral_sub_integral_lipschitzOnWith_support`,
  `MeasureTheory.wassersteinEDist_one_toReal_eq_sSup_lipschitzOnWith_support`,
  `MeasureTheory.wassersteinEDist_one_toReal_eq_sSup_lipschitzOnWith_support_apply_eq_zero`:
  integrability, McShane extension bounds, and support-restricted Kantorovich–Rubinstein duality.
- `MeasureTheory.dirac_zero_one_attainment_witness`,
  `MeasureTheory.not_isCConcave_dist_two_mul_real`,
  `MeasureTheory.sq_support_dirac_zero_one_witness`,
  `MeasureTheory.exp_neg_Icc_zero_one_lipOnNorm_witness`:
  non-vacuity and sharpness witnesses on $\mathbb{R}$.

## References

* Nada Cvetković, Han Cheng Lie, *Upper and lower bounds for local Lipschitz stability of
  Bayesian posteriors*, arXiv:2505.23541 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Metric $c$-concavity and $1$-Lipschitz potentials -/

section MetricCConcavity

variable {X : Type*} [PseudoMetricSpace X]

/-- For a `1`-Lipschitz real potential `φ`, its infimal `dist`-transform equals `-φ` pointwise. -/
theorem cTransform_dist_coe_apply_of_lipschitzWith_one {φ : X → ℝ}
    (hφ : LipschitzWith 1 φ) (y : X) :
    TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (φ x : EReal)) y =
      (-φ y : EReal) := by
  refine le_antisymm ?_ ?_
  · simpa [dist_self] using
      TauCeti.cTransform_le (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (φ x : EReal)) y y
  · refine TauCeti.le_cTransform fun x ↦ ?_
    rw [← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hxy := hφ.le_add_mul x y
    rw [NNReal.coe_one, one_mul] at hxy
    linarith

/-- For a `1`-Lipschitz real potential `φ`, its infimal `dist`-transform equals `-φ`. -/
theorem cTransform_dist_coe_of_lipschitzWith_one {φ : X → ℝ} (hφ : LipschitzWith 1 φ) :
    TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (φ x : EReal)) =
      fun y ↦ (-φ y : EReal) :=
  funext fun y ↦ cTransform_dist_coe_apply_of_lipschitzWith_one hφ y

/-- For a `1`-Lipschitz real potential `ψ`, its symmetric infimal `dist`-transform equals `-ψ`
pointwise. -/
theorem cTransformSymm_dist_coe_apply_of_lipschitzWith_one {ψ : X → ℝ}
    (hψ : LipschitzWith 1 ψ) (x : X) :
    TauCeti.cTransformSymm (fun z : X × X ↦ dist z.1 z.2) (fun y ↦ (ψ y : EReal)) x =
      (-ψ x : EReal) := by
  have hswap : (fun p : X × X ↦ dist p.2 p.1) = fun p : X × X ↦ dist p.1 p.2 :=
    funext fun p ↦ dist_comm p.2 p.1
  rw [TauCeti.cTransformSymm_eq_cTransform, hswap]
  exact cTransform_dist_coe_apply_of_lipschitzWith_one hψ x

/-- For a `1`-Lipschitz real potential `ψ`, its symmetric infimal `dist`-transform equals `-ψ`. -/
theorem cTransformSymm_dist_coe_of_lipschitzWith_one {ψ : X → ℝ} (hψ : LipschitzWith 1 ψ) :
    TauCeti.cTransformSymm (fun z : X × X ↦ dist z.1 z.2) (fun y ↦ (ψ y : EReal)) =
      fun x ↦ (-ψ x : EReal) :=
  funext fun x ↦ cTransformSymm_dist_coe_apply_of_lipschitzWith_one hψ x

/-- A real potential `φ` on a pseudometric space is `dist`-concave if and only if it is
`1`-Lipschitz. -/
theorem lipschitzWith_one_iff_isCConcave_dist {φ : X → ℝ} :
    TauCeti.IsCConcave (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (φ x : EReal)) ↔
      LipschitzWith 1 φ := by
  constructor
  · intro hφ
    set ψ := TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2) (fun x ↦ (φ x : EReal))
    have hψ : TauCeti.cTransformSymm (fun z : X × X ↦ dist z.1 z.2) ψ =
        fun x ↦ (φ x : EReal) := (TauCeti.isCConcave_iff).1 hφ
    refine LipschitzWith.of_le_add fun x y ↦ ?_
    have hx : (φ x : EReal) =
        TauCeti.cTransformSymm (fun z : X × X ↦ dist z.1 z.2) ψ x := (congrFun hψ x).symm
    have hy : (φ y : EReal) =
        TauCeti.cTransformSymm (fun z : X × X ↦ dist z.1 z.2) ψ y := (congrFun hψ y).symm
    have hdiff : ((φ x - dist x y : ℝ) : EReal) ≤
        TauCeti.cTransformSymm (fun z : X × X ↦ dist z.1 z.2) ψ y := by
      refine TauCeti.le_cTransformSymm fun z ↦ ?_
      have hxz : (φ x : EReal) ≤ (dist x z : EReal) - ψ z := by
        rw [hx]
        exact TauCeti.cTransformSymm_le _ ψ x z
      rcases eq_or_ne (ψ z) ⊥ with hbot | hbot
      · simp [hbot]
      rcases eq_or_ne (ψ z) ⊤ with htop | htop
      · simp [htop] at hxz
      obtain ⟨r, hr⟩ : ∃ r : ℝ, ψ z = (r : EReal) :=
        ⟨(ψ z).toReal, (EReal.coe_toReal htop hbot).symm⟩
      rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hxz
      rw [hr, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [dist_triangle x y z]
    rw [← hy, EReal.coe_le_coe_iff] at hdiff
    linarith
  · intro hφ
    refine (TauCeti.isCConcave_iff).2 ?_
    have hneg : LipschitzWith 1 (fun y ↦ -φ y) := hφ.neg
    rw [cTransform_dist_coe_of_lipschitzWith_one hφ]
    simp_rw [← EReal.coe_neg]
    rw [cTransformSymm_dist_coe_of_lipschitzWith_one hneg]
    funext x
    simp

/-- A real potential `ψ` on a pseudometric space is symmetrically `dist`-concave if and only if it
is `1`-Lipschitz. -/
theorem lipschitzWith_one_iff_isCConcaveSymm_dist {ψ : X → ℝ} :
    TauCeti.IsCConcaveSymm (fun z : X × X ↦ dist z.1 z.2) (fun y ↦ (ψ y : EReal)) ↔
      LipschitzWith 1 ψ := by
  have hswap : (fun p : X × X ↦ dist p.2 p.1) = fun p : X × X ↦ dist p.1 p.2 :=
    funext fun p ↦ dist_comm p.2 p.1
  rw [TauCeti.isCConcaveSymm_iff_isCConcave, hswap]
  exact lipschitzWith_one_iff_isCConcave_dist

end MetricCConcavity

/-! ### 2. Attainment in Polish Kantorovich–Rubinstein duality -/

section KantorovichRubinsteinAttainment

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma wassersteinEDist_one_ne_top_of_hasFiniteMoment
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).1 hν

private lemma abs_integral_sub_integral_le_wassersteinEDist_one_toReal
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hfin := wassersteinEDist_one_ne_top_of_hasFiniteMoment hμ hν
  have hfμ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
  have hfν : Integrable f ν := hν.integrable_of_lipschitzWith hf
  have hpos : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h1 := ENNReal.toReal_mono hfin
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hfμ hfν)
    exact (le_max_left _ 0).trans (by simpa [ENNReal.toReal_ofReal'] using h1)
  have hneg : -(∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h1 := ENNReal.toReal_mono hfin
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf.neg hfμ.neg hfν.neg)
    simp only [Pi.neg_apply, integral_neg, neg_sub_neg] at h1
    have h2 : ∫ x, f x ∂ν - ∫ x, f x ∂μ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
      (le_max_left _ 0).trans (by simpa [ENNReal.toReal_ofReal'] using h1)
    linarith
  exact abs_le.2 ⟨by linarith, hpos⟩

/-- **Attainment in Kantorovich–Rubinstein duality on Polish spaces.** For probability measures `μ`
and `ν` with finite first moment on a Polish pseudometric Borel space, there exists a
`1`-Lipschitz real potential `f` attaining `(W₁(μ, ν)).toReal`. -/
theorem exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧
      ∫ x, f x ∂μ - ∫ x, f x ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hne : Nonempty X := μ.nonempty_of_neZero
  obtain ⟨x₀⟩ := hne
  have hc : LowerSemicontinuous (fun z : X × X ↦ edist z.1 z.2) :=
    continuous_edist.lowerSemicontinuous
  have hcX : Integrable (fun x ↦ dist x x₀) μ :=
    hμ.integrable_of_lipschitzWith (LipschitzWith.dist_left x₀)
  have hcY : Integrable (fun y ↦ dist y x₀) ν :=
    hν.integrable_of_lipschitzWith (LipschitzWith.dist_left x₀)
  have hle : ∀ x y : X, edist x y ≤ ENNReal.ofReal (dist x x₀ + dist y x₀) := fun x y ↦ by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by simpa [dist_comm x₀ y] using dist_triangle x x₀ y)
  obtain ⟨φ, ψ, A, B, -, -, hμA, hνB, hφ_int, hψ_int, hfeas, hdual⟩ :=
    TauCeti.exists_kantorovichDualValue_eq_of_le_add hc hcX hcY hle
  have haeA : ∀ᵐ x ∂μ, x ∈ A :=
    (measure_eq_zero_iff_ae_notMem.1 hμA).mono fun _ hx ↦ notMem_compl_iff.1 hx
  have haeB : ∀ᵐ y ∂ν, y ∈ B :=
    (measure_eq_zero_iff_ae_notMem.1 hνB).mono fun _ hy ↦ notMem_compl_iff.1 hy
  obtain ⟨x₁, hx₁⟩ := haeA.exists
  obtain ⟨y₁, hy₁⟩ := haeB.exists
  have hBne : Nonempty B := ⟨⟨y₁, hy₁⟩⟩
  have hfeasR : ∀ x ∈ A, ∀ y ∈ B, φ x + ψ y ≤ dist x y := fun x hx y hy ↦ by
    have hxy := hfeas x hx y hy
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hxy
  let f : X → ℝ := fun x ↦ ⨅ y : B, (dist x y.val - ψ y.val)
  have hbdd : ∀ x : X, BddBelow (range fun y : B ↦ dist x y.val - ψ y.val) := fun x ↦ by
    refine ⟨φ x₁ - dist x x₁, forall_mem_range.2 fun y ↦ ?_⟩
    have h1 := hfeasR x₁ hx₁ y.val y.property
    have h2 := dist_triangle x₁ x y.val
    rw [dist_comm x₁ x] at h2
    linarith
  have hf : LipschitzWith 1 f := LipschitzWith.of_le_add fun x x' ↦ by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    have h1 : f x ≤ dist x y.val - ψ y.val := ciInf_le (hbdd x) y
    have h2 := dist_triangle x x' y.val
    linarith
  have hφf : ∀ x ∈ A, φ x ≤ f x := fun x hx ↦ le_ciInf fun y ↦ by
    linarith [hfeasR x hx y.val y.property]
  have hψf : ∀ y ∈ B, ψ y ≤ -f y := fun y hy ↦ by
    have h1 : f y ≤ dist y y - ψ y := ciInf_le (hbdd y) ⟨y, hy⟩
    rw [dist_self] at h1
    linarith
  have hfμ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
  have hfν : Integrable f ν := hν.integrable_of_lipschitzWith hf
  have hIμ : ∫ x, φ x ∂μ ≤ ∫ x, f x ∂μ :=
    integral_mono_ae hφ_int hfμ (haeA.mono hφf)
  have hIν : ∫ y, ψ y ∂ν ≤ ∫ y, -f y ∂ν :=
    integral_mono_ae hψ_int hfν.neg (haeB.mono hψf)
  rw [integral_neg] at hIν
  have hW_eq : TauCeti.wassersteinEDist 1 μ ν =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2) μ ν :=
    TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist μ ν
  have hlower : (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
    rw [hW_eq, ← hdual, TauCeti.kantorovichDualValue_def]
    linarith
  have hupper : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
    (le_abs_self _).trans (abs_integral_sub_integral_le_wassersteinEDist_one_toReal hμ hν hf)
  exact ⟨f, hf, le_antisymm hupper hlower⟩

/-- Extended-nonnegative attainment in Polish Kantorovich–Rubinstein duality. -/
theorem exists_lipschitzWith_one_ofReal_integral_sub_eq_wassersteinEDist_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) = TauCeti.wassersteinEDist 1 μ ν := by
  obtain ⟨f, hf, heq⟩ := exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one hμ hν
  refine ⟨f, hf, ?_⟩
  rw [heq, ENNReal.ofReal_toReal (wassersteinEDist_one_ne_top_of_hasFiniteMoment hμ hν)]

/-- Absolute-difference attainment in Polish Kantorovich–Rubinstein duality. -/
theorem exists_lipschitzWith_one_abs_integral_sub_eq_wassersteinEDist_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨f, hf, heq⟩ := exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one hμ hν
  refine ⟨f, hf, ?_⟩
  rw [heq, abs_of_nonneg ENNReal.toReal_nonneg]

/-- `IsGreatest` form of Polish Kantorovich–Rubinstein duality in `ℝ≥0∞`. -/
theorem isGreatest_ofReal_integral_sub_integral_lipschitzWith_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsGreatest {r : ℝ≥0∞ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) = r}
      (TauCeti.wassersteinEDist 1 μ ν) := by
  refine ⟨exists_lipschitzWith_one_ofReal_integral_sub_eq_wassersteinEDist_one hμ hν, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf
    (hμ.integrable_of_lipschitzWith hf) (hν.integrable_of_lipschitzWith hf)

/-- `IsGreatest` form of Polish Kantorovich–Rubinstein duality in `ℝ`. -/
theorem isGreatest_integral_sub_integral_lipschitzWith_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsGreatest {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ ∫ x, f x ∂μ - ∫ x, f x ∂ν = r}
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  refine ⟨exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one hμ hν, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact (le_abs_self _).trans (abs_integral_sub_integral_le_wassersteinEDist_one_toReal hμ hν hf)

/-- Absolute-difference `IsGreatest` form of Polish Kantorovich–Rubinstein duality in `ℝ`. -/
theorem isGreatest_abs_integral_sub_integral_lipschitzWith_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsGreatest {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |∫ x, f x ∂μ - ∫ x, f x ∂ν| = r}
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  refine ⟨exists_lipschitzWith_one_abs_integral_sub_eq_wassersteinEDist_one hμ hν, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  exact abs_integral_sub_integral_le_wassersteinEDist_one_toReal hμ hν hf

/-- Real `sSup` form of Polish Kantorovich–Rubinstein duality. -/
theorem wassersteinEDist_one_toReal_eq_sSup_lipschitzWith_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ ∫ x, f x ∂μ - ∫ x, f x ∂ν = r} :=
  (isGreatest_integral_sub_integral_lipschitzWith_one hμ hν).csSup_eq.symm

/-- Real absolute-difference `sSup` form of Polish Kantorovich–Rubinstein duality. -/
theorem wassersteinEDist_one_toReal_eq_sSup_abs_lipschitzWith_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |∫ x, f x ∂μ - ∫ x, f x ∂ν| = r} :=
  (isGreatest_abs_integral_sub_integral_lipschitzWith_one hμ hν).csSup_eq.symm

/-- **Basepoint-normalized attainment in Polish Kantorovich–Rubinstein duality.** For any
basepoint `x₀ : X`, there exists a `1`-Lipschitz real potential `f` vanishing at `x₀` whose
expectation difference attains `(W₁(μ, ν)).toReal`. -/
theorem exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq_wassersteinEDist_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) (x₀ : X) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧ f x₀ = 0 ∧
      ∫ x, f x ∂μ - ∫ x, f x ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨f, hf, heq⟩ := exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one hμ hν
  have hg : LipschitzWith 1 fun x ↦ f x - f x₀ := LipschitzWith.of_le_add fun x y ↦ by
    have hxy := hf.le_add_mul x y
    rw [NNReal.coe_one, one_mul] at hxy
    linarith
  refine ⟨fun x ↦ f x - f x₀, hg, sub_self _, ?_⟩
  rw [integral_sub (hμ.integrable_of_lipschitzWith hf) (integrable_const _),
    integral_sub (hν.integrable_of_lipschitzWith hf) (integrable_const _)]
  simp [heq]

/-- Basepoint-normalized `IsGreatest` form of Polish Kantorovich–Rubinstein duality in `ℝ`. -/
theorem isGreatest_integral_sub_integral_lipschitzWith_one_apply_eq_zero
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) (x₀ : X) :
    IsGreatest {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ f x₀ = 0 ∧
        ∫ x, f x ∂μ - ∫ x, f x ∂ν = r}
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  refine ⟨exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq_wassersteinEDist_one hμ hν x₀, ?_⟩
  rintro r ⟨f, hf, -, rfl⟩
  exact (le_abs_self _).trans (abs_integral_sub_integral_le_wassersteinEDist_one_toReal hμ hν hf)

/-- Basepoint-normalized real `sSup` form of Polish Kantorovich–Rubinstein duality. -/
theorem wassersteinEDist_one_toReal_eq_sSup_lipschitzWith_one_apply_eq_zero
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) (x₀ : X) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ f x₀ = 0 ∧
        ∫ x, f x ∂μ - ∫ x, f x ∂ν = r} :=
  (isGreatest_integral_sub_integral_lipschitzWith_one_apply_eq_zero hμ hν x₀).csSup_eq.symm

end KantorovichRubinsteinAttainment

/-! ### 3. Subset Lipschitz seminorm `lipOnENorm` / `lipOnNorm` and calculus -/

section LipOnNorm

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- The extended-nonnegative minimal Lipschitz constant of `g : X → ℝ` on a subset `s : Set X`. -/
@[expose] def lipOnENorm (g : X → ℝ) (s : Set X) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzOnWith K g s), (K : ℝ≥0∞)

/-- The real-valued minimal Lipschitz constant of `g : X → ℝ` on `s : Set X` (taking the
totalized value `0` when `lipOnENorm g s = ∞`; guard uses with `lipOnENorm g s ≠ ∞`). -/
@[expose] def lipOnNorm (g : X → ℝ) (s : Set X) : ℝ :=
  (lipOnENorm g s).toReal

theorem lipOnENorm_def (g : X → ℝ) (s : Set X) :
    lipOnENorm g s = ⨅ (K : ℝ≥0) (_ : LipschitzOnWith K g s), (K : ℝ≥0∞) := rfl

theorem lipOnNorm_def (g : X → ℝ) (s : Set X) :
    lipOnNorm g s = (lipOnENorm g s).toReal := rfl

theorem lipOnNorm_nonneg (g : X → ℝ) (s : Set X) : 0 ≤ lipOnNorm g s :=
  ENNReal.toReal_nonneg

theorem lipOnENorm_ne_top_iff (g : X → ℝ) (s : Set X) :
    lipOnENorm g s ≠ ∞ ↔ ∃ K : ℝ≥0, LipschitzOnWith K g s := by
  rw [lipOnENorm_def, ← lt_top_iff_ne_top, iInf_lt_top]
  simp [iInf_lt_top]

/-- Monotonicity of `lipOnENorm` under subset inclusion. -/
theorem lipOnENorm_mono {g : X → ℝ} {s t : Set X} (hst : s ⊆ t) :
    lipOnENorm g s ≤ lipOnENorm g t := by
  simp only [lipOnENorm_def]
  exact le_iInf₂ fun K hK ↦ iInf₂_le K (hK.mono hst)

/-- Monotonicity of `lipOnNorm` under subset inclusion when `g` is Lipschitz on the larger set. -/
theorem lipOnNorm_mono {g : X → ℝ} {s t : Set X} (hst : s ⊆ t) (ht : lipOnENorm g t ≠ ∞) :
    lipOnNorm g s ≤ lipOnNorm g t :=
  ENNReal.toReal_mono ht (lipOnENorm_mono hst)

@[simp]
theorem lipOnENorm_empty (g : X → ℝ) : lipOnENorm g ∅ = 0 :=
  nonpos_iff_eq_zero.1 <|
    (iInf₂_le (0 : ℝ≥0) (by simp [LipschitzOnWith] : LipschitzOnWith 0 g ∅)).trans (by simp)

@[simp]
theorem lipOnNorm_empty (g : X → ℝ) : lipOnNorm g ∅ = 0 := by
  simp [lipOnNorm_def]

@[simp]
theorem lipOnENorm_singleton (g : X → ℝ) (x : X) : lipOnENorm g {x} = 0 :=
  nonpos_iff_eq_zero.1 <|
    (iInf₂_le (0 : ℝ≥0) (by simp [LipschitzOnWith] : LipschitzOnWith 0 g {x})).trans (by simp)

@[simp]
theorem lipOnNorm_singleton (g : X → ℝ) (x : X) : lipOnNorm g {x} = 0 := by
  simp [lipOnNorm_def]

@[simp]
theorem lipOnENorm_const (c : ℝ) (s : Set X) : lipOnENorm (fun _ ↦ c) s = 0 :=
  nonpos_iff_eq_zero.1 <|
    (iInf₂_le (0 : ℝ≥0) (by simp [LipschitzOnWith] : LipschitzOnWith 0 (fun _ : X ↦ c) s)).trans
      (by simp)

@[simp]
theorem lipOnNorm_const (c : ℝ) (s : Set X) : lipOnNorm (fun _ ↦ c) s = 0 := by
  simp [lipOnNorm_def]

@[simp]
theorem lipOnENorm_neg (g : X → ℝ) (s : Set X) : lipOnENorm (fun x ↦ -g x) s = lipOnENorm g s := by
  have heq : ∀ K : ℝ≥0, LipschitzOnWith K (fun x ↦ -g x) s ↔ LipschitzOnWith K g s := fun K ↦ by
    simp only [LipschitzOnWith, edist_dist, Real.dist_eq, neg_sub_neg, abs_sub_comm]
  simp only [lipOnENorm_def, heq]

@[simp]
theorem lipOnNorm_neg (g : X → ℝ) (s : Set X) : lipOnNorm (fun x ↦ -g x) s = lipOnNorm g s := by
  simp [lipOnNorm_def]

@[simp]
theorem lipOnENorm_add_const (g : X → ℝ) (c : ℝ) (s : Set X) :
    lipOnENorm (fun x ↦ g x + c) s = lipOnENorm g s := by
  have heq : ∀ K : ℝ≥0, LipschitzOnWith K (fun x ↦ g x + c) s ↔ LipschitzOnWith K g s := fun K ↦ by
    simp only [LipschitzOnWith, edist_add_right]
  simp only [lipOnENorm_def, heq]

@[simp]
theorem lipOnNorm_add_const (g : X → ℝ) (c : ℝ) (s : Set X) :
    lipOnNorm (fun x ↦ g x + c) s = lipOnNorm g s := by
  simp [lipOnNorm_def]

@[simp]
theorem lipOnENorm_sub_const (g : X → ℝ) (c : ℝ) (s : Set X) :
    lipOnENorm (fun x ↦ g x - c) s = lipOnENorm g s := by
  simpa only [sub_eq_add_neg] using lipOnENorm_add_const g (-c) s

@[simp]
theorem lipOnNorm_sub_const (g : X → ℝ) (c : ℝ) (s : Set X) :
    lipOnNorm (fun x ↦ g x - c) s = lipOnNorm g s := by
  simp [lipOnNorm_def]

/-- Subadditivity of `lipOnENorm` under pointwise addition. -/
theorem lipOnENorm_add_le (f g : X → ℝ) (s : Set X) :
    lipOnENorm (fun x ↦ f x + g x) s ≤ lipOnENorm f s + lipOnENorm g s := by
  rw [lipOnENorm_def, lipOnENorm_def, lipOnENorm_def]
  refine ENNReal.le_iInf₂_add_iInf₂ fun Kf hKf Kg hKg ↦ ?_
  have hadd : LipschitzOnWith (Kf + Kg) (fun x ↦ f x + g x) s := hKf.add hKg
  exact (iInf₂_le (Kf + Kg) hadd).trans_eq (by simp)

/-- Subadditivity of `lipOnNorm` under pointwise addition when both summands are Lipschitz on
`s`. -/
theorem lipOnNorm_add_le {f g : X → ℝ} {s : Set X}
    (hf : lipOnENorm f s ≠ ∞) (hg : lipOnENorm g s ≠ ∞) :
    lipOnNorm (fun x ↦ f x + g x) s ≤ lipOnNorm f s + lipOnNorm g s := by
  rw [lipOnNorm_def, lipOnNorm_def, lipOnNorm_def, ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (lipOnENorm_add_le f g s)

/-- Absolute homogeneity of `lipOnENorm` under real scalar multiplication. -/
theorem lipOnENorm_const_mul (c : ℝ) (g : X → ℝ) (s : Set X) :
    lipOnENorm (fun x ↦ c * g x) s = ENNReal.ofReal |c| * lipOnENorm g s := by
  by_cases hc : c = 0
  · subst hc
    simp
  have hcpos : 0 < |c| := abs_pos.2 hc
  have heq : ∀ K : ℝ≥0, LipschitzOnWith K (fun x ↦ c * g x) s ↔
      LipschitzOnWith (K / ‖c‖₊) g s := fun K ↦ by
    have hnnpos : (0 : ℝ≥0∞) < (‖c‖₊ : ℝ≥0∞) := by
      rw [ENNReal.coe_pos, nnNorm_pos]
      exact hc
    have hne0 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := hnnpos.ne'
    have hcoe_abs : ENNReal.ofReal |c| = (‖c‖₊ : ℝ≥0∞) := by
      rw [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
    simp only [LipschitzOnWith, edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c), hcoe_abs, ENNReal.coe_div (nnNorm_ne_zero_iff.2 hc)]
    constructor <;> intro h x hx y hy
    · have h1 := h hx hy
      rw [mul_comm (‖c‖₊ : ℝ≥0∞)] at h1
      rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.coe_ne_top)).2 h1
    · calc (‖c‖₊ : ℝ≥0∞) * ENNReal.ofReal |g x - g y|
          ≤ (‖c‖₊ : ℝ≥0∞) * ((K : ℝ≥0∞) / (‖c‖₊ : ℝ≥0∞) * edist x y) :=
            mul_le_mul_right (h hx hy) (‖c‖₊ : ℝ≥0∞)
        _ = (K : ℝ≥0∞) * edist x y := by
            rw [← mul_assoc, div_eq_mul_inv, mul_comm (K : ℝ≥0∞), ← mul_assoc,
              ENNReal.mul_inv_cancel hne0 ENNReal.coe_ne_top, one_mul]
  refine le_antisymm ?_ ?_
  · rw [lipOnENorm_def, lipOnENorm_def,
      ENNReal.mul_iInf_of_ne (by simpa [hcpos]) ENNReal.ofReal_ne_top]
    refine le_iInf fun K ↦ ?_
    rw [ENNReal.mul_iInf_of_ne (by simpa [hcpos]) ENNReal.ofReal_ne_top]
    refine le_iInf fun hK ↦ ?_
    have hK' : LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * g x) s := by
      rw [heq]
      rwa [mul_div_cancel_left₀ _ (nnNorm_ne_zero_iff.2 hc)]
    refine (iInf₂_le (‖c‖₊ * K) hK').trans_eq ?_
    rw [ENNReal.coe_mul, ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
  · rw [lipOnENorm_def, lipOnENorm_def]
    refine le_iInf₂ fun K hK ↦ ?_
    rw [heq] at hK
    have hle : (⨅ K' : ℝ≥0, ⨅ (_ : LipschitzOnWith K' g s), (K' : ℝ≥0∞)) ≤
        ((K / ‖c‖₊ : ℝ≥0) : ℝ≥0∞) := iInf₂_le (K / ‖c‖₊) hK
    have hne0 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero]
      exact nnNorm_ne_zero_iff.2 hc
    calc ENNReal.ofReal |c| * (⨅ K' : ℝ≥0, ⨅ (_ : LipschitzOnWith K' g s), (K' : ℝ≥0∞))
        ≤ ENNReal.ofReal |c| * ((K / ‖c‖₊ : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul_right hle (ENNReal.ofReal |c|)
      _ = (K : ℝ≥0∞) := by
          rw [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm,
            ENNReal.coe_div (nnNorm_ne_zero_iff.2 hc), div_eq_mul_inv,
            mul_comm (K : ℝ≥0∞), ← mul_assoc,
            ENNReal.mul_inv_cancel hne0 ENNReal.coe_ne_top, one_mul]

/-- Absolute homogeneity of `lipOnNorm` under real scalar multiplication. -/
theorem lipOnNorm_const_mul (c : ℝ) (g : X → ℝ) (s : Set X) :
    lipOnNorm (fun x ↦ c * g x) s = |c| * lipOnNorm g s := by
  rw [lipOnNorm_def, lipOnENorm_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
    ← lipOnNorm_def]

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- **Difference-quotient supremum characterization in `ℝ≥0∞`.** On any pseudometric space,
`lipOnENorm g s` equals the supremum of `edist (g x) (g y) / edist x y` over `x, y ∈ s`. -/
theorem lipOnENorm_eq_iSup_edist (g : X → ℝ) (s : Set X) :
    lipOnENorm g s = ⨆ (x ∈ s) (y ∈ s), edist (g x) (g y) / edist x y := by
  set S : ℝ≥0∞ := ⨆ (x ∈ s) (y ∈ s), edist (g x) (g y) / edist x y
  refine le_antisymm ?_ ?_
  · by_cases hS : S = ⊤
    · simp [hS]
    let K : ℝ≥0 := S.toNNReal
    have hK_eq : (K : ℝ≥0∞) = S := ENNReal.coe_toNNReal hS
    have hK : LipschitzOnWith K g s := by
      intro x hx y hy
      have hxy : edist (g x) (g y) / edist x y ≤ (K : ℝ≥0∞) := by
        rw [hK_eq]
        exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
      by_cases hd0 : edist x y = 0
      · have hg0 : edist (g x) (g y) = 0 := by
          by_contra hgne
          have htop : edist (g x) (g y) / edist x y = ⊤ := by
            rw [hd0]
            exact ENNReal.div_zero hgne
          rw [htop] at hxy
          exact hS (top_le_iff.1 (hK_eq ▸ hxy))
        simp [hd0, hg0]
      · exact (ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl (edist_ne_top x y))).1 hxy
    rw [lipOnENorm_def]
    exact (iInf₂_le K hK).trans_eq hK_eq
  · refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
    rw [lipOnENorm_def]
    refine le_iInf₂ fun K hK ↦ ?_
    by_cases hd0 : edist x y = 0
    · have hg0 : edist (g x) (g y) = 0 :=
        nonpos_iff_eq_zero.1 (by simpa [hd0] using hK hx hy)
      simp [hd0, hg0]
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl (edist_ne_top x y))).2 (hK hx hy)

/-- If `lipOnENorm g s ≠ ∞`, then `g` is Lipschitz on `s` with constant `(lipOnENorm g s).toNNReal`.
-/
theorem lipschitzOnWith_toNNReal_lipOnENorm {g : X → ℝ} {s : Set X} (hg : lipOnENorm g s ≠ ∞) :
    LipschitzOnWith (lipOnENorm g s).toNNReal g s := by
  intro x hx y hy
  rw [ENNReal.coe_toNNReal hg, lipOnENorm_eq_iSup_edist]
  have hxy : edist (g x) (g y) / edist x y ≤
      ⨆ a ∈ s, ⨆ b ∈ s, edist (g a) (g b) / edist a b :=
    le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  by_cases hd0 : edist x y = 0
  · have hg0 : edist (g x) (g y) = 0 := by
      by_contra hgne
      have htop : edist (g x) (g y) / edist x y = ⊤ := by
        rw [hd0]
        exact ENNReal.div_zero hgne
      rw [htop, ← lipOnENorm_eq_iSup_edist] at hxy
      exact hg (top_le_iff.1 hxy)
    simp [hd0, hg0]
  · exact (ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl (edist_ne_top x y))).1 hxy

theorem lipOnENorm_le_iff {g : X → ℝ} {s : Set X} {K : ℝ≥0} :
    lipOnENorm g s ≤ (K : ℝ≥0∞) ↔ LipschitzOnWith K g s := by
  constructor
  · intro h
    have hfin : lipOnENorm g s ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hle : (lipOnENorm g s).toNNReal ≤ K := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
      exact h
    exact (lipschitzOnWith_toNNReal_lipOnENorm hfin).weaken hle
  · intro h
    rw [lipOnENorm_def]
    exact iInf₂_le K h

theorem lipOnNorm_le_iff {g : X → ℝ} {s : Set X} {K : ℝ≥0} (hg : lipOnENorm g s ≠ ∞) :
    lipOnNorm g s ≤ (K : ℝ) ↔ LipschitzOnWith K g s := by
  rw [lipOnNorm_def, ← lipOnENorm_le_iff, ← ENNReal.coe_toNNReal hg, ENNReal.coe_toReal,
    NNReal.coe_le_coe, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hg]

/-- Pairwise real Lipschitz inequality attained by `lipOnNorm g s` on `s`. -/
theorem abs_sub_le_lipOnNorm_mul_dist {g : X → ℝ} {s : Set X} (hg : lipOnENorm g s ≠ ∞)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    |g x - g y| ≤ lipOnNorm g s * dist x y := by
  have hlip := (lipschitzOnWith_toNNReal_lipOnENorm hg).dist_le_mul x hx y hy
  rwa [Real.dist_eq, ENNReal.coe_toNNReal_eq_toReal, ← lipOnNorm_def] at hlip

/-- **Difference-quotient supremum formula on pseudometric spaces** when `g` respects
zero-distance pairs on `s`. -/
theorem lipOnENorm_eq_iSup_of_eq_of_dist_eq_zero {g : X → ℝ} {s : Set X}
    (hsep : ∀ x ∈ s, ∀ y ∈ s, dist x y = 0 → g x = g y) :
    lipOnENorm g s =
      ⨆ (x ∈ s) (y ∈ s) (_ : dist x y ≠ 0), ENNReal.ofReal (|g x - g y| / dist x y) := by
  rw [lipOnENorm_eq_iSup_edist]
  refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
  by_cases hd0 : dist x y = 0
  · have hg : g x = g y := hsep x hx y hy hd0
    simp [hd0, hg]
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    rw [iSup_pos hd0, edist_dist, edist_dist, Real.dist_eq, ENNReal.ofReal_div_of_pos hpos]

/-- On a pseudometric space, `lipOnENorm g s = 0` iff `g` is constant on `s`. -/
theorem lipOnENorm_eq_zero_iff (g : X → ℝ) (s : Set X) :
    lipOnENorm g s = 0 ↔ ∀ x ∈ s, ∀ y ∈ s, g x = g y := by
  constructor
  · intro h x hx y hy
    have hfin : lipOnENorm g s ≠ ∞ := by simp [h]
    have hle := abs_sub_le_lipOnNorm_mul_dist hfin hx hy
    rw [lipOnNorm_def, h, ENNReal.toReal_zero, zero_mul] at hle
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
  · intro h
    refine nonpos_iff_eq_zero.1
      (lipOnENorm_le_iff.2 (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_))
    rw [h x hx y hy, dist_self, NNReal.coe_zero, zero_mul]

theorem lipOnNorm_eq_zero_iff {g : X → ℝ} {s : Set X} (hg : lipOnENorm g s ≠ ∞) :
    lipOnNorm g s = 0 ↔ ∀ x ∈ s, ∀ y ∈ s, g x = g y := by
  rw [lipOnNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hg, lipOnENorm_eq_zero_iff]

/-- Real `sSup` characterization of `lipOnNorm g s` when `lipOnENorm g s ≠ ∞`. -/
theorem lipOnNorm_eq_sSup_of_ne_top {g : X → ℝ} {s : Set X} (hg : lipOnENorm g s ≠ ∞) :
    lipOnNorm g s =
      sSup {r : ℝ | ∃ x ∈ s, ∃ y ∈ s, dist x y ≠ 0 ∧ r = |g x - g y| / dist x y} := by
  set S : Set ℝ := {r : ℝ | ∃ x ∈ s, ∃ y ∈ s, dist x y ≠ 0 ∧ r = |g x - g y| / dist x y}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]
    refine (lipOnNorm_eq_zero_iff hg).2 fun x hx y hy ↦ ?_
    by_cases hd0 : dist x y = 0
    · have hlip := (lipschitzOnWith_toNNReal_lipOnENorm hg).dist_le_mul x hx y hy
      rw [hd0, mul_zero, Real.dist_eq] at hlip
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hlip)
    · exfalso
      have hmem : |g x - g y| / dist x y ∈ S := ⟨x, hx, y, hy, hd0, rfl⟩
      rw [hS] at hmem
      exact hmem
  · have hbdd : BddAbove S := ⟨lipOnNorm g s, by
      rintro r ⟨x, hx, y, hy, hd0, rfl⟩
      have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      exact (div_le_iff₀ hpos).2 (abs_sub_le_lipOnNorm_mul_dist hg hx hy)⟩
    refine le_antisymm ?_ (csSup_le hS fun r ⟨x, hx, y, hy, hd0, hr⟩ ↦ by
      rw [hr]
      have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      exact (div_le_iff₀ hpos).2 (abs_sub_le_lipOnNorm_mul_dist hg hx hy))
    have hKnonneg : 0 ≤ sSup S := by
      obtain ⟨r, x, hx, y, hy, hd0, rfl⟩ := hS
      exact (div_nonneg (abs_nonneg _) dist_nonneg).trans (le_csSup hbdd ⟨x, hx, y, hy, hd0, rfl⟩)
    let K : ℝ≥0 := ⟨sSup S, hKnonneg⟩
    suffices hLip : LipschitzOnWith K g s from (lipOnNorm_le_iff hg).2 hLip
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq]
    by_cases hd0 : dist x y = 0
    · have hlip := (lipschitzOnWith_toNNReal_lipOnENorm hg).dist_le_mul x hx y hy
      rw [hd0, mul_zero, Real.dist_eq] at hlip
      have h0 : g x - g y = 0 := abs_nonpos_iff.1 hlip
      simp [hd0, h0]
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      exact (div_le_iff₀ hpos).1 (le_csSup hbdd ⟨x, hx, y, hy, hd0, rfl⟩)

private lemma lipschitzOnWith_mul_bound {f g : X → ℝ} {s : Set X} {Mf Mg : ℝ}
    (hf : lipOnENorm f s ≠ ∞) (hg : lipOnENorm g s ≠ ∞)
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hfbd : ∀ x ∈ s, |f x| ≤ Mf) (hgbd : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith
      ⟨Mf * lipOnNorm g s + Mg * lipOnNorm f s,
        add_nonneg (mul_nonneg hMf (lipOnNorm_nonneg g s))
          (mul_nonneg hMg (lipOnNorm_nonneg f s))⟩
      (fun x ↦ f x * g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq]
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  calc |f x * g x - f y * g y|
      ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (by simp [abs_mul])
    _ ≤ Mf * (lipOnNorm g s * dist x y) + (lipOnNorm f s * dist x y) * Mg :=
        add_le_add
          (mul_le_mul (hfbd x hx) (abs_sub_le_lipOnNorm_mul_dist hg hx hy)
            (abs_nonneg _) hMf)
          (mul_le_mul (abs_sub_le_lipOnNorm_mul_dist hf hx hy) (hgbd y hy)
            (abs_nonneg _) (mul_nonneg (lipOnNorm_nonneg f s) dist_nonneg))
    _ = (Mf * lipOnNorm g s + Mg * lipOnNorm f s) * dist x y := by ring

/-- **Product rule on bounded sets (finiteness).** If `f` and `g` are Lipschitz and bounded on `s`,
their pointwise product is Lipschitz on `s`. -/
theorem lipOnENorm_mul_ne_top {f g : X → ℝ} {s : Set X} {Mf Mg : ℝ}
    (hf : lipOnENorm f s ≠ ∞) (hg : lipOnENorm g s ≠ ∞)
    (hfbd : ∀ x ∈ s, |f x| ≤ Mf) (hgbd : ∀ x ∈ s, |g x| ≤ Mg) :
    lipOnENorm (fun x ↦ f x * g x) s ≠ ∞ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hfbd x₀ hx₀)
  have hMg : 0 ≤ Mg := (abs_nonneg _).trans (hgbd x₀ hx₀)
  exact (lipOnENorm_ne_top_iff _ _).2 ⟨_, lipschitzOnWith_mul_bound hf hg hMf hMg hfbd hgbd⟩

/-- **Product rule on bounded sets (quantitative bound).** -/
theorem lipOnNorm_mul_le {f g : X → ℝ} {s : Set X} {Mf Mg : ℝ}
    (hf : lipOnENorm f s ≠ ∞) (hg : lipOnENorm g s ≠ ∞)
    (hfbd : ∀ x ∈ s, |f x| ≤ Mf) (hgbd : ∀ x ∈ s, |g x| ≤ Mg) :
    lipOnNorm (fun x ↦ f x * g x) s ≤ Mf * lipOnNorm g s + Mg * lipOnNorm f s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hfbd x₀ hx₀)
  have hMg : 0 ≤ Mg := (abs_nonneg _).trans (hgbd x₀ hx₀)
  exact (lipOnNorm_le_iff (lipOnENorm_mul_ne_top hf hg hfbd hgbd)).2
    (lipschitzOnWith_mul_bound hf hg hMf hMg hfbd hgbd)

/-! #### Exponential composition calculus for `exp (-Φ)` -/

private lemma exp_neg_sub_le_of_le {a b : ℝ} :
    Real.exp (-a) - Real.exp (-b) ≤ Real.exp (-a) * (b - a) := by
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  calc Real.exp (-a) - Real.exp (-b)
      = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp (-a) * (b - a) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

private lemma abs_exp_neg_sub_le (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ max (Real.exp (-a)) (Real.exp (-b)) * |a - b| := by
  rcases le_total a b with hab | hba
  · have hnn : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hab))
    have hmax : Real.exp (-a) = max (Real.exp (-a)) (Real.exp (-b)) :=
      (max_eq_left (Real.exp_le_exp.2 (neg_le_neg hab))).symm
    rw [abs_of_nonneg hnn, ← abs_neg (a - b), neg_sub, abs_of_nonneg (sub_nonneg.2 hab), ← hmax]
    exact exp_neg_sub_le_of_le
  · have hnn : 0 ≤ Real.exp (-b) - Real.exp (-a) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hba))
    have hmax : Real.exp (-b) = max (Real.exp (-a)) (Real.exp (-b)) :=
      (max_eq_right (Real.exp_le_exp.2 (neg_le_neg hba))).symm
    rw [abs_sub_comm (Real.exp (-a)), abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.2 hba), ← hmax]
    exact exp_neg_sub_le_of_le

private lemma sub_le_exp_mul_exp_neg_sub_of_le {a b : ℝ} :
    b - a ≤ Real.exp b * (Real.exp (-a) - Real.exp (-b)) := by
  have h1 : b - a ≤ Real.exp (b - a) - 1 := by linarith [Real.add_one_le_exp (b - a)]
  calc b - a ≤ Real.exp (b - a) - 1 := h1
    _ = Real.exp b * (Real.exp (-a) - Real.exp (-b)) := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        simp only [sub_eq_add_neg]

private lemma abs_sub_le_max_exp_mul_abs_exp_neg_sub (a b : ℝ) :
    |a - b| ≤ max (Real.exp a) (Real.exp b) * |Real.exp (-a) - Real.exp (-b)| := by
  rcases le_total a b with hab | hba
  · have hnn : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hab))
    have hmax : Real.exp b = max (Real.exp a) (Real.exp b) :=
      (max_eq_right (Real.exp_le_exp.2 hab)).symm
    rw [← abs_neg (a - b), neg_sub, abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg hnn, ← hmax]
    exact sub_le_exp_mul_exp_neg_sub_of_le
  · have hnn : 0 ≤ Real.exp (-b) - Real.exp (-a) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hba))
    have hmax : Real.exp a = max (Real.exp a) (Real.exp b) :=
      (max_eq_left (Real.exp_le_exp.2 hba)).symm
    rw [abs_of_nonneg (sub_nonneg.2 hba), abs_sub_comm (Real.exp (-a)), abs_of_nonneg hnn, ← hmax]
    exact sub_le_exp_mul_exp_neg_sub_of_le

/-- **Extended lower-bound composition inequality for `exp (-Φ)`.** Holds unconditionally in
`ℝ≥0∞` without boundedness or nonemptiness side conditions. -/
theorem iInf_exp_mul_lipOnENorm_exp_neg_le (Φ : X → ℝ) (M : Set X) :
    (⨅ x ∈ M, ENNReal.ofReal (Real.exp (Φ x))) * lipOnENorm (fun x ↦ Real.exp (-Φ x)) M ≤
      lipOnENorm Φ M := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  set m : ℝ≥0∞ := ⨅ x ∈ M, ENNReal.ofReal (Real.exp (Φ x))
  by_cases hm0 : m = 0
  · simp [hm0]
  by_cases hΦ : lipOnENorm Φ M = ⊤
  · simp [hΦ]
  have hm_top : m ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le z₀ hz₀)
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_top
  have hm_le : ∀ x ∈ M, m.toReal ≤ Real.exp (Φ x) := fun x hx ↦
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (iInf₂_le x hx)
  let C : ℝ := lipOnNorm Φ M / m.toReal
  have hC : 0 ≤ C := div_nonneg (lipOnNorm_nonneg Φ M) hm_pos.le
  let K : ℝ≥0 := ⟨C, hC⟩
  have hKcoe : (K : ℝ) = C := rfl
  have hLip : LipschitzOnWith K (fun x ↦ Real.exp (-Φ x)) M := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, hKcoe]
    have hmax : max (Real.exp (-Φ x)) (Real.exp (-Φ y)) ≤ (m.toReal)⁻¹ := by
      refine max_le ?_ ?_
      · rw [Real.exp_neg]
        exact inv_anti₀ hm_pos (hm_le x hx)
      · rw [Real.exp_neg]
        exact inv_anti₀ hm_pos (hm_le y hy)
    calc |Real.exp (-Φ x) - Real.exp (-Φ y)|
        ≤ max (Real.exp (-Φ x)) (Real.exp (-Φ y)) * |Φ x - Φ y| := abs_exp_neg_sub_le _ _
      _ ≤ (m.toReal)⁻¹ * (lipOnNorm Φ M * dist x y) :=
          mul_le_mul hmax (abs_sub_le_lipOnNorm_mul_dist hΦ hx hy) (abs_nonneg _)
            (inv_nonneg.2 hm_pos.le)
      _ = C * dist x y := by dsimp [C]; ring
  have hle_exp : lipOnENorm (fun x ↦ Real.exp (-Φ x)) M ≤ (K : ℝ≥0∞) :=
    lipOnENorm_le_iff.2 hLip
  have hK_eq : (K : ℝ≥0∞) = lipOnENorm Φ M / m := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (lipOnNorm Φ M / m.toReal) = lipOnENorm Φ M / m
    rw [ENNReal.ofReal_div_of_pos hm_pos, lipOnNorm_def, ENNReal.ofReal_toReal hΦ,
      ENNReal.ofReal_toReal hm_top]
  rw [hK_eq] at hle_exp
  exact ENNReal.mul_le_of_le_div' hle_exp

/-- **Extended upper-bound composition inequality for `exp (-Φ)`.** Holds unconditionally in
`ℝ≥0∞` without boundedness or nonemptiness side conditions. -/
theorem lipOnENorm_le_lipOnENorm_exp_neg_mul_iSup_exp (Φ : X → ℝ) (M : Set X) :
    lipOnENorm Φ M ≤
      lipOnENorm (fun x ↦ Real.exp (-Φ x)) M * ⨆ x ∈ M, ENNReal.ofReal (Real.exp (Φ x)) := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  set S : ℝ≥0∞ := ⨆ x ∈ M, ENNReal.ofReal (Real.exp (Φ x))
  have hS0 : S ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos (Φ z₀))).trans_le (le_iSup₂_of_le z₀ hz₀ le_rfl) |>.ne'
  by_cases hexp : lipOnENorm (fun x ↦ Real.exp (-Φ x)) M = ⊤
  · rw [hexp, ENNReal.top_mul hS0]
    exact le_top
  by_cases hS_top : S = ⊤
  · by_cases hexp0 : lipOnENorm (fun x ↦ Real.exp (-Φ x)) M = 0
    · have hconst : ∀ x ∈ M, ∀ y ∈ M, Real.exp (-Φ x) = Real.exp (-Φ y) :=
        (lipOnENorm_eq_zero_iff _ M).1 hexp0
      have hconstΦ : ∀ x ∈ M, ∀ y ∈ M, Φ x = Φ y := fun x hx y hy ↦
        neg_inj.1 (Real.exp_injective (hconst x hx y hy))
      rw [(lipOnENorm_eq_zero_iff Φ M).2 hconstΦ]
      exact bot_le
    · rw [hS_top, ENNReal.mul_top hexp0]
      exact le_top
  have hS_le : ∀ x ∈ M, Real.exp (Φ x) ≤ S.toReal := fun x hx ↦ by
    have h1 : ENNReal.ofReal (Real.exp (Φ x)) ≤ S := le_iSup₂_of_le x hx le_rfl
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.toReal_mono hS_top h1
  let C : ℝ := lipOnNorm (fun x ↦ Real.exp (-Φ x)) M * S.toReal
  have hC : 0 ≤ C := mul_nonneg (lipOnNorm_nonneg _ M) ENNReal.toReal_nonneg
  let K : ℝ≥0 := ⟨C, hC⟩
  have hKcoe : (K : ℝ) = C := rfl
  have hLip : LipschitzOnWith K Φ M := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, hKcoe]
    have hmax : max (Real.exp (Φ x)) (Real.exp (Φ y)) ≤ S.toReal :=
      max_le (hS_le x hx) (hS_le y hy)
    calc |Φ x - Φ y|
        ≤ max (Real.exp (Φ x)) (Real.exp (Φ y)) * |Real.exp (-Φ x) - Real.exp (-Φ y)| :=
          abs_sub_le_max_exp_mul_abs_exp_neg_sub _ _
      _ ≤ S.toReal * (lipOnNorm (fun x ↦ Real.exp (-Φ x)) M * dist x y) :=
          mul_le_mul hmax (abs_sub_le_lipOnNorm_mul_dist hexp hx hy) (abs_nonneg _)
            ENNReal.toReal_nonneg
      _ = C * dist x y := by dsimp [C]; ring
  have hle : lipOnENorm Φ M ≤ (K : ℝ≥0∞) := lipOnENorm_le_iff.2 hLip
  refine hle.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal (lipOnNorm (fun x ↦ Real.exp (-Φ x)) M * S.toReal) = _
  rw [ENNReal.ofReal_mul (lipOnNorm_nonneg _ M), lipOnNorm_def, ENNReal.ofReal_toReal hexp,
    ENNReal.ofReal_toReal hS_top]

omit [PseudoMetricSpace X] in
private lemma iInf_exp_eq_ofReal_sInf {Φ : X → ℝ} {M : Set X} (hM : M.Nonempty)
    (hbelow : BddBelow ((fun x ↦ Real.exp (Φ x)) '' M)) :
    (⨅ x ∈ M, ENNReal.ofReal (Real.exp (Φ x))) =
      ENNReal.ofReal (sInf ((fun x ↦ Real.exp (Φ x)) '' M)) := by
  have hne : ((fun x ↦ Real.exp (Φ x)) '' M).Nonempty := hM.image _
  have hm_top : (⨅ x ∈ M, ENNReal.ofReal (Real.exp (Φ x))) ≠ ⊤ :=
    ((iInf_le_of_le hM.some (iInf_le _ hM.some_mem)).trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_toReal hm_top]
    refine ENNReal.ofReal_le_ofReal (le_csInf hne ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (iInf₂_le x hx)
  · refine le_iInf₂ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    exact csInf_le hbelow (mem_image_of_mem _ hx)

omit [PseudoMetricSpace X] in
private lemma iSup_exp_eq_ofReal_sSup {Φ : X → ℝ} {M : Set X} (hM : M.Nonempty)
    (habove : BddAbove ((fun x ↦ Real.exp (Φ x)) '' M)) :
    (⨆ x ∈ M, ENNReal.ofReal (Real.exp (Φ x))) =
      ENNReal.ofReal (sSup ((fun x ↦ Real.exp (Φ x)) '' M)) := by
  have hne : ((fun x ↦ Real.exp (Φ x)) '' M).Nonempty := hM.image _
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_csSup habove (mem_image_of_mem _ hx)
  · obtain ⟨B, hB⟩ := habove
    have htop : (⨆ x ∈ M, ENNReal.ofReal (Real.exp (Φ x))) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem _ hx)))
    refine ENNReal.ofReal_le_iff_le_toReal htop |>.2 (csSup_le hne ?_)
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ENNReal.ofReal (Real.exp (Φ x)) ≤ ⨆ y ∈ M, ENNReal.ofReal (Real.exp (Φ y)) :=
      le_iSup₂_of_le x hx le_rfl
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.toReal_mono htop h1

/-- **Finiteness equivalence for `exp (-Φ)`.** When `exp ∘ Φ` is bounded below away from zero
and bounded above on `M`, `exp (-Φ)` is Lipschitz on `M` iff `Φ` is Lipschitz on `M`. -/
theorem lipOnENorm_exp_neg_ne_top_iff {Φ : X → ℝ} {M : Set X}
    (hmin : 0 < sInf ((fun x ↦ Real.exp (Φ x)) '' M))
    (hmax : BddAbove ((fun x ↦ Real.exp (Φ x)) '' M)) :
    lipOnENorm (fun x ↦ Real.exp (-Φ x)) M ≠ ∞ ↔ lipOnENorm Φ M ≠ ∞ := by
  have hne_im : ((fun x ↦ Real.exp (Φ x)) '' M).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sInf_empty] at hmin
    exact lt_irrefl 0 hmin
  have hM : M.Nonempty := hne_im.of_image
  have hbelow : BddBelow ((fun x ↦ Real.exp (Φ x)) '' M) := by
    by_contra hnb
    rw [Real.sInf_of_not_bddBelow hnb] at hmin
    exact lt_irrefl 0 hmin
  constructor
  · intro hexp
    have hle := lipOnENorm_le_lipOnENorm_exp_neg_mul_iSup_exp Φ M
    rw [iSup_exp_eq_ofReal_sSup hM hmax] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hexp ENNReal.ofReal_ne_top) hle
  · intro hΦ
    have hle := iInf_exp_mul_lipOnENorm_exp_neg_le Φ M
    rw [iInf_exp_eq_ofReal_sInf hM hbelow] at hle
    have hm0 : ENNReal.ofReal (sInf ((fun x ↦ Real.exp (Φ x)) '' M)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 hmin).ne'
    intro htop
    rw [htop, ENNReal.mul_top hm0] at hle
    exact hΦ (top_le_iff.1 hle)

/-- **Real lower-bound composition inequality for `exp (-Φ)`** on a nonempty set `M` where `Φ`
is bounded below and above. -/
theorem sInf_exp_mul_lipOnNorm_exp_neg_le {Φ : X → ℝ} {M : Set X} (hM : M.Nonempty)
    (hbelow : BddBelow (Φ '' M)) (habove : BddAbove (Φ '' M)) (hΦ : lipOnENorm Φ M ≠ ∞) :
    sInf ((fun x ↦ Real.exp (Φ x)) '' M) * lipOnNorm (fun x ↦ Real.exp (-Φ x)) M ≤
      lipOnNorm Φ M := by
  obtain ⟨a, ha⟩ := hbelow
  have hbelow_exp : BddBelow ((fun x ↦ Real.exp (Φ x)) '' M) :=
    ⟨Real.exp a, by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_exp.2 (ha (mem_image_of_mem _ hx))⟩
  obtain ⟨b, hb⟩ := habove
  have habove_exp : BddAbove ((fun x ↦ Real.exp (Φ x)) '' M) :=
    ⟨Real.exp b, by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_exp.2 (hb (mem_image_of_mem _ hx))⟩
  have hmin_pos : 0 < sInf ((fun x ↦ Real.exp (Φ x)) '' M) :=
    (Real.exp_pos a).trans_le (le_csInf (hM.image _) fun _ ⟨x, hx, hx_eq⟩ ↦
      hx_eq ▸ Real.exp_le_exp.2 (ha (mem_image_of_mem _ hx)))
  have hexp : lipOnENorm (fun x ↦ Real.exp (-Φ x)) M ≠ ∞ :=
    (lipOnENorm_exp_neg_ne_top_iff hmin_pos habove_exp).2 hΦ
  have hle := iInf_exp_mul_lipOnENorm_exp_neg_le Φ M
  rw [iInf_exp_eq_ofReal_sInf hM hbelow_exp] at hle
  have hreal := ENNReal.toReal_mono hΦ hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hmin_pos.le, ← lipOnNorm_def, ← lipOnNorm_def]
    at hreal

/-- **Real upper-bound composition inequality for `exp (-Φ)`** on a nonempty set `M` where `Φ`
is bounded above. -/
theorem lipOnNorm_le_lipOnNorm_exp_neg_mul_sSup {Φ : X → ℝ} {M : Set X} (hM : M.Nonempty)
    (hbelow : BddBelow (Φ '' M)) (habove : BddAbove (Φ '' M))
    (hexp : lipOnENorm (fun x ↦ Real.exp (-Φ x)) M ≠ ∞) :
    lipOnNorm Φ M ≤
      lipOnNorm (fun x ↦ Real.exp (-Φ x)) M * sSup ((fun x ↦ Real.exp (Φ x)) '' M) := by
  obtain ⟨a, ha⟩ := hbelow
  have hmin_pos : 0 < sInf ((fun x ↦ Real.exp (Φ x)) '' M) :=
    (Real.exp_pos a).trans_le (le_csInf (hM.image _) fun _ ⟨x, hx, hx_eq⟩ ↦
      hx_eq ▸ Real.exp_le_exp.2 (ha (mem_image_of_mem _ hx)))
  obtain ⟨b, hb⟩ := habove
  have habove_exp : BddAbove ((fun x ↦ Real.exp (Φ x)) '' M) :=
    ⟨Real.exp b, by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_exp.2 (hb (mem_image_of_mem _ hx))⟩
  have hΦ : lipOnENorm Φ M ≠ ∞ :=
    (lipOnENorm_exp_neg_ne_top_iff hmin_pos habove_exp).1 hexp
  have hS_nonneg : 0 ≤ sSup ((fun x ↦ Real.exp (Φ x)) '' M) :=
    (Real.exp_pos (Φ hM.some)).le.trans
      (le_csSup habove_exp (mem_image_of_mem _ hM.some_mem))
  have hle := lipOnENorm_le_lipOnENorm_exp_neg_mul_iSup_exp Φ M
  rw [iSup_exp_eq_ofReal_sSup hM habove_exp] at hle
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hexp ENNReal.ofReal_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS_nonneg, ← lipOnNorm_def, ← lipOnNorm_def]
    at hreal

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X]

/-- **Difference-quotient supremum characterization on metric spaces** via `dist x y ≠ 0`. -/
theorem lipOnENorm_eq_iSup (g : X → ℝ) (s : Set X) :
    lipOnENorm g s =
      ⨆ (x ∈ s) (y ∈ s) (_ : dist x y ≠ 0), ENNReal.ofReal (|g x - g y| / dist x y) :=
  lipOnENorm_eq_iSup_of_eq_of_dist_eq_zero fun _ _ _ _ hd0 ↦ by
    rw [dist_eq_zero.1 hd0]

/-- **Difference-quotient supremum characterization on metric spaces** via `x ≠ y`. -/
theorem lipOnENorm_eq_iSup_ne (g : X → ℝ) (s : Set X) :
    lipOnENorm g s =
      ⨆ (x ∈ s) (y ∈ s) (_ : x ≠ y), ENNReal.ofReal (|g x - g y| / dist x y) := by
  rw [lipOnENorm_eq_iSup]
  simp only [ne_eq, dist_eq_zero]

/-- On a metric space, `lipOnENorm g s = 0` iff `g` is constant on distinct-point pairs in `s`. -/
theorem lipOnENorm_eq_zero_iff_dist_ne_zero (g : X → ℝ) (s : Set X) :
    lipOnENorm g s = 0 ↔ ∀ x ∈ s, ∀ y ∈ s, dist x y ≠ 0 → g x = g y := by
  rw [lipOnENorm_eq_zero_iff]
  constructor
  · intro h x hx y hy _
    exact h x hx y hy
  · intro h x hx y hy
    by_cases hd0 : dist x y = 0
    · rw [dist_eq_zero.1 hd0]
    · exact h x hx y hy hd0

/-- On a metric space, `lipOnENorm g s = 0` iff `s` is a subsingleton or `g` is constant on `s`.
-/
theorem lipOnENorm_eq_zero_iff_subsingleton_or_const (g : X → ℝ) (s : Set X) :
    lipOnENorm g s = 0 ↔ s.Subsingleton ∨ ∃ c : ℝ, ∀ x ∈ s, g x = c := by
  rw [lipOnENorm_eq_zero_iff]
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl subsingleton_empty
    · exact Or.inr ⟨g x₀, fun x hx ↦ h x hx x₀ hx₀⟩
  · rintro (hs | ⟨c, hc⟩) x hx y hy
    · rw [hs hx hy]
    · rw [hc x hx, hc y hy]

end Metric

end LipOnNorm

/-! ### 4. Support-restricted Kantorovich–Rubinstein duality -/

section SupportRestrictedKR

section WeakSupport

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {μ ν : Measure X}

/-- If `lipOnENorm g μ.support ≠ ∞` and `μ` has finite first moment, then `g` is `μ`-integrable
(with no global measurability assumption on `g`). -/
theorem integrable_of_lipOnENorm_support_ne_top [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {g : X → ℝ} (hg : lipOnENorm g μ.support ≠ ∞) :
    Integrable g μ := by
  obtain ⟨G, hG, hEq⟩ := (lipschitzOnWith_toNNReal_lipOnENorm hg).extend_real
  have hae : g =ᵐ[μ] G := Filter.Eventually.mono μ.support_mem_ae fun x hx ↦ hEq hx
  exact (hμ.integrable_of_lipschitzWith hG).congr hae.symm

/-- If `lipOnENorm g (μ + ν).support ≠ ∞` and `μ` has finite first moment, then `g` is
`μ`-integrable. -/
theorem integrable_left_of_lipOnENorm_add_support_ne_top [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {g : X → ℝ}
    (hg : lipOnENorm g (μ + ν).support ≠ ∞) :
    Integrable g μ := by
  have hsub : μ.support ⊆ (μ + ν).support := by
    rw [Measure.support_add]
    exact subset_union_left
  exact integrable_of_lipOnENorm_support_ne_top hμ
    (ne_top_of_le_ne_top hg (lipOnENorm_mono hsub))

/-- If `lipOnENorm g (μ + ν).support ≠ ∞` and `ν` has finite first moment, then `g` is
`ν`-integrable. -/
theorem integrable_right_of_lipOnENorm_add_support_ne_top [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment 1 ν) {g : X → ℝ}
    (hg : lipOnENorm g (μ + ν).support ≠ ∞) :
    Integrable g ν := by
  have hsub : ν.support ⊆ (μ + ν).support := by
    rw [Measure.support_add]
    exact subset_union_right
  exact integrable_of_lipOnENorm_support_ne_top hν
    (ne_top_of_le_ne_top hg (lipOnENorm_mono hsub))

/-- **Support-restricted weak duality.** A `1`-Lipschitz function on `(μ + ν).support` bounds
`ENNReal.ofReal (∫ g ∂μ - ∫ g ∂ν)` by `W₁(μ, ν)` for finite measures with finite first moments. -/
theorem ofReal_integral_sub_le_wassersteinEDist_one_of_lipschitzOnWith_support
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {g : X → ℝ} (hg : LipschitzOnWith 1 g (μ + ν).support) :
    ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) ≤ TauCeti.wassersteinEDist 1 μ ν := by
  obtain ⟨G, hG, hEq⟩ := hg.extend_real
  have hGμ : Integrable G μ := hμ.integrable_of_lipschitzWith hG
  have hGν : Integrable G ν := hν.integrable_of_lipschitzWith hG
  have hsubμ : μ.support ⊆ (μ + ν).support := by
    rw [Measure.support_add]; exact subset_union_left
  have hsubν : ν.support ⊆ (μ + ν).support := by
    rw [Measure.support_add]; exact subset_union_right
  have haeμ : g =ᵐ[μ] G := Filter.Eventually.mono μ.support_mem_ae fun x hx ↦ hEq (hsubμ hx)
  have haeν : g =ᵐ[ν] G := Filter.Eventually.mono ν.support_mem_ae fun x hx ↦ hEq (hsubν hx)
  rw [integral_congr_ae haeμ, integral_congr_ae haeν]
  exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hG hGμ hGν

/-- **Support-restricted Lipschitz expectation bound.** For probability measures `μ` and `ν` with
finite first moment, any function `g` with `lipOnENorm g (μ + ν).support ≠ ∞` satisfies
`|∫ g ∂μ - ∫ g ∂ν| ≤ lipOnNorm g (μ + ν).support * (W₁(μ, ν)).toReal`. -/
theorem abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {g : X → ℝ} (hg : lipOnENorm g (μ + ν).support ≠ ∞) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤
      lipOnNorm g (μ + ν).support * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).1 hν
  obtain ⟨G, hG, hEq⟩ := (lipschitzOnWith_toNNReal_lipOnENorm hg).extend_real
  have hGμ : Integrable G μ := hμ.integrable_of_lipschitzWith hG
  have hGν : Integrable G ν := hν.integrable_of_lipschitzWith hG
  have hsubμ : μ.support ⊆ (μ + ν).support := by
    rw [Measure.support_add]; exact subset_union_left
  have hsubν : ν.support ⊆ (μ + ν).support := by
    rw [Measure.support_add]; exact subset_union_right
  have haeμ : g =ᵐ[μ] G := Filter.Eventually.mono μ.support_mem_ae fun x hx ↦ hEq (hsubμ hx)
  have haeν : g =ᵐ[ν] G := Filter.Eventually.mono ν.support_mem_ae fun x hx ↦ hEq (hsubν hx)
  rw [integral_congr_ae haeμ, integral_congr_ae haeν]
  set K : ℝ≥0 := (lipOnENorm g (μ + ν).support).toNNReal
  have hK_eq : (K : ℝ) = lipOnNorm g (μ + ν).support := by
    simp [K, lipOnNorm_def, ENNReal.coe_toNNReal_eq_toReal]
  by_cases hK0 : K = 0
  · have hconst : ∀ x y : X, dist (G x) (G y) = 0 := fun x y ↦ by
      have hxy := hG.dist_le_mul x y
      rw [hK0, NNReal.coe_zero, zero_mul] at hxy
      exact le_antisymm hxy dist_nonneg
    have hμeq : ∫ x, G x ∂μ = ∫ x, G x ∂ν := by
      obtain ⟨x₀⟩ := μ.nonempty_of_neZero
      have hGeq : G = fun _ ↦ G x₀ := funext fun x ↦ by
        have h0 := hconst x x₀
        rw [Real.dist_eq, abs_eq_zero, sub_eq_zero] at h0
        exact h0
      rw [hGeq, integral_const, integral_const, probReal_univ, probReal_univ]
    rw [hμeq, sub_self, abs_zero, ← hK_eq, hK0, NNReal.coe_zero, zero_mul]
  · have hKpos : 0 < (K : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK0)
    let H : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * G x
    have hH : LipschitzWith 1 H := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      dsimp [H]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos), inv_mul_le_iff₀ hKpos]
      simpa [Real.dist_eq] using hG.dist_le_mul x y
    have hHμ : Integrable H μ := hGμ.const_mul _
    have hHν : Integrable H ν := hGν.const_mul _
    have hpos : H.comp id = H := rfl
    have h1 := ENNReal.toReal_mono hW_ne_top
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hH hHμ hHν)
    have h2 := ENNReal.toReal_mono hW_ne_top
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hH.neg hHμ.neg hHν.neg)
    have hintH : ∫ x, H x ∂μ - ∫ x, H x ∂ν = (K : ℝ)⁻¹ * (∫ x, G x ∂μ - ∫ x, G x ∂ν) := by
      simp only [H, integral_const_mul, mul_sub]
    have hpos' : (K : ℝ)⁻¹ * (∫ x, G x ∂μ - ∫ x, G x ∂ν) ≤
        (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      rw [← hintH]
      exact (le_max_left _ 0).trans (by simpa [ENNReal.toReal_ofReal'] using h1)
    have hneg' : -((K : ℝ)⁻¹ * (∫ x, G x ∂μ - ∫ x, G x ∂ν)) ≤
        (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      simp only [Pi.neg_apply, integral_neg, neg_sub_neg] at h2
      have h2' : ∫ x, H x ∂ν - ∫ x, H x ∂μ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
        (le_max_left _ 0).trans (by simpa [ENNReal.toReal_ofReal'] using h2)
      rw [← neg_sub, hintH] at h2'
      exact h2'
    have habs : |(K : ℝ)⁻¹ * (∫ x, G x ∂μ - ∫ x, G x ∂ν)| ≤
        (TauCeti.wassersteinEDist 1 μ ν).toReal := abs_le.2 ⟨by linarith, hpos'⟩
    rw [abs_mul, abs_of_pos (inv_pos.2 hKpos), inv_mul_le_iff₀ hKpos, hK_eq] at habs
    exact habs

end WeakSupport

section PolishSupport

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Support-restricted Kantorovich–Rubinstein duality.** On a Polish pseudometric Borel space,
for probability measures `μ` and `ν` with finite first moments, `W₁(μ, ν)` equals the supremum of
`ENNReal.ofReal (∫ g ∂μ - ∫ g ∂ν)` over functions `g` that are `1`-Lipschitz on `(μ + ν).support`.
-/
theorem wassersteinEDist_one_eq_iSup_lipschitzOnWith_support
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν =
      ⨆ (g : X → ℝ) (_ : LipschitzOnWith 1 g (μ + ν).support),
        ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν]
    exact iSup_mono fun f ↦ iSup_le fun hf ↦
      le_iSup_of_le (hf.lipschitzOnWith (s := (μ + ν).support)) le_rfl
  · exact iSup₂_le fun g hg ↦
      ofReal_integral_sub_le_wassersteinEDist_one_of_lipschitzOnWith_support hμ hν hg

/-- **Basepoint-normalized support-restricted Kantorovich–Rubinstein duality.** For any basepoint
`x₀ : X`, the supremum in `wassersteinEDist_one_eq_iSup_lipschitzOnWith_support` may be restricted
to functions vanishing at `x₀`. -/
theorem wassersteinEDist_one_eq_iSup_lipschitzOnWith_support_apply_eq_zero
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) (x₀ : X) :
    TauCeti.wassersteinEDist 1 μ ν =
      ⨆ (g : X → ℝ) (_ : LipschitzOnWith 1 g (μ + ν).support) (_ : g x₀ = 0),
        ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν x₀]
    exact iSup_mono fun f ↦ iSup_le fun hf ↦
      le_iSup_of_le (hf.lipschitzOnWith (s := (μ + ν).support)) le_rfl
  · exact iSup₂_le fun g hg ↦ iSup_le fun _ ↦
      ofReal_integral_sub_le_wassersteinEDist_one_of_lipschitzOnWith_support hμ hν hg

/-- Support-restricted attainment of `(W₁(μ, ν)).toReal`. -/
theorem exists_lipschitzOnWith_one_support_integral_sub_eq_wassersteinEDist_one
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ g : X → ℝ, LipschitzOnWith 1 g (μ + ν).support ∧
      ∫ x, g x ∂μ - ∫ x, g x ∂ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨f, hf, heq⟩ := exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one hμ hν
  exact ⟨f, hf.lipschitzOnWith, heq⟩

/-- Support-restricted `IsGreatest` form of Kantorovich–Rubinstein duality in `ℝ≥0∞`. -/
theorem isGreatest_ofReal_integral_sub_integral_lipschitzOnWith_support
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsGreatest {r : ℝ≥0∞ | ∃ g : X → ℝ, LipschitzOnWith 1 g (μ + ν).support ∧
        ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) = r}
      (TauCeti.wassersteinEDist 1 μ ν) := by
  obtain ⟨f, hf, heq⟩ :=
    exists_lipschitzWith_one_ofReal_integral_sub_eq_wassersteinEDist_one hμ hν
  refine ⟨⟨f, hf.lipschitzOnWith, heq⟩, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  exact ofReal_integral_sub_le_wassersteinEDist_one_of_lipschitzOnWith_support hμ hν hg

/-- Support-restricted `IsGreatest` form of Kantorovich–Rubinstein duality in `ℝ`. -/
theorem isGreatest_integral_sub_integral_lipschitzOnWith_support
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsGreatest {r : ℝ | ∃ g : X → ℝ, LipschitzOnWith 1 g (μ + ν).support ∧
        ∫ x, g x ∂μ - ∫ x, g x ∂ν = r}
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  refine ⟨exists_lipschitzOnWith_one_support_integral_sub_eq_wassersteinEDist_one hμ hν, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  have hfin : lipOnENorm g (μ + ν).support ≠ ∞ :=
    (lipOnENorm_ne_top_iff _ _).2 ⟨1, hg⟩
  have hnorm : lipOnNorm g (μ + ν).support ≤ 1 := (lipOnNorm_le_iff hfin).2 hg
  have habs := abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one hμ hν hfin
  exact (le_abs_self _).trans <| habs.trans <|
    (mul_le_mul_of_nonneg_right hnorm ENNReal.toReal_nonneg).trans_eq (one_mul _)

/-- Support-restricted absolute-difference `IsGreatest` form of Kantorovich–Rubinstein duality in
`ℝ`. -/
theorem isGreatest_abs_integral_sub_integral_lipschitzOnWith_support
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsGreatest {r : ℝ | ∃ g : X → ℝ, LipschitzOnWith 1 g (μ + ν).support ∧
        |∫ x, g x ∂μ - ∫ x, g x ∂ν| = r}
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨f, hf, heq⟩ :=
    exists_lipschitzWith_one_abs_integral_sub_eq_wassersteinEDist_one hμ hν
  refine ⟨⟨f, hf.lipschitzOnWith, heq⟩, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  have hfin : lipOnENorm g (μ + ν).support ≠ ∞ :=
    (lipOnENorm_ne_top_iff _ _).2 ⟨1, hg⟩
  have hnorm : lipOnNorm g (μ + ν).support ≤ 1 := (lipOnNorm_le_iff hfin).2 hg
  exact (abs_integral_sub_integral_le_lipOnNorm_support_mul_wassersteinEDist_one hμ hν hfin).trans
    ((mul_le_mul_of_nonneg_right hnorm ENNReal.toReal_nonneg).trans_eq (one_mul _))

/-- Support-restricted real `sSup` form of Kantorovich–Rubinstein duality. -/
theorem wassersteinEDist_one_toReal_eq_sSup_lipschitzOnWith_support
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup {r : ℝ | ∃ g : X → ℝ, LipschitzOnWith 1 g (μ + ν).support ∧
        ∫ x, g x ∂μ - ∫ x, g x ∂ν = r} :=
  (isGreatest_integral_sub_integral_lipschitzOnWith_support hμ hν).csSup_eq.symm

/-- Basepoint-normalized support-restricted real `sSup` form of Kantorovich–Rubinstein duality. -/
theorem wassersteinEDist_one_toReal_eq_sSup_lipschitzOnWith_support_apply_eq_zero
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) (x₀ : X) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup {r : ℝ | ∃ g : X → ℝ, LipschitzOnWith 1 g (μ + ν).support ∧ g x₀ = 0 ∧
        ∫ x, g x ∂μ - ∫ x, g x ∂ν = r} := by
  refine IsGreatest.csSup_eq ?_ |>.symm
  obtain ⟨f, hf, hf0, heq⟩ :=
    exists_lipschitzWith_one_apply_eq_zero_integral_sub_eq_wassersteinEDist_one hμ hν x₀
  refine ⟨⟨f, hf.lipschitzOnWith, hf0, heq⟩, ?_⟩
  rintro r ⟨g, hg, -, rfl⟩
  exact (isGreatest_integral_sub_integral_lipschitzOnWith_support hμ hν).2 ⟨g, hg, rfl⟩

end PolishSupport

end SupportRestrictedKR

/-! ### 5. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Positive attainment and metric `c`-concavity witness on `ℝ` for `δ₀` and `δ₁`, realized by
`f x = -x` with `f 0 = 0`. -/
theorem dirac_zero_one_attainment_witness :
    LipschitzWith 1 (fun x : ℝ ↦ -x) ∧
      TauCeti.IsCConcave (fun z : ℝ × ℝ ↦ dist z.1 z.2) (fun x ↦ ((-x : ℝ) : EReal)) ∧
      (-((0 : ℝ)) : ℝ) = 0 ∧
      ∫ x, (-x) ∂(Measure.dirac (0 : ℝ)) - ∫ x, (-x) ∂(Measure.dirac (1 : ℝ)) =
        (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))).toReal ∧
      (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))).toReal = 1 := by
  have hLip : LipschitzWith 1 (fun x : ℝ ↦ -x) := LipschitzWith.id.neg
  have hcc : TauCeti.IsCConcave (fun z : ℝ × ℝ ↦ dist z.1 z.2) (fun x ↦ ((-x : ℝ) : EReal)) :=
    lipschitzWith_one_iff_isCConcave_dist.2 hLip
  have hW : (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ))
      (Measure.dirac (1 : ℝ))).toReal = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  refine ⟨hLip, hcc, by norm_num, ?_, hW⟩
  rw [integral_dirac, integral_dirac, hW]
  norm_num

/-- Negative `c`-concavity witness: `x ↦ 2 * x` on `ℝ` is not `1`-Lipschitz and hence not
`dist`-concave. -/
theorem not_isCConcave_dist_two_mul_real :
    ¬ TauCeti.IsCConcave (fun z : ℝ × ℝ ↦ dist z.1 z.2) (fun x : ℝ ↦ ((2 * x : ℝ) : EReal)) := by
  rw [lipschitzWith_one_iff_isCConcave_dist]
  intro hLip
  have h01 := hLip.dist_le_mul (0 : ℝ) 1
  rw [Real.dist_eq, Real.dist_eq] at h01
  norm_num at h01

/-- Support-restricted witness on `ℝ`: `g x = x ^ 2` fails to be globally Lipschitz
(`lipOnENorm g univ = ∞`), yet on `(δ₀ + δ₁).support = {0, 1}` we have `lipOnNorm g = 1` and
`|∫ g dδ₀ - ∫ g dδ₁| = 1 = lipOnNorm g (δ₀ + δ₁).support * (W₁(δ₀, δ₁)).toReal`. -/
theorem sq_support_dirac_zero_one_witness :
    (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).support = ({0, 1} : Set ℝ) ∧
      lipOnENorm (fun x : ℝ ↦ x ^ 2) (Set.univ : Set ℝ) = ∞ ∧
      lipOnNorm (fun x : ℝ ↦ x ^ 2) (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).support = 1 ∧
      |∫ x, (x ^ 2) ∂(Measure.dirac (0 : ℝ)) - ∫ x, (x ^ 2) ∂(Measure.dirac (1 : ℝ))| =
        lipOnNorm (fun x : ℝ ↦ x ^ 2) (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).support *
          (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))).toReal := by
  have hsupp : (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).support = ({0, 1} : Set ℝ) := by
    rw [Measure.support_add, Measure.support_dirac, Measure.support_dirac, closure_singleton,
      closure_singleton]
    ext x
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
  have huniv : lipOnENorm (fun x : ℝ ↦ x ^ 2) (Set.univ : Set ℝ) = ∞ := by
    by_contra hne
    obtain ⟨K, hK⟩ := (lipOnENorm_ne_top_iff _ _).1 hne
    have h0 := hK.dist_le_mul (0 : ℝ) (mem_univ _) ((K : ℝ) + 1) (mem_univ _)
    rw [Real.dist_eq, Real.dist_eq] at h0
    have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
    have hneg : -((K : ℝ) + 1) < 0 := by linarith
    have hneg2 : (0 : ℝ) ^ 2 - ((K : ℝ) + 1) ^ 2 < 0 := by nlinarith
    rw [zero_sub, abs_of_neg hneg, abs_of_neg hneg2] at h0
    nlinarith [sq_nonneg (K : ℝ)]
  have hLip1 : LipschitzOnWith 1 (fun x : ℝ ↦ x ^ 2) ({0, 1} : Set ℝ) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [Real.dist_eq]
  have hENorm1 : lipOnENorm (fun x : ℝ ↦ x ^ 2) ({0, 1} : Set ℝ) = 1 := by
    refine le_antisymm (lipOnENorm_le_iff.2 hLip1) ?_
    rw [lipOnENorm_eq_iSup]
    have hmem : ENNReal.ofReal (|((0 : ℝ) ^ 2) - ((1 : ℝ) ^ 2)| / dist (0 : ℝ) 1) ≤
        ⨆ (x ∈ ({0, 1} : Set ℝ)) (y ∈ ({0, 1} : Set ℝ)) (_ : dist x y ≠ 0),
          ENNReal.ofReal (|x ^ 2 - y ^ 2| / dist x y) :=
      le_iSup₂_of_le (0 : ℝ) (by simp)
        (le_iSup₂_of_le (1 : ℝ) (by simp)
          (le_iSup_of_le (by norm_num [Real.dist_eq] : dist (0 : ℝ) 1 ≠ 0) le_rfl))
    simpa [Real.dist_eq] using hmem
  have hNorm1 : lipOnNorm (fun x : ℝ ↦ x ^ 2)
      (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).support = 1 := by
    rw [hsupp, lipOnNorm_def, hENorm1, ENNReal.toReal_one]
  have hW : (TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ))
      (Measure.dirac (1 : ℝ))).toReal = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
    norm_num
  refine ⟨hsupp, huniv, hNorm1, ?_⟩
  rw [hNorm1, hW, integral_dirac, integral_dirac]
  norm_num

/-- Exponential-composition non-vacuity witness on `[0, 1] ⊆ ℝ`: `exp (-x)` satisfies
`lipOnENorm (fun x ↦ exp (-x)) [0, 1] ≠ ∞` and the two-sided bounds
`lipOnNorm (fun x ↦ exp (-x)) [0, 1] ≤ 1 ≤ exp 1 * lipOnNorm (fun x ↦ exp (-x)) [0, 1]`. -/
theorem exp_neg_Icc_zero_one_lipOnNorm_witness :
    lipOnENorm (fun x : ℝ ↦ Real.exp (-x)) (Icc (0 : ℝ) 1) ≠ ∞ ∧
      lipOnNorm (fun x : ℝ ↦ Real.exp (-x)) (Icc (0 : ℝ) 1) ≤ 1 ∧
      1 ≤ Real.exp 1 * lipOnNorm (fun x : ℝ ↦ Real.exp (-x)) (Icc (0 : ℝ) 1) := by
  let M : Set ℝ := Icc (0 : ℝ) 1
  have hM : M.Nonempty := ⟨0, by norm_num [M]⟩
  have hbelow : BddBelow ((fun x : ℝ ↦ x) '' M) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hx.1⟩
  have habove : BddAbove ((fun x : ℝ ↦ x) '' M) := ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hx.2⟩
  have hid_enorm : lipOnENorm (fun x : ℝ ↦ x) M = 1 := by
    refine le_antisymm (lipOnENorm_le_iff.2 (LipschitzWith.id.lipschitzOnWith (s := M))) ?_
    rw [lipOnENorm_eq_iSup]
    have h01 : ENNReal.ofReal (|(0 : ℝ) - 1| / dist (0 : ℝ) 1) ≤
        ⨆ (x ∈ M) (y ∈ M) (_ : dist x y ≠ 0), ENNReal.ofReal (|x - y| / dist x y) :=
      le_iSup₂_of_le (0 : ℝ) (by norm_num [M])
        (le_iSup₂_of_le (1 : ℝ) (by norm_num [M])
          (le_iSup_of_le (by norm_num [Real.dist_eq] : dist (0 : ℝ) 1 ≠ 0) le_rfl))
    simpa [Real.dist_eq] using h01
  have hid_ne : lipOnENorm (fun x : ℝ ↦ x) M ≠ ∞ := by simp [hid_enorm]
  have hid_norm : lipOnNorm (fun x : ℝ ↦ x) M = 1 := by simp [lipOnNorm_def, hid_enorm]
  have hsInf : sInf ((fun x : ℝ ↦ Real.exp x) '' M) = 1 := by
    refine le_antisymm ?_ (le_csInf (hM.image _) fun _ ⟨x, hx, hxe⟩ ↦ by
      rw [← hxe, ← Real.exp_zero]
      exact Real.exp_le_exp.2 hx.1)
    simpa using csInf_le ⟨1, by rintro _ ⟨x, hx, rfl⟩; simpa using Real.exp_le_exp.2 hx.1⟩
      (mem_image_of_mem Real.exp (by norm_num [M] : (0 : ℝ) ∈ M))
  have hsSup : sSup ((fun x : ℝ ↦ Real.exp x) '' M) = Real.exp 1 := by
    refine le_antisymm (csSup_le (hM.image _) fun _ ⟨x, hx, hxe⟩ ↦ by
      rw [← hxe]; exact Real.exp_le_exp.2 hx.2) ?_
    exact le_csSup ⟨Real.exp 1, by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_exp.2 hx.2⟩
      (mem_image_of_mem Real.exp (by norm_num [M] : (1 : ℝ) ∈ M))
  have habove_exp : BddAbove ((fun x : ℝ ↦ Real.exp x) '' M) :=
    ⟨Real.exp 1, by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_exp.2 hx.2⟩
  have hexp_ne : lipOnENorm (fun x : ℝ ↦ Real.exp (-x)) M ≠ ∞ :=
    (lipOnENorm_exp_neg_ne_top_iff (by rw [hsInf]; norm_num) habove_exp).2 hid_ne
  have h1 := sInf_exp_mul_lipOnNorm_exp_neg_le hM hbelow habove hid_ne
  have h2 := lipOnNorm_le_lipOnNorm_exp_neg_mul_sSup hM hbelow habove hexp_ne
  rw [hsInf, one_mul, hid_norm] at h1
  rw [hsSup, hid_norm, mul_comm] at h2
  exact ⟨hexp_ne, h1, h2⟩

end Witnesses

end MeasureTheory
