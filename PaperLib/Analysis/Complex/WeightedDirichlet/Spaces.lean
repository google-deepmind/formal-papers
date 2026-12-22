/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedDirichlet.Basic

/-!
# Higher-Order Weighted Dirichlet Spaces $\mathcal{H}_{\mu, m}(\mathbb{D})$

Constructs the higher-order weighted Dirichlet spaces `Complex.WeightedDirichletSpace μ m`
($\mathcal{H}_{\mu, m}(\mathbb{D})$), shifted Taylor partial sums `Complex.partialSum m n`, and
normalized spaces `Complex.ZeroWeightedDirichletSpace μ m`
($\widehat{\mathcal{H}}_{\mu, m}(\mathbb{D})$) on `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Complex.WeightedDirichletSpace`, `Complex.WeightedDirichletSpace.mkOfDifferentiableOn`,
  `Complex.WeightedDirichletSpace.weightedDirichletSemiInner`,
  `Complex.WeightedDirichletSpace.norm_weightedDirichletSemiInner_le`,
  `Complex.WeightedDirichletSpace.iteratedDerivBergman`,
  `Complex.WeightedDirichletSpace.norm_iteratedDerivBergman_sq_le`,
  `Complex.WeightedDirichletSpace.norm_iteratedDeriv_le_of_mem_ball`,
  `Complex.WeightedDirichletSpace.weightedDirichletIntegral_eq_zero_iff`,
  `Complex.WeightedDirichletSpace.weightedDirichletIntegral_eq_zero_iff_diskTaylorCoeff`.
* `Complex.partialSum`, `Complex.partialSum_def`, `Complex.differentiableOn_partialSum`,
  `Complex.diskTaylorCoeff_partialSum`.
* `Complex.ZeroWeightedDirichletSpace`, `Complex.ZeroWeightedDirichletSpace.mkOfDifferentiableOn`,
  `Complex.ZeroWeightedDirichletSpace.toWeightedDirichletSpace`.

## References

* Li He, Yuanhao Yan, *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*,
  arXiv:2510.26133 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Higher-Order Weighted Dirichlet Space `WeightedDirichletSpace μ m` -/

/-- The higher-order weighted Dirichlet space $\mathcal{H}_{\mu, m}(\mathbb{D})$ of holomorphic
functions on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside) with
`eWeightedDirichletIntegral μ m f < ⊤`. -/
structure WeightedDirichletSpace (μ : Measure ℂ) (m : ℕ) where
  /-- The underlying function `ℂ → ℂ`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- Finiteness of the extended weighted Dirichlet integral of order `m`. -/
  eWeightedDirichletIntegral_ne_top' : eWeightedDirichletIntegral μ m toFun ≠ ⊤
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace WeightedDirichletSpace

section BasicAPI

variable {μ : Measure ℂ} {m : ℕ}

/-- `FunLike` instance viewing an element of `WeightedDirichletSpace μ m` as `ℂ → ℂ`. -/
instance instFunLike : FunLike (WeightedDirichletSpace μ m) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =] theorem coe_mk (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hfin, h0⟩ : WeightedDirichletSpace μ m) z = f z := rfl

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeightedDirichletSpace μ m) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'

/-- Continuity on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeightedDirichletSpace μ m) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn

/-- Analyticity on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : WeightedDirichletSpace μ m) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := f.differentiableOn.analyticOnNhd isOpen_ball

/-- Finiteness of `eWeightedDirichletIntegral μ m f`. -/
theorem eWeightedDirichletIntegral_ne_top (f : WeightedDirichletSpace μ m) :
    eWeightedDirichletIntegral μ m f ≠ ⊤ := f.eWeightedDirichletIntegral_ne_top'

/-- Every element vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem apply_of_notMem (f : WeightedDirichletSpace μ m)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz

/-- Two elements of `WeightedDirichletSpace μ m` are equal iff they agree on `ball 0 1`. -/
@[ext] theorem ext {f g : WeightedDirichletSpace μ m}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `WeightedDirichletSpace μ m` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` with finite `eWeightedDirichletIntegral μ m`, extending by `0` outside. -/
def mkOfDifferentiableOn (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤) : WeightedDirichletSpace μ m where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  eWeightedDirichletIntegral_ne_top' := by
    rwa [eWeightedDirichletIntegral_congr μ m fun _ hz ↦ indicator_of_mem hz f]
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

/-- Definitional expansion of `WeightedDirichletSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤) (z : ℂ) :
    mkOfDifferentiableOn μ m f hf hfin z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn μ m f hf hfin z = f z := indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =] theorem mkOfDifferentiableOn_apply_of_notMem (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn μ m f hf hfin z = 0 := indicator_of_notMem hz f

end BasicAPI

section VectorSpace

variable {μ : Measure ℂ} {m : ℕ}

private lemma measurable_indicator_of_continuousOn {s : Set ℂ} (hs : MeasurableSet s)
    {φ : ℂ → ℝ≥0∞} (hφ : ContinuousOn φ s) : Measurable (s.indicator φ) := by
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · rw [show s.domRestrict (s.indicator φ) = s.domRestrict φ by
      ext z; exact indicator_of_mem z.property _]
    exact (continuousOn_iff_continuous_domRestrict.mp hφ).measurable
  · rw [show sᶜ.domRestrict (s.indicator φ) = fun _ ↦ 0 by
      ext z; exact indicator_of_notMem z.property _]
    exact measurable_const

private lemma norm_add_sq_le_two_mul (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a + b)]

private lemma lintegral_two_mul_add_le (ν : Measure ℂ) {s : Set ℂ} (hs : MeasurableSet s)
    (u v : ℂ → ℝ) (w : ℂ → ℝ) (hu : ContinuousOn u s)
    (huv : ∀ z ∈ s, w z ≤ 2 * u z ^ 2 + 2 * v z ^ 2) (hν : ∀ᵐ z ∂ν, z ∈ s) :
    ∫⁻ z, ENNReal.ofReal (w z) ∂ν ≤
      2 * ∫⁻ z, ENNReal.ofReal (u z ^ 2) ∂ν + 2 * ∫⁻ z, ENNReal.ofReal (v z ^ 2) ∂ν := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  let U : ℂ → ℝ≥0∞ := s.indicator fun z ↦ ENNReal.ofReal (u z ^ 2)
  let V : ℂ → ℝ≥0∞ := s.indicator fun z ↦ ENNReal.ofReal (v z ^ 2)
  have hU_m : Measurable U := measurable_indicator_of_continuousOn hs
    (ENNReal.continuous_ofReal.comp_continuousOn (hu.pow 2))
  have hae : ∀ᵐ z ∂ν, ENNReal.ofReal (w z) ≤ 2 * U z + 2 * V z :=
    hν.mono fun z hz ↦ (ENNReal.ofReal_le_ofReal (huv z hz)).trans_eq <| by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      dsimp only [U, V]; rw [indicator_of_mem hz, indicator_of_mem hz]
  refine (lintegral_mono_ae hae).trans_eq ?_
  rw [lintegral_add_left (f := fun z ↦ 2 * U z) (g := fun z ↦ 2 * V z) (measurable_const.mul hU_m),
    lintegral_const_mul' _ _ htwo, lintegral_const_mul' _ _ htwo]
  congr 2 <;> exact lintegral_congr_ae (hν.mono fun _ hz ↦ indicator_of_mem hz _)

/-- The zero function has zero extended weighted Dirichlet integral. -/
theorem eWeightedDirichletIntegral_zero_fun (μ : Measure ℂ) (m : ℕ) :
    eWeightedDirichletIntegral μ m (0 : ℂ → ℂ) = 0 := by
  cases m with
  | zero => rw [eWeightedDirichletIntegral_zero]; exact le_antisymm (iSup_le fun _ ↦ by simp) bot_le
  | succ m =>
    rw [eWeightedDirichletIntegral_succ]; have h0 : (0 : ℂ → ℂ) = fun _ ↦ 0 := rfl; simp [h0]

/-- Negation preserves `eWeightedDirichletIntegral`. -/
theorem eWeightedDirichletIntegral_neg_fun (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral μ m (-f) = eWeightedDirichletIntegral μ m f := by
  cases m with
  | zero => simp [eWeightedDirichletIntegral_zero]
  | succ m =>
    simp only [eWeightedDirichletIntegral_succ]
    congr 1; exact lintegral_congr fun z ↦ by rw [iteratedDeriv_neg, norm_neg]

/-- Scalar homogeneity of `eWeightedDirichletIntegral`. -/
theorem eWeightedDirichletIntegral_smul_fun (μ : Measure ℂ) (m : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral μ m (c • f) =
      ENNReal.ofReal (‖c‖ ^ 2) * eWeightedDirichletIntegral μ m f := by
  cases m with
  | zero =>
    rw [eWeightedDirichletIntegral_zero, eWeightedDirichletIntegral_zero, ENNReal.mul_iSup]
    refine iSup_congr fun r ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun isClosed_sphere.measurableSet fun ζ _ ↦ by
      simp [Pi.smul_apply, smul_eq_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  | succ m =>
    rw [eWeightedDirichletIntegral_succ, eWeightedDirichletIntegral_succ, mul_left_comm]
    congr 1; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z ↦ by
      rw [iteratedDeriv_const_smul_field, norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

/-- Subadditivity bound `D_{μ, m}(f + g) ≤ 2 D_{μ, m}(f) + 2 D_{μ, m}(g)` for functions
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem eWeightedDirichletIntegral_add_le (μ : Measure ℂ) (m : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    eWeightedDirichletIntegral μ m (f + g) ≤
      2 * eWeightedDirichletIntegral μ m f + 2 * eWeightedDirichletIntegral μ m g := by
  cases m with
  | zero =>
    rw [eWeightedDirichletIntegral_zero, eWeightedDirichletIntegral_zero,
      eWeightedDirichletIntegral_zero]
    refine iSup_le fun r ↦ ?_
    have hmap : MapsTo (fun ζ : ℂ ↦ (r.val : ℂ) * ζ) (sphere (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      fun ζ hζ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg r.property.1,
          mem_sphere_zero_iff_norm.mp hζ, mul_one]; exact r.property.2
    have hle := lintegral_two_mul_add_le (μ.restrict (sphere (0 : ℂ) 1))
      isClosed_sphere.measurableSet (fun ζ ↦ ‖f ((r.val : ℂ) * ζ)‖)
      (fun ζ ↦ ‖g ((r.val : ℂ) * ζ)‖) (fun ζ ↦ ‖(f + g) ((r.val : ℂ) * ζ)‖ ^ 2)
      (hf.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmap).norm
      (fun ζ _ ↦ norm_add_sq_le_two_mul _ _) (ae_restrict_mem isClosed_sphere.measurableSet)
    refine hle.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (le_iSup (fun s : {s : ℝ // s ∈ Set.Ico (0 : ℝ) 1} ↦
        ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (‖f ((s.val : ℂ) * ζ)‖ ^ 2) ∂μ) r) bot_le
    · exact mul_le_mul_of_nonneg_left (le_iSup (fun s : {s : ℝ // s ∈ Set.Ico (0 : ℝ) 1} ↦
        ∫⁻ ζ in sphere (0 : ℂ) 1, ENNReal.ofReal (‖g ((s.val : ℂ) * ζ)‖ ^ 2) ∂μ) r) bot_le
  | succ m =>
    rw [eWeightedDirichletIntegral_succ, eWeightedDirichletIntegral_succ,
      eWeightedDirichletIntegral_succ]
    have hle := lintegral_two_mul_add_le (weightedDirichletAreaMeasure μ (m + 1))
      isOpen_ball.measurableSet (fun z ↦ ‖iteratedDeriv (m + 1) f z‖)
      (fun z ↦ ‖iteratedDeriv (m + 1) g z‖) (fun z ↦ ‖iteratedDeriv (m + 1) (f + g) z‖ ^ 2)
      (differentiableOn_iteratedDeriv hf (m + 1)).continuousOn.norm
      (fun z hz ↦ by
        rw [iteratedDeriv_add ((hf.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt.of_le le_top)
          ((hg.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt.of_le le_top)]
        exact norm_add_sq_le_two_mul _ _)
      (ae_mem_ball_weightedDirichletAreaMeasure μ (m + 1))
    refine (mul_le_mul_of_nonneg_left hle bot_le).trans_eq ?_; rw [mul_add]; congr 1 <;> ring

/-- Closure of `eWeightedDirichletIntegral μ m · ≠ ⊤` under addition on `Metric.ball 0 1`. -/
theorem eWeightedDirichletIntegral_add_ne_top {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfin_f : eWeightedDirichletIntegral μ m f ≠ ⊤)
    (hfin_g : eWeightedDirichletIntegral μ m g ≠ ⊤) :
    eWeightedDirichletIntegral μ m (f + g) ≠ ⊤ :=
  ((eWeightedDirichletIntegral_add_le μ m hf hg).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hfin_f.lt_top,
      ENNReal.mul_lt_top (by simp) hfin_g.lt_top⟩)).ne

/-- Zero element of `WeightedDirichletSpace μ m`. -/
instance instZero : Zero (WeightedDirichletSpace μ m) where
  zero := ⟨0, differentiableOn_const 0,
    by rw [eWeightedDirichletIntegral_zero_fun]; exact ENNReal.zero_ne_top, fun _ _ ↦ rfl⟩

/-- Pointwise addition on `WeightedDirichletSpace μ m`. -/
instance instAdd : Add (WeightedDirichletSpace μ m) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn,
    eWeightedDirichletIntegral_add_ne_top f.differentiableOn g.differentiableOn
      f.eWeightedDirichletIntegral_ne_top g.eWeightedDirichletIntegral_ne_top,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Pointwise negation on `WeightedDirichletSpace μ m`. -/
instance instNeg : Neg (WeightedDirichletSpace μ m) where
  neg f := ⟨-f, f.differentiableOn.neg,
    by rw [eWeightedDirichletIntegral_neg_fun]; exact f.eWeightedDirichletIntegral_ne_top,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Pointwise subtraction on `WeightedDirichletSpace μ m`. -/
instance instSub : Sub (WeightedDirichletSpace μ m) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn,
    by
      rw [sub_eq_add_neg]
      exact eWeightedDirichletIntegral_add_ne_top f.differentiableOn g.differentiableOn.neg
        f.eWeightedDirichletIntegral_ne_top
        (by rw [eWeightedDirichletIntegral_neg_fun]; exact g.eWeightedDirichletIntegral_ne_top),
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩

/-- Complex scalar multiplication on `WeightedDirichletSpace μ m`. -/
instance instSMulComplex : SMul ℂ (WeightedDirichletSpace μ m) where
  smul c f := ⟨c • (f : ℂ → ℂ), f.differentiableOn.const_smul c,
    by
      rw [eWeightedDirichletIntegral_smul_fun]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.eWeightedDirichletIntegral_ne_top,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

/-- Real scalar multiplication on `WeightedDirichletSpace μ m`. -/
instance instSMulReal : SMul ℝ (WeightedDirichletSpace μ m) where
  smul c f := ⟨c • (f : ℂ → ℂ),
    by simpa [Complex.real_smul] using f.differentiableOn.const_smul (c : ℂ),
    by
      rw [show c • (f : ℂ → ℂ) = (c : ℂ) • (f : ℂ → ℂ) from funext fun _ ↦ Complex.real_smul,
        eWeightedDirichletIntegral_smul_fun]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.eWeightedDirichletIntegral_ne_top,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedDirichletSpace μ m) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : WeightedDirichletSpace μ m) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : WeightedDirichletSpace μ m) (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : WeightedDirichletSpace μ m) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedDirichletSpace μ m) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : WeightedDirichletSpace μ m) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by change c • f z = _; rw [Complex.real_smul]

/-- `AddCommGroup` structure on `WeightedDirichletSpace μ m`. -/
instance instAddCommGroup : AddCommGroup (WeightedDirichletSpace μ m) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `WeightedDirichletSpace μ m`. -/
instance instModuleComplex : Module ℂ (WeightedDirichletSpace μ m) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `WeightedDirichletSpace μ m`. -/
instance instModuleReal : Module ℝ (WeightedDirichletSpace μ m) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp; ring
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → WeightedDirichletSpace μ m`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedDirichletSpace μ m) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

end VectorSpace

section SemiInnerProduct

variable {μ : Measure ℂ} {m : ℕ}

/-- Sesquilinear semi-inner product on `WeightedDirichletSpace μ m` (`1 ≤ m`). -/
def weightedDirichletSemiInner (μ : Measure ℂ) (m : ℕ) (f g : WeightedDirichletSpace μ m) : ℂ :=
  ((m.factorial * (m - 1).factorial : ℂ)⁻¹) *
    ∫ z, starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m g z
      ∂weightedDirichletAreaMeasure μ m

/-- Definitional expansion of `WeightedDirichletSpace.weightedDirichletSemiInner`. -/
theorem weightedDirichletSemiInner_def (μ : Measure ℂ) (m : ℕ)
    (f g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m f g =
      ((m.factorial * (m - 1).factorial : ℂ)⁻¹) *
        ∫ z, starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m g z
          ∂weightedDirichletAreaMeasure μ m := rfl

/-- For `1 ≤ m`, `iteratedDeriv m f ∈ L^2(weightedDirichletAreaMeasure μ m)`. -/
theorem memLp_iteratedDeriv_weightedDirichletAreaMeasure (hm : 1 ≤ m)
    (f : WeightedDirichletSpace μ m) :
    MemLp (iteratedDeriv m f) (ENNReal.ofReal 2) (weightedDirichletAreaMeasure μ m) := by
  have hmeas : AEStronglyMeasurable (iteratedDeriv m f) (weightedDirichletAreaMeasure μ m) := by
    rw [weightedDirichletAreaMeasure_def]
    exact (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_iteratedDeriv f.differentiableOn m).continuousOn).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hfin := f.eWeightedDirichletIntegral_ne_top
  rw [eWeightedDirichletIntegral_of_one_le μ hm] at hfin
  have hlt : ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2)
      ∂weightedDirichletAreaMeasure μ m ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hfin; exact hfin rfl
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by simp) ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal zero_le_two,
    show ∫⁻ z, ‖iteratedDeriv m f z‖ₑ ^ (2 : ℝ) ∂weightedDirichletAreaMeasure μ m =
      ∫⁻ z, ENNReal.ofReal (‖iteratedDeriv m f z‖ ^ 2) ∂weightedDirichletAreaMeasure μ m from
      lintegral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)])]
  exact hlt.lt_top

/-- Integrability of `z ↦ ‖iteratedDeriv m f z‖ ^ 2` against `weightedDirichletAreaMeasure μ m`. -/
theorem integrable_iteratedDeriv_sq (hm : 1 ≤ m) (f : WeightedDirichletSpace μ m) :
    Integrable (fun z ↦ ‖iteratedDeriv m f z‖ ^ 2) (weightedDirichletAreaMeasure μ m) := by
  simpa [ENNReal.toReal_ofReal zero_le_two] using
    (memLp_iteratedDeriv_weightedDirichletAreaMeasure hm f).integrable_norm_rpow
      (by simp) ENNReal.ofReal_ne_top

/-- Integrability of `z ↦ starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m g z`. -/
theorem integrable_conj_iteratedDeriv_mul (hm : 1 ≤ m) (f g : WeightedDirichletSpace μ m) :
    Integrable (fun z ↦ starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m g z)
      (weightedDirichletAreaMeasure μ m) := by
  have hmeas : AEStronglyMeasurable
      (fun z ↦ starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m g z)
      (weightedDirichletAreaMeasure μ m) :=
    (continuous_star.comp_aestronglyMeasurable
      (memLp_iteratedDeriv_weightedDirichletAreaMeasure hm f).aestronglyMeasurable).mul
      (memLp_iteratedDeriv_weightedDirichletAreaMeasure hm g).aestronglyMeasurable
  refine ((integrable_iteratedDeriv_sq hm f).add (integrable_iteratedDeriv_sq hm g)).mono' hmeas
    (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply]; rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖iteratedDeriv m f z‖ - ‖iteratedDeriv m g z‖),
    mul_nonneg (norm_nonneg (iteratedDeriv m f z)) (norm_nonneg (iteratedDeriv m g z))]

/-- Real integral formula for `weightedDirichletIntegral μ m f` (`1 ≤ m`). -/
theorem weightedDirichletIntegral_eq_integral (hm : 1 ≤ m) (f : WeightedDirichletSpace μ m) :
    weightedDirichletIntegral μ m f =
      ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
        ∫ z, ‖iteratedDeriv m f z‖ ^ 2 ∂weightedDirichletAreaMeasure μ m := by
  rw [weightedDirichletIntegral_def, eWeightedDirichletIntegral_of_one_le μ hm,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_iteratedDeriv_sq hm f)
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Diagonal formula
`weightedDirichletSemiInner μ m f f = (weightedDirichletIntegral μ m f : ℂ)`. -/
theorem weightedDirichletSemiInner_self_eq (hm : 1 ≤ m) (f : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m f f = (weightedDirichletIntegral μ m f : ℂ) := by
  rw [weightedDirichletSemiInner_def, weightedDirichletIntegral_eq_integral hm f,
    show (fun z ↦ starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m f z) =
      fun z ↦ Complex.ofRealCLM (‖iteratedDeriv m f z‖ ^ 2) from
      funext fun z ↦ by rw [Complex.conj_mul', Complex.ofRealCLM_apply]; norm_cast,
    Complex.ofRealCLM.integral_comp_comm (integrable_iteratedDeriv_sq hm f),
    Complex.ofRealCLM_apply]
  push_cast; rfl

/-- Real-part diagonal formula for `weightedDirichletSemiInner` (`1 ≤ m`). -/
theorem norm_iteratedDeriv_weightedDirichletSemiInner_sq (hm : 1 ≤ m)
    (f : WeightedDirichletSpace μ m) :
    ((m.factorial * (m - 1).factorial : ℝ)⁻¹) *
        ∫ z, ‖iteratedDeriv m f z‖ ^ 2 ∂weightedDirichletAreaMeasure μ m =
      (weightedDirichletSemiInner μ m f f).re := by
  rw [← weightedDirichletIntegral_eq_integral hm f, weightedDirichletSemiInner_self_eq hm f,
    Complex.ofReal_re]

/-- Left additivity of `weightedDirichletSemiInner` (`1 ≤ m`). -/
theorem weightedDirichletSemiInner_add_left (hm : 1 ≤ m) (f₁ f₂ g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m (f₁ + f₂) g =
      weightedDirichletSemiInner μ m f₁ g + weightedDirichletSemiInner μ m f₂ g := by
  rw [weightedDirichletSemiInner_def, weightedDirichletSemiInner_def,
    weightedDirichletSemiInner_def, ← mul_add,
    ← integral_add (integrable_conj_iteratedDeriv_mul hm f₁ g)
      (integrable_conj_iteratedDeriv_mul hm f₂ g)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_weightedDirichletAreaMeasure μ m] with z hz
  change starRingEnd ℂ (iteratedDeriv m ((f₁ : ℂ → ℂ) + (f₂ : ℂ → ℂ)) z) *
      iteratedDeriv m g z = _
  rw [iteratedDeriv_add ((f₁.analyticOnNhd z hz).contDiffAt.of_le le_top)
    ((f₂.analyticOnNhd z hz).contDiffAt.of_le le_top), map_add, add_mul]

/-- Right additivity of `weightedDirichletSemiInner` (`1 ≤ m`). -/
theorem weightedDirichletSemiInner_add_right (hm : 1 ≤ m)
    (f g₁ g₂ : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m f (g₁ + g₂) =
      weightedDirichletSemiInner μ m f g₁ + weightedDirichletSemiInner μ m f g₂ := by
  rw [weightedDirichletSemiInner_def, weightedDirichletSemiInner_def,
    weightedDirichletSemiInner_def, ← mul_add,
    ← integral_add (integrable_conj_iteratedDeriv_mul hm f g₁)
      (integrable_conj_iteratedDeriv_mul hm f g₂)]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_weightedDirichletAreaMeasure μ m] with z hz
  change starRingEnd ℂ (iteratedDeriv m f z) *
      iteratedDeriv m ((g₁ : ℂ → ℂ) + (g₂ : ℂ → ℂ)) z = _
  rw [iteratedDeriv_add ((g₁.analyticOnNhd z hz).contDiffAt.of_le le_top)
    ((g₂.analyticOnNhd z hz).contDiffAt.of_le le_top), mul_add]

/-- Conjugate-linearity in the first argument of `weightedDirichletSemiInner`. -/
theorem weightedDirichletSemiInner_smul_left (c : ℂ) (f g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m (c • f) g =
      starRingEnd ℂ c * weightedDirichletSemiInner μ m f g := by
  rw [weightedDirichletSemiInner_def, weightedDirichletSemiInner_def,
    show (fun z ↦ starRingEnd ℂ (iteratedDeriv m (c • f) z) * iteratedDeriv m g z) =
      fun z ↦ starRingEnd ℂ c * (starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m g z) from
      funext fun z ↦ by
        change starRingEnd ℂ (iteratedDeriv m (c • (f : ℂ → ℂ)) z) * iteratedDeriv m g z = _
        rw [iteratedDeriv_const_smul_field, smul_eq_mul, map_mul, mul_assoc],
    integral_const_mul]; ring

/-- Linearity in the second argument of `weightedDirichletSemiInner`. -/
theorem weightedDirichletSemiInner_smul_right (c : ℂ) (f g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m f (c • g) = c * weightedDirichletSemiInner μ m f g := by
  rw [weightedDirichletSemiInner_def, weightedDirichletSemiInner_def,
    show (fun z ↦ starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m (c • g) z) =
      fun z ↦ c * (starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m g z) from
      funext fun z ↦ by
        change starRingEnd ℂ (iteratedDeriv m f z) * iteratedDeriv m (c • (g : ℂ → ℂ)) z = _
        rw [iteratedDeriv_const_smul_field, smul_eq_mul]; ring,
    integral_const_mul]; ring

/-- Conjugate symmetry of `weightedDirichletSemiInner`. -/
theorem weightedDirichletSemiInner_conj_symm (f g : WeightedDirichletSpace μ m) :
    starRingEnd ℂ (weightedDirichletSemiInner μ m g f) = weightedDirichletSemiInner μ m f g := by
  rw [weightedDirichletSemiInner_def, weightedDirichletSemiInner_def, map_mul,
    show starRingEnd ℂ ((m.factorial * (m - 1).factorial : ℂ)⁻¹) =
        ((m.factorial * (m - 1).factorial : ℂ)⁻¹) from by
      have : ((m.factorial * (m - 1).factorial : ℂ)⁻¹) =
          (((m.factorial * (m - 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.conj_ofReal],
    ← integral_conj]
  congr 2; ext z; rw [map_mul, starRingEnd_self_apply, mul_comm]

@[simp] theorem weightedDirichletSemiInner_zero_left (g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m 0 g = 0 := by
  rw [← zero_smul ℂ g, weightedDirichletSemiInner_smul_left, map_zero, zero_mul]

@[simp] theorem weightedDirichletSemiInner_zero_right (f : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m f 0 = 0 := by
  rw [← zero_smul ℂ f, weightedDirichletSemiInner_smul_right, zero_mul]

@[simp] theorem weightedDirichletSemiInner_neg_left (f g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m (-f) g = -weightedDirichletSemiInner μ m f g := by
  rw [← neg_one_smul ℂ f, weightedDirichletSemiInner_smul_left, map_neg, map_one, neg_one_mul]

@[simp] theorem weightedDirichletSemiInner_neg_right (f g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m f (-g) = -weightedDirichletSemiInner μ m f g := by
  rw [← neg_one_smul ℂ g, weightedDirichletSemiInner_smul_right, neg_one_mul]

/-- Left subtraction linearity of `weightedDirichletSemiInner` (`1 ≤ m`). -/
theorem weightedDirichletSemiInner_sub_left (hm : 1 ≤ m) (f₁ f₂ g : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m (f₁ - f₂) g =
      weightedDirichletSemiInner μ m f₁ g - weightedDirichletSemiInner μ m f₂ g := by
  rw [sub_eq_add_neg, weightedDirichletSemiInner_add_left hm,
    weightedDirichletSemiInner_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `weightedDirichletSemiInner` (`1 ≤ m`). -/
theorem weightedDirichletSemiInner_sub_right (hm : 1 ≤ m) (f g₁ g₂ : WeightedDirichletSpace μ m) :
    weightedDirichletSemiInner μ m f (g₁ - g₂) =
      weightedDirichletSemiInner μ m f g₁ - weightedDirichletSemiInner μ m f g₂ := by
  rw [sub_eq_add_neg, weightedDirichletSemiInner_add_right hm,
    weightedDirichletSemiInner_neg_right, sub_eq_add_neg]

/-- Cauchy--Schwarz inequality for `weightedDirichletSemiInner` (`1 ≤ m`). -/
theorem norm_weightedDirichletSemiInner_le (hm : 1 ≤ m) (f g : WeightedDirichletSpace μ m) :
    ‖weightedDirichletSemiInner μ m f g‖ ≤
      Real.sqrt (weightedDirichletIntegral μ m f) *
        Real.sqrt (weightedDirichletIntegral μ m g) := by
  set I : ℂ := weightedDirichletSemiInner μ m f g
  by_cases hI : I = 0
  · rw [hI, norm_zero]; positivity
  have hI_pos : 0 < ‖I‖ := norm_pos_iff.mpr hI
  set u : ℂ := I / (‖I‖ : ℂ)
  have hu_mul : starRingEnd ℂ u * u = 1 := by
    have hun : ‖u‖ = 1 := by
      simp only [u, norm_div, Complex.norm_real, norm_norm]; exact div_self hI_pos.ne'
    rw [Complex.conj_mul']; norm_cast; rw [hun, one_pow]
  have huI : starRingEnd ℂ u * I = (‖I‖ : ℂ) := by
    dsimp only [u]; rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    norm_cast; field_simp [hI_pos.ne']
  have hIu : u * starRingEnd ℂ I = (‖I‖ : ℂ) := by
    simpa [map_mul, starRingEnd_self_apply, mul_comm] using congrArg (starRingEnd ℂ) huI
  have hquad : ∀ t : ℝ, 0 ≤ weightedDirichletIntegral μ m f - 2 * t * ‖I‖ +
      t ^ 2 * weightedDirichletIntegral μ m g := fun t ↦ by
    have hnn :=
      weightedDirichletIntegral_nonneg μ m (u • f - (t : ℂ) • g : WeightedDirichletSpace μ m)
    have hid : ((weightedDirichletIntegral μ m
          ((u • f - (t : ℂ) • g : WeightedDirichletSpace μ m) : ℂ → ℂ) : ℝ) : ℂ) =
        ((weightedDirichletIntegral μ m f - 2 * t * ‖I‖ +
          t ^ 2 * weightedDirichletIntegral μ m g : ℝ) : ℂ) := by
      have hns : -((t : ℂ) • g) = (-(t : ℂ)) • g := (neg_smul _ _).symm
      rw [← weightedDirichletSemiInner_self_eq hm (u • f - (t : ℂ) • g), sub_eq_add_neg, hns,
        weightedDirichletSemiInner_add_left hm, weightedDirichletSemiInner_add_right hm,
        weightedDirichletSemiInner_add_right hm]
      simp_rw [weightedDirichletSemiInner_smul_left, weightedDirichletSemiInner_smul_right]
      rw [weightedDirichletSemiInner_self_eq hm f, weightedDirichletSemiInner_self_eq hm g,
        ← weightedDirichletSemiInner_conj_symm g f]
      rw [← mul_assoc, hu_mul, one_mul, map_neg, Complex.conj_ofReal]
      simp only [neg_mul, mul_neg, neg_neg]
      rw [mul_left_comm _ (t : ℂ) I, huI, hIu]; push_cast; ring
    have hre := congrArg Complex.re hid; simp only [Complex.ofReal_re] at hre; linarith
  have hsq : ‖I‖ ^ 2 ≤ weightedDirichletIntegral μ m f * weightedDirichletIntegral μ m g := by
    by_cases hg0 : weightedDirichletIntegral μ m g = 0
    · have hlin := hquad ((weightedDirichletIntegral μ m f + 1) / (2 * ‖I‖))
      rw [hg0, mul_zero, add_zero, show 2 * ((weightedDirichletIntegral μ m f + 1) / (2 * ‖I‖)) *
        ‖I‖ = weightedDirichletIntegral μ m f + 1 by field_simp [hI_pos.ne']] at hlin; linarith
    · have hg_pos : 0 < weightedDirichletIntegral μ m g :=
        lt_of_le_of_ne (weightedDirichletIntegral_nonneg μ m g) (Ne.symm hg0)
      have hmin := hquad (‖I‖ / weightedDirichletIntegral μ m g)
      rw [show 2 * (‖I‖ / weightedDirichletIntegral μ m g) * ‖I‖ =
          2 * ‖I‖ ^ 2 / weightedDirichletIntegral μ m g by ring,
        show (‖I‖ / weightedDirichletIntegral μ m g) ^ 2 * weightedDirichletIntegral μ m g =
          ‖I‖ ^ 2 / weightedDirichletIntegral μ m g by field_simp [hg_pos.ne']] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hg_pos.le
      rw [zero_mul, sub_add_eq_add_sub, sub_mul, add_mul,
        div_mul_cancel₀ _ hg_pos.ne', div_mul_cancel₀ _ hg_pos.ne'] at hmul; linarith
  calc ‖I‖ = Real.sqrt (‖I‖ ^ 2) := (Real.sqrt_sq (norm_nonneg I)).symm
    _ ≤ Real.sqrt (weightedDirichletIntegral μ m f * weightedDirichletIntegral μ m g) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (weightedDirichletIntegral μ m f) *
          Real.sqrt (weightedDirichletIntegral μ m g) :=
        Real.sqrt_mul (weightedDirichletIntegral_nonneg μ m f) _

end SemiInnerProduct

section BergmanComparison

variable {μ : Measure ℂ} {m : ℕ}

local instance instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

/-- View `iteratedDeriv m f` as an element of `DiskWeightedBergmanSpace 2 (m : ℝ)`. -/
def iteratedDerivBergman [IsFiniteMeasure μ] (f : WeightedDirichletSpace μ m) (hm : 1 ≤ m)
    (hμ : 0 < μ (sphere (0 : ℂ) 1)) : DiskWeightedBergmanSpace 2 (m : ℝ) :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn 2 (m : ℝ) (iteratedDeriv m f)
    (differentiableOn_iteratedDeriv f.differentiableOn m)
    (memLp_iteratedDeriv_weightedDiskAreaMeasure_of_ne_top hm f.differentiableOn hμ
      f.eWeightedDirichletIntegral_ne_top)

/-- Definitional expansion of `WeightedDirichletSpace.iteratedDerivBergman`. -/
theorem iteratedDerivBergman_def [IsFiniteMeasure μ] (f : WeightedDirichletSpace μ m)
    (hm : 1 ≤ m) (hμ : 0 < μ (sphere (0 : ℂ) 1)) (z : ℂ) :
    iteratedDerivBergman f hm hμ z = (ball (0 : ℂ) 1).indicator (iteratedDeriv m f) z := rfl

@[simp, grind =] theorem iteratedDerivBergman_apply_of_mem [IsFiniteMeasure μ]
    (f : WeightedDirichletSpace μ m) (hm : 1 ≤ m) (hμ : 0 < μ (sphere (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDerivBergman f hm hμ z = iteratedDeriv m f z :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 (m : ℝ) _ _ _ hz

@[grind =] theorem iteratedDerivBergman_apply_of_notMem [IsFiniteMeasure μ]
    (f : WeightedDirichletSpace μ m) (hm : 1 ≤ m) (hμ : 0 < μ (sphere (0 : ℂ) 1))
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    iteratedDerivBergman f hm hμ z = 0 :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem 2 (m : ℝ) _ _ _ hz

/-- Weighted Bergman `L^2` norm bound by `weightedDirichletIntegral μ m f`. -/
theorem norm_iteratedDerivBergman_sq_le [IsFiniteMeasure μ] (hm : 1 ≤ m)
    (hμ : 0 < μ (sphere (0 : ℂ) 1)) (f : WeightedDirichletSpace μ m) :
    ‖iteratedDerivBergman f hm hμ‖ ^ 2 ≤
      (4 * (m.factorial * (m - 1).factorial : ℝ) / μ.real (sphere (0 : ℂ) 1)) *
        weightedDirichletIntegral μ m f := by
  have : Fact ((-1 : ℝ) < (m : ℝ)) := ⟨by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]⟩
  have hμ_pos : 0 < μ.real (sphere (0 : ℂ) 1) := ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)
  have hint : Integrable (fun z ↦ ‖iteratedDeriv m f z‖ ^ 2) (weightedDiskAreaMeasure (m : ℝ)) := by
    simpa [Real.rpow_two] using
      (iteratedDerivBergman f hm hμ).integrable_norm_rpow.congr
        ((ae_mem_ball_weightedDiskAreaMeasure (m : ℝ)).mono fun z hz ↦ by simp [hz])
  have hrpow : ‖iteratedDerivBergman f hm hμ‖ ^ 2 =
      ∫ z, ‖iteratedDeriv m f z‖ ^ 2 ∂weightedDiskAreaMeasure (m : ℝ) := by
    have h2 := (iteratedDerivBergman f hm hμ).norm_rpow_eq_integral
    rw [Real.rpow_two] at h2; rw [h2]
    exact integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure (m : ℝ)).mono fun z hz ↦ by
      simp [hz])
  have hdom := mul_lintegral_iteratedDeriv_weightedDiskAreaMeasure_le μ hm f.differentiableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← hrpow, ← ENNReal.ofReal_toReal (measure_ne_top μ (sphere (0 : ℂ) 1)), ← measureReal_def,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hdom
  have hreal := ENNReal.toReal_mono f.eWeightedDirichletIntegral_ne_top hdom
  rw [ENNReal.toReal_ofReal (by positivity), ← weightedDirichletIntegral_def] at hreal
  have hinv_pos : 0 < (4 * (m.factorial * (m - 1).factorial : ℝ))⁻¹ * μ.real (sphere (0 : ℂ) 1) :=
    mul_pos (by positivity) hμ_pos
  have hdiv := mul_le_mul_of_nonneg_left hreal (inv_pos.mpr hinv_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ hinv_pos.ne', one_mul] at hdiv
  refine hdiv.trans_eq ?_
  have hm_pos : (0 : ℝ) < (m.factorial * (m - 1).factorial : ℝ) := by positivity
  field_simp [hμ_pos.ne', hm_pos.ne']

/-- Interior pointwise bound on `‖iteratedDeriv m f z‖` on `Metric.ball (0 : ℂ) 1` (`1 ≤ m`). -/
theorem norm_iteratedDeriv_le_of_mem_ball [IsFiniteMeasure μ] (hm : 1 ≤ m)
    (hμ : 0 < μ (sphere (0 : ℂ) 1)) (f : WeightedDirichletSpace μ m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv m f z‖ ≤
      Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
        μ.real (sphere (0 : ℂ) 1)) *
        (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) *
        Real.sqrt (weightedDirichletIntegral μ m f) := by
  have : Fact ((-1 : ℝ) < (m : ℝ)) := ⟨by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]⟩
  have hev := (iteratedDerivBergman f hm hμ).norm_eval_le hz
  rw [iteratedDerivBergman_apply_of_mem f hm hμ hz] at hev
  have hnorm_le : ‖iteratedDerivBergman f hm hμ‖ ≤
      Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) / μ.real (sphere (0 : ℂ) 1)) *
        Real.sqrt (weightedDirichletIntegral μ m f) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (norm_iteratedDerivBergman_sq_le hm hμ f)
  have h1z : 0 ≤ (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) :=
    Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) _
  have hconst : ((m : ℝ) + 1) ^ (1 / (2 : ℝ)) *
      Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) / μ.real (sphere (0 : ℂ) 1)) =
      Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
        μ.real (sphere (0 : ℂ) 1)) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]; congr 1; ring
  calc ‖iteratedDeriv m f z‖
      ≤ ((m : ℝ) + 1) ^ (1 / (2 : ℝ)) * (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) *
          ‖iteratedDerivBergman f hm hμ‖ := hev
    _ ≤ ((m : ℝ) + 1) ^ (1 / (2 : ℝ)) * (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) *
          (Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) / μ.real (sphere (0 : ℂ) 1)) *
            Real.sqrt (weightedDirichletIntegral μ m f)) :=
        mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg (by positivity) h1z)
    _ = Real.sqrt (4 * (m.factorial * (m - 1).factorial : ℝ) * ((m : ℝ) + 1) /
          μ.real (sphere (0 : ℂ) 1)) *
          (1 - ‖z‖ ^ 2) ^ (-(((m : ℝ) + 2) / 2)) *
          Real.sqrt (weightedDirichletIntegral μ m f) := by rw [← hconst]; ring

/-- Definiteness criterion: `D_{μ, m}(f) = 0` iff `f^{(m)} = 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem weightedDirichletIntegral_eq_zero_iff [IsFiniteMeasure μ] (hm : 1 ≤ m)
    (hμ : 0 < μ (sphere (0 : ℂ) 1)) (f : WeightedDirichletSpace μ m) :
    weightedDirichletIntegral μ m f = 0 ↔ ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv m f z = 0 := by
  refine ⟨fun h0 z hz ↦ ?_, fun h0 ↦ ?_⟩
  · have hle := norm_iteratedDeriv_le_of_mem_ball hm hμ f hz
    rw [h0, Real.sqrt_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rw [weightedDirichletIntegral_eq_integral hm f,
      (integral_congr_ae ((ae_mem_ball_weightedDirichletAreaMeasure μ m).mono fun z hz ↦ by
        simp [h0 z hz])).trans (integral_zero _ _), mul_zero]

/-- Taylor-coefficient criterion: `D_{μ, m}(f) = 0` iff `diskTaylorCoeff f k = 0` for all
`m ≤ k`. -/
theorem weightedDirichletIntegral_eq_zero_iff_diskTaylorCoeff [IsFiniteMeasure μ] (hm : 1 ≤ m)
    (hμ : 0 < μ (sphere (0 : ℂ) 1)) (f : WeightedDirichletSpace μ m) :
    weightedDirichletIntegral μ m f = 0 ↔ ∀ k : ℕ, m ≤ k → diskTaylorCoeff f k = 0 := by
  rw [weightedDirichletIntegral_eq_zero_iff hm hμ f]
  refine ⟨fun h0 k hk ↦ ?_, fun hcoeff z hz ↦ ?_⟩
  · have hev : iteratedDeriv m f =ᶠ[𝓝 (0 : ℂ)] 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) h0
    have hd : diskTaylorCoeff (iteratedDeriv m f) (k - m) = 0 := by
      have h0_eq : (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) := rfl
      rw [diskTaylorCoeff_def, hev.iteratedDeriv_eq (k - m), h0_eq, iteratedDeriv_const]; simp
    rw [diskTaylorCoeff_iteratedDeriv, Nat.sub_add_cancel hk] at hd
    exact (mul_eq_zero.mp hd).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'))
  · have hsum := hasSum_iteratedDeriv_diskTaylorCoeff f.differentiableOn m hz
    rw [show (fun n : ℕ ↦ (m.factorial : ℂ) * (Nat.choose (n + m) m : ℂ) *
        diskTaylorCoeff f (n + m) * z ^ n) = fun _ ↦ 0 from by
      ext n; rw [hcoeff (n + m) (Nat.le_add_left m n), mul_zero, zero_mul]] at hsum
    exact (hasSum_zero.unique hsum).symm

end BergmanComparison

end WeightedDirichletSpace

/-! ### Shifted Taylor Partial Sums `partialSum m n` -/

section PartialSum

/-- The shifted Taylor partial sum `(S_{m, n} f)(z) = ∑_{k=m}^{m+n} a_k(f) z^k`. -/
def partialSum (m n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc m (m + n), diskTaylorCoeff f k * z ^ k

/-- Definitional expansion of `Complex.partialSum`. -/
theorem partialSum_def (m n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    partialSum m n f z = ∑ k ∈ Finset.Icc m (m + n), diskTaylorCoeff f k * z ^ k := rfl

/-- `Complex.partialSum m n f` is entire (differentiable on any `s : Set ℂ`). -/
theorem differentiableOn_partialSum (m n : ℕ) (f : ℂ → ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (partialSum m n f) s :=
  DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_pow k)

/-- Taylor coefficients of `Complex.partialSum m n f` at `0`. -/
theorem diskTaylorCoeff_partialSum (m n : ℕ) (f : ℂ → ℂ) (j : ℕ) :
    diskTaylorCoeff (partialSum m n f) j =
      if m ≤ j ∧ j ≤ m + n then diskTaylorCoeff f j else 0 := by
  have hfun : partialSum m n f =
      ∑ k ∈ Finset.Icc m (m + n), fun z : ℂ ↦ diskTaylorCoeff f k * z ^ k := by
    ext z; simp [partialSum_def]
  rw [hfun, diskTaylorCoeff_finset_sum (Finset.Icc m (m + n))
    (f := fun k z ↦ diskTaylorCoeff f k * z ^ k)
    fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_pow k)]
  have hterm : ∀ k : ℕ, diskTaylorCoeff (fun z : ℂ ↦ diskTaylorCoeff f k * z ^ k) j =
      if k = j then diskTaylorCoeff f j else 0 := fun k ↦ by
    change diskTaylorCoeff (diskTaylorCoeff f k • fun z : ℂ ↦ z ^ k) j = _
    rw [diskTaylorCoeff_smul, diskTaylorCoeff_pow]
    by_cases hkj : k = j <;> simp [hkj, Ne.symm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_Icc]

end PartialSum

/-! ### Normalized Weighted Dirichlet Space `ZeroWeightedDirichletSpace μ m` -/

/-- The normalized higher-order weighted Dirichlet space
$\widehat{\mathcal{H}}_{\mu, m}(\mathbb{D})$ consisting of `f ∈ WeightedDirichletSpace μ m` with
`∀ k < m, diskTaylorCoeff f k = 0`. -/
structure ZeroWeightedDirichletSpace (μ : Measure ℂ) (m : ℕ) where
  /-- The underlying element of `WeightedDirichletSpace μ m`. -/
  toSpace : WeightedDirichletSpace μ m
  /-- Vanishing of the first `m` Taylor coefficients at `0`. -/
  coeff_eq_zero' : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff toSpace k = 0

namespace ZeroWeightedDirichletSpace

section BasicAPI

variable {μ : Measure ℂ} {m : ℕ}

/-- `FunLike` instance viewing an element of `ZeroWeightedDirichletSpace μ m` as `ℂ → ℂ`. -/
instance instFunLike : FunLike (ZeroWeightedDirichletSpace μ m) ℂ ℂ where
  coe f := f.toSpace
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

@[simp, grind =] theorem coe_mk (f : WeightedDirichletSpace μ m)
    (hc : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff f k = 0) (z : ℂ) :
    (⟨f, hc⟩ : ZeroWeightedDirichletSpace μ m) z = f z := rfl

@[simp, grind =] theorem toSpace_apply (f : ZeroWeightedDirichletSpace μ m) (z : ℂ) :
    f.toSpace z = f z := rfl

/-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : ZeroWeightedDirichletSpace μ m) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.toSpace.differentiableOn

/-- Continuity on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : ZeroWeightedDirichletSpace μ m) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.toSpace.continuousOn

/-- Analyticity on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd (f : ZeroWeightedDirichletSpace μ m) :
    AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := f.toSpace.analyticOnNhd

/-- Finiteness of `eWeightedDirichletIntegral μ m f`. -/
theorem eWeightedDirichletIntegral_ne_top (f : ZeroWeightedDirichletSpace μ m) :
    eWeightedDirichletIntegral μ m f ≠ ⊤ := f.toSpace.eWeightedDirichletIntegral_ne_top

/-- Vanishing of the first `m` Taylor coefficients at `0`. -/
theorem coeff_eq_zero (f : ZeroWeightedDirichletSpace μ m) {k : ℕ} (hk : k < m) :
    diskTaylorCoeff f k = 0 := f.coeff_eq_zero' hk

/-- Every element vanishes outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem apply_of_notMem (f : ZeroWeightedDirichletSpace μ m)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.toSpace.apply_of_notMem hz

/-- Two elements of `ZeroWeightedDirichletSpace μ m` are equal iff they agree on `ball 0 1`. -/
@[ext] theorem ext {f g : ZeroWeightedDirichletSpace μ m}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]

/-- Construct an element of `ZeroWeightedDirichletSpace μ m` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` with finite `eWeightedDirichletIntegral μ m` and vanishing first `m`
Taylor coefficients. -/
def mkOfDifferentiableOn (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤)
    (hcoeff : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff f k = 0) : ZeroWeightedDirichletSpace μ m where
  toSpace := WeightedDirichletSpace.mkOfDifferentiableOn μ m f hf hfin
  coeff_eq_zero' k hk := by
    have hev : (WeightedDirichletSpace.mkOfDifferentiableOn μ m f hf hfin : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
        f := Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun _ hz ↦
      WeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem μ m f hf hfin hz
    rw [diskTaylorCoeff_def, hev.iteratedDeriv_eq k, ← diskTaylorCoeff_def]; exact hcoeff hk

/-- Definitional expansion of `ZeroWeightedDirichletSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤)
    (hcoeff : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff f k = 0) (z : ℂ) :
    mkOfDifferentiableOn μ m f hf hfin hcoeff z = (ball (0 : ℂ) 1).indicator f z := rfl

@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤)
    (hcoeff : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff f k = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn μ m f hf hfin hcoeff z = f z := indicator_of_mem hz f

/-- Outside `Metric.ball (0 : ℂ) 1`, `mkOfDifferentiableOn` vanishes. -/
@[grind =] theorem mkOfDifferentiableOn_apply_of_notMem (μ : Measure ℂ) (m : ℕ) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfin : eWeightedDirichletIntegral μ m f ≠ ⊤)
    (hcoeff : ∀ ⦃k : ℕ⦄, k < m → diskTaylorCoeff f k = 0) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn μ m f hf hfin hcoeff z = 0 := indicator_of_notMem hz f

end BasicAPI

section VectorSpace

variable {μ : Measure ℂ} {m : ℕ}

/-- Zero element of `ZeroWeightedDirichletSpace μ m`. -/
instance instZero : Zero (ZeroWeightedDirichletSpace μ m) where
  zero := ⟨0, fun k _ ↦ by
    change diskTaylorCoeff (0 : ℂ → ℂ) k = 0; exact diskTaylorCoeff_fun_zero k⟩

/-- Addition on `ZeroWeightedDirichletSpace μ m`. -/
instance instAdd : Add (ZeroWeightedDirichletSpace μ m) where
  add f g := ⟨f.toSpace + g.toSpace, fun k hk ↦ by
    change diskTaylorCoeff ((f.toSpace : ℂ → ℂ) + (g.toSpace : ℂ → ℂ)) k = 0
    rw [diskTaylorCoeff_add f.toSpace.differentiableOn g.toSpace.differentiableOn,
      f.coeff_eq_zero' hk, g.coeff_eq_zero' hk, add_zero]⟩

/-- Negation on `ZeroWeightedDirichletSpace μ m`. -/
instance instNeg : Neg (ZeroWeightedDirichletSpace μ m) where
  neg f := ⟨-f.toSpace, fun k hk ↦ by
    change diskTaylorCoeff (-(f.toSpace : ℂ → ℂ)) k = 0
    rw [diskTaylorCoeff_neg, f.coeff_eq_zero' hk, neg_zero]⟩

/-- Subtraction on `ZeroWeightedDirichletSpace μ m`. -/
instance instSub : Sub (ZeroWeightedDirichletSpace μ m) where
  sub f g := ⟨f.toSpace - g.toSpace, fun k hk ↦ by
    change diskTaylorCoeff ((f.toSpace : ℂ → ℂ) - (g.toSpace : ℂ → ℂ)) k = 0
    rw [diskTaylorCoeff_sub f.toSpace.differentiableOn g.toSpace.differentiableOn,
      f.coeff_eq_zero' hk, g.coeff_eq_zero' hk, sub_zero]⟩

/-- Complex scalar multiplication on `ZeroWeightedDirichletSpace μ m`. -/
instance instSMulComplex : SMul ℂ (ZeroWeightedDirichletSpace μ m) where
  smul c f := ⟨c • f.toSpace, fun k hk ↦ by
    change diskTaylorCoeff (c • (f.toSpace : ℂ → ℂ)) k = 0
    rw [diskTaylorCoeff_smul, f.coeff_eq_zero' hk, mul_zero]⟩

/-- Real scalar multiplication on `ZeroWeightedDirichletSpace μ m`. -/
instance instSMulReal : SMul ℝ (ZeroWeightedDirichletSpace μ m) where
  smul c f := ⟨c • f.toSpace, fun k hk ↦ by
    rw [show ((c • f.toSpace : WeightedDirichletSpace μ m) : ℂ → ℂ) =
        (c : ℂ) • (f.toSpace : ℂ → ℂ) from funext fun _ ↦ by simp,
      diskTaylorCoeff_smul, f.coeff_eq_zero' hk, mul_zero]⟩

@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : ZeroWeightedDirichletSpace μ m) z = 0 := rfl

@[simp, grind =] theorem add_apply (f g : ZeroWeightedDirichletSpace μ m) (z : ℂ) :
    (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply (f : ZeroWeightedDirichletSpace μ m) (z : ℂ) :
    (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply (f g : ZeroWeightedDirichletSpace μ m) (z : ℂ) :
    (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply (c : ℂ) (f : ZeroWeightedDirichletSpace μ m) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : ZeroWeightedDirichletSpace μ m) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := by change c • f.toSpace z = _; simp

@[simp, grind =] theorem toSpace_zero : ((0 : ZeroWeightedDirichletSpace μ m).toSpace) = 0 := rfl

@[simp, grind =] theorem toSpace_add (f g : ZeroWeightedDirichletSpace μ m) :
    (f + g).toSpace = f.toSpace + g.toSpace := rfl

@[simp, grind =] theorem toSpace_neg (f : ZeroWeightedDirichletSpace μ m) :
    (-f).toSpace = -f.toSpace := rfl

@[simp, grind =] theorem toSpace_sub (f g : ZeroWeightedDirichletSpace μ m) :
    (f - g).toSpace = f.toSpace - g.toSpace := rfl

@[simp, grind =] theorem toSpace_smul (c : ℂ) (f : ZeroWeightedDirichletSpace μ m) :
    (c • f).toSpace = c • f.toSpace := rfl

@[simp, grind =] theorem toSpace_real_smul (c : ℝ) (f : ZeroWeightedDirichletSpace μ m) :
    (c • f).toSpace = c • f.toSpace := rfl

/-- `AddCommGroup` structure on `ZeroWeightedDirichletSpace μ m`. -/
instance instAddCommGroup : AddCommGroup (ZeroWeightedDirichletSpace μ m) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `ZeroWeightedDirichletSpace μ m`. -/
instance instModuleComplex : Module ℂ (ZeroWeightedDirichletSpace μ m) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

/-- Real `Module` structure on `ZeroWeightedDirichletSpace μ m`. -/
instance instModuleReal : Module ℝ (ZeroWeightedDirichletSpace μ m) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp; ring
  zero_smul _ := by ext z _; simp

/-- Scalar tower `ℝ → ℂ → ZeroWeightedDirichletSpace μ m`. -/
instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (ZeroWeightedDirichletSpace μ m) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- Canonical `ℂ`-linear inclusion
`ZeroWeightedDirichletSpace μ m →ₗ[ℂ] WeightedDirichletSpace μ m`. -/
def toWeightedDirichletSpace (μ : Measure ℂ) (m : ℕ) :
    ZeroWeightedDirichletSpace μ m →ₗ[ℂ] WeightedDirichletSpace μ m where
  toFun := toSpace
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toWeightedDirichletSpace_apply (f : ZeroWeightedDirichletSpace μ m) :
    toWeightedDirichletSpace μ m f = f.toSpace := rfl

/-- `toWeightedDirichletSpace μ m` is injective. -/
theorem toWeightedDirichletSpace_injective : Function.Injective (toWeightedDirichletSpace μ m) :=
  fun _ _ h ↦ ext fun z _ ↦ DFunLike.congr_fun h z

end VectorSpace

end ZeroWeightedDirichletSpace

end Complex
