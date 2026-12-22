module

public import PaperLib.Analysis.SectorialCalculus.DunfordCalculus

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Bounded $H^\infty$-Functional Calculus, Regularizer Evaluation, and Hilbert Duality

Bounded $H^\infty(\Sigma_\theta)$ functional calculus for sectorial operators on complex Banach
and Hilbert spaces, built on `PaperLib.Analysis.SectorialCalculus.DunfordCalculus`.

## Main declarations

- Regularizer & dilations: `sectorCalc_comm_resolvent`, `sectorCalc_sectorRegularizer`,
  `sectorCalc_sectorRegularizer_apply`, `ker_sectorCalc_sectorRegularizer_eq_bot`,
  `range_sectorCalc_sectorRegularizer_eq_domain_inf_range`,
  `dense_range_sectorCalc_sectorRegularizer`, `differentiableOn_sectorCalc_dilate`,
  `continuousOn_sectorCalc_dilate`, `continuousOn_sectorCalc_realDilate`.
- Bounded $H^\infty$-calculus: `HasBoundedHInftyCalculus`, `hasBoundedHInftyCalculus_iff`,
  `mono_angle`, `mono_sectorial_angle`, `hasBoundedHInftyCalculus_of_bounded_invertible`.
- Hilbert-space duality: `sectorCalc_adjoint`, `hasBoundedHInftyCalculus_adjoint`,
  `hasBoundedHInftyCalculus_adjoint_iff`.
- Witnesses: `hasBoundedHInftyCalculus_diagOneTwoPMap`, `not_hasBoundedHInftyCalculus_negIdPMap`.

## Source correspondence

- Haase Ch. 2 & 5; Hytönen–van Neerven–Veraar–Weis Vol. II Ch. 10; Chen–Sun arXiv:1207.1174 §1.2
  (Definition 1.2 Remark 1.3 ).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Private contour-integral and Cauchy-estimate helpers -/

section PrivateHelpers

private noncomputable abbrev rayOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) (t : ℝ) : X →L[ℂ] X :=
  (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
    A.resolvent (Complex.sectorRay γ t)

private lemma continuous_sectorRay (γ : ℝ) : Continuous (Complex.sectorRay γ) := by
  rw [show Complex.sectorRay γ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) from
    funext (Complex.sectorRay_def γ)]
  exact Complex.continuous_ofReal.mul continuous_const

private lemma sectorRay_eq_exp (x y : ℝ) :
    Complex.sectorRay y (Real.exp x) = Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) := by
  rw [Complex.sectorRay_def, Complex.exp_add, Complex.ofReal_exp]

private lemma dunfordSectorIntegral_eq_rayOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) :
    A.dunfordSectorIntegral γ f = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) f t - rayOp A γ f t := by
  simp only [LinearPMap.dunfordSectorIntegral_def, rayOp, Complex.ofReal_neg, neg_mul]

private lemma neg_one_mem_resolventSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} {ω : ℝ} (hA : A.IsSectorialOfAngle ω) :
    (-1 : ℂ) ∈ A.continuousResolventSet := by
  simpa using hA.neg_ofReal_mem_resolventSet zero_lt_one

private lemma integrableOn_rayOp_pm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} {ω θ γ : ℝ} (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγθ : γ < θ)
    (hθ : θ ≤ Real.pi) {f : ℂ → ℂ} (hdec : Complex.IsSectorDecay θ f)
    (hcont : ContinuousOn f (Complex.openSector θ)) :
    IntegrableOn (rayOp A (-γ) f) (Set.Ioi 0) ∧ IntegrableOn (rayOp A γ f) (Set.Ioi 0) :=
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  ⟨hA.integrableOn_dunfordRay (γ := -γ) (by rwa [abs_neg, abs_of_pos hγ0])
      (by rwa [abs_neg, abs_of_pos hγ0]) hθ hdec hcont,
   hA.integrableOn_dunfordRay (γ := γ) (by rwa [abs_of_pos hγ0])
      (by rwa [abs_of_pos hγ0]) hθ hdec hcont⟩

private lemma integrableOn_min_rpow_div {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ min (t ^ s) (t ^ (-s)) / t) (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith))).congr_fun
      (fun t ht ↦ by dsimp only; rw [min_eq_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)),
        Real.rpow_sub ht.1, Real.rpow_one]) measurableSet_Ioc,
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one).congr_fun
      (fun t ht ↦ by dsimp only; rw [min_eq_right
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)),
        Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one]) measurableSet_Ioi⟩

private noncomputable def rectBoundaryInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a b c d : ℝ) : E :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I))

private lemma rectBoundaryInt_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b c d : ℝ} (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectBoundaryInt f a b c d = 0 := by
  simpa [rectBoundaryInt] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * Complex.I) ((b : ℂ) + (d : ℂ) * Complex.I) (by simpa using hf)

private lemma rectBoundaryInt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {a b c d : ℝ}
    (h1 : ∀ y ∈ ({c, d} : Set _), IntervalIntegrable (fun x : ℝ ↦ f (x + y * Complex.I)) volume a b)
    (h2 : ∀ y ∈ ({c, d} : Set _), IntervalIntegrable (fun x : ℝ ↦ g (x + y * Complex.I)) volume a b)
    (h3 : ∀ x ∈ ({a, b} : Set _), IntervalIntegrable (fun y : ℝ ↦ f (x + y * Complex.I)) volume c d)
    (h4 : ∀ x ∈ ({a, b} : Set _),
      IntervalIntegrable (fun y : ℝ ↦ g (x + y * Complex.I)) volume c d) :
    rectBoundaryInt (fun w ↦ f w + g w) a b c d =
      rectBoundaryInt f a b c d + rectBoundaryInt g a b c d := by
  dsimp only [rectBoundaryInt]
  rw [intervalIntegral.integral_add (h1 c (Or.inl rfl)) (h2 c (Or.inl rfl)),
    intervalIntegral.integral_add (h1 d (Or.inr rfl)) (h2 d (Or.inr rfl)),
    intervalIntegral.integral_add (h3 b (Or.inr rfl)) (h4 b (Or.inr rfl)),
    intervalIntegral.integral_add (h3 a (Or.inl rfl)) (h4 a (Or.inl rfl)), smul_add, smul_add]
  abel

private lemma rectBoundaryInt_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → ℂ) (v : E) (a b c d : ℝ) :
    rectBoundaryInt (fun w ↦ f w • v) a b c d = rectBoundaryInt f a b c d • v := by
  simp only [rectBoundaryInt, intervalIntegral.integral_smul_const, smul_eq_mul, smul_smul,
    sub_smul, add_smul]

private lemma tendsto_rectBoundaryInt_of_edges {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {c d : ℝ} {L₁ L₂ : E}
    (hb : Tendsto (fun n : ℕ ↦ ∫ x : ℝ in -(n : ℝ)..(n : ℝ), F (x + c * Complex.I)) atTop (𝓝 L₁))
    (ht : Tendsto (fun n : ℕ ↦ ∫ x : ℝ in -(n : ℝ)..(n : ℝ), F (x + d * Complex.I)) atTop (𝓝 L₂))
    (hv : ∀ σ : ℝ, |σ| = 1 → Tendsto (fun n : ℕ ↦ Complex.I • ∫ y : ℝ in c..d,
      F (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ rectBoundaryInt F (-(n : ℝ)) (n : ℝ) c d) atTop (𝓝 (L₁ - L₂)) := by
  have hvR := hv 1 (by simp); simp only [one_mul] at hvR
  have hvL := hv (-1) (by simp); simp only [neg_one_mul] at hvL
  simpa only [rectBoundaryInt, add_zero, sub_zero] using ((hb.sub ht).add hvR).sub hvL

private lemma integral_horiz_of_hasDerivAt {H h : ℂ → ℂ} {a b y : ℝ}
    (hd : ∀ x ∈ Set.uIcc a b, HasDerivAt H (h (x + y * Complex.I)) (x + y * Complex.I))
    (hi : IntervalIntegrable (fun x : ℝ ↦ h (x + y * Complex.I)) volume a b) :
    ∫ x : ℝ in a..b, h (x + y * Complex.I) = H (b + y * Complex.I) - H (a + y * Complex.I) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
    simpa [Function.comp_def] using (hd x hx).comp x
      ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I))) hi

private lemma I_mul_integral_vert_of_hasDerivAt {H h : ℂ → ℂ} {x c d : ℝ}
    (hd : ∀ y ∈ Set.uIcc c d, HasDerivAt H (h (x + y * Complex.I)) (x + y * Complex.I))
    (hi : IntervalIntegrable (fun y : ℝ ↦ h (x + y * Complex.I)) volume c d) :
    Complex.I • ∫ y : ℝ in c..d, h (x + y * Complex.I) =
      H (x + d * Complex.I) - H (x + c * Complex.I) := by
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ by
    simpa [Function.comp_def, mul_comm (h _) Complex.I] using (hd y hy).comp y
      (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)))
    (hi.const_mul Complex.I)

private lemma tendsto_exp_ray_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} {α : ℝ} {f : ℂ → ℂ} (hint : IntegrableOn (rayOp A α f) (Set.Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ in -(n : ℝ)..(n : ℝ),
        (f (Complex.exp (x + α * Complex.I)) * Complex.exp (x + α * Complex.I)) •
          A.resolvent (Complex.exp (x + α * Complex.I)))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), rayOp A α f t)) := by
  set G := rayOp A α f
  have heq : ∀ n : ℕ, ∫ x : ℝ in -(n : ℝ)..(n : ℝ), Real.exp x • G (Real.exp x) =
      ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))).indicator G t :=
    fun n ↦ by
      calc ∫ x : ℝ in -(n : ℝ)..(n : ℝ), Real.exp x • G (Real.exp x)
          = ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), G t :=
            intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := G)
              Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
              (fun x _ ↦ (Real.exp_pos x).le)
        _ = _ := by
            rw [intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith)),
              ← MeasureTheory.integral_indicator measurableSet_Ioc,
              MeasureTheory.setIntegral_indicator measurableSet_Ioc,
              Set.inter_eq_right.mpr fun t (ht : t ∈ Set.Ioc _ _) ↦ lt_trans (Real.exp_pos _) ht.1,
              MeasureTheory.integral_indicator measurableSet_Ioc]
  have hbase : Tendsto (fun n : ℕ ↦ ∫ x : ℝ in -(n : ℝ)..(n : ℝ), Real.exp x • G (Real.exp x))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), G t)) := by
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖G t‖)
      (Eventually.of_forall fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hint.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
        tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds ht),
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop t)] with n hn1 hn2
    exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hn1, hn2⟩) _).symm
  exact hbase.congr fun _ ↦ intervalIntegral.integral_congr fun x _ ↦ by
    dsimp only [G]; rw [← sectorRay_eq_exp, ← Complex.coe_smul, smul_smul]; congr 1
    rw [Complex.sectorRay_def]; ring

private lemma exp_add_two_pi_sub_mul_I (x γ : ℝ) :
    Complex.exp ((x : ℂ) + ((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I) := by
  rw [show (x : ℂ) + ((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I =
      (x : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_notMem_closedSector_of_im_mem_Icc {α γ : ℝ} (hγ0 : 0 < γ) (hαγ : α < γ)
    {w : ℂ} (hw : w.im ∈ Set.Icc γ (2 * Real.pi - γ)) :
    Complex.exp w ∉ Complex.closedSector α := by
  rw [Complex.mem_closedSector_iff, not_or, not_le]; refine ⟨Complex.exp_ne_zero w, ?_⟩
  rw [show Complex.exp w = Complex.sectorRay w.im (Real.exp w.re) by
      rw [sectorRay_eq_exp, Complex.re_add_im],
    Complex.sectorRay_def, Complex.arg_ofReal_mul (Real.exp_pos _), Complex.exp_mul_I]
  rcases le_or_gt w.im Real.pi with hpi | hpi
  · rw [Complex.arg_cos_add_sin_mul_I ⟨by linarith [hw.1, Real.pi_pos], hpi⟩,
      abs_of_pos (lt_of_lt_of_le hγ0 hw.1)]; linarith [hw.1]
  · rw [show Complex.cos (w.im : ℂ) + Complex.sin (w.im : ℂ) * Complex.I =
        Complex.cos ((w.im - 2 * Real.pi : ℝ) : ℂ) +
          Complex.sin ((w.im - 2 * Real.pi : ℝ) : ℂ) * Complex.I by
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_sub_two_pi, Real.sin_sub_two_pi],
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [hw.2], by linarith [hw.2]⟩,
      abs_of_neg (by linarith [hw.2])]; linarith [hw.2]

private lemma one_add_exp_mem_slitPlane_of_sin_ne_zero {x y : ℝ} (hsin : Real.sin y ≠ 0) :
    1 + Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inr <| by
  rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_add, ← Complex.ofReal_exp,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
    zero_mul, add_zero]
  exact mul_ne_zero (Real.exp_pos x).ne' hsin

private lemma one_add_exp_mem_slitPlane_edge {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    {y : ℝ} (hy : y ∈ ({γ, 2 * Real.pi - γ} : Set ℝ)) (x : ℝ) :
    1 + Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane :=
  one_add_exp_mem_slitPlane_of_sin_ne_zero <| by
    have h0 := (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ).ne'
    rcases hy with rfl | rfl
    · exact h0
    · rw [Real.sin_two_pi_sub]; exact neg_ne_zero.mpr h0

private lemma one_add_exp_ne_zero_vert {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ ({-a, a} : Set ℝ))
    (y : ℝ) : 1 + Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
  have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> simp [ha.ne']
  have h1 : ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
  rw [Complex.norm_exp, show ((x : ℂ) + (y : ℂ) * Complex.I).re = x by simp] at h1
  exact hx0 (Real.exp_injective (h1.trans Real.exp_zero.symm))

private lemma intervalIntegrable_inv_pow_mul_exp {k : ℕ} {u v : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (hne : ∀ t ∈ Set.uIcc u v, 1 + Complex.exp (g t) ≠ 0) :
    IntervalIntegrable (fun t ↦ ((1 + Complex.exp (g t)) ^ k)⁻¹ * Complex.exp (g t)) volume u v :=
  ((((continuous_const.add (Complex.continuous_exp.comp hg)).pow k).continuousOn.inv₀
    fun t ht ↦ pow_ne_zero k (hne t ht)).mul
    (Complex.continuous_exp.comp hg).continuousOn).intervalIntegrable

private lemma rectBoundaryInt_inv_one_add_sq_exp {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    {a : ℝ} (ha : 0 < a) :
    rectBoundaryInt (fun w ↦ -((1 + Complex.exp w) ^ 2)⁻¹ * Complex.exp w)
      (-a) a γ (2 * Real.pi - γ) = 0 := by
  set h : ℂ → ℂ := fun w ↦ -((1 + Complex.exp w) ^ 2)⁻¹ * Complex.exp w
  have hd : ∀ {w : ℂ}, 1 + Complex.exp w ≠ 0 →
      HasDerivAt (fun z ↦ (1 + Complex.exp z)⁻¹) (h w) w := fun hne ↦
    (((Complex.hasDerivAt_exp _).const_add 1).inv hne).congr_deriv (by dsimp only [h]; ring)
  have he : ∀ y ∈ ({γ, 2 * Real.pi - γ} : Set ℝ), ∀ x : ℝ,
      1 + Complex.exp (x + y * Complex.I) ≠ 0 :=
    fun _ hy x ↦ Complex.slitPlane_ne_zero (one_add_exp_mem_slitPlane_edge hγ0 hγπ hy x)
  have hi : ∀ {u v : ℝ} {g : ℝ → ℂ}, Continuous g →
      (∀ t ∈ Set.uIcc u v, 1 + Complex.exp (g t) ≠ 0) →
      IntervalIntegrable (fun t ↦ h (g t)) volume u v := fun hg hne ↦ by
    convert (intervalIntegrable_inv_pow_mul_exp (k := 2) hg hne).neg using 1
    ext t; simp only [h, Pi.neg_apply, neg_mul]
  change rectBoundaryInt h (-a) a γ (2 * Real.pi - γ) = 0; dsimp only [rectBoundaryInt]
  rw [integral_horiz_of_hasDerivAt (fun x _ ↦ hd (he γ (Or.inl rfl) x))
      (hi (Complex.continuous_ofReal.add continuous_const) fun x _ ↦ he γ (Or.inl rfl) x),
    integral_horiz_of_hasDerivAt (fun x _ ↦ hd (he _ (Or.inr rfl) x))
      (hi (Complex.continuous_ofReal.add continuous_const) fun x _ ↦ he _ (Or.inr rfl) x),
    I_mul_integral_vert_of_hasDerivAt (fun y _ ↦ hd (one_add_exp_ne_zero_vert ha (Or.inr rfl) y))
      (hi (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y _ ↦
        one_add_exp_ne_zero_vert ha (Or.inr rfl) y),
    I_mul_integral_vert_of_hasDerivAt (fun y _ ↦ hd (one_add_exp_ne_zero_vert ha (Or.inl rfl) y))
      (hi (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y _ ↦
        one_add_exp_ne_zero_vert ha (Or.inl rfl) y)]; ring

private lemma rectBoundaryInt_exp_div_one_add_exp {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    {a : ℝ} (ha : 0 < a) :
    rectBoundaryInt (fun w ↦ (1 + Complex.exp w)⁻¹ * Complex.exp w)
      (-a) a γ (2 * Real.pi - γ) = 2 * Real.pi * Complex.I := by
  set h : ℂ → ℂ := fun w ↦ (1 + Complex.exp w)⁻¹ * Complex.exp w
  have hslit_neg : ∀ {w : ℂ}, w.re < 0 → 1 + Complex.exp w ∈ Complex.slitPlane := fun {w} hw ↦
    Or.inl <| by
      have h1 : ‖Complex.exp w‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hw
      rw [Complex.add_re, Complex.one_re]
      linarith [(abs_le.mp (Complex.abs_re_le_norm (Complex.exp w))).1]
  have hd_log : ∀ {w : ℂ}, 1 + Complex.exp w ∈ Complex.slitPlane →
      HasDerivAt (fun z ↦ Complex.log (1 + Complex.exp z)) (h w) w := fun {w} hw ↦ by
    simpa [h, Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Complex.hasDerivAt_log hw).comp w ((Complex.hasDerivAt_exp w).const_add 1)
  have hd_neg : ∀ {w : ℂ}, 1 + Complex.exp (-w) ∈ Complex.slitPlane →
      HasDerivAt (fun z ↦ z + Complex.log (1 + Complex.exp (-z))) (h w) w := fun {w} hw ↦ by
    refine ((hasDerivAt_id w).add ((Complex.hasDerivAt_log hw).comp w (by
      simpa using ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).const_add 1
      : HasDerivAt (fun z ↦ 1 + Complex.exp (-z)) (-Complex.exp (-w)) w))).congr_deriv ?_
    have hne2 : 1 + Complex.exp w ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero hw (by
      rw [Complex.exp_neg, eq_neg_of_add_eq_zero_right h0, inv_neg, inv_one, add_neg_cancel])
    dsimp only [h]; rw [Complex.exp_neg, show 1 + (Complex.exp w)⁻¹ =
      (1 + Complex.exp w) / Complex.exp w by field_simp [Complex.exp_ne_zero w]; ring]
    field_simp [hne2, Complex.exp_ne_zero w]; ring
  have hi : ∀ {u v : ℝ} {g : ℝ → ℂ}, Continuous g →
      (∀ t ∈ Set.uIcc u v, 1 + Complex.exp (g t) ≠ 0) →
      IntervalIntegrable (fun t ↦ h (g t)) volume u v := fun hg hne ↦ by
    simpa only [h, pow_one] using intervalIntegrable_inv_pow_mul_exp (k := 1) hg hne
  have hns : ∀ y ∈ ({γ, 2 * Real.pi - γ} : Set ℝ), ∀ x : ℝ,
      1 + Complex.exp (-(x + y * Complex.I)) ∈ Complex.slitPlane := fun y hy x ↦ by
    rw [show -((x : ℂ) + (y : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    refine one_add_exp_mem_slitPlane_of_sin_ne_zero ?_
    have h0 := (Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ).ne'
    rcases hy with rfl | rfl
    · rw [Real.sin_neg]; exact neg_ne_zero.mpr h0
    · rw [Real.sin_neg, Real.sin_two_pi_sub, neg_neg]; exact h0
  have hh_int : ∀ y ∈ ({γ, 2 * Real.pi - γ} : Set ℝ), ∀ u v : ℝ,
      IntervalIntegrable (fun x : ℝ ↦ h (x + y * Complex.I)) volume u v := fun y hy _ _ ↦
    hi (Complex.continuous_ofReal.add continuous_const) fun x _ ↦
      Complex.slitPlane_ne_zero (one_add_exp_mem_slitPlane_edge hγ0 hγπ hy x)
  have hhor := fun y (hy : y ∈ ({γ, 2 * Real.pi - γ} : Set ℝ)) ↦ by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (hh_int y hy (-a) 0)
      (hh_int y hy 0 a)).symm
    rw [integral_horiz_of_hasDerivAt
        (fun x _ ↦ hd_log (one_add_exp_mem_slitPlane_edge hγ0 hγπ hy x)) (hh_int y hy (-a) 0),
      integral_horiz_of_hasDerivAt (fun x _ ↦ hd_neg (hns y hy x)) (hh_int y hy 0 a)] at h1
    simpa only [Complex.ofReal_zero, zero_add] using h1
  change rectBoundaryInt h (-a) a γ (2 * Real.pi - γ) = 2 * Real.pi * Complex.I
  dsimp only [rectBoundaryInt]
  rw [hhor γ (Or.inl rfl), hhor _ (Or.inr rfl),
    I_mul_integral_vert_of_hasDerivAt (fun y _ ↦ hd_neg (hslit_neg (by simp; linarith)))
      (hi (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y _ ↦
        one_add_exp_ne_zero_vert ha (Or.inr rfl) y),
    I_mul_integral_vert_of_hasDerivAt (fun y _ ↦ hd_log (hslit_neg (by simp; linarith)))
      (hi (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y _ ↦
        one_add_exp_ne_zero_vert ha (Or.inl rfl) y),
    show Complex.exp (((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((γ : ℂ) * Complex.I)) by
      simpa [Complex.ofReal_zero, neg_mul] using exp_add_two_pi_sub_mul_I 0 γ,
    show Complex.exp (-(((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((γ : ℂ) * Complex.I) by
      rw [show -(((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I) =
          (γ : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]]
  have hlog_diff : Complex.log (1 + Complex.exp ((γ : ℂ) * Complex.I)) -
      Complex.log (1 + Complex.exp (-((γ : ℂ) * Complex.I))) = (γ : ℂ) * Complex.I := by
    have harg : (1 + Complex.exp ((γ : ℂ) * Complex.I)).arg = γ / 2 := by
      have hfac : 1 + Complex.exp ((γ : ℂ) * Complex.I) =
          ((2 * Real.cos (γ / 2) : ℝ) : ℂ) * Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [show (1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I) =
            (Complex.exp (-(((γ / 2 : ℝ) : ℂ) * Complex.I)) +
              Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I) by
            rw [add_mul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
            congr 2; push_cast; ring]
        congr 1; rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
          Complex.sin_neg, ← Complex.ofReal_cos]; push_cast; ring
      rw [hfac, Complex.arg_ofReal_mul (mul_pos two_pos
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)), Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [show 1 + Complex.exp (-((γ : ℂ) * Complex.I)) =
        starRingEnd ℂ (1 + Complex.exp ((γ : ℂ) * Complex.I)) by
        rw [map_add, map_one, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg],
      Complex.log_conj _ (by rw [harg]; linarith), Complex.sub_conj, Complex.log_im, harg]
    push_cast; ring
  push_cast; linear_combination 2 * hlog_diff

private lemma sector_ball_subset_openSector {θ' θ : ℝ} (hθ'0 : 0 < θ') (hθ'θ : θ' < θ)
    (hθ : θ ≤ Real.pi) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ u ∈ Complex.openSector θ', Metric.closedBall u (ρ * ‖u‖) ⊆ Complex.openSector θ := by
  set η : ℝ := min (θ - θ') (Real.pi / 2); set ρ : ℝ := Real.sin (η / 2) / 2
  have hη0 : 0 < η := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hη1 : η ≤ θ - θ' := min_le_left _ _; have hη2 : η ≤ Real.pi / 2 := min_le_right _ _
  have hsin_pos : 0 < Real.sin (η / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  refine ⟨ρ, by positivity, by dsimp only [ρ]; linarith [Real.sin_le_one (η / 2)],
    fun u hu v hv ↦ ?_⟩
  have hu0 : u ≠ 0 := (Complex.mem_openSector_iff.mp hu).1
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set ζ : ℂ := (v - u) / u
  have hζ_le : ‖ζ‖ ≤ ρ := by
    rw [norm_div, div_le_iff₀ hu_pos]; simpa [Metric.mem_closedBall, dist_eq_norm] using hv
  have hre : 1 / 2 ≤ (1 + ζ).re := by
    rw [Complex.add_re, Complex.one_re]; dsimp only [ρ] at hζ_le
    linarith [(abs_le.mp (Complex.abs_re_le_norm ζ)).1, Real.sin_le_one (η / 2)]
  have h1ζ_ne : 1 + ζ ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this hre; linarith
  have harg_lt : |(1 + ζ).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hsin_le : Real.sin |(1 + ζ).arg| ≤ Real.sin (η / 2) := by
    have hsin_abs : Real.sin |(1 + ζ).arg| = |Real.sin (1 + ζ).arg| := by
      rcases le_or_gt 0 (1 + ζ).arg with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [(abs_lt.mp harg_lt).2, Real.pi_pos]))]
      · have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(1 + ζ).arg)
          (by linarith [(abs_lt.mp harg_lt).1, Real.pi_pos])
        rw [Real.sin_neg] at hsn; rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
    have him : |(1 + ζ).im| = ‖1 + ζ‖ * |Real.sin (1 + ζ).arg| := by
      simpa only [abs_mul, abs_norm] using (congrArg abs (Complex.norm_mul_sin_arg (1 + ζ))).symm
    have him_le : |(1 + ζ).im| ≤ Real.sin (η / 2) / 2 := by
      simpa only [Complex.add_im, Complex.one_im, zero_add] using
        (Complex.abs_im_le_norm ζ).trans hζ_le
    rw [hsin_abs]
    linarith [mul_le_mul_of_nonneg_right (hre.trans (Complex.re_le_norm _))
      (abs_nonneg (Real.sin (1 + ζ).arg))]
  have harg_le : |(1 + ζ).arg| ≤ η / 2 := by
    by_contra hgt; push Not at hgt
    linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) harg_lt.le hgt]
  have h1ζ_mem : 1 + ζ ∈ Complex.openSector η :=
    Complex.mem_openSector_iff.mpr ⟨h1ζ_ne, by linarith⟩
  rw [show v = u * (1 + ζ) by dsimp only [ζ]; field_simp [hu0]; ring]
  exact Complex.openSector_mono (by linarith)
    (Complex.mul_mem_openSector_add hu h1ζ_mem (by linarith))

private lemma norm_mul_deriv_le_of_isSectorDecay {θ' θ : ℝ} (hθ'0 : 0 < θ') (hθ'θ : θ' < θ)
    (hθ : θ ≤ Real.pi) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ u ∈ Complex.openSector θ', ‖u * deriv f u‖ ≤ C * min (‖u‖ ^ s) (‖u‖ ^ (-s)) := by
  obtain ⟨s, hs, c, hc, hfb⟩ := Complex.isSectorDecay_iff_min_rpow.mp hf_dec
  obtain ⟨ρ, hρ0, hρ_half, hball⟩ := sector_ball_subset_openSector hθ'0 hθ'θ hθ
  refine ⟨s, hs, c * 2 ^ s / ρ, by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (Complex.mem_openSector_iff.mp hu).1
  have hsp : ∀ v ∈ Metric.sphere u (ρ * ‖u‖),
      ‖f v‖ ≤ c * 2 ^ s * min (‖u‖ ^ s) (‖u‖ ^ (-s)) := fun v hv ↦ by
    have hv_dist : ‖v - u‖ = ρ * ‖u‖ := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
    have hv_lo : ‖u‖ / 2 ≤ ‖v‖ := by
      have htri := norm_sub_norm_le u v; rw [norm_sub_rev, hv_dist] at htri; nlinarith
    have hv_hi : ‖v‖ ≤ 2 * ‖u‖ := by
      have htri := norm_sub_norm_le v u; rw [hv_dist] at htri; nlinarith
    have hmin : min (‖v‖ ^ s) (‖v‖ ^ (-s)) ≤ 2 ^ s * min (‖u‖ ^ s) (‖u‖ ^ (-s)) := by
      rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg (by norm_num) s)]
      exact le_min ((min_le_left _ _).trans ((Real.rpow_le_rpow (norm_nonneg v) hv_hi
          hs.le).trans_eq (Real.mul_rpow (by norm_num) hu_pos.le)))
        ((min_le_right _ _).trans ((Real.rpow_le_rpow_of_nonpos (half_pos hu_pos) hv_lo
          (neg_nonpos.mpr hs.le)).trans_eq (by
            rw [Real.div_rpow hu_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              div_inv_eq_mul, mul_comm])))
    exact (hfb v (hball u hu (Metric.sphere_subset_closedBall hv))).trans
      ((mul_le_mul_of_nonneg_left hmin hc.le).trans_eq (by ring))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (mul_pos hρ0 hu_pos) (hf_diff.mono (Metric.closure_ball_subset_closedBall.trans
      (hball u hu))).diffContOnCl hsp) hu_pos.le).trans_eq (by field_simp [hρ0.ne', hu_pos.ne'])

end PrivateHelpers

/-! ### Regularizer evaluation, kernel/range, and holomorphy of dilations -/

namespace LinearPMap

section RegularizerAndDilations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma isSectorDecay_congr {θ : ℝ} {f g : ℂ → ℂ} (hf : Complex.IsSectorDecay θ f)
    (heq : ∀ z ∈ Complex.openSector θ, f z = g z) : Complex.IsSectorDecay θ g := by
  obtain ⟨s, hs, c, hc, hb⟩ := Complex.isSectorDecay_iff.mp hf
  exact Complex.isSectorDecay_iff.mpr ⟨s, hs, c, hc, fun z hz ↦ heq z hz ▸ hb z hz⟩

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- Every resolvent $R(\zeta, A)$ ($\zeta \in \rho(A)$) commutes with $f(A)$ for
$f \in H^\infty_0(\Sigma_\theta)$. -/
theorem sectorCalc_comm_resolvent [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi) {ζ : ℂ} (hζ : ζ ∈ A.continuousResolventSet)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) :
    (A.resolvent ζ).comp (A.sectorCalc ω θ f) = (A.sectorCalc ω θ f).comp (A.resolvent ζ) := by
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have ⟨hi1, hi2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ hf_dec hf_diff.continuousOn
  have hint : IntegrableOn (fun t : ℝ ↦ rayOp A (-γ) f t - rayOp A γ f t) (Set.Ioi 0) :=
    hi1.sub hi2
  rw [sectorCalc_def, dunfordSectorIntegral_eq_rayOp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp]; congr 1
  change (ContinuousLinearMap.compL ℂ X X X (A.resolvent ζ))
      (∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) f t - rayOp A γ f t) =
    ((ContinuousLinearMap.compL ℂ X X X).flip (A.resolvent ζ))
      (∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) f t - rayOp A γ f t)
  rw [← (ContinuousLinearMap.compL ℂ X X X (A.resolvent ζ)).integral_comp_comm hint,
    ← ((ContinuousLinearMap.compL ℂ X X X).flip (A.resolvent ζ)).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hres : ∀ α : ℝ, |α| = γ → Complex.sectorRay α t ∈ A.continuousResolventSet := fun α hα ↦
    hA.mem_resolventSet (Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith))
  change (A.resolvent ζ).comp (rayOp A (-γ) f t - rayOp A γ f t) =
    (rayOp A (-γ) f t - rayOp A γ f t).comp (A.resolvent ζ)
  dsimp only [rayOp]
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
    resolvent_comm hζ (hres (-γ) (by rw [abs_neg, abs_of_pos hγ0])),
    resolvent_comm hζ (hres γ (abs_of_pos hγ0))]

private lemma rectBoundaryInt_sectorRegularizer_eq [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {γ : ℝ} (hωγ : ω < γ) (hγπ : γ < Real.pi) {a : ℝ} (ha : 0 < a) :
    rectBoundaryInt (fun w ↦ (Complex.exp w / (1 + Complex.exp w) ^ 2 * Complex.exp w) •
        A.resolvent (Complex.exp w)) (-a) a γ (2 * Real.pi - γ) =
      (2 * Real.pi * Complex.I : ℂ) •
        (A.resolvent (-1) + (A.resolvent (-1)).comp (A.resolvent (-1))) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  set R : X →L[ℂ] X := A.resolvent (-1)
  set F : ℂ → X →L[ℂ] X := fun w ↦
    (Complex.exp w / (1 + Complex.exp w) ^ 2 * Complex.exp w) • A.resolvent (Complex.exp w)
  set T₁ : ℂ → X →L[ℂ] X := fun w ↦ (-((1 + Complex.exp w) ^ 2)⁻¹ * Complex.exp w) • R
  set T₂ : ℂ → X →L[ℂ] X := fun w ↦ ((1 + Complex.exp w)⁻¹ * Complex.exp w) • (R + R.comp R)
  set T₃ : ℂ → X →L[ℂ] X := fun w ↦ Complex.exp w •
    ((Complex.exp w • A.resolvent (Complex.exp w) - ContinuousLinearMap.id ℂ X).comp (R.comp R))
  have hF_decomp : ∀ w : ℂ, w.im ∈ Set.Icc γ (2 * Real.pi - γ) → 1 + Complex.exp w ≠ 0 →
      F w = T₁ w + T₂ w + T₃ w := fun w hw h1ne ↦ by
    have hres1 : A.resolvent (Complex.exp w) =
        R - (1 + Complex.exp w) • (A.resolvent (Complex.exp w)).comp R := by
      have h := resolvent_sub_resolvent
        (hA.mem_resolventSet (exp_notMem_closedSector_of_im_mem_Icc hγ0 hωγ hw))
        (neg_one_mem_resolventSet hA)
      rw [show (-1 : ℂ) - Complex.exp w = -(1 + Complex.exp w) by ring, _root_.neg_smul] at h
      exact (sub_eq_iff_eq_add.mp h).trans (by abel)
    have hres2 : A.resolvent (Complex.exp w) = R - (1 + Complex.exp w) • (R.comp R) +
        ((1 + Complex.exp w) ^ 2) • ((A.resolvent (Complex.exp w)).comp (R.comp R)) := by
      conv_lhs => rw [hres1]; rw [hres1]
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, smul_sub, smul_smul,
        sq, ContinuousLinearMap.comp_assoc]; abel
    have halg : (Complex.exp w / (1 + Complex.exp w) ^ 2) • A.resolvent (Complex.exp w) =
        -((1 + Complex.exp w) ^ 2)⁻¹ • R + (1 + Complex.exp w)⁻¹ • (R + R.comp R) +
          (Complex.exp w • A.resolvent (Complex.exp w) - ContinuousLinearMap.id ℂ X).comp
            (R.comp R) := by
      conv_lhs => rw [hres2]
      rw [smul_add, smul_sub, smul_smul, smul_smul, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, smul_add,
        show Complex.exp w / (1 + Complex.exp w) ^ 2 * (1 + Complex.exp w) ^ 2 =
          Complex.exp w by field_simp [h1ne],
        show Complex.exp w / (1 + Complex.exp w) ^ 2 * (1 + Complex.exp w) =
          1 - (1 + Complex.exp w)⁻¹ by field_simp [h1ne]; ring,
        show Complex.exp w / (1 + Complex.exp w) ^ 2 =
          (1 + Complex.exp w)⁻¹ - ((1 + Complex.exp w) ^ 2)⁻¹ by field_simp [h1ne]; ring,
        sub_smul, sub_smul, one_smul, _root_.neg_smul]; abel
    dsimp only [F, T₁, T₂, T₃]; rw [mul_comm, ← smul_smul, halg, smul_add, smul_add, smul_smul,
      smul_smul]; congr 1; congr 1 <;> (congr 1; ring)
  have hrect_T3 : rectBoundaryInt T₃ (-a) a γ (2 * Real.pi - γ) = 0 :=
    rectBoundaryInt_eq_zero <| Complex.differentiable_exp.differentiableOn.smul <|
      ((ContinuousLinearMap.compL ℂ X X X).flip (R.comp R)).differentiable.differentiableOn.comp
        ((Complex.differentiable_exp.differentiableOn.smul
          (hA.differentiableOn_resolvent.comp Complex.differentiable_exp.differentiableOn
            fun w hw ↦ exp_notMem_closedSector_of_im_mem_Icc hγ0 hωγ
              (by simpa [Set.uIcc_of_le (by linarith : γ ≤ 2 * Real.pi - γ)] using hw.2))).sub
          (differentiableOn_const _)) (Set.mapsTo_univ _ _)
  have hseg : ∀ {u v : ℝ} {g : ℝ → ℂ}, Continuous g →
      (∀ t ∈ Set.uIcc u v, 1 + Complex.exp (g t) ≠ 0) →
      (∀ t ∈ Set.uIcc u v, (g t).im ∈ Set.Icc γ (2 * Real.pi - γ)) →
      IntervalIntegrable (fun t ↦ T₁ (g t)) volume u v ∧
      IntervalIntegrable (fun t ↦ T₂ (g t)) volume u v ∧
      IntervalIntegrable (fun t ↦ T₃ (g t)) volume u v := fun hg hne him ↦
    ⟨((((((continuous_const.add (Complex.continuous_exp.comp hg)).pow 2).continuousOn.inv₀
        fun t ht ↦ pow_ne_zero 2 (hne t ht)).neg.mul
        (Complex.continuous_exp.comp hg).continuousOn).smul continuousOn_const)).intervalIntegrable,
      ((((continuous_const.add (Complex.continuous_exp.comp hg)).continuousOn.inv₀ hne).mul
        (Complex.continuous_exp.comp hg).continuousOn).smul continuousOn_const).intervalIntegrable,
      ((Complex.continuous_exp.comp hg).continuousOn.smul
        (((ContinuousLinearMap.compL ℂ X X X).flip (R.comp R)).continuous.comp_continuousOn
          (((Complex.continuous_exp.comp hg).continuousOn.smul
            (hA.continuousOn_resolvent.comp (Complex.continuous_exp.comp hg).continuousOn
              fun t ht ↦ exp_notMem_closedSector_of_im_mem_Icc hγ0 hωγ (him t ht))).sub
            continuousOn_const))).intervalIntegrable⟩
  have he : ∀ y ∈ ({γ, 2 * Real.pi - γ} : Set _), ∀ x : ℝ,
      1 + Complex.exp (x + y * Complex.I) ≠ 0 :=
    fun _ hy x ↦ Complex.slitPlane_ne_zero (one_add_exp_mem_slitPlane_edge hγ0 hγπ hy x)
  have hh_int := fun y (hy : y ∈ ({γ, 2 * Real.pi - γ} : Set _)) ↦
    hseg (u := -a) (v := a) (Complex.continuous_ofReal.add continuous_const) (fun x _ ↦ he y hy x)
      (fun x _ ↦ by rcases hy with rfl | rfl <;> simp <;> linarith)
  have hv_int := fun x (hx : x ∈ ({-a, a} : Set _)) ↦
    hseg (u := γ) (v := 2 * Real.pi - γ)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y _ ↦ one_add_exp_ne_zero_vert ha hx y)
      (fun y hy ↦ by simpa [Set.uIcc_of_le (by linarith : γ ≤ 2 * Real.pi - γ)] using hy)
  have hF_congr : rectBoundaryInt F (-a) a γ (2 * Real.pi - γ) =
      rectBoundaryInt (fun w ↦ (T₁ w + T₂ w) + T₃ w) (-a) a γ (2 * Real.pi - γ) := by
    have him_v : ∀ y ∈ Set.uIcc γ (2 * Real.pi - γ), y ∈ Set.Icc γ (2 * Real.pi - γ) :=
      fun _ hy ↦ by rwa [Set.uIcc_of_le (by linarith)] at hy
    dsimp only [rectBoundaryInt]
    rw [intervalIntegral.integral_congr fun x _ ↦
        hF_decomp _ (by simp; linarith) (he _ (Or.inl rfl) x),
      intervalIntegral.integral_congr fun x _ ↦
        hF_decomp _ (by simp; linarith) (he _ (Or.inr rfl) x),
      intervalIntegral.integral_congr fun y hy ↦
        hF_decomp _ (by simpa using him_v y hy) (one_add_exp_ne_zero_vert ha (Or.inr rfl) y),
      intervalIntegral.integral_congr fun y hy ↦
        hF_decomp _ (by simpa using him_v y hy) (one_add_exp_ne_zero_vert ha (Or.inl rfl) y)]
  change rectBoundaryInt F (-a) a γ (2 * Real.pi - γ) = _
  rw [hF_congr,
    rectBoundaryInt_add (fun y hy ↦ (hh_int y hy).1.add (hh_int y hy).2.1)
      (fun y hy ↦ (hh_int y hy).2.2) (fun x hx ↦ (hv_int x hx).1.add (hv_int x hx).2.1)
      (fun x hx ↦ (hv_int x hx).2.2),
    rectBoundaryInt_add (fun y hy ↦ (hh_int y hy).1) (fun y hy ↦ (hh_int y hy).2.1)
      (fun x hx ↦ (hv_int x hx).1) (fun x hx ↦ (hv_int x hx).2.1),
    rectBoundaryInt_smul_const, rectBoundaryInt_inv_one_add_sq_exp hγ0 hγπ ha, zero_smul,
    hrect_T3, zero_add, add_zero, rectBoundaryInt_smul_const,
    rectBoundaryInt_exp_div_one_add_exp hγ0 hγπ ha]

/-- **Regularizer evaluation**: for $\varphi(z) = z (1 + z)^{-2} \in H^\infty_0(\Sigma_\theta)$
($\omega < \theta < \pi$), $\varphi(A) = A (1 + A)^{-2} = -R(-1, A) - R(-1, A)^2$. -/
theorem sectorCalc_sectorRegularizer [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) =
      -(A.resolvent (-1)) - (A.resolvent (-1)).comp (A.resolvent (-1)) := by
  set γ : ℝ := (ω + θ) / 2; set φ : ℂ → ℂ := fun z ↦ z / (1 + z) ^ 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hφ_eq : ∀ z ∈ Complex.openSector θ,
      Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val z = φ z := fun z hz ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_sectorRegularizer_apply]
  rw [sectorCalc_def, dunfordSectorIntegral_congr (g := φ) (by rwa [abs_of_pos hγ0]) hφ_eq]
  set F : ℂ → X →L[ℂ] X := fun w ↦ (φ (Complex.exp w) * Complex.exp w) • A.resolvent (Complex.exp w)
  have ⟨hint_neg, hint_pos⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ.le
    (isSectorDecay_congr (Complex.mem_hInftyZeroIdeal_iff.mp
      (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ)) hφ_eq)
    ((Complex.sectorRegularizer θ hθ).property.continuousOn.congr fun z hz ↦ (hφ_eq z hz).symm)
  have htop_lim : Tendsto (fun n : ℕ ↦ ∫ x : ℝ in -(n : ℝ)..(n : ℝ),
      F (x + ((2 * Real.pi - γ : ℝ) : ℂ) * Complex.I)) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) φ t)) :=
    (tendsto_exp_ray_integral hint_neg).congr fun n ↦ intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [F]; rw [exp_add_two_pi_sub_mul_I]
  obtain ⟨K, _, hKbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2) (by linarith) (by linarith)
  have hlim := tendsto_rectBoundaryInt_of_edges (F := F) (c := γ) (d := 2 * Real.pi - γ)
    (tendsto_exp_ray_integral hint_pos) htop_lim fun σ hσ ↦ by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
          tendsto_natCast_atTop_atTop).const_mul ((2 * Real.pi - 2 * γ) * (4 * K)))
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have he2 : (2 : ℝ) ≤ Real.exp (n : ℝ) :=
        ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)).trans
          (Real.exp_le_exp.mpr (Nat.one_le_cast.mpr hn))
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * K * Real.exp (-(n : ℝ)))
        fun y hy ↦ ?_).trans_eq (by rw [show 2 * Real.pi - γ - γ = 2 * Real.pi - 2 * γ by ring,
          abs_of_pos (by linarith)]; ring)
      rw [Set.uIoc_of_le (by linarith)] at hy
      set w : ℂ := ((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hres := hKbound _ (exp_notMem_closedSector_of_im_mem_Icc hγ0 (by linarith) (w := w)
        ⟨by simp [w, hy.1.le], by simp [w, hy.2]⟩)
      have hzn : ‖Complex.exp w‖ = Real.exp (σ * (n : ℝ)) := by rw [Complex.norm_exp]; simp [w]
      have hφ_le : ‖φ (Complex.exp w)‖ ≤ 4 * Real.exp (-(n : ℝ)) := by
        dsimp only [φ]; rw [norm_div, norm_pow, hzn]
        rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
        · rw [one_mul]
          have h1z : Real.exp (n : ℝ) / 2 ≤ ‖1 + Complex.exp w‖ := by
            have htri := norm_sub_norm_le (Complex.exp w) (-1)
            rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, hzn, one_mul] at htri; linarith
          exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos (by positivity))
            (pow_le_pow_left₀ (by positivity) h1z 2)).trans_eq
            (by rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring)
        · rw [neg_one_mul]
          have he_inv : Real.exp (-(n : ℝ)) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) he2
          have h1z : (1 / 2 : ℝ) ≤ ‖1 + Complex.exp w‖ := by
            have htri := norm_sub_norm_le (1 : ℂ) (-Complex.exp w)
            rw [sub_neg_eq_add, norm_one, norm_neg, hzn, neg_one_mul] at htri; linarith
          exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
            (pow_le_pow_left₀ (by norm_num) h1z 2)).trans_eq (by ring)
      dsimp only [F]; rw [← smul_smul, norm_smul]
      exact (mul_le_mul hφ_le hres (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hdiff_eq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (eventually_ge_atTop (1 : ℕ) |>.mono fun n hn ↦
      (hA.rectBoundaryInt_sectorRegularizer_eq hωγ (hγθ.trans hθ)
        (Nat.cast_pos.mpr (by omega))).symm))
  rw [dunfordSectorIntegral_eq_rayOp, integral_sub hint_neg hint_pos,
    show (∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) φ t) - _ =
      -((∫ t in Set.Ioi (0 : ℝ), rayOp A γ φ t) -
        (∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) φ t)) by abel,
    hdiff_eq, _root_.smul_neg, smul_smul, inv_mul_cancel₀ h2pi_ne, one_smul, neg_add,
    sub_eq_add_neg]

/-- Pointwise action of the regularizer $\varphi(A)$ as $A (1 + A)^{-2} x = A (R(-1, A)^2 x)$. -/
theorem sectorCalc_sectorRegularizer_apply [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (x : X) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) x =
      A ⟨A.resolvent (-1) (A.resolvent (-1) x),
        resolvent_mem_domain (by simpa using hA.neg_ofReal_mem_resolventSet zero_lt_one) _⟩ := by
  rw [hA.sectorCalc_sectorRegularizer hωθ hθ, apply_resolvent (neg_one_mem_resolventSet hA)]
  simp only [_root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply, neg_one_smul]; abel

/-- On $u \in D(A)$, the regularizer acts as $\varphi(A) u = R(-1, A)^2 (A u)$. -/
theorem sectorCalc_sectorRegularizer_apply_of_mem_domain [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (u : A.domain) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) (u : X) =
      A.resolvent (-1) (A.resolvent (-1) (A u)) := by
  have hres := neg_one_mem_resolventSet hA
  rw [hA.sectorCalc_sectorRegularizer_apply hωθ hθ (u : X),
    ← resolvent_apply_comm hres ⟨A.resolvent (-1) (u : X), resolvent_mem_domain hres (u : X)⟩,
    ← resolvent_apply_comm hres u]

/-- A sectorial operator with dense range on any complex normed space is injective. -/
theorem ker_eq_bot_of_dense_range (hA : A.IsSectorialOfAngle ω)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) : A.ker = ⊥ := by
  have hdisj := hA.disjoint_ker_closure_range
  rwa [Submodule.dense_iff_topologicalClosure_eq_top.mp hrange, disjoint_top] at hdisj

/-- If $A$ is injective ($\ker A = 0$), then the regularizer $\varphi(A)$ is injective. -/
theorem ker_sectorCalc_sectorRegularizer_eq_bot [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) (hker : A.ker = ⊥) :
    LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) : X →ₗ[ℂ] X) = ⊥ := by
  have hres := neg_one_mem_resolventSet hA
  have hR_inj : ∀ y : X, A.resolvent (-1) y = 0 → y = 0 := fun y hy ↦ by
    have h := smul_sub_apply_resolvent hres y
    have hsub : (⟨A.resolvent (-1) y, resolvent_mem_domain hres y⟩ : A.domain) = 0 := Subtype.ext hy
    rw [hsub, A.map_zero, sub_zero, hy, smul_zero] at h; exact h.symm
  rw [eq_bot_iff]; intro x hx
  change A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) x = 0 at hx
  rw [hA.sectorCalc_sectorRegularizer_apply hωθ hθ x] at hx
  have hmem : A.resolvent (-1) (A.resolvent (-1) x) ∈ A.ker :=
    mem_ker_iff.mpr ⟨⟨A.resolvent (-1) (A.resolvent (-1) x), resolvent_mem_domain hres _⟩, rfl, hx⟩
  rw [hker, Submodule.mem_bot] at hmem; rw [Submodule.mem_bot]; exact hR_inj x (hR_inj _ hmem)

/-- If $A$ has dense range, then the regularizer $\varphi(A)$ is injective. -/
theorem ker_sectorCalc_sectorRegularizer_eq_bot_of_dense_range [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    LinearMap.ker (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) : X →ₗ[ℂ] X) = ⊥ :=
  hA.ker_sectorCalc_sectorRegularizer_eq_bot hωθ hθ (hA.ker_eq_bot_of_dense_range hrange)

/-- The range of the regularizer $\varphi(A) = A(1+A)^{-2}$ equals $D(A) \cap \mathrm{ran}\, A$. -/
theorem range_sectorCalc_sectorRegularizer_eq_domain_inf_range [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi) :
    LinearMap.range (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) : X →ₗ[ℂ] X) =
      A.domain ⊓ LinearMap.range A.toFun := by
  have hres := neg_one_mem_resolventSet hA
  refine le_antisymm ?_ ?_
  · rintro y ⟨x, rfl⟩; refine ⟨?_, ?_⟩
    · change A.sectorCalc ω θ _ x ∈ A.domain; rw [hA.sectorCalc_sectorRegularizer hωθ hθ]
      exact A.domain.sub_mem (A.domain.neg_mem (resolvent_mem_domain hres x))
        (resolvent_mem_domain hres _)
    · change A.sectorCalc ω θ _ x ∈ LinearMap.range A.toFun
      rw [hA.sectorCalc_sectorRegularizer_apply hωθ hθ x]; exact LinearMap.mem_range.mpr ⟨_, rfl⟩
  · rintro y ⟨hy_dom, hy_ran⟩; obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy_ran
    let v : A.domain :=
      ⟨(-1 : ℂ) • (u : X) - A u, A.domain.sub_mem (A.domain.smul_mem _ u.property) hy_dom⟩
    refine LinearMap.mem_range.mpr ⟨(-1 : ℂ) • (v : X) - A v, ?_⟩
    change A.sectorCalc ω θ _ _ = A u; rw [hA.sectorCalc_sectorRegularizer_apply hωθ hθ]
    congr 1; apply Subtype.ext; rw [resolvent_smul_sub_apply hres v]
    exact resolvent_smul_sub_apply hres u

/-- If a sectorial operator $A$ has dense range, then $\varphi(A)$ has dense range. -/
theorem dense_range_sectorCalc_sectorRegularizer [CompleteSpace X]
    (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ < Real.pi)
    (hrange : Dense (LinearMap.range A.toFun : Set X)) :
    Dense (LinearMap.range (A.sectorCalc ω θ
      (Complex.bcfZeroExtend (Complex.sectorRegularizer θ hθ).val) : X →ₗ[ℂ] X) : Set X) := by
  rw [hA.range_sectorCalc_sectorRegularizer_eq_domain_inf_range hωθ hθ]
  exact hA.dense_domain_inf_range hrange

/-- Evaluating `sectorCalc` on `Complex.hInftyDilate` coincides with $w \mapsto F(zw)$. -/
lemma sectorCalc_hInftyDilate_eq (hA : A.IsSectorialOfAngle ω) {θ α : ℝ}
    (hα : α < θ - ω) (hθ : θ ≤ Real.pi) {z : ℂ} (hz : z ∈ Complex.openSector α)
    (F : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.sectorCalc ω (θ - α) (Complex.bcfZeroExtend (Complex.hInftyDilate hθ hz F).val) =
      A.sectorCalc ω (θ - α) (fun w ↦ Complex.bcfZeroExtend F.val (z * w)) :=
  sectorCalc_congr hA.nonneg (by linarith) fun w hw ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyDilate_apply,
      Complex.bcfZeroExtend_of_mem _
        (by simpa only [add_sub_cancel] using Complex.mul_mem_openSector_add hz hw (by linarith))]

/-- Evaluating `sectorCalc` on `Complex.hInftyRealDilate` coincides with $w \mapsto F(tw)$. -/
lemma sectorCalc_hInftyRealDilate_eq (hA : A.IsSectorialOfAngle ω) {θ t : ℝ}
    (hωθ : ω < θ) (ht : 0 < t) (F : Complex.HInftyBanachAlg (Complex.openSector θ)) :
    A.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyRealDilate ht F).val) =
      A.sectorCalc ω θ (fun w ↦ Complex.bcfZeroExtend F.val ((t : ℂ) * w)) :=
  sectorCalc_congr hA.nonneg hωθ fun w hw ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyRealDilate_apply,
      Complex.bcfZeroExtend_of_mem _ ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hw)]

/-- **Holomorphicity of complex dilations**: for $F \in H^\infty_0(\Sigma_\theta)$ and
$0 < \alpha < \theta - \omega$ ($\theta \le \pi$), $z \mapsto F(z A)$ is holomorphic on
$\Sigma_\alpha$. -/
theorem differentiableOn_sectorCalc_dilate (hA : A.IsSectorialOfAngle ω)
    {θ α : ℝ} (hα0 : 0 < α) (hα : α < θ - ω) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hF : F ∈ Complex.HInftyZeroIdeal θ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ A.sectorCalc ω (θ - α) (fun w ↦ Complex.bcfZeroExtend F.val (z * w)))
      (Complex.openSector α) := by
  intro z₀ hz₀
  obtain ⟨hz₀_ne, hz₀_arg⟩ := Complex.mem_openSector_iff.mp hz₀
  set γ : ℝ := (ω + (θ - α)) / 2; set f : ℂ → ℂ := Complex.bcfZeroExtend F.val
  set α' : ℝ := (|z₀.arg| + α) / 2; set θ' : ℝ := (α' + γ + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ - α := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hα'_lt : α' < α := by dsimp only [α']; linarith
  have hθ'_lt : θ' < θ := by dsimp only [θ', α']; linarith
  have hθ'_gt : α' + γ < θ' := by dsimp only [θ', α']; linarith
  obtain ⟨s, hs, C, hC, hderiv_bd⟩ := norm_mul_deriv_le_of_isSectorDecay
    (by dsimp only [θ', α']; linarith [abs_nonneg z₀.arg]) hθ'_lt hθ F.property
    (Complex.mem_hInftyZeroIdeal_iff.mp hF)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (Complex.isOpen_openSector α') z₀
    (Complex.mem_openSector_iff.mpr ⟨hz₀_ne, by dsimp only [α']; linarith⟩)
  set r : ℝ := min r₁ (‖z₀‖ / 2)
  have hr_pos : 0 < r := lt_min hr₁ (half_pos (norm_pos_iff.mpr hz₀_ne))
  have hball_sub : Metric.ball z₀ r ⊆ Complex.openSector α' :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hball_norm : ∀ z ∈ Metric.ball z₀ r, ‖z₀‖ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * ‖z₀‖ := fun z hz ↦ by
    have hd : ‖z - z₀‖ < ‖z₀‖ / 2 := by
      simpa [dist_eq_norm] using lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
    have h1 := norm_sub_norm_le z₀ z; rw [norm_sub_rev] at h1
    exact ⟨by linarith, by linarith [norm_sub_norm_le z z₀]⟩
  obtain ⟨K, _, hKbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2) (by linarith) (by linarith)
  have hdil_dec : ∀ {z : ℂ}, z ∈ Complex.openSector α →
      Complex.IsSectorDecay (θ - α) (fun w ↦ f (z * w)) ∧
      ContinuousOn (fun w ↦ f (z * w)) (Complex.openSector (θ - α)) := fun {z} hz ↦
    have hm : ∀ w ∈ Complex.openSector (θ - α), z * w ∈ Complex.openSector θ := fun w hw ↦ by
      simpa only [add_sub_cancel] using Complex.mul_mem_openSector_add hz hw (by linarith)
    ⟨isSectorDecay_congr (Complex.mem_hInftyZeroIdeal_iff.mp
        (Complex.hInftyDilate_mem_hInftyZeroIdeal hθ hz hF)) fun w hw ↦ by
        rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyDilate_apply]
        dsimp only [f]
        exact (Complex.bcfZeroExtend_of_mem F.val (hm w hw)).symm,
      F.property.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hm⟩
  have hray_diff : ∀ β : ℝ, |β| = γ → DifferentiableAt ℂ
      (fun z : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), rayOp A β (fun w ↦ f (z * w)) t) z₀ := fun β hβ ↦ by
    set G : ℂ → ℝ → X →L[ℂ] X := fun z t ↦ rayOp A β (fun w ↦ f (z * w)) t
    set G' : ℂ → ℝ → X →L[ℂ] X := fun z t ↦
      (deriv f (z * Complex.sectorRay β t) * Complex.sectorRay β t *
        Complex.exp ((β : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay β t)
    set Mz : ℝ := max ((2 * ‖z₀‖) ^ s) ((‖z₀‖ / 2) ^ (-s))
    have hMz_pos : 0 < Mz := lt_of_lt_of_le (Real.rpow_pos_of_pos (by
      have := norm_pos_iff.mpr hz₀_ne; positivity) s) (le_max_left _ _)
    have hzw_mem : ∀ z ∈ Metric.ball z₀ r, ∀ t : ℝ, 0 < t →
        z * Complex.sectorRay β t ∈ Complex.openSector θ' := fun z hz t ht ↦ by
      simpa only [add_sub_cancel] using Complex.mul_mem_openSector_add (hball_sub hz)
        (Complex.sectorRay_mem_openSector (θ := θ' - α') ht (by linarith)) (by linarith)
    have hres_cont : ContinuousOn (fun t ↦ A.resolvent (Complex.sectorRay β t)) (Set.Ioi 0) :=
      hA.continuousOn_resolvent.comp (continuous_sectorRay β).continuousOn fun t ht ↦
        Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr_pos)
      (F := G) (F' := G')
      (bound := fun t ↦ (C * Mz * K / (‖z₀‖ / 2)) * (min (t ^ s) (t ^ (-s)) / t))
      ?_ ?_ ?_ ?_ ((integrableOn_min_rpow_div hs).const_mul _) ?_).2.differentiableAt
    · filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
      exact (((F.property.continuousOn.comp (continuous_const.mul
          (continuous_sectorRay β)).continuousOn
        fun t ht ↦ Complex.openSector_mono hθ'_lt.le (hzw_mem z hz t ht)).mul
        continuousOn_const).smul hres_cont).aestronglyMeasurable measurableSet_Ioi
    · exact hA.integrableOn_dunfordRay (γ := β) (by linarith) (by linarith) (by linarith)
        (hdil_dec hz₀).1 (hdil_dec hz₀).2
    · exact (((((F.property.deriv (Complex.isOpen_openSector θ)).continuousOn.comp
        (continuous_const.mul (continuous_sectorRay β)).continuousOn fun t ht ↦
        Complex.openSector_mono hθ'_lt.le (hzw_mem z₀ (Metric.mem_ball_self hr_pos) t ht)).mul
        (continuous_sectorRay β).continuousOn).mul continuousOn_const).smul
        hres_cont).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
      obtain ⟨hz_lo, hz_hi⟩ := hball_norm z hz
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hz₀_ne)) hz_lo
      have hn_ray : ‖Complex.sectorRay β t‖ = t := Complex.norm_sectorRay β ht.le
      have hres := hKbound _ (Complex.sectorRay_notMem_closedSector (γ := β) ht
        (by linarith) (by linarith))
      rw [norm_smul, hn_ray] at hres
      have hmin_le : min (‖z * Complex.sectorRay β t‖ ^ s) (‖z * Complex.sectorRay β t‖ ^ (-s)) ≤
          Mz * min (t ^ s) (t ^ (-s)) := by
        rw [norm_mul, hn_ray, Real.mul_rpow hz_pos.le ht.le, Real.mul_rpow hz_pos.le ht.le,
          mul_min_of_nonneg _ _ hMz_pos.le]
        exact le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow hz_pos.le hz_hi hs.le).trans (le_max_left _ _))
            (Real.rpow_nonneg ht.le _)))
          ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_nonpos (half_pos (norm_pos_iff.mpr hz₀_ne)) hz_lo
              (neg_nonpos.mpr hs.le)).trans (le_max_right _ _)) (Real.rpow_nonneg ht.le _)))
      have hder_est : ‖deriv f (z * Complex.sectorRay β t) * Complex.sectorRay β t‖ ≤
          C * Mz / (‖z₀‖ / 2) * min (t ^ s) (t ^ (-s)) := by
        have h1 : ‖z‖ * ‖deriv f (z * Complex.sectorRay β t) * Complex.sectorRay β t‖ ≤
            C * Mz * min (t ^ s) (t ^ (-s)) := by
          rw [show ‖z‖ * ‖deriv f (z * Complex.sectorRay β t) * Complex.sectorRay β t‖ =
              ‖z * Complex.sectorRay β t * deriv f (z * Complex.sectorRay β t)‖ by
            rw [norm_mul, norm_mul, norm_mul]; ring]
          exact (hderiv_bd _ (hzw_mem z hz t ht)).trans
            ((mul_le_mul_of_nonneg_left hmin_le hC.le).trans_eq (by ring))
        rw [div_mul_eq_mul_div, le_div_iff₀' (half_pos (norm_pos_iff.mpr hz₀_ne))]
        exact (mul_le_mul_of_nonneg_right hz_lo (norm_nonneg _)).trans h1
      dsimp only [G']; rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (mul_le_mul hder_est ((le_div_iff₀' ht).mpr hres) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
      exact ((((F.property.differentiableAt ((Complex.isOpen_openSector θ).mem_nhds
        (Complex.openSector_mono hθ'_lt.le (hzw_mem z hz t ht)))).hasDerivAt.comp z
        (by simpa using (hasDerivAt_id z).mul_const (Complex.sectorRay β t) :
          HasDerivAt (fun w : ℂ ↦ w * Complex.sectorRay β t) (Complex.sectorRay β t) z)).mul_const
        (Complex.exp ((β : ℂ) * Complex.I))).smul_const (A.resolvent (Complex.sectorRay β t)))
  refine ((((hray_diff (-γ) (by rw [abs_neg, abs_of_pos hγ0])).sub
    (hray_diff γ (abs_of_pos hγ0))).const_smul
      (2 * Real.pi * Complex.I : ℂ)⁻¹).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
  have ⟨hi1, hi2⟩ := integrableOn_rayOp_pm hA hωγ hγθ (by linarith)
    (hdil_dec (Complex.openSector_mono hα'_lt.le (hball_sub hz))).1
    (hdil_dec (Complex.openSector_mono hα'_lt.le (hball_sub hz))).2
  dsimp only [Pi.smul_apply, Pi.sub_apply]
  rw [sectorCalc_def, dunfordSectorIntegral_eq_rayOp, integral_sub hi1 hi2]

/-- Continuity of complex dilations $z \mapsto F(z A)$ on $\Sigma_\alpha$. -/
theorem continuousOn_sectorCalc_dilate (hA : A.IsSectorialOfAngle ω)
    {θ α : ℝ} (hα0 : 0 < α) (hα : α < θ - ω) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hF : F ∈ Complex.HInftyZeroIdeal θ) :
    ContinuousOn
      (fun z : ℂ ↦ A.sectorCalc ω (θ - α) (fun w ↦ Complex.bcfZeroExtend F.val (z * w)))
      (Complex.openSector α) :=
  (hA.differentiableOn_sectorCalc_dilate hα0 hα hθ hF).continuousOn

/-- Continuity of positive real dilations $t \mapsto F(t A)$ on $(0, \infty)$ for
$F \in H^\infty_0(\Sigma_\theta)$. -/
theorem continuousOn_sectorCalc_realDilate [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {F : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hF : F ∈ Complex.HInftyZeroIdeal θ) :
    ContinuousOn
      (fun t : ℝ ↦ A.sectorCalc ω θ (fun w ↦ Complex.bcfZeroExtend F.val ((t : ℂ) * w)))
      (Set.Ioi (0 : ℝ)) := by
  set α : ℝ := (θ - ω) / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  refine ((hA.continuousOn_sectorCalc_dilate hα0 (by dsimp only [α]; linarith) hθ hF).comp
    Complex.continuous_ofReal.continuousOn fun t ht ↦ Complex.ofReal_mem_openSector ht hα0).congr
    fun t (ht : 0 < t) ↦ (hA.sectorCalc_eq_of_angle le_rfl (by dsimp only [α]; linarith) hωθ
      (by dsimp only [α]; linarith) hθ
      (F.property.comp ((differentiableOn_const (t : ℂ)).mul differentiableOn_id) fun w hw ↦
        (Complex.ofReal_mul_mem_openSector_iff ht).mpr hw)
      (isSectorDecay_congr (Complex.mem_hInftyZeroIdeal_iff.mp
        (Complex.hInftyRealDilate_mem_hInftyZeroIdeal ht hF)) fun w hw ↦ by
        rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyRealDilate_apply]
        dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
        exact (Complex.bcfZeroExtend_of_mem F.val
          ((Complex.ofReal_mul_mem_openSector_iff ht).mpr hw)).symm)).symm

end IsSectorialOfAngle

end RegularizerAndDilations

/-! ### Bounded $H^\infty(\Sigma_\theta)$ functional calculus -/

section BoundedHInfty

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A sectorial operator $A$ of angle $\omega \in [0, \pi)$ admits a **bounded
$H^\infty(\Sigma_\theta)$ functional calculus** ($\omega < \theta < \pi$) if there exists $K > 0$
such that $\|f(A)\| \le K \|f\|_{H^\infty(\Sigma_\theta)}$ for all
$f \in H^\infty_0(\Sigma_\theta)$. -/
def HasBoundedHInftyCalculus (A : X →ₗ.[ℂ] X) (ω θ : ℝ) : Prop :=
  A.IsSectorialOfAngle ω ∧ ω < θ ∧ θ < Real.pi ∧
    ∃ K > 0, ∀ f ∈ Complex.HInftyZeroIdeal θ,
      ‖A.sectorCalc ω θ (Complex.bcfZeroExtend f.val)‖ ≤ K * ‖f‖

@[simp, grind =]
lemma hasBoundedHInftyCalculus_iff (A : X →ₗ.[ℂ] X) (ω θ : ℝ) :
    A.HasBoundedHInftyCalculus ω θ ↔
      A.IsSectorialOfAngle ω ∧ ω < θ ∧ θ < Real.pi ∧
        ∃ K > 0, ∀ f ∈ Complex.HInftyZeroIdeal θ,
          ‖A.sectorCalc ω θ (Complex.bcfZeroExtend f.val)‖ ≤ K * ‖f‖ := by rfl

namespace HasBoundedHInftyCalculus

variable {A : X →ₗ.[ℂ] X} {ω θ : ℝ}

lemma isSectorialOfAngle (h : A.HasBoundedHInftyCalculus ω θ) : A.IsSectorialOfAngle ω := h.1

lemma angle_lt (h : A.HasBoundedHInftyCalculus ω θ) : ω < θ := h.2.1

lemma lt_pi (h : A.HasBoundedHInftyCalculus ω θ) : θ < Real.pi := h.2.2.1

lemma exists_bound (h : A.HasBoundedHInftyCalculus ω θ) :
    ∃ K > 0, ∀ f ∈ Complex.HInftyZeroIdeal θ,
      ‖A.sectorCalc ω θ (Complex.bcfZeroExtend f.val)‖ ≤ K * ‖f‖ := h.2.2.2

/-- Monotonicity of bounded $H^\infty$-calculus in the calculus angle $\theta \le \theta' < \pi$. -/
theorem mono_angle [CompleteSpace X] (h : A.HasBoundedHInftyCalculus ω θ)
    {θ' : ℝ} (hθθ' : θ ≤ θ') (hθ' : θ' < Real.pi) : A.HasBoundedHInftyCalculus ω θ' := by
  obtain ⟨K, hK, hbound⟩ := h.exists_bound
  refine ⟨h.isSectorialOfAngle, lt_of_lt_of_le h.angle_lt hθθ', hθ', K, hK, fun f hf ↦ ?_⟩
  rw [← h.isSectorialOfAngle.sectorCalc_hInftyRestrict h.angle_lt hθθ' hθ'.le hf]
  exact (hbound _ (Complex.hInftyRestrict_mem_hInftyZeroIdeal hθθ' hf)).trans
    (mul_le_mul_of_nonneg_left (Complex.norm_hInftyRestrict_le hθθ' f) hK.le)

/-- Monotonicity of bounded $H^\infty$-calculus in the sectorial angle $\omega \le \omega'$. -/
theorem mono_sectorial_angle [CompleteSpace X] (h : A.HasBoundedHInftyCalculus ω θ)
    {ω' : ℝ} (hωω' : ω ≤ ω') (hω'θ : ω' < θ) : A.HasBoundedHInftyCalculus ω' θ := by
  obtain ⟨K, hK, hbound⟩ := h.exists_bound
  refine ⟨h.isSectorialOfAngle.mono hωω' (hω'θ.trans h.lt_pi), hω'θ, h.lt_pi, K, hK, fun f hf ↦ ?_⟩
  rw [← h.isSectorialOfAngle.sectorCalc_eq_of_angle hωω' h.angle_lt hω'θ le_rfl h.lt_pi.le
      f.property
    (Complex.mem_hInftyZeroIdeal_iff.mp hf)]
  exact hbound f hf

end HasBoundedHInftyCalculus

/-- **Bounded invertible sectorial operators admit a bounded $H^\infty(\Sigma_\theta)$-calculus**:
if $A$ is sectorial of angle $\omega$, $0 \in \rho(A)$, and $A$ agrees with $T \in \mathcal{B}(X)$
on $D(A)$, then $A$ has a bounded $H^\infty(\Sigma_\theta)$ calculus for $\omega < \theta < \pi$. -/
theorem IsSectorialOfAngle.hasBoundedHInftyCalculus_of_bounded_invertible [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} {ω θ : ℝ} (hA : A.IsSectorialOfAngle ω) (hωθ : ω < θ) (hθ : θ < Real.pi)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) {T : X →L[ℂ] X} (hT : ∀ u : A.domain, A u = T u) :
    A.HasBoundedHInftyCalculus ω θ := by
  have hdom : ∀ x : X, x ∈ A.domain := fun x ↦ by
    have hg : Continuous (fun y : X ↦ (y, T y)) := continuous_id.prodMk T.continuous
    have hmem : (x, T x) ∈ (A.graph : Set (X × X)) := hA.isClosed.closure_eq ▸
      (closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact (mem_graph_iff A).mpr ⟨⟨u, hu⟩, rfl, hT _⟩))
        (image_closure_subset_closure_image hg ⟨x, hA.dense_domain x, rfl⟩)
    obtain ⟨u, hu, _⟩ := (mem_graph_iff A).mp hmem; dsimp only at hu; exact hu ▸ u.property
  let M : X →L[ℂ] X := -ContinuousLinearMap.id ℂ X - T
  let S : X →L[ℂ] X := M.comp (M.comp (-(A.resolvent 0)))
  set φ := Complex.sectorRegularizer θ hθ
  have hφ := Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ
  have hR1 : ∀ y : X, A.resolvent (-1) (M y) = y := fun y ↦ by
    have h := resolvent_smul_sub_apply (neg_one_mem_resolventSet hA) ⟨y, hdom y⟩
    rw [hT, neg_one_smul] at h
    simpa only [M, _root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.id_apply] using h
  have hφS : (A.sectorCalc ω θ (Complex.bcfZeroExtend φ.val)).comp S =
      ContinuousLinearMap.id ℂ X := by
    ext x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, S]
    rw [hA.sectorCalc_sectorRegularizer_apply hωθ hθ, hT]; dsimp only
    rw [hR1, hR1, _root_.neg_apply, T.map_neg]
    have h := smul_sub_apply_resolvent h0 x; rwa [zero_smul, zero_sub, hT] at h
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have ⟨hi1, hi2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ.le (Complex.mem_hInftyZeroIdeal_iff.mp hφ)
    φ.property.continuousOn
  set Iφ : ℝ := ∫ t in Set.Ioi (0 : ℝ), (‖rayOp A (-γ) (Complex.bcfZeroExtend φ.val) t‖ +
    ‖rayOp A γ (Complex.bcfZeroExtend φ.val) t‖)
  set C : ℝ := (2 * Real.pi)⁻¹ * Iφ * ‖S‖ + 1
  have hIφ0 : 0 ≤ Iφ := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  have hC_pos : 0 < C := by
    have : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    dsimp only [C]; positivity
  refine ⟨hA, hωθ, hθ, C, hC_pos, fun f hf ↦ ?_⟩
  have hfac : A.sectorCalc ω θ (Complex.bcfZeroExtend f.val) =
      (A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).val)).comp S := by
    rw [hA.sectorCalc_mul hωθ hθ.le hf hφ, ContinuousLinearMap.comp_assoc, hφS,
      ContinuousLinearMap.comp_id]
  have hfφ_le : ‖A.sectorCalc ω θ (Complex.bcfZeroExtend (f * φ).val)‖ ≤
      (2 * Real.pi)⁻¹ * Iφ * ‖f‖ := by
    have ⟨hj1, hj2⟩ := integrableOn_rayOp_pm hA hωγ hγθ hθ.le
      (Complex.mem_hInftyZeroIdeal_iff.mp (Ideal.mul_mem_right φ _ hf))
          (f * φ).property.continuousOn
    rw [sectorCalc_def, dunfordSectorIntegral_eq_rayOp, norm_smul, norm_inv, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (hj1.sub hj2).norm ((hi1.norm.add hi2.norm).const_mul ‖f‖)
        measurableSet_Ioi fun t (ht : 0 < t) ↦ (norm_sub_le _ _).trans <| by
          have hpt : ∀ α : ℝ, |α| = γ → ‖rayOp A α (Complex.bcfZeroExtend (f * φ).val) t‖ ≤
              ‖f‖ * ‖rayOp A α (Complex.bcfZeroExtend φ.val) t‖ := fun α hα ↦ by
            have hz := Complex.sectorRay_mem_openSector (γ := α) (θ := θ) ht (by linarith)
            dsimp only [rayOp]
            rw [Complex.bcfZeroExtend_mul_of_mem f φ hz, mul_assoc, ← smul_smul, norm_smul]
            exact mul_le_mul_of_nonneg_right (Complex.norm_bcfZeroExtend_le_of_mem_openSector f hz)
              (norm_nonneg _)
          have h1 := hpt (-γ) (by rw [abs_neg, abs_of_pos hγ0])
          have h2 := hpt γ (abs_of_pos hγ0); dsimp only [Pi.add_apply]; linarith
      ).trans_eq (by rw [integral_const_mul, mul_comm]; rfl))
      (inv_nonneg.mpr (by linarith [Real.pi_pos]))
  rw [hfac]
  exact (ContinuousLinearMap.opNorm_comp_le _ S).trans <|
    (mul_le_mul_of_nonneg_right hfφ_le (norm_nonneg S)).trans <| by
      rw [show (2 * Real.pi)⁻¹ * Iφ * ‖f‖ * ‖S‖ = ((2 * Real.pi)⁻¹ * Iφ * ‖S‖) * ‖f‖ by ring]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg f)

end BoundedHInfty

/-! ### Hilbert-space duality -/

section HilbertDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsSectorialOfAngle

variable {A : H →ₗ.[ℂ] H} {ω : ℝ}

/-- **Hilbert-space duality for the Dunford–Riesz calculus**: for every
$f \in H^\infty_0(\Sigma_\theta)$ ($\omega < \theta \le \pi$),
$f^\#(A^\dagger) = f(A)^\dagger$ where $f^\#(z) = \overline{f(\bar z)}$. -/
theorem sectorCalc_adjoint (hA : A.IsSectorialOfAngle ω) {θ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} (hf : f ∈ Complex.HInftyZeroIdeal θ) :
    A.adjoint.sectorCalc ω θ (Complex.bcfZeroExtend (Complex.hInftyConjReflect θ f).val) =
      (A.sectorCalc ω θ (Complex.bcfZeroExtend f.val)).adjoint := by
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have ⟨hi1, hi2⟩ :=
    integrableOn_rayOp_pm hA hωγ hγθ hθ
        (Complex.mem_hInftyZeroIdeal_iff.mp hf) f.property.continuousOn
  have hint : IntegrableOn (fun t : ℝ ↦ rayOp A (-γ) (Complex.bcfZeroExtend f.val) t -
      rayOp A γ (Complex.bcfZeroExtend f.val) t) (Set.Ioi 0) := hi1.sub hi2
  let adjR : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
    { toFun := fun T ↦ T.adjoint
      map_add' := fun T S ↦ _root_.map_add ContinuousLinearMap.adjoint T S
      map_smul' := fun r T ↦ by
        change ((r : ℂ) • T).adjoint = (r : ℂ) • T.adjoint
        rw [LinearIsometryEquiv.map_smulₛₗ, Complex.conj_ofReal]
      cont := ContinuousLinearMap.adjoint.continuous }
  have hconj_ray : ∀ α t : ℝ, starRingEnd ℂ (Complex.sectorRay α t) = Complex.sectorRay (-α) t :=
    fun α t ↦ by
      rw [Complex.sectorRay_def, Complex.sectorRay_def, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 2; push_cast; ring
  have hconj_rayOp : ∀ α : ℝ, |α| = γ → ∀ t ∈ Set.Ioi (0 : ℝ),
      (rayOp A α (Complex.bcfZeroExtend f.val) t).adjoint =
        rayOp A.adjoint (-α) (Complex.bcfZeroExtend (Complex.hInftyConjReflect θ f).val) t :=
    fun α hα t ht ↦ by
      have hres_α := hA.mem_resolventSet
        (Complex.sectorRay_notMem_closedSector ht (by linarith) (by linarith))
      dsimp only [rayOp]
      rw [LinearIsometryEquiv.map_smulₛₗ, map_mul,
        ← adjoint_resolvent_eq hA.dense_domain hA.isClosed hres_α, hconj_ray α t,
        Complex.bcfZeroExtend_of_mem f.val (Complex.sectorRay_mem_openSector ht (by rwa [hα])),
        Complex.bcfZeroExtend_of_mem (Complex.hInftyConjReflect θ f).val
          (Complex.sectorRay_mem_openSector ht (by rwa [abs_neg, hα])),
        Complex.coe_hInftyConjReflect_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      congr 1; congr 1
      · congr 1; congr 1; exact Subtype.ext (by simpa only [neg_neg] using (hconj_ray (-α) t).symm)
      · congr 1; push_cast; ring
  rw [sectorCalc_def, sectorCalc_def, dunfordSectorIntegral_eq_rayOp,
    dunfordSectorIntegral_eq_rayOp, LinearIsometryEquiv.map_smulₛₗ,
    show starRingEnd ℂ (2 * Real.pi * Complex.I : ℂ)⁻¹ = -(2 * Real.pi * Complex.I : ℂ)⁻¹ by
      rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, inv_neg], _root_.neg_smul, ← _root_.smul_neg]
  congr 1; change _ = -(adjR (∫ t in Set.Ioi (0 : ℝ), _))
  rw [← adjR.integral_comp_comm hint, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  change _ = -((rayOp A (-γ) _ t - rayOp A γ _ t).adjoint)
  rw [_root_.map_sub ContinuousLinearMap.adjoint,
    hconj_rayOp (-γ) (by rw [abs_neg, abs_of_pos hγ0]) t ht,
    hconj_rayOp γ (abs_of_pos hγ0) t ht, neg_neg, neg_sub]

/-- **Hilbert-space duality for bounded $H^\infty$-calculus**: if $A$ has a bounded
$H^\infty(\Sigma_\theta)$ calculus on a complex Hilbert space, then so does $A^\dagger$. -/
theorem hasBoundedHInftyCalculus_adjoint (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (h : A.HasBoundedHInftyCalculus ω θ) : A.adjoint.HasBoundedHInftyCalculus ω θ := by
  obtain ⟨K, hK, hbound⟩ := h.exists_bound
  refine ⟨hA.adjoint, h.angle_lt, h.lt_pi, K, hK, fun g hg ↦ ?_⟩
  let f := Complex.hInftyConjReflect θ g
  have hf : f ∈ Complex.HInftyZeroIdeal θ := Complex.hInftyConjReflect_mem_hInftyZeroIdeal hg
  conv_lhs => rw [← Complex.hInftyConjReflect_involutive θ g]
  rw [hA.sectorCalc_adjoint h.angle_lt h.lt_pi.le hf, ContinuousLinearMap.adjoint.norm_map]
  exact (hbound f hf).trans_eq (by rw [Complex.norm_hInftyConjReflect])

/-- On a complex Hilbert space, $A$ admits a bounded $H^\infty(\Sigma_\theta)$ calculus iff
$A^\dagger$ does. -/
theorem hasBoundedHInftyCalculus_adjoint_iff (hA : A.IsSectorialOfAngle ω) {θ : ℝ} :
    A.adjoint.HasBoundedHInftyCalculus ω θ ↔ A.HasBoundedHInftyCalculus ω θ :=
  ⟨fun h ↦ by have h2 := hA.adjoint.hasBoundedHInftyCalculus_adjoint h
              rwa [adjoint_adjoint hA.isClosed hA.dense_domain] at h2,
   hA.hasBoundedHInftyCalculus_adjoint⟩

end IsSectorialOfAngle

end HilbertDuality

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Positive witness: `diagOneTwoPMap` ($\mathrm{diag}(1, 2)$ on $\mathbb{C}^2$) admits a bounded
$H^\infty(\Sigma_\theta)$ functional calculus for every $0 < \theta < \pi$. -/
theorem hasBoundedHInftyCalculus_diagOneTwoPMap {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    diagOneTwoPMap.HasBoundedHInftyCalculus 0 θ := by
  let E := EuclideanSpace ℂ (Fin 2); have hA := isSectorialOfAngle_diagOneTwoPMap
  have hdom : diagOneTwoPMap.domain = ⊤ :=
    (Submodule.isClosed_of_finiteDimensional diagOneTwoPMap.domain).submodule_topologicalClosure_eq
      |>.symm.trans (Submodule.dense_iff_topologicalClosure_eq_top.mp hA.dense_domain)
  let T : E →L[ℂ] E := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ diagOneTwoPMap ⟨x, hdom ▸ Submodule.mem_top⟩
      map_add' := fun x y ↦ diagOneTwoPMap.map_add ⟨x, _⟩ ⟨y, _⟩
      map_smul' := fun c x ↦ by
        simpa using diagOneTwoPMap.map_smul c ⟨x, hdom ▸ Submodule.mem_top⟩ }
  have hT_eq : ∀ u : diagOneTwoPMap.domain, diagOneTwoPMap u = T u := fun u ↦ by
    change diagOneTwoPMap u = diagOneTwoPMap ⟨u.val, _⟩; congr 1
  have hT_inj : Function.Injective T := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ by
    have hmem : x ∈ diagOneTwoPMap.ker := mem_ker_iff.mpr ⟨⟨x, hdom ▸ Submodule.mem_top⟩, rfl, hx⟩
    rwa [ker_diagOneTwoPMap] at hmem
  let eT : E ≃ₗ[ℂ] E := LinearEquiv.ofBijective T.toLinearMap
    ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  have h0 : (0 : ℂ) ∈ diagOneTwoPMap.continuousResolventSet := mem_continuousResolventSet_iff.mpr
    ⟨-eT.symm.toLinearMap.toContinuousLinearMap, fun _ ↦ hdom ▸ Submodule.mem_top, fun y ↦ by
      rw [hT_eq, zero_smul, zero_sub]
      change -T (-(eT.symm y)) = y; rw [T.map_neg, neg_neg]; exact eT.apply_symm_apply y, fun x ↦ by
      rw [hT_eq, zero_smul, zero_sub]
      change -(eT.symm (-T x.val)) = x.val; rw [_root_.map_neg eT.symm, neg_neg]
      exact eT.symm_apply_apply x.val⟩
  exact hA.hasBoundedHInftyCalculus_of_bounded_invertible hθ0 hθ h0 hT_eq

/-- Negative witness: on any nontrivial complex normed space `X`, `negIdPMap X` ($-I$) fails to
have a bounded $H^\infty(\Sigma_\theta)$ functional calculus for all $\omega, \theta$. -/
theorem not_hasBoundedHInftyCalculus_negIdPMap (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] (ω θ : ℝ) :
    ¬ (negIdPMap X).HasBoundedHInftyCalculus ω θ :=
  fun h ↦ not_isSectorialOfAngle_negIdPMap X ω h.isSectorialOfAngle

end Witnesses

end LinearPMap
