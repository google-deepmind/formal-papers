/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.GeometricManifolds.LorentzGeometry
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Morse Lemma and Visual Boundary Homeomorphism for Hyperbolic Space

This module proves the Morse stability lemma for bi-Lipschitz quasi-geodesics in `HypSpace m` and
constructs the functorial equivariant boundary homeomorphism `∂f : HypSphere m ≃ₜ HypSphere m`
induced by any bi-Lipschitz homeomorphism `f : HypSpace m ≃ₜ HypSpace m`.

All estimates are completely elementary (zero differential calculus):
- Exact hyperbolic projection `(axisRadius, axisParam)` onto the `e₀`-axis geodesic satisfies
  `cosh (hypDist x (axisGeod m s)) = axisRadius x * cosh (s - axisParam x)`.
- Cauchy–Schwarz on the orthogonal complement yields the exponential projection contraction
  `|axisParam x - axisParam y| ≤ 2 * sinh (hypDist x y / 2) / √(axisRadius x * axisRadius y)`.
- Discretizing any maximal excursion outside radius `R` yields the Morse bound `morseConst K`.
- Combining with an elementary angle bound on `hypDir x = ‖x‖⁻¹ • x` yields uniform Cauchy
  convergence of `hypDir (f (hypRay θ t))` on `HypSphere m`, continuity of `∂f`, Lorentz
  equivariance, functoriality `∂(f₂ ∘ f₁) = ∂f₂ ∘ ∂f₁`, and hence `∂f : HypSphere m ≃ₜ HypSphere m`.
-/

public section

open Filter Topology Set
open scoped InnerProductSpace

noncomputable section

namespace TauCeti.Mostow

open LorentzGroup

/-! ### Part 1: Elementary Hyperbolic Identities and Continuity -/

/-- Half-angle identity `cosh u - 1 = 2 * sinh (u / 2) ^ 2`. -/
theorem cosh_sub_one_eq (u : ℝ) : Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq (Real.exp (u / 2) - Real.exp (-(u / 2)))]

/-- Subtraction formula for `Real.cosh`. -/
theorem cosh_sub_eq (s t : ℝ) :
    Real.cosh (s - t) = Real.cosh s * Real.cosh t - Real.sinh s * Real.sinh t := by
  rw [sub_eq_add_neg, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]
  ring

/-- `Real.sinh` diverges to `+∞` as `t → +∞`. -/
private theorem tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop :=
  tendsto_atTop_mono' atTop
    (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact Real.self_le_sinh_iff.mpr hx)
    tendsto_id

/-- `hypDist` is jointly continuous on `HypSpace m × HypSpace m`. -/
theorem continuous_hypDist {m : ℕ} :
    Continuous (fun p : HypSpace m × HypSpace m ↦ hypDist p.1 p.2) := by
  have htime : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ hypTime x) :=
    (contDiff_hypTime (m := m)).continuous
  have harg : Continuous (fun p : HypSpace m × HypSpace m ↦
      -lorentzForm (hypLift p.1.ofWithMetric) (hypLift p.2.ofWithMetric)) := by
    have heq : (fun p : HypSpace m × HypSpace m ↦
        -lorentzForm (hypLift p.1.ofWithMetric) (hypLift p.2.ofWithMetric)) =
        fun p ↦ hypTime p.1.ofWithMetric * hypTime p.2.ofWithMetric -
          ⟪p.1.ofWithMetric, p.2.ofWithMetric⟫_ℝ := by
      funext p
      rw [lorentzForm_apply, hypLift_fst, hypLift_fst, hypLift_snd, hypLift_snd, neg_sub]
    rw [heq]
    have h1 : Continuous (fun p : HypSpace m × HypSpace m ↦ p.1.ofWithMetric) :=
      WithMetric.continuous_ofWithMetric.comp continuous_fst
    have h2 : Continuous (fun p : HypSpace m × HypSpace m ↦ p.2.ofWithMetric) :=
      WithMetric.continuous_ofWithMetric.comp continuous_snd
    exact ((htime.comp h1).mul (htime.comp h2)).sub (h1.inner h2)
  refine (Real.continuousOn_arcosh.comp_continuous harg fun p ↦
    one_le_neg_lorentzForm_hypLift p.1.ofWithMetric p.2.ofWithMetric).congr fun p ↦ ?_
  change Real.arcosh (-lorentzForm (hypLift p.1.ofWithMetric) (hypLift p.2.ofWithMetric)) =
    hypDist p.1 p.2
  rw [← cosh_hypDist, Real.arcosh_cosh (hypDist_nonneg _ _)]

/-- The boundary action of a Lorentz transformation on `HypSphere m` is continuous. -/
theorem continuous_lorentzGroup_smul_sphere {m : ℕ} (A : LorentzGroup m) :
    Continuous (fun θ : HypSphere m ↦ A • θ) := by
  have hAcont : Continuous (fun v : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ A v) := by
    simpa only [LorentzGroup.coe_toContinuousLinearEquiv] using
      A.toContinuousLinearEquiv.continuous
  have hnull : Continuous (fun θ : HypSphere m ↦
      A ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1))))) :=
    hAcont.comp (continuous_const.prodMk continuous_subtypeVal)
  have hfac : Continuous (fun θ : HypSphere m ↦ lorentzFactor A θ) := by
    refine (continuous_fst.comp hnull).congr fun θ ↦ ?_
    have h1 := congrArg Prod.fst (lorentz_apply_null A θ)
    simpa using h1
  have hcoe : Continuous (fun θ : HypSphere m ↦
      ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
    have heq : (fun θ : HypSphere m ↦
        ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) =
        fun θ ↦ (lorentzFactor A θ)⁻¹ •
          (A ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1))))).2 := by
      funext θ; exact smul_sphere_coe A θ
    rw [heq]
    exact (hfac.inv₀ fun θ ↦ (lorentzFactor_pos A θ).ne').smul (continuous_snd.comp hnull)
  exact hcoe.subtype_mk _

/-- Any map `HypSpace m → HypSpace m` that is Lipschitz with respect to `hypDist` is continuous. -/
theorem continuous_of_hypDist_lipschitz {m : ℕ} {f : HypSpace m → HypSpace m} {K : ℝ}
    (_hK : 0 ≤ K) (hf : ∀ x y : HypSpace m, hypDist (f x) (f y) ≤ K * hypDist x y) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨A, hA⟩ := LorentzGroup.exists_smul_hypOrigin_eq (f x)
  have hdist0 : Tendsto (fun y ↦ hypDist x y) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y ↦ hypDist x y) :=
      continuous_hypDist.comp (continuous_const.prodMk continuous_id)
    simpa [hypDist_self] using hc.tendsto x
  have hfdist0 : Tendsto (fun y ↦ hypDist (f x) (f y)) (𝓝 x) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdist0.const_mul K) (fun y ↦ hypDist_nonneg _ _) (fun y ↦ hf x y)
  have hnorm0 : Tendsto (fun y ↦ ‖(A⁻¹ • f y).ofWithMetric‖) (𝓝 x) (𝓝 0) := by
    have hsinh : Tendsto (fun y ↦ Real.sinh (hypDist (f x) (f y))) (𝓝 x) (𝓝 0) := by
      simpa [Function.comp_def, Real.sinh_zero] using (Real.continuous_sinh.tendsto 0).comp hfdist0
    refine hsinh.congr fun y ↦ ?_
    have h1 : hypDist (hypOrigin m) (A⁻¹ • f y) = hypDist (f x) (f y) := by
      calc hypDist (hypOrigin m) (A⁻¹ • f y)
          = hypDist (A • hypOrigin m) (A • (A⁻¹ • f y)) := (hypDist_smul A _ _).symm
        _ = hypDist (f x) (f y) := by rw [hA, smul_inv_smul]
    rw [← h1, sinh_hypDist_hypOrigin]
  have hvec0 : Tendsto (fun y ↦ (A⁻¹ • f y).ofWithMetric) (𝓝 x) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hsmul0 : Tendsto (fun y ↦ A⁻¹ • f y) (𝓝 x) (𝓝 (hypOrigin m)) := by
    have h0eq : WithMetric.toWithMetric (hypMetric m) (0 : EuclideanSpace ℝ (Fin (m + 1))) =
        hypOrigin m := WithMetric.ext (by simp [ofWithMetric_hypOrigin])
    have h := (WithMetric.continuous_toWithMetric (g := hypMetric m)).tendsto 0 |>.comp hvec0
    rw [h0eq] at h
    exact h.congr fun y ↦ WithMetric.toWithMetric_ofWithMetric (hypMetric m) (A⁻¹ • f y)
  have hfinal := (A.toIsom.continuous.tendsto (hypOrigin m)).comp hsmul0
  refine hfinal.congr' (Eventually.of_forall fun y ↦ ?_) |>.trans ?_
  · simp [LorentzGroup.toIsom_apply]
  · simp [LorentzGroup.toIsom_apply, hA]

/-! ### Part 2: Radial Geodesic Rays and Direction Map -/

/-- Unit-speed radial geodesic ray from `hypOrigin m` in direction `θ ∈ HypSphere m`. -/
def hypRay {m : ℕ} (θ : HypSphere m) (t : ℝ) : HypSpace m :=
  WithMetric.toWithMetric (hypMetric m) (Real.sinh t • (θ : EuclideanSpace ℝ (Fin (m + 1))))

@[simp]
theorem hypRay_zero {m : ℕ} (θ : HypSphere m) : hypRay θ 0 = hypOrigin m := by
  apply WithMetric.ext
  simp [hypRay, ofWithMetric_hypOrigin]

theorem hypTime_hypRay {m : ℕ} (θ : HypSphere m) (t : ℝ) :
    hypTime (hypRay θ t).ofWithMetric = Real.cosh t := by
  rw [hypRay, WithMetric.ofWithMetric_toWithMetric, hypTime_def, norm_smul, Real.norm_eq_abs,
    hypSphere_norm, mul_one, sq_abs, ← Real.cosh_sq',
    Real.sqrt_sq (Real.cosh_pos t).le]

theorem hypLift_hypRay {m : ℕ} (θ : HypSphere m) (t : ℝ) :
    hypLift (hypRay θ t).ofWithMetric =
      (Real.cosh t, Real.sinh t • (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
  refine Prod.ext ?_ ?_
  · rw [hypLift_fst]
    exact hypTime_hypRay θ t
  · rw [hypLift_snd]
    simp [hypRay]

theorem hypDist_hypRay {m : ℕ} (θ : HypSphere m) (s t : ℝ) :
    hypDist (hypRay θ s) (hypRay θ t) = |s - t| := by
  have hcosh : Real.cosh (hypDist (hypRay θ s) (hypRay θ t)) = Real.cosh |s - t| := by
    rw [cosh_hypDist, lorentzForm_apply, hypLift_hypRay, hypLift_hypRay, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, hypSphere_norm, one_pow, mul_one,
      conj_trivial, neg_sub, Real.cosh_abs, cosh_sub_eq]
  have h1 := congrArg Real.arcosh hcosh
  rw [Real.arcosh_cosh (hypDist_nonneg _ _), Real.arcosh_cosh (abs_nonneg _)] at h1
  exact h1

theorem hypDist_hypOrigin_hypRay {m : ℕ} (θ : HypSphere m) {t : ℝ} (ht : 0 ≤ t) :
    hypDist (hypOrigin m) (hypRay θ t) = t := by
  rw [← hypRay_zero θ, hypDist_hypRay, zero_sub, abs_neg, abs_of_nonneg ht]

theorem continuous_hypRay_snd {m : ℕ} (θ : HypSphere m) : Continuous (hypRay θ) :=
  WithMetric.continuous_toWithMetric.comp (Real.continuous_sinh.smul continuous_const)

theorem continuous_hypRay_fst {m : ℕ} (t : ℝ) : Continuous (fun θ : HypSphere m ↦ hypRay θ t) :=
  WithMetric.continuous_toWithMetric.comp
    ((continuous_const (y := Real.sinh t)).smul continuous_subtypeVal)

/-- Euclidean unit direction `‖x‖⁻¹ • x` of a point `x : HypSpace m` (equals `0` at `hypOrigin m`).
-/
def hypDir {m : ℕ} (x : HypSpace m) : EuclideanSpace ℝ (Fin (m + 1)) :=
  ‖x.ofWithMetric‖⁻¹ • x.ofWithMetric

theorem norm_hypDir {m : ℕ} {x : HypSpace m} (hx : x ≠ hypOrigin m) : ‖hypDir x‖ = 1 := by
  have hne : x.ofWithMetric ≠ 0 :=
    fun h0 ↦ hx (WithMetric.ext (h0.trans (ofWithMetric_hypOrigin m).symm))
  have hpos : 0 < ‖x.ofWithMetric‖ := norm_pos_iff.mpr hne
  rw [hypDir, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem hypDir_hypRay {m : ℕ} (θ : HypSphere m) {t : ℝ} (ht : 0 < t) :
    hypDir (hypRay θ t) = (θ : EuclideanSpace ℝ (Fin (m + 1))) := by
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  rw [hypDir, hypRay, WithMetric.ofWithMetric_toWithMetric, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs, hypSphere_norm, mul_one, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem hypDir_ofOrthogonal_smul {m : ℕ}
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (x : HypSpace m) :
    hypDir (ofOrthogonal U • x) = U (hypDir x) := by
  rw [hypDir, hypDir, ofOrthogonal_smul, U.norm_map, map_smul]

/-- Elementary angle bound in `HypSpace m`: for two points away from `hypOrigin m`,
`‖hypDir x - hypDir y‖² ≤ 2 * cosh (hypDist x y) / (sinh d(0, x) * sinh d(0, y))`. -/
theorem norm_sq_hypDir_sub_le {m : ℕ} {x y : HypSpace m}
    (hx : x ≠ hypOrigin m) (hy : y ≠ hypOrigin m) :
    ‖hypDir x - hypDir y‖ ^ 2 ≤
      2 * Real.cosh (hypDist x y) /
        (Real.sinh (hypDist (hypOrigin m) x) * Real.sinh (hypDist (hypOrigin m) y)) := by
  set rx : ℝ := ‖x.ofWithMetric‖
  set ry : ℝ := ‖y.ofWithMetric‖
  have hrx : rx = Real.sinh (hypDist (hypOrigin m) x) := (sinh_hypDist_hypOrigin x).symm
  have hry : ry = Real.sinh (hypDist (hypOrigin m) y) := (sinh_hypDist_hypOrigin y).symm
  have hrx_pos : 0 < rx :=
    norm_pos_iff.mpr fun h0 ↦ hx (WithMetric.ext (h0.trans (ofWithMetric_hypOrigin m).symm))
  have hry_pos : 0 < ry :=
    norm_pos_iff.mpr fun h0 ↦ hy (WithMetric.ext (h0.trans (ofWithMetric_hypOrigin m).symm))
  have hprod_pos : 0 < rx * ry := mul_pos hrx_pos hry_pos
  have hnorm_sq : ‖hypDir x - hypDir y‖ ^ 2 = 2 * (1 - ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ /
      (rx * ry)) := by
    rw [norm_sub_sq_real, norm_hypDir hx, norm_hypDir hy, hypDir, hypDir,
      inner_smul_left, inner_smul_right, conj_trivial]
    dsimp only [rx, ry]
    field_simp [hrx_pos.ne', hry_pos.ne']
    ring
  have hcosh : Real.cosh (hypDist x y) =
      hypTime x.ofWithMetric * hypTime y.ofWithMetric - ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ :=
    cosh_hypDist_eq x y
  have htx : rx ≤ hypTime x.ofWithMetric := (norm_lt_hypTime x.ofWithMetric).le
  have hty : ry ≤ hypTime y.ofWithMetric := (norm_lt_hypTime y.ofWithMetric).le
  have hprod_le : rx * ry ≤ hypTime x.ofWithMetric * hypTime y.ofWithMetric :=
    mul_le_mul htx hty hry_pos.le (hypTime_pos x.ofWithMetric).le
  have hdiff : rx * ry - ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ ≤ Real.cosh (hypDist x y) := by
    linarith
  rw [← hrx, ← hry, hnorm_sq, show 1 - ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ / (rx * ry) =
      (rx * ry - ⟪x.ofWithMetric, y.ofWithMetric⟫_ℝ) / (rx * ry) by field_simp [hprod_pos.ne']]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) hprod_pos.le

/-! ### Part 3: Axis Geodesic Projection and Zero-Calculus Morse Lemma -/

/-- The standard `0`-th coordinate direction `e₀ ∈ HypSphere m`. -/
def axisDir (m : ℕ) : HypSphere m :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
      simp
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))]⟩

/-- The `e₀`-axis geodesic `s ↦ hypRay (axisDir m) s` in `HypSpace m`. -/
def axisGeod (m : ℕ) (t : ℝ) : HypSpace m :=
  hypRay (axisDir m) t

@[simp]
theorem axisGeod_zero (m : ℕ) : axisGeod m 0 = hypOrigin m := hypRay_zero (axisDir m)

theorem hypDist_axisGeod {m : ℕ} (s t : ℝ) : hypDist (axisGeod m s) (axisGeod m t) = |s - t| :=
  hypDist_hypRay (axisDir m) s t

/-- Radial factor `cosh (dist(x, axis)) = √(1 + ‖x_⊥‖²) ≥ 1` of a point `x : HypSpace m`. -/
def axisRadius {m : ℕ} (x : HypSpace m) : ℝ :=
  Real.sqrt (1 + ‖hypTailCLM m x.ofWithMetric‖ ^ 2)

/-- Closest-point parameter along the `e₀`-axis geodesic: `arsinh (x₀ / axisRadius x)`. -/
def axisParam {m : ℕ} (x : HypSpace m) : ℝ :=
  Real.arsinh (x.ofWithMetric 0 / axisRadius x)

theorem one_le_axisRadius {m : ℕ} (x : HypSpace m) : 1 ≤ axisRadius x :=
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ axisRadius x := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem axisRadius_pos {m : ℕ} (x : HypSpace m) : 0 < axisRadius x :=
  lt_of_lt_of_le zero_lt_one (one_le_axisRadius x)

theorem axisRadius_sq {m : ℕ} (x : HypSpace m) :
    axisRadius x ^ 2 = 1 + ‖hypTailCLM m x.ofWithMetric‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem continuous_axisRadius {m : ℕ} : Continuous (axisRadius (m := m)) := by
  have h1 : Continuous (fun x : HypSpace m ↦ hypTailCLM m x.ofWithMetric) :=
    (hypTailCLM m).continuous.comp WithMetric.continuous_ofWithMetric
  exact Real.continuous_sqrt.comp (continuous_const.add (h1.norm.pow 2))

theorem continuous_axisParam {m : ℕ} : Continuous (axisParam (m := m)) := by
  have h0 : Continuous (fun x : HypSpace m ↦ x.ofWithMetric 0) :=
    (EuclideanSpace.proj (0 : Fin (m + 1))).continuous.comp WithMetric.continuous_ofWithMetric
  exact Real.continuous_arsinh.comp
    (h0.div continuous_axisRadius fun x ↦ (axisRadius_pos x).ne')

theorem axisRadius_mul_sinh_axisParam {m : ℕ} (x : HypSpace m) :
    axisRadius x * Real.sinh (axisParam x) = x.ofWithMetric 0 := by
  rw [axisParam, Real.sinh_arsinh, mul_div_cancel₀ _ (axisRadius_pos x).ne']

theorem axisRadius_mul_cosh_axisParam {m : ℕ} (x : HypSpace m) :
    axisRadius x * Real.cosh (axisParam x) = hypTime x.ofWithMetric := by
  have hpos1 : 0 < axisRadius x * Real.cosh (axisParam x) :=
    mul_pos (axisRadius_pos x) (Real.cosh_pos _)
  have hpos2 : 0 < hypTime x.ofWithMetric := hypTime_pos x.ofWithMetric
  have hsq : (axisRadius x * Real.cosh (axisParam x)) ^ 2 = hypTime x.ofWithMetric ^ 2 := by
    rw [mul_pow, Real.cosh_sq', mul_add, mul_one, ← mul_pow, axisRadius_mul_sinh_axisParam,
      axisRadius_sq, hypTime_sq, norm_sq_split]
    ring
  nlinarith

@[simp]
theorem axisRadius_axisGeod {m : ℕ} (s : ℝ) : axisRadius (axisGeod m s) = 1 := by
  have htail : hypTailCLM m (axisGeod m s).ofWithMetric = 0 := by
    ext i
    simp [axisGeod, hypRay, axisDir, hypTailCLM_apply]
  simp [axisRadius, htail]

@[simp]
theorem axisParam_axisGeod {m : ℕ} (s : ℝ) : axisParam (axisGeod m s) = s := by
  have h0 : (axisGeod m s).ofWithMetric 0 = Real.sinh s := by
    simp [axisGeod, hypRay, axisDir]
  rw [axisParam, axisRadius_axisGeod, div_one, h0, Real.arsinh_sinh]

/-- Exact distance formula from any `x : HypSpace m` to `axisGeod m s`. -/
theorem cosh_hypDist_axisGeod {m : ℕ} (x : HypSpace m) (s : ℝ) :
    Real.cosh (hypDist x (axisGeod m s)) = axisRadius x * Real.cosh (s - axisParam x) := by
  rw [cosh_hypDist_eq, axisGeod, hypTime_hypRay]
  have hinner : ⟪x.ofWithMetric, (hypRay (axisDir m) s).ofWithMetric⟫_ℝ =
      x.ofWithMetric 0 * Real.sinh s := by
    simp [hypRay, axisDir, inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
  rw [hinner, ← axisRadius_mul_cosh_axisParam x, ← axisRadius_mul_sinh_axisParam x, cosh_sub_eq]
  ring

theorem hypDist_axisGeod_axisParam {m : ℕ} (x : HypSpace m) :
    hypDist x (axisGeod m (axisParam x)) = Real.arcosh (axisRadius x) := by
  have h := cosh_hypDist_axisGeod x (axisParam x)
  rw [sub_self, Real.cosh_zero, mul_one] at h
  have h1 := congrArg Real.arcosh h
  rw [Real.arcosh_cosh (hypDist_nonneg _ _)] at h1
  exact h1

theorem hypDist_axisGeod_axisParam_le {m : ℕ} (x : HypSpace m) (s : ℝ) :
    hypDist x (axisGeod m (axisParam x)) ≤ hypDist x (axisGeod m s) := by
  have hle : Real.cosh (hypDist x (axisGeod m (axisParam x))) ≤
      Real.cosh (hypDist x (axisGeod m s)) := by
    rw [cosh_hypDist_axisGeod, cosh_hypDist_axisGeod, sub_self, Real.cosh_zero, mul_one]
    exact le_mul_of_one_le_right (axisRadius_pos x).le (Real.one_le_cosh _)
  have h := (Real.cosh_le_cosh).mp hle
  rwa [abs_of_nonneg (hypDist_nonneg _ _), abs_of_nonneg (hypDist_nonneg _ _)] at h

/-- **No-Calculus Projection Contraction**: projecting onto the axis geodesic contracts distances
exponentially in the radial height `√(axisRadius x * axisRadius y)`. -/
theorem abs_axisParam_sub_le {m : ℕ} (x y : HypSpace m) :
    |axisParam x - axisParam y| ≤
      2 * Real.sinh (hypDist x y / 2) / Real.sqrt (axisRadius x * axisRadius y) := by
  set rx := axisRadius x
  set ry := axisRadius y
  set wx := hypTailCLM m x.ofWithMetric
  set wy := hypTailCLM m y.ofWithMetric
  have hrx : 1 ≤ rx := one_le_axisRadius x
  have hry : 1 ≤ ry := one_le_axisRadius y
  have hprod_pos : 0 < rx * ry := mul_pos (axisRadius_pos x) (axisRadius_pos y)
  have hsqrt_pos : 0 < Real.sqrt (rx * ry) := Real.sqrt_pos.mpr hprod_pos
  have hwx : ‖wx‖ ^ 2 = rx ^ 2 - 1 := by linarith [axisRadius_sq x]
  have hwy : ‖wy‖ ^ 2 = ry ^ 2 - 1 := by linarith [axisRadius_sq y]
  have hwprod : ‖wx‖ * ‖wy‖ ≤ rx * ry - 1 := by
    have hsq : (‖wx‖ * ‖wy‖) ^ 2 ≤ (rx * ry - 1) ^ 2 := by
      rw [mul_pow, hwx, hwy]
      nlinarith [sq_nonneg (rx - ry)]
    have hnonneg : 0 ≤ rx * ry - 1 := by nlinarith
    nlinarith [mul_nonneg (norm_nonneg wx) (norm_nonneg wy)]
  have hcosh_ge : rx * ry * (Real.cosh (axisParam x - axisParam y) - 1) ≤
      Real.cosh (hypDist x y) - 1 := by
    have h1 : Real.cosh (hypDist x y) =
        rx * ry * Real.cosh (axisParam x - axisParam y) - ⟪wx, wy⟫_ℝ := by
      rw [cosh_hypDist_eq, inner_split, ← axisRadius_mul_cosh_axisParam x,
        ← axisRadius_mul_cosh_axisParam y, ← axisRadius_mul_sinh_axisParam x,
        ← axisRadius_mul_sinh_axisParam y, cosh_sub_eq]
      ring
    have hcs : ⟪wx, wy⟫_ℝ ≤ ‖wx‖ * ‖wy‖ := real_inner_le_norm wx wy
    linarith
  have hsinh_abs : |axisParam x - axisParam y| / 2 ≤
      Real.sinh (|axisParam x - axisParam y| / 2) :=
    Real.self_le_sinh_iff.mpr (by positivity)
  have hsq_bound : rx * ry * |axisParam x - axisParam y| ^ 2 ≤
      (2 * Real.sinh (hypDist x y / 2)) ^ 2 := by
    have hhalf_l : 2 * (|axisParam x - axisParam y| / 2) ^ 2 ≤
        Real.cosh (axisParam x - axisParam y) - 1 := by
      rw [← Real.cosh_abs (axisParam x - axisParam y), cosh_sub_one_eq]
      nlinarith [abs_nonneg (axisParam x - axisParam y)]
    have hhalf_r : Real.cosh (hypDist x y) - 1 = 2 * Real.sinh (hypDist x y / 2) ^ 2 :=
      cosh_sub_one_eq _
    nlinarith
  rw [le_div_iff₀ hsqrt_pos]
  have hnonneg_r : 0 ≤ 2 * Real.sinh (hypDist x y / 2) := by
    have : 0 ≤ Real.sinh (hypDist x y / 2) :=
      Real.sinh_nonneg_iff.mpr (div_nonneg (hypDist_nonneg x y) zero_le_two)
    linarith
  have hsq' : (|axisParam x - axisParam y| * Real.sqrt (rx * ry)) ^ 2 ≤
      (2 * Real.sinh (hypDist x y / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod_pos.le]
    linarith
  nlinarith [mul_nonneg (abs_nonneg (axisParam x - axisParam y)) hsqrt_pos.le]

/-- Any two points `x, y : HypSpace m` can be moved by a Lorentz isometry onto the axis geodesic
segment `[axisGeod m 0, axisGeod m (hypDist x y)]`. -/
theorem exists_lorentzGroup_axisGeod_segment {m : ℕ} (x y : HypSpace m) :
    ∃ A : LorentzGroup m, A • x = axisGeod m 0 ∧ A • y = axisGeod m (hypDist x y) := by
  obtain ⟨A₁, hA₁⟩ := LorentzGroup.exists_smul_hypOrigin_eq x
  set p : HypSpace m := A₁⁻¹ • y
  have hAx : A₁⁻¹ • x = hypOrigin m := by rw [← hA₁, inv_smul_smul]
  have hdp : hypDist (hypOrigin m) p = hypDist x y := by
    rw [← hAx, hypDist_smul]
  by_cases hp : p = hypOrigin m
  · refine ⟨A₁⁻¹, by rw [hAx, axisGeod_zero], ?_⟩
    have hd0 : hypDist x y = 0 := by rw [← hdp, hp, hypDist_self]
    rw [hd0, axisGeod_zero]
    exact hp
  · set u : EuclideanSpace ℝ (Fin (m + 1)) := hypDir p
    have hu : ‖u‖ = 1 := norm_hypDir hp
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero hu
    refine ⟨ofOrthogonal U.symm * A₁⁻¹, ?_, ?_⟩
    · rw [mul_smul, hAx, axisGeod_zero]
      apply WithMetric.ext
      simp [ofOrthogonal_smul, ofWithMetric_hypOrigin]
    · rw [mul_smul, ← hdp]
      apply WithMetric.ext
      rw [ofOrthogonal_smul]
      have hne : p.ofWithMetric ≠ 0 :=
        fun h0 ↦ hp (WithMetric.ext (h0.trans (ofWithMetric_hypOrigin m).symm))
      have hpos : 0 < ‖p.ofWithMetric‖ := norm_pos_iff.mpr hne
      have hpvec : p.ofWithMetric = ‖p.ofWithMetric‖ • u := by
        simp [u, hypDir, smul_smul, mul_inv_cancel₀ hpos.ne']
      have hUsym : U.symm u = EuclideanSpace.single 0 (1 : ℝ) := by
        rw [← hU, U.symm_apply_apply]
      rw [hpvec, map_smul, hUsym, ← sinh_hypDist_hypOrigin]
      simp [axisGeod, hypRay, axisDir]

/-- Explicit Morse excursion constant for `K`-bi-Lipschitz curves in `HypSpace m`. -/
def morseConst (K : ℝ) : ℝ :=
  (2 * K ^ 2 + 1) * Real.arcosh (max 2 (4 * K * Real.sinh (K / 2))) + K / 2

theorem morseConst_pos {K : ℝ} (hK : 1 ≤ K) : 0 < morseConst K := by
  have h1 : (1 : ℝ) < max 2 (4 * K * Real.sinh (K / 2)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have ha : 0 < Real.arcosh (max 2 (4 * K * Real.sinh (K / 2))) := by
    have h0 : Real.arcosh 1 < Real.arcosh (max 2 (4 * K * Real.sinh (K / 2))) :=
      (Real.arcosh_lt_arcosh zero_lt_one (by linarith)).mpr h1
    have h0' : Real.arcosh 1 = 0 := by rw [← Real.cosh_zero, Real.arcosh_cosh le_rfl]
    rwa [h0'] at h0
  rw [morseConst]
  nlinarith

/-- **Zero-Calculus Morse Lemma**: any `K`-bi-Lipschitz curve `c` on `[0, T]` joining
`axisGeod m 0` to `axisGeod m L` stays within hyperbolic distance `morseConst K` of the axis. -/
theorem morse_axis_excursion {m : ℕ} {K T L : ℝ} (hK : 1 ≤ K)
    {c : ℝ → HypSpace m} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc0 : c 0 = axisGeod m 0) (hcT : c T = axisGeod m L)
    (hbilip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      K⁻¹ * |s - t| ≤ hypDist (c s) (c t) ∧ hypDist (c s) (c t) ≤ K * |s - t|)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    hypDist (c t₀) (axisGeod m (axisParam (c t₀))) ≤ morseConst K := by
  set R : ℝ := max 2 (4 * K * Real.sinh (K / 2))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := by linarith
  have hRK : 4 * K * Real.sinh (K / 2) ≤ R := le_max_right _ _
  set R₀ : ℝ := Real.arcosh R
  have hR₀_pos : 0 ≤ R₀ := Real.arcosh_nonneg hR1
  have hR_eq : Real.cosh R₀ = R := Real.cosh_arcosh hR1
  have hR₀_le : R₀ ≤ morseConst K := by
    rw [morseConst]
    nlinarith [sq_nonneg K]
  by_cases hle : axisRadius (c t₀) ≤ R
  · rw [hypDist_axisGeod_axisParam]
    exact ((Real.arcosh_le_arcosh (axisRadius_pos _) (by linarith)).mpr hle).trans hR₀_le
  push Not at hle
  have hrad_cont : ContinuousOn (fun t ↦ axisRadius (c t)) (Set.Icc 0 T) :=
    continuous_axisRadius.comp_continuousOn hc_cont
  -- Left exit time `t₁ < t₀` where `axisRadius (c t₁) = R`
  set S₁ : Set ℝ := {t ∈ Set.Icc 0 t₀ | axisRadius (c t) ≤ R}
  have hS₁_ne : S₁.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, by rw [hc0, axisRadius_axisGeod]; exact hR1⟩
  have hS₁_closed : IsClosed S₁ := by
    have hsub : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₀.2
    exact (hrad_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS₁_bdd : BddAbove S₁ := ⟨t₀, fun _ ht ↦ ht.1.2⟩
  set t₁ : ℝ := sSup S₁
  have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦ by
    have : axisRadius (c t₀) ≤ R := hEq ▸ ht₁_mem.2
    linarith
  -- Right exit time `t₂ > t₀` where `axisRadius (c t₂) = R`
  set S₂ : Set ℝ := {t ∈ Set.Icc t₀ T | axisRadius (c t) ≤ R}
  have hS₂_ne : S₂.Nonempty := ⟨T, ⟨ht₀.2, le_rfl⟩, by rw [hcT, axisRadius_axisGeod]; exact hR1⟩
  have hS₂_closed : IsClosed S₂ := by
    have hsub : Set.Icc t₀ T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left ht₀.1
    exact (hrad_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS₂_bdd : BddBelow S₂ := ⟨t₀, fun _ ht ↦ ht.1.1⟩
  set t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have ht₂_gt : t₀ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun hEq ↦ by
    have : axisRadius (c t₀) ≤ R := hEq.symm ▸ ht₂_mem.2
    linarith
  have ht₁_Icc : t₁ ∈ Set.Icc 0 T := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₀.2⟩
  have ht₂_Icc : t₂ ∈ Set.Icc 0 T := ⟨ht₀.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩
  -- On `(t₁, t₂)`, `R < axisRadius (c t)`; by continuity, `R ≤ axisRadius (c t)` on `[t₁, t₂]`.
  have hopen_gt : ∀ t ∈ Set.Ioo t₁ t₂, R < axisRadius (c t) := by
    intro t ht
    by_contra hnot
    push Not at hnot
    rcases le_or_gt t t₀ with htt₀ | ht₀t
    · have hmem : t ∈ S₁ := ⟨⟨ht₁_mem.1.1.trans ht.1.le, htt₀⟩, hnot⟩
      have := le_csSup hS₁_bdd hmem
      linarith [ht.1]
    · have hmem : t ∈ S₂ := ⟨⟨ht₀t.le, ht.2.le.trans ht₂_mem.1.2⟩, hnot⟩
      have := csInf_le hS₂_bdd hmem
      linarith [ht.2]
  have hclosed_ge : ∀ t ∈ Set.Icc t₁ t₂, R ≤ axisRadius (c t) := by
    have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₁_Icc.1 ht₂_Icc.2
    have hcl : IsClosed {t ∈ Set.Icc t₁ t₂ | R ≤ axisRadius (c t)} :=
      (hrad_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hioo : Set.Ioo t₁ t₂ ⊆ {t ∈ Set.Icc t₁ t₂ | R ≤ axisRadius (c t)} :=
      fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, (hopen_gt t ht).le⟩
    have hclos : Set.Icc t₁ t₂ ⊆ {t ∈ Set.Icc t₁ t₂ | R ≤ axisRadius (c t)} := by
      have hne : t₁ < t₂ := ht₁_lt.trans ht₂_gt
      simpa [closure_Ioo hne.ne] using hcl.closure_subset_iff.mpr hioo
    exact fun t ht ↦ (hclos ht).2
  -- Discretize `[t₁, t₂]` into `N = ⌊t₂ - t₁⌋ + 1` steps of size `δ ≤ 1`
  have hlen_pos : 0 < t₂ - t₁ := by linarith
  set N : ℕ := Nat.floor (t₂ - t₁) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_gt : t₂ - t₁ < N := by
    have := Nat.lt_floor_add_one (t₂ - t₁)
    simpa [N] using this
  have hN_le : (N : ℝ) ≤ t₂ - t₁ + 1 := by
    have := Nat.floor_le hlen_pos.le
    push_cast [N]
    linarith
  set δ : ℝ := (t₂ - t₁) / N
  have hδ_pos : 0 < δ := div_pos hlen_pos hN_pos
  have hδ_le : δ ≤ 1 := (div_le_one hN_pos).mpr hN_gt.le
  set u : ℕ → ℝ := fun k ↦ t₁ + k * δ
  have hu_mem : ∀ k ≤ N, u k ∈ Set.Icc t₁ t₂ := by
    intro k hk
    have hkR : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    constructor
    · dsimp [u]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hδ_pos.le)
    · dsimp [u]
      have : (k : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right hkR hδ_pos.le
      rw [mul_div_cancel₀ _ hN_pos.ne'] at this
      linarith
  have hstep : ∀ k < N, |axisParam (c (u (k + 1))) - axisParam (c (u k))| ≤ 1 / (2 * K) := by
    intro k hk
    have hkm1 : u k ∈ Set.Icc t₁ t₂ := hu_mem k hk.le
    have hkm2 : u (k + 1) ∈ Set.Icc t₁ t₂ := hu_mem (k + 1) hk
    have hk1_T : u k ∈ Set.Icc 0 T := ⟨ht₁_Icc.1.trans hkm1.1, hkm1.2.trans ht₂_Icc.2⟩
    have hk2_T : u (k + 1) ∈ Set.Icc 0 T := ⟨ht₁_Icc.1.trans hkm2.1, hkm2.2.trans ht₂_Icc.2⟩
    have hdiff : u (k + 1) - u k = δ := by dsimp [u]; push_cast; ring
    have hd_le : hypDist (c (u (k + 1))) (c (u k)) ≤ K := by
      have h1 := (hbilip _ hk2_T _ hk1_T).2
      rw [hdiff, abs_of_pos hδ_pos] at h1
      exact h1.trans (mul_le_of_le_one_right (by linarith) hδ_le)
    have hr1 : R ≤ axisRadius (c (u (k + 1))) := hclosed_ge _ hkm2
    have hr2 : R ≤ axisRadius (c (u k)) := hclosed_ge _ hkm1
    have hsqrt_ge : R ≤ Real.sqrt (axisRadius (c (u (k + 1))) * axisRadius (c (u k))) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R), sq]
      exact Real.sqrt_le_sqrt (mul_le_mul hr1 hr2 (by linarith) (axisRadius_pos _).le)
    calc |axisParam (c (u (k + 1))) - axisParam (c (u k))|
        ≤ 2 * Real.sinh (hypDist (c (u (k + 1))) (c (u k)) / 2) /
            Real.sqrt (axisRadius (c (u (k + 1))) * axisRadius (c (u k))) :=
          abs_axisParam_sub_le _ _
      _ ≤ 2 * Real.sinh (K / 2) / R := by
          have hsinh_le : Real.sinh (hypDist (c (u (k + 1))) (c (u k)) / 2) ≤ Real.sinh (K / 2) :=
            Real.sinh_le_sinh.mpr (by linarith)
          have hsinh_nn : 0 ≤ Real.sinh (K / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
          exact div_le_div₀ (by linarith) (by linarith) (by linarith) hsqrt_ge
      _ ≤ 1 / (2 * K) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
  -- Sum telescoping differences across the `N` steps
  have hparam_diff : |axisParam (c t₂) - axisParam (c t₁)| ≤ (N : ℝ) * (1 / (2 * K)) := by
    have htel : ∀ n ≤ N, |axisParam (c (u n)) - axisParam (c (u 0))| ≤ (n : ℝ) * (1 / (2 * K)) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have htri : |axisParam (c (u (n + 1))) - axisParam (c (u 0))| ≤
            |axisParam (c (u (n + 1))) - axisParam (c (u n))| +
            |axisParam (c (u n)) - axisParam (c (u 0))| := by
          simpa using abs_sub_le (axisParam (c (u (n + 1)))) (axisParam (c (u n)))
            (axisParam (c (u 0)))
        have h1 := hstep n hn
        have h2 := ih (Nat.le_of_succ_le hn)
        push_cast
        linarith
    have hu0 : u 0 = t₁ := by simp [u]
    have huN : u N = t₂ := by
      dsimp [u, δ]
      rw [mul_div_cancel₀ _ hN_pos.ne']
      ring
    simpa [hu0, huN] using htel N le_rfl
  -- Bound `t₂ - t₁` via triangle inequality along the axis
  have hd_t₁ : hypDist (c t₁) (axisGeod m (axisParam (c t₁))) ≤ R₀ := by
    rw [hypDist_axisGeod_axisParam]
    exact (Real.arcosh_le_arcosh (axisRadius_pos _) (by linarith)).mpr ht₁_mem.2
  have hd_t₂ : hypDist (c t₂) (axisGeod m (axisParam (c t₂))) ≤ R₀ := by
    rw [hypDist_axisGeod_axisParam]
    exact (Real.arcosh_le_arcosh (axisRadius_pos _) (by linarith)).mpr ht₂_mem.2
  have hlower : K⁻¹ * (t₂ - t₁) ≤ 2 * R₀ + (t₂ - t₁ + 1) / (2 * K) := by
    have h1 : K⁻¹ * (t₂ - t₁) ≤ hypDist (c t₁) (c t₂) := by
      have h := (hbilip t₁ ht₁_Icc t₂ ht₂_Icc).1
      rwa [show |t₁ - t₂| = t₂ - t₁ by rw [abs_sub_comm, abs_of_pos hlen_pos]] at h
    have htri1 := hypDist_triangle (c t₁) (axisGeod m (axisParam (c t₁))) (c t₂)
    have htri2 := hypDist_triangle (axisGeod m (axisParam (c t₁)))
      (axisGeod m (axisParam (c t₂))) (c t₂)
    rw [hypDist_axisGeod, abs_sub_comm] at htri2
    rw [hypDist_comm (axisGeod m (axisParam (c t₂))) (c t₂)] at htri2
    have hN_mul : (N : ℝ) * (1 / (2 * K)) ≤ (t₂ - t₁ + 1) / (2 * K) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hN_le (by linarith)
    linarith
  have hlen_le : t₂ - t₁ ≤ 4 * K * R₀ + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlower (by linarith : (0 : ℝ) ≤ 2 * K)
    have hL : 2 * K * (K⁻¹ * (t₂ - t₁)) = 2 * (t₂ - t₁) := by
      field_simp [show K ≠ 0 by linarith]
    have hR : 2 * K * (2 * R₀ + (t₂ - t₁ + 1) / (2 * K)) = 4 * K * R₀ + (t₂ - t₁ + 1) := by
      field_simp [show K ≠ 0 by linarith]
      ring
    linarith
  -- Choose the closer exit endpoint `t₁` or `t₂` to `t₀`
  have hmin : t₀ - t₁ ≤ 2 * K * R₀ + 1 / 2 ∨ t₂ - t₀ ≤ 2 * K * R₀ + 1 / 2 := by
    by_contra hnot
    push Not at hnot
    linarith
  rcases hmin with hclose | hclose
  · calc hypDist (c t₀) (axisGeod m (axisParam (c t₀)))
        ≤ hypDist (c t₀) (axisGeod m (axisParam (c t₁))) := hypDist_axisGeod_axisParam_le _ _
      _ ≤ hypDist (c t₀) (c t₁) + hypDist (c t₁) (axisGeod m (axisParam (c t₁))) :=
          hypDist_triangle _ _ _
      _ ≤ K * (t₀ - t₁) + R₀ := by
          have h1 := (hbilip t₀ ht₀ t₁ ht₁_Icc).2
          rw [abs_of_pos (by linarith : 0 < t₀ - t₁)] at h1
          linarith
      _ ≤ morseConst K := by
          rw [morseConst]
          nlinarith
  · calc hypDist (c t₀) (axisGeod m (axisParam (c t₀)))
        ≤ hypDist (c t₀) (axisGeod m (axisParam (c t₂))) := hypDist_axisGeod_axisParam_le _ _
      _ ≤ hypDist (c t₀) (c t₂) + hypDist (c t₂) (axisGeod m (axisParam (c t₂))) :=
          hypDist_triangle _ _ _
      _ ≤ K * (t₂ - t₀) + R₀ := by
          have h1 := (hbilip t₀ ht₀ t₂ ht₂_Icc).2
          rw [abs_sub_comm, abs_of_pos (by linarith : 0 < t₂ - t₀)] at h1
          linarith
      _ ≤ morseConst K := by
          rw [morseConst]
          nlinarith

/-- **4-line IVT positivity**: for a `K`-bi-Lipschitz curve `c` from `axisGeod m 0` to
`axisGeod m L` (`L > 0`), once `t > K * morseConst K`, the axis projection `axisParam (c t)` is
strictly positive. -/
theorem axisParam_pos_of_gt_mul_morseConst {m : ℕ} {K T L : ℝ} (hK : 1 ≤ K) (hL : 0 < L)
    {c : ℝ → HypSpace m} (hc_cont : ContinuousOn c (Set.Icc 0 T))
    (hc0 : c 0 = axisGeod m 0) (hcT : c T = axisGeod m L)
    (hbilip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      K⁻¹ * |s - t| ≤ hypDist (c s) (c t) ∧ hypDist (c s) (c t) ≤ K * |s - t|)
    {t : ℝ} (ht_gt : K * morseConst K < t) (htT : t ≤ T) :
    0 < axisParam (c t) := by
  have ht_pos : 0 < t := lt_trans (mul_pos (by linarith) (morseConst_pos hK)) ht_gt
  have hT_nn : 0 ≤ T := ht_pos.le.trans htT
  by_contra hle
  push Not at hle
  have hcont_p : ContinuousOn (fun s ↦ axisParam (c s)) (Set.Icc t T) :=
    continuous_axisParam.comp_continuousOn (hc_cont.mono (Set.Icc_subset_Icc_left ht_pos.le))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (axisParam (c t)) (axisParam (c T)) := by
    rw [hcT, axisParam_axisGeod]
    exact ⟨hle, hL.le⟩
  obtain ⟨t', ht'_mem, ht'_zero⟩ := intermediate_value_Icc htT hcont_p h0_mem
  dsimp only at ht'_zero
  have ht'_Icc : t' ∈ Set.Icc 0 T := ⟨ht_pos.le.trans ht'_mem.1, ht'_mem.2⟩
  have hmorse := morse_axis_excursion hK hc_cont hc0 hcT hbilip ht'_Icc
  rw [ht'_zero, ← hc0] at hmorse
  have hlow := (hbilip 0 ⟨le_rfl, hT_nn⟩ t' ht'_Icc).1
  rw [zero_sub, abs_neg, abs_of_nonneg ht'_Icc.1, hypDist_comm] at hlow
  have hmul : t' ≤ K * morseConst K := by
    have h1 : K⁻¹ * t' ≤ morseConst K := hlow.trans hmorse
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ K)
    rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at h2
  linarith [ht'_mem.1]

/-! ### Part 4: Boundary Limits, Equivariance, and Functoriality -/

/-- Two diverging paths in `HypSpace m` at bounded hyperbolic distance share the same limit
direction in `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem tendsto_hypDir_of_bounded_dist {m : ℕ} {p q : ℝ → HypSpace m} {C : ℝ}
    {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hdist : ∀ᶠ t in atTop, hypDist (p t) (q t) ≤ C)
    (hp_div : Tendsto (fun t ↦ hypDist (hypOrigin m) (p t)) atTop atTop)
    (hp_dir : Tendsto (fun t ↦ hypDir (p t)) atTop (𝓝 u)) :
    Tendsto (fun t ↦ hypDir (q t)) atTop (𝓝 u) := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨t, ht⟩ := hdist.exists
    exact (hypDist_nonneg _ _).trans ht
  have hdiff0 : Tendsto (fun t ↦ ‖hypDir (q t) - hypDir (p t)‖) atTop (𝓝 0) := by
    have hsinh_div : Tendsto (fun t ↦ Real.sinh (hypDist (hypOrigin m) (p t) - C)) atTop atTop :=
      (tendsto_sinh_atTop.comp (tendsto_atTop_add_const_right atTop (-C) hp_div))
    have hbound_zero : Tendsto (fun t ↦
        Real.sqrt (2 * Real.cosh C) / Real.sinh (hypDist (hypOrigin m) (p t) - C)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsinh_div
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
    filter_upwards [hdist, hp_div.eventually_gt_atTop (C + 1)] with t hdt hpt
    have hp_pos : 0 < hypDist (hypOrigin m) (p t) := by linarith
    have hq_ge : hypDist (hypOrigin m) (p t) - C ≤ hypDist (hypOrigin m) (q t) := by
      have := hypDist_triangle (hypOrigin m) (q t) (p t)
      rw [hypDist_comm (q t) (p t)] at this
      linarith
    have hq_pos : 0 < hypDist (hypOrigin m) (q t) := by linarith
    have hp_ne : p t ≠ hypOrigin m := fun h0 ↦ by rw [h0, hypDist_self] at hp_pos; linarith
    have hq_ne : q t ≠ hypOrigin m := fun h0 ↦ by rw [h0, hypDist_self] at hq_pos; linarith
    have hangle := norm_sq_hypDir_sub_le hq_ne hp_ne
    rw [hypDist_comm (q t) (p t)] at hangle
    set s := Real.sinh (hypDist (hypOrigin m) (p t) - C)
    have hs_pos : 0 < s := Real.sinh_pos_iff.mpr (by linarith)
    have hsq_le : ‖hypDir (q t) - hypDir (p t)‖ ^ 2 ≤ (Real.sqrt (2 * Real.cosh C) / s) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      refine hangle.trans ?_
      have hc_le : Real.cosh (hypDist (p t) (q t)) ≤ Real.cosh C := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (hypDist_nonneg _ _), abs_of_nonneg hC_nn]
        exact hdt
      have hs1 : s ≤ Real.sinh (hypDist (hypOrigin m) (q t)) := Real.sinh_le_sinh.mpr hq_ge
      have hs2 : s ≤ Real.sinh (hypDist (hypOrigin m) (p t)) :=
        Real.sinh_le_sinh.mpr (by linarith)
      have hden : s ^ 2 ≤ Real.sinh (hypDist (hypOrigin m) (q t)) *
          Real.sinh (hypDist (hypOrigin m) (p t)) := by
        rw [sq]
        exact mul_le_mul hs1 hs2 hs_pos.le (Real.sinh_nonneg_iff.mpr hq_pos.le)
      exact div_le_div₀ (by positivity) (by linarith) (pow_pos hs_pos 2) hden
    have hr_nn : 0 ≤ Real.sqrt (2 * Real.cosh C) / s := by positivity
    nlinarith [norm_nonneg (hypDir (q t) - hypDir (p t))]
  have hsub0 : Tendsto (fun t ↦ hypDir (q t) - hypDir (p t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff0
  have hsum := hsub0.add hp_dir
  simpa using hsum

/-- A Lorentz isometry `A` transforms the asymptotic direction of any diverging curve `p` by the
boundary action `A • θ`. -/
theorem tendsto_hypDir_smul {m : ℕ} (A : LorentzGroup m) {p : ℝ → HypSpace m} {θ : HypSphere m}
    (hp_div : Tendsto (fun t ↦ hypDist (hypOrigin m) (p t)) atTop atTop)
    (hp_dir : Tendsto (fun t ↦ hypDir (p t)) atTop (𝓝 (θ : EuclideanSpace ℝ (Fin (m + 1))))) :
    Tendsto (fun t ↦ hypDir (A • p t)) atTop
      (𝓝 ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
  set r : ℝ → ℝ := fun t ↦ ‖(p t).ofWithMetric‖
  have hr_div : Tendsto r atTop atTop := by
    have h := tendsto_sinh_atTop.comp hp_div
    exact h.congr fun t ↦ by simp [r, sinh_hypDist_hypOrigin]
  have hr_inv0 : Tendsto (fun t ↦ (r t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hr_div
  have htime_div : Tendsto (fun t ↦ (r t)⁻¹ * hypTime (p t).ofWithMetric) atTop (𝓝 1) := by
    have hsq : Tendsto (fun t ↦ Real.sqrt ((r t)⁻¹ ^ 2 + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t ↦ (r t)⁻¹ ^ 2 + 1) atTop (𝓝 1) := by
        simpa using (hr_inv0.pow 2).add tendsto_const_nhds
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
    refine hsq.congr' ?_
    filter_upwards [hr_div.eventually_gt_atTop 0] with t hrt
    rw [hypTime_def]
    have h1 : (r t)⁻¹ ^ 2 + 1 = (1 + r t ^ 2) / r t ^ 2 := by field_simp [hrt.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hrt.le, div_eq_inv_mul]
  have hlift_lim : Tendsto (fun t ↦ (r t)⁻¹ • hypLift (p t).ofWithMetric) atTop
      (𝓝 ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1))))) := by
    refine (htime_div.prodMk_nhds hp_dir).congr fun t ↦ ?_
    refine Prod.ext ?_ ?_
    · simp [hypLift_fst]
    · simp [hypLift_snd, hypDir, r]
  have hAlift : Tendsto (fun t ↦ (r t)⁻¹ • hypLift (A • p t).ofWithMetric) atTop
      (𝓝 (lorentzFactor A θ • ((1 : ℝ), ((A • θ : HypSphere m) :
        EuclideanSpace ℝ (Fin (m + 1)))))) := by
    have hAcont : Continuous (fun v : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ A v) := by
      simpa only [LorentzGroup.coe_toContinuousLinearEquiv] using
        A.toContinuousLinearEquiv.continuous
    have h := (hAcont.tendsto _).comp hlift_lim
    rw [← lorentz_apply_null A θ]
    refine h.congr fun t ↦ ?_
    change A ((r t)⁻¹ • hypLift (p t).ofWithMetric) = (r t)⁻¹ • hypLift (A • p t).ofWithMetric
    rw [map_smul, hypLift_smul]
  have hvec : Tendsto (fun t ↦ (r t)⁻¹ • (A • p t).ofWithMetric) atTop
      (𝓝 (lorentzFactor A θ • ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))))) :=
    ((continuous_snd.tendsto _).comp hAlift).congr fun t ↦ by simp [ofWithMetric_smul]
  have hnorm : Tendsto (fun t ↦ ‖(r t)⁻¹ • (A • p t).ofWithMetric‖) atTop
      (𝓝 (lorentzFactor A θ)) := by
    have h := hvec.norm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lorentzFactor_pos A θ), hypSphere_norm,
      mul_one] at h
    exact h
  have hquot : Tendsto (fun t ↦ ‖(r t)⁻¹ • (A • p t).ofWithMetric‖⁻¹ •
      ((r t)⁻¹ • (A • p t).ofWithMetric)) atTop
      (𝓝 ((lorentzFactor A θ)⁻¹ • (lorentzFactor A θ •
        ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))))) :=
    (hnorm.inv₀ (lorentzFactor_pos A θ).ne').smul hvec
  rw [smul_smul, inv_mul_cancel₀ (lorentzFactor_pos A θ).ne', one_smul] at hquot
  refine hquot.congr' ?_
  filter_upwards [hr_div.eventually_gt_atTop 0] with t hrt
  rw [hypDir, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrt), mul_inv_rev, inv_inv,
    smul_smul, mul_assoc, mul_inv_cancel₀ hrt.ne', mul_one]

/-- Exact asymptotic Lorentz ray shift: `A • hypRay θ t` stays within bounded hyperbolic distance
of `hypRay (A • θ) (t + log (lorentzFactor A θ))` for all `t ≥ 0`. -/
theorem hypDist_smul_hypRay_bounded {m : ℕ} (A : LorentzGroup m) (θ : HypSphere m) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      hypDist (A • hypRay θ t) (hypRay (A • θ) (t + Real.log (lorentzFactor A θ))) ≤ C := by
  set lam : ℝ := lorentzFactor A θ
  have hlam : 0 < lam := lorentzFactor_pos A θ
  set vP : ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
    (1, ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))))
  set vM : ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
    (1, -((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))))
  set w : ℝ × EuclideanSpace ℝ (Fin (m + 1)) := A (1, -(θ : EuclideanSpace ℝ (Fin (m + 1))))
  set K : ℝ := 1 + (lam⁻¹ / 4) * |lorentzForm w vM|
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (lam⁻¹ / 4) * |lorentzForm w vM| := by positivity
    dsimp only [K]
    linarith
  refine ⟨Real.arcosh K, fun t ht ↦ ?_⟩
  have hcosh_le : Real.cosh (hypDist (A • hypRay θ t) (hypRay (A • θ) (t + Real.log lam))) ≤ K := by
    rw [cosh_hypDist, hypLift_smul, hypLift_hypRay, hypLift_hypRay]
    have hsplit1 : ((Real.cosh t : ℝ), Real.sinh t • (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
        (Real.exp t / 2) • ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1)))) +
        (Real.exp (-t) / 2) • ((1 : ℝ), -(θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
      refine Prod.ext ?_ ?_
      · simp [Real.cosh_eq]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_neg, Real.sinh_eq]
        rw [← sub_eq_add_neg, ← sub_smul]
        congr 1; ring
    have hA1 : A ((Real.cosh t : ℝ), Real.sinh t • (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
        (lam * Real.exp t / 2) • vP + (Real.exp (-t) / 2) • w := by
      rw [hsplit1, map_add, map_smul, map_smul, lorentz_apply_null A θ, smul_smul]
      congr 1
      congr 1
      ring
    have hexpP : Real.exp (t + Real.log lam) = lam * Real.exp t := by
      rw [Real.exp_add, Real.exp_log hlam, mul_comm]
    have hexpM : Real.exp (-(t + Real.log lam)) = lam⁻¹ * Real.exp (-t) := by
      rw [neg_add, Real.exp_add, show Real.exp (-Real.log lam) = lam⁻¹ by
        rw [Real.exp_neg, Real.exp_log hlam], mul_comm]
    have hsplit2 : ((Real.cosh (t + Real.log lam) : ℝ),
        Real.sinh (t + Real.log lam) •
          ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) =
        (lam * Real.exp t / 2) • vP + (lam⁻¹ * Real.exp (-t) / 2) • vM := by
      refine Prod.ext ?_ ?_
      · rw [Real.cosh_eq, hexpP, hexpM]
        simp only [Prod.fst_add, Prod.smul_fst, vP, vM, smul_eq_mul, mul_one]
        ring
      · rw [Real.sinh_eq, hexpP, hexpM]
        simp only [Prod.snd_add, Prod.smul_snd, smul_neg, vP, vM]
        rw [← sub_eq_add_neg, ← sub_smul]
        congr 1; ring
    have hPP : lorentzForm vP vP = 0 := by
      rw [lorentzForm_apply]
      simp only [vP, real_inner_self_eq_norm_sq, hypSphere_norm]
      norm_num
    have hPM : lorentzForm vP vM = -2 := by
      rw [lorentzForm_apply]
      simp only [vP, vM, inner_neg_right, real_inner_self_eq_norm_sq, hypSphere_norm]
      norm_num
    have hWP : lorentzForm w vP = -2 * lam⁻¹ := by
      have hvP : vP = lam⁻¹ • A (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
        rw [lorentz_apply_null A θ, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
      rw [hvP, map_smul, smul_eq_mul, A.map_lorentzForm]
      have h1 : lorentzForm ((1 : ℝ), -(θ : EuclideanSpace ℝ (Fin (m + 1))))
          ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1)))) = -2 := by
        rw [lorentzForm_apply]
        simp only [inner_neg_left, real_inner_self_eq_norm_sq, hypSphere_norm]
        norm_num
      rw [h1]; ring
    simp only [hA1, hsplit2, map_add, map_smul, add_apply, smul_apply, hPP, hPM, hWP,
      smul_eq_mul, mul_zero, zero_add]
    have hcancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcancel2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by
      rw [← Real.exp_add]; ring_nf
    have hval : -(lam * Real.exp t / 2 * (Real.exp (-t) / 2 * (-2 * lam⁻¹)) +
        lam⁻¹ * Real.exp (-t) / 2 *
          (lam * Real.exp t / 2 * -2 + Real.exp (-t) / 2 * lorentzForm w vM)) =
        1 - (lam⁻¹ * Real.exp (-(2 * t)) / 4) * lorentzForm w vM := by
      calc _ = (lam * lam⁻¹) * (Real.exp t * Real.exp (-t)) -
              lam⁻¹ * (Real.exp (-t) * Real.exp (-t)) / 4 * lorentzForm w vM := by ring
        _ = 1 - (lam⁻¹ * Real.exp (-(2 * t)) / 4) * lorentzForm w vM := by
              rw [mul_inv_cancel₀ hlam.ne', hcancel, hcancel2]; ring
    rw [hval]
    have hexp_le : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hterm : -(lam⁻¹ * Real.exp (-(2 * t)) / 4 * lorentzForm w vM) ≤
        (lam⁻¹ / 4) * |lorentzForm w vM| := by
      have h1 : -(lorentzForm w vM) ≤ |lorentzForm w vM| := neg_le_abs _
      have h2 : 0 ≤ lam⁻¹ * Real.exp (-(2 * t)) / 4 := by positivity
      calc -(lam⁻¹ * Real.exp (-(2 * t)) / 4 * lorentzForm w vM)
          = (lam⁻¹ * Real.exp (-(2 * t)) / 4) * (-(lorentzForm w vM)) := by ring
        _ ≤ (lam⁻¹ * Real.exp (-(2 * t)) / 4) * |lorentzForm w vM| :=
            mul_le_mul_of_nonneg_left h1 h2
        _ ≤ (lam⁻¹ / 4) * |lorentzForm w vM| := by
            have : lam⁻¹ * Real.exp (-(2 * t)) / 4 ≤ lam⁻¹ / 4 := by
              have := mul_le_mul_of_nonneg_left hexp_le (inv_pos.mpr hlam).le
              linarith
            exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    dsimp only [K]
    linarith
  have h1 := (Real.arcosh_le_arcosh (Real.cosh_pos _) (by linarith)).mpr hcosh_le
  rwa [Real.arcosh_cosh (hypDist_nonneg _ _)] at h1

/-! ### Part 5: Boundary Map and Equivariant Boundary Homeomorphism -/

/-- A map `f : HypSpace m → HypSpace m` is `K`-bi-Lipschitz with constant `K ≥ 1`. -/
def IsHypBiLipschitz {m : ℕ} (K : ℝ) (f : HypSpace m → HypSpace m) : Prop :=
  1 ≤ K ∧ ∀ x y : HypSpace m,
    K⁻¹ * hypDist x y ≤ hypDist (f x) (f y) ∧ hypDist (f x) (f y) ≤ K * hypDist x y

/-- Uniform Cauchy bound for `hypDir (f (hypRay θ T))` when `f` is `K`-bi-Lipschitz and fixes
`hypOrigin m`. -/
private theorem hypDir_cauchy_of_fix_origin {m : ℕ} {K : ℝ} {f : HypSpace m → HypSpace m}
    (hf : IsHypBiLipschitz K f) (h0 : f (hypOrigin m) = hypOrigin m)
    (θ : HypSphere m) {T₁ T₂ : ℝ} (hT₁ : K * morseConst K < T₁) (hT₁₂ : T₁ ≤ T₂) :
    ‖hypDir (f (hypRay θ T₁)) - hypDir (f (hypRay θ T₂))‖ ≤
      Real.sqrt (2 * Real.cosh (morseConst K)) / Real.sinh (K⁻¹ * T₁ - morseConst K) := by
  have hK : 1 ≤ K := hf.1
  have hM : 0 < morseConst K := morseConst_pos hK
  have hT₁_pos : 0 < T₁ := lt_trans (mul_pos (by linarith) hM) hT₁
  have hT₂_pos : 0 < T₂ := lt_of_lt_of_le hT₁_pos hT₁₂
  set L : ℝ := hypDist (hypOrigin m) (f (hypRay θ T₂))
  have hL_ge : K⁻¹ * T₂ ≤ L := by
    have h := (hf.2 (hypOrigin m) (hypRay θ T₂)).1
    rwa [h0, hypDist_hypOrigin_hypRay θ hT₂_pos.le] at h
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos (inv_pos.mpr (by linarith)) hT₂_pos) hL_ge
  obtain ⟨A, hA0, hAT₂⟩ :=
    exists_lorentzGroup_axisGeod_segment (hypOrigin m) (f (hypRay θ T₂))
  rw [axisGeod_zero] at hA0
  obtain ⟨U, hU⟩ := exists_ofOrthogonal_of_smul_hypOrigin hA0
  set c : ℝ → HypSpace m := fun t ↦ A • f (hypRay θ t)
  have hf_cont : Continuous f :=
    continuous_of_hypDist_lipschitz (by linarith) fun x y ↦ (hf.2 x y).2
  have hc_cont : ContinuousOn c (Set.Icc 0 T₂) :=
    ((A.toIsom.continuous.comp (hf_cont.comp (continuous_hypRay_snd θ))).congr fun t ↦
      LorentzGroup.toIsom_apply A (f (hypRay θ t))).continuousOn
  have hc0 : c 0 = axisGeod m 0 := by simp [c, h0, hA0]
  have hcT₂ : c T₂ = axisGeod m L := hAT₂
  have hc_bilip : ∀ s ∈ Set.Icc 0 T₂, ∀ t ∈ Set.Icc 0 T₂,
      K⁻¹ * |s - t| ≤ hypDist (c s) (c t) ∧ hypDist (c s) (c t) ≤ K * |s - t| := by
    intro s _ t _
    simpa only [c, hypDist_smul, hypDist_hypRay] using hf.2 (hypRay θ s) (hypRay θ t)
  have hT₁_mem : T₁ ∈ Set.Icc 0 T₂ := ⟨hT₁_pos.le, hT₁₂⟩
  have hmorse : hypDist (c T₁) (axisGeod m (axisParam (c T₁))) ≤ morseConst K :=
    morse_axis_excursion hK hc_cont hc0 hcT₂ hc_bilip hT₁_mem
  have hs_pos : 0 < axisParam (c T₁) :=
    axisParam_pos_of_gt_mul_morseConst hK hL_pos hc_cont hc0 hcT₂ hc_bilip hT₁ hT₁₂
  set s : ℝ := axisParam (c T₁)
  have hd_cT₁ : K⁻¹ * T₁ ≤ hypDist (hypOrigin m) (c T₁) := by
    have h := (hc_bilip 0 ⟨le_rfl, hT₂_pos.le⟩ T₁ hT₁_mem).1
    rwa [hc0, axisGeod_zero, zero_sub, abs_neg, abs_of_pos hT₁_pos] at h
  have hgap : 0 < K⁻¹ * T₁ - morseConst K := by
    have h1 := mul_lt_mul_of_pos_left hT₁ (inv_pos.mpr (by linarith : (0 : ℝ) < K))
    rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at h1
    linarith
  have hs_ge : K⁻¹ * T₁ - morseConst K ≤ s := by
    have htri := hypDist_triangle (hypOrigin m) (axisGeod m s) (c T₁)
    have hax : hypDist (hypOrigin m) (axisGeod m s) = s :=
      hypDist_hypOrigin_hypRay (axisDir m) hs_pos.le
    rw [hypDist_comm (axisGeod m s) (c T₁), hax] at htri
    linarith
  have hcT₁_ne : c T₁ ≠ hypOrigin m := fun hEq ↦ by
    rw [hEq, hypDist_self] at hd_cT₁
    linarith [mul_pos (inv_pos.mpr (by linarith : (0 : ℝ) < K)) hT₁_pos]
  have hax_ne : axisGeod m s ≠ hypOrigin m := fun hEq ↦ by
    have := hypDist_hypOrigin_hypRay (axisDir m) hs_pos.le
    change hypDist (hypOrigin m) (axisGeod m s) = s at this
    rw [hEq, hypDist_self] at this
    linarith
  have hdir_eq : hypDir (c T₂) = hypDir (axisGeod m s) := by
    rw [hcT₂, axisGeod, axisGeod, hypDir_hypRay (axisDir m) hL_pos,
      hypDir_hypRay (axisDir m) hs_pos]
  have hangle := norm_sq_hypDir_sub_le hcT₁_ne hax_ne
  rw [← hdir_eq] at hangle
  have hnorm_U : ‖hypDir (f (hypRay θ T₁)) - hypDir (f (hypRay θ T₂))‖ =
      ‖hypDir (c T₁) - hypDir (c T₂)‖ := by
    simp only [c, hU, hypDir_ofOrthogonal_smul, ← map_sub, U.norm_map]
  rw [hnorm_U]
  set sh := Real.sinh (K⁻¹ * T₁ - morseConst K)
  have hsh_pos : 0 < sh := Real.sinh_pos_iff.mpr hgap
  have hsq_le : ‖hypDir (c T₁) - hypDir (c T₂)‖ ^ 2 ≤
      (Real.sqrt (2 * Real.cosh (morseConst K)) / sh) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    refine hangle.trans ?_
    have hc_le : Real.cosh (hypDist (c T₁) (axisGeod m s)) ≤ Real.cosh (morseConst K) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (hypDist_nonneg _ _), abs_of_nonneg hM.le]
      exact hmorse
    have hs1 : sh ≤ Real.sinh (hypDist (hypOrigin m) (c T₁)) :=
      Real.sinh_le_sinh.mpr (by linarith)
    have hs2 : sh ≤ Real.sinh (hypDist (hypOrigin m) (axisGeod m s)) := by
      have : hypDist (hypOrigin m) (axisGeod m s) = s :=
        hypDist_hypOrigin_hypRay (axisDir m) hs_pos.le
      rw [this]
      exact Real.sinh_le_sinh.mpr hs_ge
    have hden : sh ^ 2 ≤ Real.sinh (hypDist (hypOrigin m) (c T₁)) *
        Real.sinh (hypDist (hypOrigin m) (axisGeod m s)) := by
      rw [sq]
      exact mul_le_mul hs1 hs2 hsh_pos.le (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _))
    exact div_le_div₀ (by positivity) (by linarith) (pow_pos hsh_pos 2) hden
  have hr_nn : 0 ≤ Real.sqrt (2 * Real.cosh (morseConst K)) / sh := by positivity
  nlinarith [norm_nonneg (hypDir (c T₁) - hypDir (c T₂))]

/-- Existence and continuity of the boundary map for a `K`-bi-Lipschitz map fixing `hypOrigin m`.
-/
private theorem exists_boundaryLimit_of_fix_origin {m : ℕ} {K : ℝ} {f : HypSpace m → HypSpace m}
    (hf : IsHypBiLipschitz K f) (h0 : f (hypOrigin m) = hypOrigin m) :
    ∃ φ : HypSphere m → HypSphere m, Continuous φ ∧
      ∀ θ : HypSphere m,
        Tendsto (fun t ↦ hypDir (f (hypRay θ t))) atTop
          (𝓝 ((φ θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hK : 1 ≤ K := hf.1
  have hM : 0 < morseConst K := morseConst_pos hK
  have hbound_zero : Tendsto (fun T : ℝ ↦
      Real.sqrt (2 * Real.cosh (morseConst K)) / Real.sinh (K⁻¹ * T - morseConst K))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun T : ℝ ↦ K⁻¹ * T - morseConst K) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-morseConst K)
        (Tendsto.const_mul_atTop (inv_pos.mpr (by linarith)) tendsto_id))
    exact tendsto_const_nhds.div_atTop (tendsto_sinh_atTop.comp harg)
  have hlim_ex : ∀ θ : HypSphere m, ∃ u : EuclideanSpace ℝ (Fin (m + 1)),
      Tendsto (fun t ↦ hypDir (f (hypRay θ t))) atTop (𝓝 u) ∧ ‖u‖ = 1 := by
    intro θ
    have hcauchy : CauchySeq (fun t : ℝ ↦ hypDir (f (hypRay θ t))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hbound_zero) ε hε
      refine ⟨max (K * morseConst K + 1) T₀, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have ht₁_gt : K * morseConst K < t₁ := by linarith [le_max_left (K * morseConst K + 1) T₀]
      have ht₂_gt : K * morseConst K < t₂ := by linarith [le_max_left (K * morseConst K + 1) T₀]
      rcases le_total t₁ t₂ with h12 | h21
      · have hbd := hypDir_cauchy_of_fix_origin hf h0 θ ht₁_gt h12
        have hlt := hT₀ t₁ ((le_max_right _ _).trans ht₁)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
          have : 0 < K⁻¹ * t₁ - morseConst K := by
            have := mul_lt_mul_of_pos_left ht₁_gt (inv_pos.mpr (by linarith : (0 : ℝ) < K))
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at this
            linarith
          have : 0 < Real.sinh (K⁻¹ * t₁ - morseConst K) := Real.sinh_pos_iff.mpr this
          positivity)] at hlt
        rw [dist_eq_norm]
        exact hbd.trans_lt hlt
      · have hbd := hypDir_cauchy_of_fix_origin hf h0 θ ht₂_gt h21
        have hlt := hT₀ t₂ ((le_max_right _ _).trans ht₂)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
          have : 0 < K⁻¹ * t₂ - morseConst K := by
            have := mul_lt_mul_of_pos_left ht₂_gt (inv_pos.mpr (by linarith : (0 : ℝ) < K))
            rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at this
            linarith
          have : 0 < Real.sinh (K⁻¹ * t₂ - morseConst K) := Real.sinh_pos_iff.mpr this
          positivity)] at hlt
        rw [dist_comm, dist_eq_norm]
        exact hbd.trans_lt hlt
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hnorm : ‖u‖ = 1 := by
      have h1 : Tendsto (fun t ↦ ‖hypDir (f (hypRay θ t))‖) atTop (𝓝 ‖u‖) := hu.norm
      have h2 : Tendsto (fun t ↦ ‖hypDir (f (hypRay θ t))‖) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        symm
        apply norm_hypDir
        intro hEq
        have hlow := (hf.2 (hypOrigin m) (hypRay θ t)).1
        rw [h0, hEq, hypDist_self, hypDist_hypOrigin_hypRay θ ht.le] at hlow
        linarith [mul_pos (inv_pos.mpr (by linarith : (0 : ℝ) < K)) ht]
      exact tendsto_nhds_unique h1 h2
    exact ⟨u, hu, hnorm⟩
  choose u hu_lim hu_norm using hlim_ex
  let φ : HypSphere m → HypSphere m := fun θ ↦ ⟨u θ, mem_sphere_zero_iff_norm.mpr (hu_norm θ)⟩
  have hunif : TendstoUniformly (fun T θ ↦ hypDir (f (hypRay θ T))) u atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hbound_zero) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop (max (K * morseConst K + 1) T₀)] with T hT θ
    have hT_gt : K * morseConst K < T := by linarith [le_max_left (K * morseConst K + 1) T₀]
    have hle : ‖hypDir (f (hypRay θ T)) - u θ‖ ≤
        Real.sqrt (2 * Real.cosh (morseConst K)) / Real.sinh (K⁻¹ * T - morseConst K) := by
      have hlim : Tendsto (fun T₂ ↦ ‖hypDir (f (hypRay θ T)) - hypDir (f (hypRay θ T₂))‖)
          atTop (𝓝 ‖hypDir (f (hypRay θ T)) - u θ‖) :=
        (tendsto_const_nhds.sub (hu_lim θ)).norm
      exact le_of_tendsto hlim (by
        filter_upwards [eventually_ge_atTop T] with T₂ hT₂
        exact hypDir_cauchy_of_fix_origin hf h0 θ hT_gt hT₂)
    have hlt := hT₀ T ((le_max_right _ _).trans hT)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have : 0 < K⁻¹ * T - morseConst K := by
        have := mul_lt_mul_of_pos_left hT_gt (inv_pos.mpr (by linarith : (0 : ℝ) < K))
        rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at this
        linarith
      have : 0 < Real.sinh (K⁻¹ * T - morseConst K) := Real.sinh_pos_iff.mpr this
      positivity)] at hlt
    rw [dist_comm, dist_eq_norm]
    linarith
  have hf_cont : Continuous f :=
    continuous_of_hypDist_lipschitz (by linarith) fun x y ↦ (hf.2 x y).2
  have hu_cont : Continuous u := by
    refine hunif.continuous (Filter.Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hvec : Continuous (fun θ : HypSphere m ↦ (f (hypRay θ T)).ofWithMetric) :=
      WithMetric.continuous_ofWithMetric.comp (hf_cont.comp (continuous_hypRay_fst T))
    have hne : ∀ θ : HypSphere m, ‖(f (hypRay θ T)).ofWithMetric‖ ≠ 0 := by
      intro θ h0norm
      have hEq : f (hypRay θ T) = hypOrigin m :=
        WithMetric.ext ((norm_eq_zero.mp h0norm).trans (ofWithMetric_hypOrigin m).symm)
      have hlow := (hf.2 (hypOrigin m) (hypRay θ T)).1
      rw [h0, hEq, hypDist_self, hypDist_hypOrigin_hypRay θ hT.le] at hlow
      linarith [mul_pos (inv_pos.mpr (by linarith : (0 : ℝ) < K)) hT]
    exact (hvec.norm.inv₀ hne).smul hvec
  exact ⟨φ, hu_cont.subtype_mk _, hu_lim⟩

/-- Every `K`-bi-Lipschitz map `f : HypSpace m → HypSpace m` induces a continuous boundary map
`φ : HypSphere m → HypSphere m` giving the limit of `hypDir (f (hypRay θ t))` as `t → ∞`. -/
theorem exists_boundaryLimit {m : ℕ} {K : ℝ} {f : HypSpace m → HypSpace m}
    (hf : IsHypBiLipschitz K f) :
    ∃ φ : HypSphere m → HypSphere m, Continuous φ ∧
      ∀ θ : HypSphere m,
        Tendsto (fun t ↦ hypDir (f (hypRay θ t))) atTop
          (𝓝 ((φ θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
  obtain ⟨B, hB⟩ := LorentzGroup.exists_smul_hypOrigin_eq (f (hypOrigin m))
  let g : HypSpace m → HypSpace m := fun x ↦ B⁻¹ • f x
  have hg : IsHypBiLipschitz K g := ⟨hf.1, fun x y ↦ by simpa [g, hypDist_smul] using hf.2 x y⟩
  have hg0 : g (hypOrigin m) = hypOrigin m := by simp [g, ← hB]
  obtain ⟨ψ, hψ_cont, hψ_lim⟩ := exists_boundaryLimit_of_fix_origin hg hg0
  refine ⟨fun θ ↦ B • ψ θ, (continuous_lorentzGroup_smul_sphere B).comp hψ_cont, fun θ ↦ ?_⟩
  have hdiv : Tendsto (fun t ↦ hypDist (hypOrigin m) (g (hypRay θ t))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop (inv_pos.mpr (by linarith [hf.1])) tendsto_id)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := (hg.2 (hypOrigin m) (hypRay θ t)).1
    rwa [hg0, hypDist_hypOrigin_hypRay θ ht] at h
  have h := tendsto_hypDir_smul B hdiv (hψ_lim θ)
  exact h.congr fun t ↦ by simp [g]

/-- The continuous boundary map `∂f : HypSphere m → HypSphere m` induced by a bi-Lipschitz map
`f : HypSpace m → HypSpace m`. -/
def boundaryMap {m : ℕ} (f : HypSpace m → HypSpace m) (hf : ∃ K, IsHypBiLipschitz K f) :
    HypSphere m → HypSphere m :=
  Classical.choose (exists_boundaryLimit (Classical.choose_spec hf))

theorem continuous_boundaryMap {m : ℕ} (f : HypSpace m → HypSpace m)
    (hf : ∃ K, IsHypBiLipschitz K f) : Continuous (boundaryMap f hf) :=
  (Classical.choose_spec (exists_boundaryLimit (Classical.choose_spec hf))).1

theorem tendsto_hypDir_boundaryMap {m : ℕ} (f : HypSpace m → HypSpace m)
    (hf : ∃ K, IsHypBiLipschitz K f) (θ : HypSphere m) :
    Tendsto (fun t ↦ hypDir (f (hypRay θ t))) atTop
      (𝓝 ((boundaryMap f hf θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) :=
  (Classical.choose_spec (exists_boundaryLimit (Classical.choose_spec hf))).2 θ

theorem boundaryMap_eq_of_tendsto {m : ℕ} {f : HypSpace m → HypSpace m}
    (hf : ∃ K, IsHypBiLipschitz K f) {θ ψ : HypSphere m}
    (h : Tendsto (fun t ↦ hypDir (f (hypRay θ t))) atTop
      (𝓝 ((ψ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))))) :
    boundaryMap f hf θ = ψ :=
  Subtype.ext (tendsto_nhds_unique (tendsto_hypDir_boundaryMap f hf θ) h)

/-- Helper: divergence of `f (hypRay θ t)` from `hypOrigin m`. -/
private theorem tendsto_hypDist_map_hypRay_atTop {m : ℕ} {K : ℝ} {f : HypSpace m → HypSpace m}
    (hf : IsHypBiLipschitz K f) (θ : HypSphere m) :
    Tendsto (fun t ↦ hypDist (hypOrigin m) (f (hypRay θ t))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-hypDist (hypOrigin m) (f (hypOrigin m)))
      (Tendsto.const_mul_atTop (inv_pos.mpr (by linarith [hf.1])) tendsto_id))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 := (hf.2 (hypOrigin m) (hypRay θ t)).1
  rw [hypDist_hypOrigin_hypRay θ ht] at h1
  have htri := hypDist_triangle (f (hypOrigin m)) (hypOrigin m) (f (hypRay θ t))
  rw [hypDist_comm (f (hypOrigin m)) (hypOrigin m)] at htri
  dsimp only [id_eq]
  linarith

/-- Functoriality on the identity map. -/
theorem boundaryMap_id {m : ℕ} (hid : ∃ K, IsHypBiLipschitz K (id : HypSpace m → HypSpace m))
    (θ : HypSphere m) : boundaryMap id hid θ = θ := by
  apply boundaryMap_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hypDir_hypRay θ ht).symm

/-- Equivariance of the boundary map under intertwining Lorentz isometries. -/
theorem boundaryMap_equivariant {m : ℕ} {f : HypSpace m → HypSpace m}
    (hf : ∃ K, IsHypBiLipschitz K f) {A B : LorentzGroup m}
    (heq : ∀ x : HypSpace m, f (A • x) = B • f x) (θ : HypSphere m) :
    boundaryMap f hf (A • θ) = B • boundaryMap f hf θ := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨C, hC⟩ := hypDist_smul_hypRay_bounded A θ
  set s : ℝ := Real.log (lorentzFactor A θ)
  have hdist : ∀ᶠ t in atTop,
      hypDist (B • f (hypRay θ t)) (f (hypRay (A • θ) (t + s))) ≤ K * C := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← heq (hypRay θ t)]
    exact (hK.2 _ _).2.trans (mul_le_mul_of_nonneg_left (hC t ht) (by linarith [hK.1]))
  have hdiv : Tendsto (fun t ↦ hypDist (hypOrigin m) (B • f (hypRay θ t))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-hypDist (hypOrigin m) (B • hypOrigin m))
        (tendsto_hypDist_map_hypRay_atTop hK θ))
    filter_upwards with t
    have htri := hypDist_triangle (B • hypOrigin m) (hypOrigin m) (B • f (hypRay θ t))
    rw [hypDist_comm (B • hypOrigin m) (hypOrigin m)] at htri
    have heqB : hypDist (B • hypOrigin m) (B • f (hypRay θ t)) =
        hypDist (hypOrigin m) (f (hypRay θ t)) := hypDist_smul B _ _
    linarith
  have hBdir := tendsto_hypDir_smul B (tendsto_hypDist_map_hypRay_atTop hK θ)
    (tendsto_hypDir_boundaryMap f ⟨K, hK⟩ θ)
  have hshift : Tendsto (fun t ↦ hypDir (f (hypRay (A • θ) (t + s)))) atTop
      (𝓝 ((B • boundaryMap f ⟨K, hK⟩ θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) :=
    tendsto_hypDir_of_bounded_dist hdist hdiv hBdir
  have hlim2 : Tendsto (fun t ↦ hypDir (f (hypRay (A • θ) (t + s)))) atTop
      (𝓝 ((boundaryMap f ⟨K, hK⟩ (A • θ) : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) :=
    (tendsto_hypDir_boundaryMap f ⟨K, hK⟩ (A • θ)).comp
      (tendsto_atTop_add_const_right atTop s tendsto_id)
  exact Subtype.ext (tendsto_nhds_unique hlim2 hshift)

/-- Continuous closest-point parameter of `x : HypSpace m` along the ray `hypRay u`. -/
private def rayParam {m : ℕ} (x : HypSpace m) (u : HypSphere m) : ℝ :=
  Real.arsinh (⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ /
    Real.sqrt (hypTime x.ofWithMetric ^ 2 -
      ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ^ 2))

private theorem hypTime_sq_sub_inner_sq_pos {m : ℕ} (x : HypSpace m) (u : HypSphere m) :
    0 < hypTime x.ofWithMetric ^ 2 -
      ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ^ 2 := by
  have hcs : |⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ| ≤ ‖x.ofWithMetric‖ := by
    simpa [hypSphere_norm] using abs_real_inner_le_norm x.ofWithMetric (u : _)
  have hsq : ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ^ 2 ≤
      ‖x.ofWithMetric‖ ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ,
      norm_nonneg x.ofWithMetric]
  rw [hypTime_sq]
  linarith

private theorem rayParam_eq_axisParam {m : ℕ} (x : HypSpace m) (u : HypSphere m)
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hU : U (axisDir m : EuclideanSpace ℝ (Fin (m + 1))) = u) :
    rayParam x u = axisParam (ofOrthogonal U.symm • x) ∧
    hypDist x (hypRay u (rayParam x u)) =
      hypDist (ofOrthogonal U.symm • x)
        (axisGeod m (axisParam (ofOrthogonal U.symm • x))) := by
  have h0 : (ofOrthogonal U.symm • x).ofWithMetric 0 =
      ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := by
    rw [ofOrthogonal_smul]
    have h1 : (U.symm x.ofWithMetric) 0 =
        ⟪U.symm x.ofWithMetric, (axisDir m : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ := by
      simp [axisDir, EuclideanSpace.inner_single_right]
    rw [h1, ← U.inner_map_map, U.apply_symm_apply, hU]
  have hrad : axisRadius (ofOrthogonal U.symm • x) =
      Real.sqrt (hypTime x.ofWithMetric ^ 2 -
        ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ^ 2) := by
    have hsq1 : axisRadius (ofOrthogonal U.symm • x) ^ 2 =
        hypTime x.ofWithMetric ^ 2 -
          ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ^ 2 := by
      rw [axisRadius_sq, ← h0, hypTime_sq]
      have hnorm : ‖(ofOrthogonal U.symm • x).ofWithMetric‖ = ‖x.ofWithMetric‖ := by
        rw [ofOrthogonal_smul]
        exact U.symm.norm_map _
      have hsplit := norm_sq_split (ofOrthogonal U.symm • x).ofWithMetric
      rw [hnorm] at hsplit
      linarith
    rw [← Real.sqrt_sq (axisRadius_pos _).le, hsq1]
  have hpar : rayParam x u = axisParam (ofOrthogonal U.symm • x) := by
    rw [rayParam, axisParam, h0, hrad]
  refine ⟨hpar, ?_⟩
  rw [← hypDist_smul (ofOrthogonal U.symm), hpar]
  congr 1
  apply WithMetric.ext
  rw [ofOrthogonal_smul]
  simp only [axisGeod, hypRay, WithMetric.ofWithMetric_toWithMetric, map_smul, ← hU,
    U.symm_apply_apply]

/-- Morse ray stability: `f (hypRay θ t)` stays within uniform bounded hyperbolic distance of the
asymptotic ray `hypRay (boundaryMap f hf θ)` with parameter tending to `+∞`. -/
private theorem exists_ray_tracking {m : ℕ} {K : ℝ} {f : HypSpace m → HypSpace m}
    (hf : IsHypBiLipschitz K f) (θ : HypSphere m) :
    ∃ (C : ℝ) (s : ℝ → ℝ), Tendsto s atTop atTop ∧
      ∀ᶠ t in atTop, hypDist (f (hypRay θ t)) (hypRay (boundaryMap f ⟨K, hf⟩ θ) (s t)) ≤ C := by
  let _ := Classical.decEq (HypSpace m)
  obtain ⟨B, hB⟩ := LorentzGroup.exists_smul_hypOrigin_eq (f (hypOrigin m))
  let g : HypSpace m → HypSpace m := fun x ↦ B⁻¹ • f x
  have hg : IsHypBiLipschitz K g := ⟨hf.1, fun x y ↦ by simpa [g, hypDist_smul] using hf.2 x y⟩
  have hg0 : g (hypOrigin m) = hypOrigin m := by simp [g, ← hB]
  set ψ : HypSphere m := boundaryMap f ⟨K, hf⟩ θ
  set ψg : HypSphere m := B⁻¹ • ψ
  have hψg_lim : Tendsto (fun T ↦ hypDir (g (hypRay θ T))) atTop
      (𝓝 ((ψg : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) :=
    tendsto_hypDir_smul B⁻¹ (tendsto_hypDist_map_hypRay_atTop hf θ)
      (tendsto_hypDir_boundaryMap f ⟨K, hf⟩ θ)
  have hg_cont : Continuous g :=
    continuous_of_hypDist_lipschitz (by linarith [hf.1]) fun x y ↦ (hg.2 x y).2
  have hg_ne : ∀ T : ℝ, 0 < T → g (hypRay θ T) ≠ hypOrigin m := by
    intro T hT hEq
    have hlow := (hg.2 (hypOrigin m) (hypRay θ T)).1
    rw [hg0, hEq, hypDist_self, hypDist_hypOrigin_hypRay θ hT.le] at hlow
    linarith [mul_pos (inv_pos.mpr (by linarith [hf.1] : (0 : ℝ) < K)) hT]
  let uT : ℝ → HypSphere m := fun T ↦
    if hT : g (hypRay θ T) = hypOrigin m then ψg
    else ⟨hypDir (g (hypRay θ T)), mem_sphere_zero_iff_norm.mpr (norm_hypDir hT)⟩
  have hu_lim : Tendsto uT atTop (𝓝 ψg) := by
    rw [tendsto_subtype_rng]
    refine hψg_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [uT, hg_ne T hT]
  have hg_track : ∀ t > K * morseConst K,
      hypDist (g (hypRay θ t)) (hypRay ψg (rayParam (g (hypRay θ t)) ψg)) ≤ morseConst K ∧
      0 ≤ rayParam (g (hypRay θ t)) ψg := by
    intro t ht
    have ht_pos : 0 < t := lt_trans (mul_pos (by linarith [hf.1]) (morseConst_pos hf.1)) ht
    set x := g (hypRay θ t)
    have hinner : Continuous (fun u : HypSphere m ↦
        ⟪x.ofWithMetric, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) :=
      continuous_const.inner continuous_subtypeVal
    have hpar_cont : Continuous (fun u : HypSphere m ↦ rayParam x u) :=
      Real.continuous_arsinh.comp (hinner.div
        (Real.continuous_sqrt.comp (continuous_const.sub (hinner.pow 2)))
        fun u ↦ (Real.sqrt_pos.mpr (hypTime_sq_sub_inner_sq_pos x u)).ne')
    have hcont_dist : Continuous (fun u : HypSphere m ↦ hypDist x (hypRay u (rayParam x u))) := by
      have hray : Continuous (fun u : HypSphere m ↦ hypRay u (rayParam x u)) :=
        WithMetric.continuous_toWithMetric.comp
          ((Real.continuous_sinh.comp hpar_cont).smul continuous_subtypeVal)
      exact continuous_hypDist.comp (continuous_const.prodMk hray)
    have hboundT : ∀ T ≥ t,
        hypDist x (hypRay (uT T) (rayParam x (uT T))) ≤ morseConst K ∧
        0 < rayParam x (uT T) := by
      intro T hT
      have hT_pos : 0 < T := lt_of_lt_of_le ht_pos hT
      have hneT : g (hypRay θ T) ≠ hypOrigin m := hg_ne T hT_pos
      have huT_val : (uT T : EuclideanSpace ℝ (Fin (m + 1))) = hypDir (g (hypRay θ T)) := by
        simp [uT, hneT]
      obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero
        (show ‖(uT T : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 from hypSphere_norm (uT T))
      have hU_axis : U (axisDir m : EuclideanSpace ℝ (Fin (m + 1))) = uT T := hU
      set c : ℝ → HypSpace m := fun s ↦ ofOrthogonal U.symm • g (hypRay θ s)
      set L : ℝ := hypDist (hypOrigin m) (g (hypRay θ T))
      have hL_pos : 0 < L := by
        have hlow := (hg.2 (hypOrigin m) (hypRay θ T)).1
        rw [hg0, hypDist_hypOrigin_hypRay θ hT_pos.le] at hlow
        linarith [mul_pos (inv_pos.mpr (by linarith [hf.1] : (0 : ℝ) < K)) hT_pos]
      have hc_cont : ContinuousOn c (Set.Icc 0 T) :=
        (((ofOrthogonal U.symm).toIsom.continuous.comp
          (hg_cont.comp (continuous_hypRay_snd θ))).congr fun s ↦
            LorentzGroup.toIsom_apply (ofOrthogonal U.symm) (g (hypRay θ s))).continuousOn
      have hc0 : c 0 = axisGeod m 0 := by
        apply WithMetric.ext
        rw [axisGeod_zero, ofOrthogonal_smul, hypRay_zero, hg0, ofWithMetric_hypOrigin, map_zero]
      have hcT : c T = axisGeod m L := by
        apply WithMetric.ext
        rw [ofOrthogonal_smul]
        have hvec : (g (hypRay θ T)).ofWithMetric =
            Real.sinh L • (uT T : EuclideanSpace ℝ (Fin (m + 1))) := by
          rw [huT_val, hypDir, sinh_hypDist_hypOrigin, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦
              hneT (WithMetric.ext (h0.trans (ofWithMetric_hypOrigin m).symm))), one_smul]
        rw [hvec, map_smul, ← hU_axis, U.symm_apply_apply]
        simp [axisGeod, hypRay]
      have hc_bilip : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
          K⁻¹ * |s₁ - s₂| ≤ hypDist (c s₁) (c s₂) ∧ hypDist (c s₁) (c s₂) ≤ K * |s₁ - s₂| := by
        intro s₁ _ s₂ _
        simpa only [c, hypDist_smul, hypDist_hypRay] using hg.2 (hypRay θ s₁) (hypRay θ s₂)
      have hpar_eq := rayParam_eq_axisParam x (uT T) U hU_axis
      refine ⟨?_, ?_⟩
      · rw [hpar_eq.2]
        exact morse_axis_excursion hf.1 hc_cont hc0 hcT hc_bilip ⟨ht_pos.le, hT⟩
      · rw [hpar_eq.1]
        exact axisParam_pos_of_gt_mul_morseConst hf.1 hL_pos hc_cont hc0 hcT hc_bilip ht hT
    refine ⟨le_of_tendsto ((hcont_dist.tendsto ψg).comp hu_lim) ?_,
      ge_of_tendsto ((hpar_cont.tendsto ψg).comp hu_lim) ?_⟩
    · filter_upwards [eventually_ge_atTop t] with T hT
      exact (hboundT T hT).1
    · filter_upwards [eventually_ge_atTop t] with T hT
      exact (hboundT T hT).2.le
  obtain ⟨C₁, hC₁⟩ := hypDist_smul_hypRay_bounded B ψg
  set shift : ℝ := Real.log (lorentzFactor B ψg)
  refine ⟨morseConst K + C₁, fun t ↦ rayParam (g (hypRay θ t)) ψg + shift, ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-morseConst K + shift)
        (Tendsto.const_mul_atTop (inv_pos.mpr (by linarith [hf.1])) tendsto_id))
    filter_upwards [eventually_gt_atTop (K * morseConst K)] with t ht
    have ht_pos : 0 < t := lt_trans (mul_pos (by linarith [hf.1]) (morseConst_pos hf.1)) ht
    obtain ⟨hdist_t, hpar_nn⟩ := hg_track t ht
    have hlow : K⁻¹ * t ≤ hypDist (hypOrigin m) (g (hypRay θ t)) := by
      have h := (hg.2 (hypOrigin m) (hypRay θ t)).1
      rwa [hg0, hypDist_hypOrigin_hypRay θ ht_pos.le] at h
    have htri := hypDist_triangle (hypOrigin m)
      (hypRay ψg (rayParam (g (hypRay θ t)) ψg)) (g (hypRay θ t))
    rw [hypDist_comm (hypRay ψg _) (g (hypRay θ t)),
      hypDist_hypOrigin_hypRay ψg hpar_nn] at htri
    dsimp only [id_eq]
    linarith
  · filter_upwards [eventually_gt_atTop (K * morseConst K)] with t ht
    obtain ⟨hdist_t, hpar_nn⟩ := hg_track t ht
    have hBf : B • g (hypRay θ t) = f (hypRay θ t) := by simp [g]
    have hBψ : B • ψg = ψ := by simp [ψg]
    calc hypDist (f (hypRay θ t)) (hypRay ψ (rayParam (g (hypRay θ t)) ψg + shift))
        ≤ hypDist (f (hypRay θ t)) (B • hypRay ψg (rayParam (g (hypRay θ t)) ψg)) +
            hypDist (B • hypRay ψg (rayParam (g (hypRay θ t)) ψg))
              (hypRay (B • ψg) (rayParam (g (hypRay θ t)) ψg + shift)) := by
            rw [hBψ]
            exact hypDist_triangle _ _ _
      _ ≤ morseConst K + C₁ := by
            rw [← hBf, hypDist_smul]
            exact add_le_add hdist_t (hC₁ _ hpar_nn)

/-- Functoriality of the boundary map under composition of bi-Lipschitz maps. -/
theorem boundaryMap_comp {m : ℕ} {f₁ f₂ : HypSpace m → HypSpace m}
    (hf₁ : ∃ K₁, IsHypBiLipschitz K₁ f₁) (hf₂ : ∃ K₂, IsHypBiLipschitz K₂ f₂)
    (hcomp : ∃ K, IsHypBiLipschitz K (f₂ ∘ f₁)) (θ : HypSphere m) :
    boundaryMap (f₂ ∘ f₁) hcomp θ = boundaryMap f₂ hf₂ (boundaryMap f₁ hf₁ θ) := by
  obtain ⟨K₁, hK₁⟩ := hf₁
  obtain ⟨K₂, hK₂⟩ := hf₂
  obtain ⟨C, s, hs_div, htrack⟩ := exists_ray_tracking hK₁ θ
  set ψ := boundaryMap f₁ ⟨K₁, hK₁⟩ θ
  have hdist : ∀ᶠ t in atTop,
      hypDist (f₂ (f₁ (hypRay θ t))) (f₂ (hypRay ψ (s t))) ≤ K₂ * C := by
    filter_upwards [htrack] with t ht
    exact (hK₂.2 _ _).2.trans (mul_le_mul_of_nonneg_left ht (by linarith [hK₂.1]))
  have hdiv : Tendsto (fun t ↦ hypDist (hypOrigin m) (f₂ (f₁ (hypRay θ t)))) atTop atTop := by
    obtain ⟨K, hK⟩ := hcomp
    exact tendsto_hypDist_map_hypRay_atTop hK θ
  have hlim1 : Tendsto (fun t ↦ hypDir (f₂ (hypRay ψ (s t)))) atTop
      (𝓝 ((boundaryMap f₂ ⟨K₂, hK₂⟩ ψ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) :=
    (tendsto_hypDir_boundaryMap f₂ ⟨K₂, hK₂⟩ ψ).comp hs_div
  have hlim2 : Tendsto (fun t ↦ hypDir (f₂ (hypRay ψ (s t)))) atTop
      (𝓝 ((boundaryMap (f₂ ∘ f₁) hcomp θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) :=
    tendsto_hypDir_of_bounded_dist hdist hdiv (tendsto_hypDir_boundaryMap (f₂ ∘ f₁) hcomp θ)
  exact Subtype.ext (tendsto_nhds_unique hlim2 hlim1)

/-- Any bi-Lipschitz homeomorphism `f : HypSpace m ≃ₜ HypSpace m` induces an equivariant boundary
homeomorphism `∂f : HypSphere m ≃ₜ HypSphere m`. -/
def boundaryHomeomorph {m : ℕ} (f : HypSpace m ≃ₜ HypSpace m) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ x y : HypSpace m, hypDist (f x) (f y) ≤ K * hypDist x y)
    (hf_symm : ∀ x y : HypSpace m, hypDist (f.symm x) (f.symm y) ≤ K * hypDist x y) :
    HypSphere m ≃ₜ HypSphere m :=
  have hbilip : ∃ K', IsHypBiLipschitz K' f := ⟨K, hK, fun x y ↦ ⟨by
    have h := hf_symm (f x) (f y)
    rw [f.symm_apply_apply, f.symm_apply_apply] at h
    have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr (by linarith : (0 : ℝ) < K)).le
    rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at h1, hf x y⟩⟩
  have hbilip_symm : ∃ K', IsHypBiLipschitz K' f.symm := ⟨K, hK, fun x y ↦ ⟨by
    have h := hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply] at h
    have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr (by linarith : (0 : ℝ) < K)).le
    rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at h1, hf_symm x y⟩⟩
  have hid : ∃ K', IsHypBiLipschitz K' (id : HypSpace m → HypSpace m) :=
    ⟨1, le_rfl, fun x y ↦ by simp⟩
  { toFun := boundaryMap f hbilip
    invFun := boundaryMap f.symm hbilip_symm
    left_inv := fun θ ↦ by
      have hcomp : (f.symm ∘ f : HypSpace m → HypSpace m) = id := funext f.symm_apply_apply
      have h1 := boundaryMap_comp hbilip hbilip_symm (hcomp.symm ▸ hid) θ
      rw [← h1]
      simpa [hcomp] using boundaryMap_id hid θ
    right_inv := fun θ ↦ by
      have hcomp : (f ∘ f.symm : HypSpace m → HypSpace m) = id := funext f.apply_symm_apply
      have h1 := boundaryMap_comp hbilip_symm hbilip (hcomp.symm ▸ hid) θ
      rw [← h1]
      simpa [hcomp] using boundaryMap_id hid θ
    continuous_toFun := continuous_boundaryMap f hbilip
    continuous_invFun := continuous_boundaryMap f.symm hbilip_symm }

/-- Equivariance of `boundaryHomeomorph`: if `f (A • x) = B • f x` for all `x`, then
`∂f (A • θ) = B • ∂f θ` for all `θ ∈ HypSphere m`. -/
theorem boundaryHomeomorph_equivariant {m : ℕ} (f : HypSpace m ≃ₜ HypSpace m) {K : ℝ} (hK : 1 ≤ K)
    (hf : ∀ x y : HypSpace m, hypDist (f x) (f y) ≤ K * hypDist x y)
    (hf_symm : ∀ x y : HypSpace m, hypDist (f.symm x) (f.symm y) ≤ K * hypDist x y)
    {A B : LorentzGroup m} (heq : ∀ x : HypSpace m, f (A • x) = B • f x) (θ : HypSphere m) :
    boundaryHomeomorph f hK hf hf_symm (A • θ) = B • boundaryHomeomorph f hK hf hf_symm θ := by
  have hbilip : ∃ K', IsHypBiLipschitz K' f := ⟨K, hK, fun x y ↦ ⟨by
    have h := hf_symm (f x) (f y)
    rw [f.symm_apply_apply, f.symm_apply_apply] at h
    have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr (by linarith : (0 : ℝ) < K)).le
    rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at h1, hf x y⟩⟩
  exact boundaryMap_equivariant hbilip heq θ

end TauCeti.Mostow

end
