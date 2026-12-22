module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.LocalConstancy
public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.LoomisWhitney

import Mathlib.Analysis.Calculus.Taylor

/-!
# Model Phase Geometry, Parabolic Rescaling, Cap Affine Maps, and Partial Tilings

Under standard Lean axioms, geometric and scaling primitives for the Bourgain–Demeter
induction-on-dimension proof of
separable $C^2 \oplus C^3$ decoupling:

* Model phases $\varphi(x_0, x') = \eta(x_0) + \frac{1}{2} \sum_{j = 1}^k \sigma_j x_j^2$ with
  global $C^2(\mathbb{R})$ curves $\eta$ (`IsModelCurve`) and sign tuples $\sigma_j \in \{\pm 1\}$
  (`IsSignTuple`), gradients, tangent normal vectors, and sharp second-order Taylor bounds.
* Exact parabolic rescaling (`parabolicRescaleCurve`, `sepC2ParabRescCLE`) preserving
  `IsModelCurve` parameters $(M, c_\eta)$ identically.
* Cap-aligned affine maps (`capAffineCLE`) and their adjoints mapping unit lattice cubes into
  infinite tubes (`infTube`) around `modelUnitNormal`.
* Partial cube tilings (`IsPartialCubeTiling`), cube-intersection volume packing, trivial Hölder
  decoupling, and two-level repartitioning.

## Main declarations

* Model curves, signs, phases, gradients, and normals:
  `MeasureTheory.IsModelCurve`, `MeasureTheory.isModelCurve_iff`,
  `MeasureTheory.isModelCurve_half_sq`, `MeasureTheory.not_isModelCurve_zero`,
  `MeasureTheory.IsSignTuple`, `MeasureTheory.isSignTuple_iff`,
  `MeasureTheory.isSignTuple_const_one`, `MeasureTheory.not_isSignTuple_const_zero`,
  `MeasureTheory.modelPhase`, `MeasureTheory.modelPhase_def`,
  `MeasureTheory.modelGrad`, `MeasureTheory.modelRawNormal`, `MeasureTheory.modelUnitNormal`,
  `MeasureTheory.modelCurve_deriv_bounds`, `MeasureTheory.modelCurve_taylor_bounds`,
  `MeasureTheory.abs_modelPhase_taylor_error_le`.
* Parabolic rescaling:
  `MeasureTheory.parabolicRescaleCurve`, `MeasureTheory.parabolicRescaleCurve_def`,
  `MeasureTheory.parabolicRescaleCurve_isModelCurve`, `MeasureTheory.sepC2ParabRescCLE`,
  `MeasureTheory.graphPoint`, `MeasureTheory.parabolicRescale_phase_identity`,
  `MeasureTheory.tsupport_fourier_parabolicRescale_subset`.
* Cap-aligned affine maps and dual tubes:
  `MeasureTheory.capAffineCLE`, `MeasureTheory.adjointCLE_capAffineCLE_apply`,
  `MeasureTheory.det_capAffineCLE`, `MeasureTheory.capAffineCLE_maps_cap_into_unitCube`,
  `MeasureTheory.dualBox_subset_infTube`.
* Partial cube tilings and decoupling tree utilities:
  `MeasureTheory.IsPartialCubeTiling`, `MeasureTheory.isPartialCubeTiling_iff`,
  `MeasureTheory.isPartialCubeTiling_singleton_zero`,
  `MeasureTheory.not_isPartialCubeTiling_of_nonpos`,
  `MeasureTheory.not_isPartialCubeTiling_outside`,
  `MeasureTheory.IsPartialCubeTiling.card_le_four_div_pow`,
  `MeasureTheory.IsPartialCubeTiling.card_filter_inter_cube_le`,
  `MeasureTheory.hypersurfaceDecouplingBound_trivial`,
  `MeasureTheory.hypersurfaceDecouplingBound_repartition`,
  `MeasureTheory.hypersurfaceDecouplingBound_of_subset`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 1: Model Phases, Gradients, Normals, and Taylor Estimates -/

section ModelPhase

/-- Global $C^2(\mathbb{R})$ model curve with $\eta(0) = \eta'(0) = 0$ and uniform convexity
$c_\eta \le \eta''(t) \le M$ for all $t \in \mathbb{R}$. -/
def IsModelCurve (η : ℝ → ℝ) (M c_eta : ℝ) : Prop :=
  0 ≤ M ∧ 0 < c_eta ∧ ContDiff ℝ 2 η ∧ η 0 = 0 ∧ deriv η 0 = 0 ∧
    ∀ t : ℝ, c_eta ≤ iteratedDeriv 2 η t ∧ iteratedDeriv 2 η t ≤ M

/-- Definitional characterization of `IsModelCurve η M c_eta`. -/
lemma isModelCurve_iff {η : ℝ → ℝ} {M c_eta : ℝ} :
    IsModelCurve η M c_eta ↔
      0 ≤ M ∧ 0 < c_eta ∧ ContDiff ℝ 2 η ∧ η 0 = 0 ∧ deriv η 0 = 0 ∧
        ∀ t : ℝ, c_eta ≤ iteratedDeriv 2 η t ∧ iteratedDeriv 2 η t ≤ M :=
  Iff.rfl

/-- Tuple of diagonal signs $\sigma_j \in \{1, -1\}$. -/
def IsSignTuple {k : ℕ} (σ : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, σ j = 1 ∨ σ j = -1

/-- Definitional characterization of `IsSignTuple σ`. -/
lemma isSignTuple_iff {k : ℕ} {σ : Fin k → ℝ} :
    IsSignTuple σ ↔ ∀ j : Fin k, σ j = 1 ∨ σ j = -1 :=
  Iff.rfl

/-- Every entry of a sign tuple squares to `1`. -/
lemma IsSignTuple.sq {k : ℕ} {σ : Fin k → ℝ} (hσ : IsSignTuple σ) (j : Fin k) :
    σ j ^ 2 = 1 := by
  rcases hσ j with h | h <;> simp [h]

/-- Every entry of a sign tuple has absolute value `1`. -/
lemma IsSignTuple.abs {k : ℕ} {σ : Fin k → ℝ} (hσ : IsSignTuple σ) (j : Fin k) :
    |σ j| = 1 := by
  rcases hσ j with h | h <;> simp [h]

/-- Every entry of a sign tuple satisfies `σ j * σ j = 1`. -/
lemma IsSignTuple.mul_self {k : ℕ} {σ : Fin k → ℝ} (hσ : IsSignTuple σ) (j : Fin k) :
    σ j * σ j = 1 := by
  rcases hσ j with h | h <;> simp [h]

/-- Standard model curve $\eta(t) = \frac{1}{2} t^2$ satisfies `IsModelCurve _ 1 1`. -/
lemma isModelCurve_half_sq : IsModelCurve (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 1 1 := by
  have hsm : ContDiff ℝ 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) :=
    contDiff_const.mul (contDiff_fun_id.pow 2)
  have hd1 : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = id := by ext t; simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = fun _ ↦ 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext t; exact deriv_id t
  refine ⟨zero_le_one, zero_lt_one, hsm, by simp, by rw [hd1]; rfl, fun t ↦ ?_⟩
  rw [hd2]; exact ⟨le_rfl, le_rfl⟩

/-- The identically zero function fails `IsModelCurve _ 1 1` since its second derivative vanishes.
-/
lemma not_isModelCurve_zero : ¬ IsModelCurve (fun _ : ℝ ↦ (0 : ℝ)) 1 1 := by
  intro h
  have h2 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  have hle := (h.2.2.2.2.2 0).1
  linarith

/-- The constant all-ones tuple of length `k` is a sign tuple. -/
lemma isSignTuple_const_one (k : ℕ) : IsSignTuple (fun _ : Fin k ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inl rfl

/-- The constant all-zeros tuple of length `k + 1` is not a sign tuple. -/
lemma not_isSignTuple_const_zero (k : ℕ) : ¬ IsSignTuple (fun _ : Fin (k + 1) ↦ (0 : ℝ)) := by
  intro h
  rcases h 0 with h1 | h1 <;> norm_num at h1

/-- Model separable phase $\varphi(x_0, x') = \eta(x_0) + \frac{1}{2} \sum_{j = 1}^k \sigma_j
x_j^2$ on $\mathbb{R}^{k + 1}$. -/
noncomputable def modelPhase {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  η (x 0) + (1 / 2 : ℝ) * ∑ j : Fin k, σ j * x j.succ ^ 2

/-- Function-level unfolding of `modelPhase η σ`. -/
lemma modelPhase_def {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ) :
    modelPhase η σ =
      fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
        η (x 0) + (1 / 2 : ℝ) * ∑ j : Fin k, σ j * x j.succ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `modelPhase η σ x`. -/
@[simp]
lemma modelPhase_apply {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    modelPhase η σ x = η (x 0) + (1 / 2 : ℝ) * ∑ j : Fin k, σ j * x j.succ ^ 2 := rfl

/-- Continuity of `modelPhase η σ` whenever `η` is continuous. -/
lemma continuous_modelPhase {k : ℕ} {η : ℝ → ℝ} (hη : Continuous η) (σ : Fin k → ℝ) :
    Continuous (modelPhase η σ) := by
  rw [modelPhase_def]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ η (x 0) :=
    hη.comp (PiLp.continuous_apply 2 _ 0)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
      ∑ j : Fin k, σ j * x j.succ ^ 2 := by
    have hterm : ∀ j : Fin k, Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
        σ j * x j.succ ^ 2 := fun j ↦
      continuous_const.mul ((PiLp.continuous_apply 2 _ j.succ).pow 2)
    fun_prop
  exact h0.add (continuous_const.mul h1)

/-- Gradient $\nabla \varphi(x) = (\eta'(x_0), \sigma_1 x_1, \dots, \sigma_k x_k)$ of a model
phase. -/
noncomputable def modelGrad {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.cons (deriv η (x 0)) fun j : Fin k ↦ σ j * x j.succ)

/-- Zeroth coordinate of `modelGrad η σ x`. -/
@[simp]
lemma modelGrad_zero {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    modelGrad η σ x 0 = deriv η (x 0) := rfl

/-- Successor coordinates of `modelGrad η σ x`. -/
@[simp]
lemma modelGrad_succ {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin k) :
    modelGrad η σ x j.succ = σ j * x j.succ := rfl

/-- Unnormalized graph normal $(\nabla \varphi(x), -1) \in \mathbb{R}^{k + 2}$. -/
noncomputable def modelRawNormal {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin (k + 1) ↦ modelGrad η σ x i) (-1))

/-- Horizontal coordinates of `modelRawNormal η σ x`. -/
@[simp]
lemma modelRawNormal_castSucc {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    modelRawNormal η σ x i.castSucc = modelGrad η σ x i := by
  simp [modelRawNormal]

/-- Last coordinate of `modelRawNormal η σ x` equals `-1`. -/
@[simp]
lemma modelRawNormal_last {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    modelRawNormal η σ x (Fin.last (k + 1)) = -1 := by
  simp [modelRawNormal]

/-- Lower bound `1 ≤ ‖modelRawNormal η σ x‖` from the last coordinate `-1`. -/
lemma one_le_norm_modelRawNormal {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    1 ≤ ‖modelRawNormal η σ x‖ := by
  have h := PiLp.norm_apply_le (modelRawNormal η σ x) (Fin.last (k + 1))
  simpa using h

/-- Strict positivity of `‖modelRawNormal η σ x‖`. -/
lemma norm_modelRawNormal_pos {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    0 < ‖modelRawNormal η σ x‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_modelRawNormal η σ x)

/-- Unit normal vector $\nu(x) = (\nabla \varphi(x), -1) / \|(\nabla \varphi(x), -1)\|$ in
$\mathbb{R}^{k + 2}$. -/
noncomputable def modelUnitNormal {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  ‖modelRawNormal η σ x‖⁻¹ • modelRawNormal η σ x

/-- The normalized graph normal `modelUnitNormal η σ x` has Euclidean norm `1`. -/
lemma norm_modelUnitNormal {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖modelUnitNormal η σ x‖ = 1 := by
  rw [modelUnitNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos
    (norm_modelRawNormal_pos η σ x), inv_mul_cancel₀ (norm_modelRawNormal_pos η σ x).ne']

/-- Mean value bounds on `deriv η` for a model curve: `c_eta * |t - a| ≤ |η'(t) - η'(a)| ≤
M * |t - a|`. -/
lemma modelCurve_deriv_bounds {η : ℝ → ℝ} {M c_eta : ℝ} (hη : IsModelCurve η M c_eta) (a t : ℝ) :
    c_eta * |t - a| ≤ |deriv η t - deriv η a| ∧ |deriv η t - deriv η a| ≤ M * |t - a| := by
  rcases eq_or_ne t a with rfl | hne
  · simp
  have hc1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hη.2.2.1).2.2
  have hdiff : Differentiable ℝ (deriv η) := hc1.differentiable one_ne_zero
  have hderiv2 : ∀ u, deriv (deriv η) u = iteratedDeriv 2 η u := fun u ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  suffices hord : ∀ x y : ℝ, x < y →
      c_eta * (y - x) ≤ deriv η y - deriv η x ∧ deriv η y - deriv η x ≤ M * (y - x) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hord t a hlt
      have hpos : 0 < a - t := sub_pos.mpr hlt
      have hpos' : 0 ≤ deriv η a - deriv η t :=
        le_trans (mul_nonneg hη.2.1.le hpos.le) h.1
      rw [abs_sub_comm t a, abs_sub_comm (deriv η t) (deriv η a),
        abs_of_pos hpos, abs_of_nonneg hpos']
      exact h
    · have h := hord a t hgt
      have hpos : 0 < t - a := sub_pos.mpr hgt
      have hpos' : 0 ≤ deriv η t - deriv η a :=
        le_trans (mul_nonneg hη.2.1.le hpos.le) h.1
      rw [abs_of_pos hpos, abs_of_nonneg hpos']
      exact h
  intro x y hxy
  obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (deriv η) hxy
    hdiff.continuous.continuousOn hdiff.differentiableOn
  rw [hderiv2 ξ] at hξ
  have hsub_pos : 0 < y - x := sub_pos.mpr hxy
  have heq : deriv η y - deriv η x = iteratedDeriv 2 η ξ * (y - x) := by
    rw [eq_div_iff hsub_pos.ne'] at hξ; linarith
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (hη.2.2.2.2.2 ξ).1 hsub_pos.le,
    mul_le_mul_of_nonneg_right (hη.2.2.2.2.2 ξ).2 hsub_pos.le⟩

/-- Linear derivative bound `|η'(t)| ≤ M * |t|` for a model curve `η` with `η'(0) = 0`. -/
lemma abs_deriv_modelCurve_le {η : ℝ → ℝ} {M c_eta : ℝ} (hη : IsModelCurve η M c_eta) (t : ℝ) :
    |deriv η t| ≤ M * |t| := by
  have h := (modelCurve_deriv_bounds hη 0 t).2
  simpa [hη.2.2.2.2.1] using h

/-- Sharp second-order Taylor remainder bounds for a model curve `η`:
`(c_eta / 2) * (t - a)^2 ≤ η t - η a - η'(a) (t - a) ≤ (M / 2) * (t - a)^2`. -/
lemma modelCurve_taylor_bounds {η : ℝ → ℝ} {M c_eta : ℝ} (hη : IsModelCurve η M c_eta) (a t : ℝ) :
    (c_eta / 2) * (t - a) ^ 2 ≤ η t - η a - deriv η a * (t - a) ∧
      η t - η a - deriv η a * (t - a) ≤ (M / 2) * (t - a) ^ 2 := by
  rcases eq_or_ne a t with rfl | hne
  · simp
  obtain ⟨ξ, _, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := η) (n := 1) hne
    hη.2.2.1.contDiffOn
  have hu : UniqueDiffOn ℝ (Set.uIcc a t) := uniqueDiffOn_uIcc hne
  have ha : a ∈ Set.uIcc a t := Set.left_mem_uIcc
  have hdiff : DifferentiableAt ℝ η a := hη.2.2.1.differentiable (by norm_num) a
  have htay : taylorWithinEval η 1 (Set.uIcc a t) a t = η a + deriv η a * (t - a) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
      hdiff.derivWithin (hu a ha)]
    simp [smul_eq_mul, mul_comm]
  rw [htay, Nat.factorial_two] at hξ
  have heq : η t - η a - deriv η a * (t - a) = iteratedDeriv 2 η ξ * (t - a) ^ 2 / 2 := by
    linarith
  rw [heq]
  have hsq : 0 ≤ (t - a) ^ 2 := sq_nonneg _
  have hbd := hη.2.2.2.2.2 ξ
  constructor <;> nlinarith

/-- Absolute second-order Taylor remainder upper bound for a model curve `η`:
`|η t - η a - η'(a) (t - a)| ≤ (M / 2) * (t - a)^2`. -/
lemma abs_modelCurve_taylor_error_le {η : ℝ → ℝ} {M c_eta : ℝ} (hη : IsModelCurve η M c_eta)
    (a t : ℝ) :
    |η t - η a - deriv η a * (t - a)| ≤ (M / 2) * (t - a) ^ 2 := by
  have h := modelCurve_taylor_bounds hη a t
  have hnn : 0 ≤ η t - η a - deriv η a * (t - a) :=
    le_trans (mul_nonneg (by linarith [hη.2.1]) (sq_nonneg _)) h.1
  rw [abs_of_nonneg hnn]
  exact h.2

/-- Second-order Taylor bound for `modelPhase η σ`:
`|φ(x) - φ(c) - ⟪∇φ(c), x - c⟫| ≤ ((M + 1) / 2) * ‖x - c‖^2`. -/
lemma abs_modelPhase_taylor_error_le {k : ℕ} {η : ℝ → ℝ} {M c_eta : ℝ}
    (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    (c x : EuclideanSpace ℝ (Fin (k + 1))) :
    |modelPhase η σ x - modelPhase η σ c - ⟪modelGrad η σ c, x - c⟫| ≤
      ((M + 1) / 2) * ‖x - c‖ ^ 2 := by
  have hinner : ⟪modelGrad η σ c, x - c⟫ =
      deriv η (c 0) * (x 0 - c 0) + ∑ j : Fin k, σ j * c j.succ * (x j.succ - c j.succ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
    simp [mul_comm]
  have hdiff : modelPhase η σ x - modelPhase η σ c - ⟪modelGrad η σ c, x - c⟫ =
      (η (x 0) - η (c 0) - deriv η (c 0) * (x 0 - c 0)) +
        (1 / 2 : ℝ) * ∑ j : Fin k, σ j * (x j.succ - c j.succ) ^ 2 := by
    rw [hinner, modelPhase_apply, modelPhase_apply]
    have hq : (1 / 2 : ℝ) * ∑ j : Fin k, σ j * x j.succ ^ 2 -
        (1 / 2 : ℝ) * ∑ j : Fin k, σ j * c j.succ ^ 2 -
        ∑ j : Fin k, σ j * c j.succ * (x j.succ - c j.succ) =
        (1 / 2 : ℝ) * ∑ j : Fin k, σ j * (x j.succ - c j.succ) ^ 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hnorm_sq : ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + ∑ j : Fin k, (x j.succ - c j.succ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [Real.norm_eq_abs]
  rw [hdiff, hnorm_sq]
  have h0 := abs_modelCurve_taylor_error_le hη (c 0) (x 0)
  have hquad : |(1 / 2 : ℝ) * ∑ j : Fin k, σ j * (x j.succ - c j.succ) ^ 2| ≤
      (1 / 2 : ℝ) * ∑ j : Fin k, (x j.succ - c j.succ) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, hσ.abs j, one_mul, abs_of_nonneg (sq_nonneg _)]
  have hsum_nn : 0 ≤ ∑ j : Fin k, (x j.succ - c j.succ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc |(η (x 0) - η (c 0) - deriv η (c 0) * (x 0 - c 0)) +
          (1 / 2 : ℝ) * ∑ j : Fin k, σ j * (x j.succ - c j.succ) ^ 2|
      ≤ |η (x 0) - η (c 0) - deriv η (c 0) * (x 0 - c 0)| +
          |(1 / 2 : ℝ) * ∑ j : Fin k, σ j * (x j.succ - c j.succ) ^ 2| := abs_add_le _ _
    _ ≤ (M / 2) * (x 0 - c 0) ^ 2 +
          (1 / 2 : ℝ) * ∑ j : Fin k, (x j.succ - c j.succ) ^ 2 := add_le_add h0 hquad
    _ ≤ ((M + 1) / 2) * ((x 0 - c 0) ^ 2 + ∑ j : Fin k, (x j.succ - c j.succ) ^ 2) := by
          nlinarith [hη.1, sq_nonneg (x 0 - c 0), hsum_nn]

/-- Upper bound on `‖modelRawNormal η σ x‖` when `x` lies in the box `[-R, R]^{k + 1}`. -/
lemma norm_modelRawNormal_le {k : ℕ} {η : ℝ → ℝ} {M c_eta R : ℝ}
    (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ) (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ∀ i : Fin (k + 1), |x i| ≤ R) :
    ‖modelRawNormal η σ x‖ ≤ 1 + (M + 1) * R * (k + 1 : ℝ) := by
  have hM : 0 ≤ M := hη.1
  have hsq : ‖modelRawNormal η σ x‖ ^ 2 ≤ (1 + (M + 1) * R * (k + 1 : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [modelRawNormal_castSucc, modelRawNormal_last, modelGrad_zero, modelGrad_succ,
      Real.norm_eq_abs, abs_neg, abs_one, one_pow, sq_abs]
    have h0 : deriv η (x 0) ^ 2 ≤ (M * R) ^ 2 := by
      have h1 : |deriv η (x 0)| ≤ M * R :=
        (abs_deriv_modelCurve_le hη (x 0)).trans (mul_le_mul_of_nonneg_left (hx 0) hM)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have htail : ∑ j : Fin k, (σ j * x j.succ) ^ 2 ≤ (k : ℝ) * R ^ 2 := by
      calc ∑ j : Fin k, (σ j * x j.succ) ^ 2
          = ∑ j : Fin k, x j.succ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
              rw [mul_pow, hσ.sq j, one_mul]
        _ ≤ ∑ _ : Fin k, R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx j.succ) 2
        _ = (k : ℝ) * R ^ 2 := by simp
    have h1 : (M * R) ^ 2 + (k : ℝ) * R ^ 2 ≤ ((M + 1) * R * (k + 1 : ℝ)) ^ 2 := by
      have hfact : (M * R) ^ 2 + (k : ℝ) * R ^ 2 = (M ^ 2 + (k : ℝ)) * R ^ 2 := by ring
      have hrhs : ((M + 1) * R * (k + 1 : ℝ)) ^ 2 = ((M + 1) ^ 2 * (k + 1 : ℝ) ^ 2) * R ^ 2 := by
        ring
      rw [hfact, hrhs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
      have hM1 : (1 : ℝ) ≤ (M + 1) ^ 2 := by nlinarith
      nlinarith
    have hMR_nn : 0 ≤ (M + 1) * R * (k + 1 : ℝ) := by positivity
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

end ModelPhase

/-! ### Section 2: Parabolic Rescaling for Model Phases -/

section ParabolicRescaling

/-- Parabolic rescaling of a univariate curve `η` at center `a` and scale `s`:
`u ↦ (η (a + s * u) - η a - η'(a) * (s * u)) / s^2`. -/
noncomputable def parabolicRescaleCurve (η : ℝ → ℝ) (a s : ℝ) (u : ℝ) : ℝ :=
  (η (a + s * u) - η a - deriv η a * (s * u)) / s ^ 2

/-- Function-level unfolding of `parabolicRescaleCurve η a s`. -/
lemma parabolicRescaleCurve_def (η : ℝ → ℝ) (a s : ℝ) :
    parabolicRescaleCurve η a s =
      fun u : ℝ ↦ (η (a + s * u) - η a - deriv η a * (s * u)) / s ^ 2 :=
  rfl

/-- Parabolic rescaling preserves `IsModelCurve η M c_eta` with identical parameters `(M, c_eta)`.
-/
theorem parabolicRescaleCurve_isModelCurve {η : ℝ → ℝ} {M c_eta : ℝ}
    (hη : IsModelCurve η M c_eta) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    IsModelCurve (parabolicRescaleCurve η a s) M c_eta := by
  have hs0 : s ≠ 0 := hs.ne'
  have haff : ContDiff ℝ 2 (fun u : ℝ ↦ a + s * u) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hsm : ContDiff ℝ 2 (parabolicRescaleCurve η a s) := by
    rw [parabolicRescaleCurve_def]
    exact (((hη.2.2.1.comp haff).sub contDiff_const).sub
      (contDiff_const.mul (contDiff_const.mul contDiff_id))).div_const (s ^ 2)
  have hd1_at : ∀ u : ℝ, HasDerivAt (parabolicRescaleCurve η a s)
      ((deriv η (a + s * u) - deriv η a) / s) u := fun u ↦ by
    have hdiff_η : DifferentiableAt ℝ η (a + s * u) :=
      hη.2.2.1.differentiable (by norm_num) (a + s * u)
    have hlin : HasDerivAt (fun t : ℝ ↦ a + s * t) s u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ s * t) (s * 1) u := (hasDerivAt_id u).const_mul s
      simpa using h1.const_add a
    have hcomp : HasDerivAt (fun t : ℝ ↦ η (a + s * t)) (deriv η (a + s * u) * s) u :=
      hdiff_η.hasDerivAt.comp u hlin
    have hlin2 : HasDerivAt (fun t : ℝ ↦ deriv η a * (s * t)) (deriv η a * s) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ s * t) (s * 1) u := (hasDerivAt_id u).const_mul s
      simpa using h1.const_mul (deriv η a)
    have hsub : HasDerivAt (fun t : ℝ ↦ η (a + s * t) - η a - deriv η a * (s * t))
        (deriv η (a + s * u) * s - deriv η a * s) u :=
      (hcomp.sub_const (η a)).sub hlin2
    have hdiv := hsub.div_const (s ^ 2)
    have hval : (deriv η (a + s * u) * s - deriv η a * s) / s ^ 2 =
        (deriv η (a + s * u) - deriv η a) / s := by field_simp [hs0]
    rw [hval] at hdiv
    exact hdiv
  have hd1 : deriv (parabolicRescaleCurve η a s) =
      fun u ↦ (deriv η (a + s * u) - deriv η a) / s :=
    funext fun u ↦ (hd1_at u).deriv
  have hd2 : ∀ u : ℝ, iteratedDeriv 2 (parabolicRescaleCurve η a s) u =
      iteratedDeriv 2 η (a + s * u) := fun u ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hc1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hη.2.2.1).2.2
    have hdiff_d : DifferentiableAt ℝ (deriv η) (a + s * u) :=
      hc1.differentiable one_ne_zero (a + s * u)
    have hlin : HasDerivAt (fun t : ℝ ↦ a + s * t) s u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ s * t) (s * 1) u := (hasDerivAt_id u).const_mul s
      simpa using h1.const_add a
    have hcomp0 : HasDerivAt (fun t : ℝ ↦ deriv η (a + s * t))
        (deriv (deriv η) (a + s * u) * s) u := by
      simpa [Function.comp_def] using hdiff_d.hasDerivAt.comp u hlin
    have hcomp : HasDerivAt (fun t : ℝ ↦ (deriv η (a + s * t) - deriv η a) / s)
        ((deriv (deriv η) (a + s * u) * s) / s) u :=
      (hcomp0.sub_const (deriv η a)).div_const s
    rw [hcomp.deriv, mul_div_cancel_right₀ _ hs0, iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨hη.1, hη.2.1, hsm, ?_, ?_, fun u ↦ ?_⟩
  · simp [parabolicRescaleCurve]
  · simp [hd1]
  · rw [hd2 u]; exact hη.2.2.2.2.2 (a + s * u)

/-- Parabolic frequency-space rescaling automorphism `(u, τ) ↦ (s • u, s^2 * τ + s * ⟪g, u⟫)`. -/
noncomputable def sepC2ParabRescCLE {k : ℕ} (g : EuclideanSpace ℝ (Fin (k + 1))) {s : ℝ}
    (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ζ ↦ WithLp.toLp 2 (Fin.snoc
        (fun i : Fin (k + 1) ↦ s * ζ i.castSucc)
        (s ^ 2 * ζ (Fin.last (k + 1)) + s * ⟪g, hypersurfaceHorizProj ζ⟫)),
      invFun := fun ξ ↦ WithLp.toLp 2 (Fin.snoc
        (fun i : Fin (k + 1) ↦ s⁻¹ * ξ i.castSucc)
        ((s ^ 2)⁻¹ * (ξ (Fin.last (k + 1)) - ⟪g, hypersurfaceHorizProj ξ⟫))),
      map_add' := fun ζ₁ ζ₂ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, WithLp.ofLp_add, Pi.add_apply, map_add, inner_add_right]; ring
        · simp only [Fin.snoc_castSucc, WithLp.ofLp_add, Pi.add_apply]; ring
      map_smul' := fun r ζ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, map_smul, inner_smul_right]; ring
        · simp only [Fin.snoc_castSucc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring
      left_inv := fun ζ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hhor : hypersurfaceHorizProj (WithLp.toLp 2 (Fin.snoc
              (fun j : Fin (k + 1) ↦ s * ζ j.castSucc)
              (s ^ 2 * ζ (Fin.last (k + 1)) + s * ⟪g, hypersurfaceHorizProj ζ⟫))) =
              s • hypersurfaceHorizProj ζ := by
            ext j; simp
          simp only [Fin.snoc_last, hhor, inner_smul_right]
          field_simp [hs]; ring
        · simp only [Fin.snoc_castSucc]; field_simp [hs]
      right_inv := fun ξ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hhor : hypersurfaceHorizProj (WithLp.toLp 2 (Fin.snoc
              (fun j : Fin (k + 1) ↦ s⁻¹ * ξ j.castSucc)
              ((s ^ 2)⁻¹ * (ξ (Fin.last (k + 1)) - ⟪g, hypersurfaceHorizProj ξ⟫)))) =
              s⁻¹ • hypersurfaceHorizProj ξ := by
            ext j; simp
          simp only [Fin.snoc_last, hhor, inner_smul_right]
          field_simp [hs]; ring
        · simp only [Fin.snoc_castSucc]; field_simp [hs] }

/-- Horizontal coordinates of `sepC2ParabRescCLE g hs ζ`. -/
@[simp]
lemma sepC2ParabRescCLE_cSucc {k : ℕ} (g : EuclideanSpace ℝ (Fin (k + 1))) {s : ℝ}
    (hs : s ≠ 0) (ζ : EuclideanSpace ℝ (Fin (k + 2))) (i : Fin (k + 1)) :
    sepC2ParabRescCLE g hs ζ i.castSucc = s * ζ i.castSucc := by
  simp [sepC2ParabRescCLE]

/-- Last coordinate of `sepC2ParabRescCLE g hs ζ`. -/
@[simp]
lemma sepC2ParabRescCLE_last {k : ℕ} (g : EuclideanSpace ℝ (Fin (k + 1))) {s : ℝ}
    (hs : s ≠ 0) (ζ : EuclideanSpace ℝ (Fin (k + 2))) :
    sepC2ParabRescCLE g hs ζ (Fin.last (k + 1)) =
      s ^ 2 * ζ (Fin.last (k + 1)) + s * ⟪g, hypersurfaceHorizProj ζ⟫ := by
  simp [sepC2ParabRescCLE]

/-- Exact graph lift `(c, φ(c)) ∈ ℝ^{m + 1}` of a horizontal point `c ∈ ℝ^m`. -/
noncomputable def graphPoint {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ c i) (φ c))

/-- Horizontal coordinates of `graphPoint φ c`. -/
@[simp]
lemma graphPoint_castSucc {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    graphPoint φ c i.castSucc = c i := by
  simp [graphPoint]

/-- Last coordinate of `graphPoint φ c` equals `φ c`. -/
@[simp]
lemma graphPoint_last {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) :
    graphPoint φ c (Fin.last m) = φ c := by
  simp [graphPoint]

/-- Exact parabolic rescaling identity for `modelPhase`: under `ξ = L ζ + (c, φ(c))`,
`ξ_{last} - φ(π_hor ξ) = s^2 * (ζ_{last} - φ_rescaled(π_hor ζ))`. -/
lemma parabolicRescale_phase_identity {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (c : EuclideanSpace ℝ (Fin (k + 1))) {s : ℝ} (hs : s ≠ 0)
    (ζ : EuclideanSpace ℝ (Fin (k + 2))) :
    let L := sepC2ParabRescCLE (modelGrad η σ c) hs
    let b := graphPoint (modelPhase η σ) c
    let ξ := L ζ + b
    hypersurfaceHorizProj ξ = c + s • hypersurfaceHorizProj ζ ∧
      ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ) =
        s ^ 2 * (ζ (Fin.last (k + 1)) -
          modelPhase (parabolicRescaleCurve η (c 0) s) σ (hypersurfaceHorizProj ζ)) := by
  intro L b ξ
  have hhor : hypersurfaceHorizProj ξ = c + s • hypersurfaceHorizProj ζ := by
    ext i; simp only [ξ, L, b, hypersurfaceHorizProj_apply, WithLp.ofLp_add, Pi.add_apply,
      sepC2ParabRescCLE_cSucc, graphPoint_castSucc, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  refine ⟨hhor, ?_⟩
  rw [hhor]
  have hinner : ⟪modelGrad η σ c, hypersurfaceHorizProj ζ⟫ =
      deriv η (c 0) * ζ 0 + ∑ j : Fin k, σ j * c j.succ * ζ j.succ.castSucc := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
    simp [mul_comm]
  have hlast : ξ (Fin.last (k + 1)) =
      s ^ 2 * ζ (Fin.last (k + 1)) + s * ⟪modelGrad η σ c, hypersurfaceHorizProj ζ⟫ +
        modelPhase η σ c := by
    simp [ξ, L, b]
  rw [hlast, hinner, modelPhase_apply, modelPhase_apply, modelPhase_apply]
  have h0_eq : (c + s • hypersurfaceHorizProj ζ) 0 = c 0 + s * ζ 0 := by simp
  have hsucc_eq : ∀ j : Fin k, (c + s • hypersurfaceHorizProj ζ) j.succ =
      c j.succ + s * ζ j.succ.castSucc := fun j ↦ by simp
  rw [h0_eq]
  simp_rw [hsucc_eq]
  have hcurve : s ^ 2 * parabolicRescaleCurve η (c 0) s (hypersurfaceHorizProj ζ 0) =
      η (c 0 + s * ζ 0) - η (c 0) - deriv η (c 0) * (s * ζ 0) := by
    simp only [parabolicRescaleCurve, hypersurfaceHorizProj_apply, Fin.castSucc_zero]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    field_simp [hs2]
  have hsum : (1 / 2 : ℝ) * ∑ j : Fin k, σ j * (c j.succ + s * ζ j.succ.castSucc) ^ 2 -
      (1 / 2 : ℝ) * ∑ j : Fin k, σ j * c j.succ ^ 2 -
      s * ∑ j : Fin k, σ j * c j.succ * ζ j.succ.castSucc =
      s ^ 2 * ((1 / 2 : ℝ) * ∑ j : Fin k, σ j * (hypersurfaceHorizProj ζ j.succ) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hypersurfaceHorizProj_apply]; ring
  linarith

/-- Parabolic rescaling preserves vertical neighborhood membership with scaled cube and thickness.
-/
theorem tsupport_fourier_parabolicRescale_subset {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (c c' : EuclideanSpace ℝ (Fin (k + 1))) {s δ r : ℝ} (hs : 0 < s)
    (f : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hsupp : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube c' r)) :
    tsupport (𝓕 (sepSchFreqAff (sepC2ParabRescCLE (modelGrad η σ c) hs.ne')
        (graphPoint (modelPhase η σ) c) f : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase (parabolicRescaleCurve η (c 0) s) σ) (δ / s ^ 2)
        (hypersurfaceCube (s⁻¹ • (c' - c)) (r / s)) := by
  intro ζ hζ
  have hmem := hsupp (tsupport_fourier_schwartzFreqAffine_subset _ _ f hζ)
  rw [mem_hypersurfaceVerticalNbhd_iff] at hmem ⊢
  obtain ⟨hhor, hvert⟩ := parabolicRescale_phase_identity η σ c hs.ne' ζ
  have hmem1 := hmem.1
  have hmem2 := hmem.2
  rw [hhor] at hmem1
  constructor
  · rw [mem_hypersurfaceCube_iff]
    intro i
    have hi := mem_hypersurfaceCube_iff.mp hmem1 i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have heq : ζ i.castSucc - s⁻¹ * (c' i - c i) = (c i + s * ζ i.castSucc - c' i) / s := by
      field_simp [hs.ne']; ring
    rw [hypersurfaceHorizProj_apply, heq, abs_div, abs_of_pos hs, div_div, mul_comm s 2, ← div_div]
    exact div_le_div_of_nonneg_right hi hs.le
  · have h2 : |s ^ 2 * (ζ (Fin.last (k + 1)) -
        modelPhase (parabolicRescaleCurve η (c 0) s) σ (hypersurfaceHorizProj ζ))| ≤ δ := by
      rw [← hvert]; exact hmem2
    rw [abs_mul, abs_of_pos (pow_pos hs 2)] at h2
    exact (le_div_iff₀ (pow_pos hs 2)).mpr (by linarith)

end ParabolicRescaling

/-! ### Section 3: Cap-Aligned Affine Maps and Dual Tube Geometry -/

section CapAffineGeometry

/-- Cap-aligned frequency affine linear part mapping `(u, τ)` to `(r⁻¹ • u, t⁻¹ * (τ - ⟪g, u⟫))`.
-/
noncomputable def capAffineCLE {m : ℕ} (g : EuclideanSpace ℝ (Fin m)) {r t : ℝ}
    (hr : r ≠ 0) (ht : t ≠ 0) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ WithLp.toLp 2 (Fin.snoc
        (fun i : Fin m ↦ r⁻¹ * ξ i.castSucc)
        (t⁻¹ * (ξ (Fin.last m) - ⟪g, hypersurfaceHorizProj ξ⟫))),
      invFun := fun ζ ↦ WithLp.toLp 2 (Fin.snoc
        (fun i : Fin m ↦ r * ζ i.castSucc)
        (t * ζ (Fin.last m) + r * ⟪g, hypersurfaceHorizProj ζ⟫)),
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, WithLp.ofLp_add, Pi.add_apply, map_add, inner_add_right]; ring
        · simp only [Fin.snoc_castSucc, WithLp.ofLp_add, Pi.add_apply]; ring
      map_smul' := fun a ξ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, map_smul, inner_smul_right]; ring
        · simp only [Fin.snoc_castSucc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring
      left_inv := fun ξ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hhor : hypersurfaceHorizProj (WithLp.toLp 2 (Fin.snoc
              (fun j : Fin m ↦ r⁻¹ * ξ j.castSucc)
              (t⁻¹ * (ξ (Fin.last m) - ⟪g, hypersurfaceHorizProj ξ⟫)))) =
              r⁻¹ • hypersurfaceHorizProj ξ := by ext j; simp
          simp only [Fin.snoc_last, hhor, inner_smul_right]; field_simp [hr, ht]; ring
        · simp only [Fin.snoc_castSucc]; field_simp [hr]
      right_inv := fun ζ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hhor : hypersurfaceHorizProj (WithLp.toLp 2 (Fin.snoc
              (fun j : Fin m ↦ r * ζ j.castSucc)
              (t * ζ (Fin.last m) + r * ⟪g, hypersurfaceHorizProj ζ⟫))) =
              r • hypersurfaceHorizProj ζ := by ext j; simp
          simp only [Fin.snoc_last, hhor, inner_smul_right]; field_simp [hr, ht]; ring
        · simp only [Fin.snoc_castSucc]; field_simp [hr] }

/-- Horizontal coordinates of `capAffineCLE g hr ht ξ`. -/
@[simp]
lemma capAffineCLE_castSucc {m : ℕ} (g : EuclideanSpace ℝ (Fin m)) {r t : ℝ}
    (hr : r ≠ 0) (ht : t ≠ 0) (ξ : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    capAffineCLE g hr ht ξ i.castSucc = r⁻¹ * ξ i.castSucc := by
  simp [capAffineCLE]

/-- Last coordinate of `capAffineCLE g hr ht ξ`. -/
@[simp]
lemma capAffineCLE_last {m : ℕ} (g : EuclideanSpace ℝ (Fin m)) {r t : ℝ}
    (hr : r ≠ 0) (ht : t ≠ 0) (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    capAffineCLE g hr ht ξ (Fin.last m) =
      t⁻¹ * (ξ (Fin.last m) - ⟪g, hypersurfaceHorizProj ξ⟫) := by
  simp [capAffineCLE]

/-- Explicit coordinate formula for `adjointCLE (capAffineCLE g hr ht)`. -/
lemma adjointCLE_capAffineCLE_apply {m : ℕ} (g : EuclideanSpace ℝ (Fin m)) {r t : ℝ}
    (hr : r ≠ 0) (ht : t ≠ 0) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    (∀ i : Fin m,
      adjointCLE (capAffineCLE g hr ht) w i.castSucc =
        r⁻¹ * w i.castSucc - t⁻¹ * w (Fin.last m) * g i) ∧
    adjointCLE (capAffineCLE g hr ht) w (Fin.last m) = t⁻¹ * w (Fin.last m) := by
  have hinner : ∀ j : Fin (m + 1),
      adjointCLE (capAffineCLE g hr ht) w j =
        ⟪capAffineCLE g hr ht (EuclideanSpace.single j 1), w⟫ := fun j ↦ by
    have h1 : ⟪EuclideanSpace.single j (1 : ℝ), adjointCLE (capAffineCLE g hr ht) w⟫ =
        ⟪capAffineCLE g hr ht (EuclideanSpace.single j 1), w⟫ := by
      rw [adjointCLE_apply, ContinuousLinearMap.adjoint_inner_right]
      rfl
    simpa [EuclideanSpace.inner_single_left] using h1
  constructor
  · intro i
    rw [hinner i.castSucc, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_castSucc]
    simp only [star_trivial, capAffineCLE_castSucc, capAffineCLE_last, PiLp.single_apply]
    have h1 : ∑ j : Fin m, w j.castSucc * (r⁻¹ * if j.castSucc = i.castSucc then (1 : ℝ) else 0) =
        r⁻¹ * w i.castSucc := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hne; simp [Fin.castSucc_inj.ne.mpr hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ⟪g, hypersurfaceHorizProj (EuclideanSpace.single i.castSucc (1 : ℝ))⟫ = g i := by
      have hhor : hypersurfaceHorizProj (EuclideanSpace.single i.castSucc (1 : ℝ)) =
          EuclideanSpace.single i 1 := by
        ext j; simp [PiLp.single_apply, Fin.castSucc_inj]
      rw [hhor, EuclideanSpace.inner_single_right]; simp
    have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    simp only [hne, ↓reduceIte, h1, h2]
    ring
  · rw [hinner (Fin.last m), EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_castSucc]
    simp only [star_trivial, capAffineCLE_castSucc, capAffineCLE_last, PiLp.single_apply]
    have h1 : ∑ j : Fin m, w j.castSucc * (r⁻¹ * if j.castSucc = Fin.last m then (1 : ℝ) else 0) =
        0 := Finset.sum_eq_zero fun j _ ↦ by simp [(Fin.castSucc_lt_last j).ne]
    have h2 : hypersurfaceHorizProj (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = 0 := by
      ext j; simp [(Fin.castSucc_lt_last j).ne]
    simp only [h1, h2, inner_zero_right, ↓reduceIte, sub_zero, zero_add]
    ring

/-- Determinant of `capAffineCLE g hr ht` equals `r⁻¹ ^ m * t⁻¹`. -/
lemma det_capAffineCLE {m : ℕ} (g : EuclideanSpace ℝ (Fin m)) {r t : ℝ}
    (hr : r ≠ 0) (ht : t ≠ 0) :
    LinearMap.det (capAffineCLE g hr ht).toLinearMap = r⁻¹ ^ m * t⁻¹ := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  let M := LinearMap.toMatrix b.toBasis b.toBasis (capAffineCLE g hr ht).toLinearMap
  have hM : ∀ i j : Fin (m + 1), M i j = capAffineCLE g hr ht (EuclideanSpace.single j 1) i :=
    fun i j ↦ by
      simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply]
      rfl
  have hlower : M.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    rw [hM i j]
    refine Fin.lastCases ?_ (fun i' hi' ↦ ?_) i hlt
    · intro hlt'; exact absurd hlt' (not_lt.mpr (Fin.le_last j))
    · simp only [capAffineCLE_castSucc, PiLp.single_apply, hi'.ne, ↓reduceIte, mul_zero]
  rw [Matrix.det_of_isLowerTriangular M hlower, Fin.prod_univ_castSucc]
  have hdiag_c : ∀ i : Fin m, M i.castSucc i.castSucc = r⁻¹ := fun i ↦ by
    rw [hM]; simp
  have hdiag_l : M (Fin.last m) (Fin.last m) = t⁻¹ := by
    rw [hM]
    have hhor : hypersurfaceHorizProj (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = 0 := by
      ext j; simp [(Fin.castSucc_lt_last j).ne]
    simp [hhor]
  simp [hdiag_c, hdiag_l]

/-- A model-phase cap of horizontal side `r` and vertical thickness `δ` maps into the unit cube
`Q(0, 1)` under `ξ ↦ capAffineCLE g hr ht (ξ - (c, φ(c)))` whenever
`2 * (δ + ((M + 1) / 2) * (k + 1) * (r / 2)^2) ≤ t`. -/
lemma capAffineCLE_maps_cap_into_unitCube {k : ℕ} {η : ℝ → ℝ} {M c_eta : ℝ}
    (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    (c : EuclideanSpace ℝ (Fin (k + 1))) {r t δ : ℝ} (hr : 0 < r) (ht : 0 < t)
    (ht_ge : 2 * (δ + ((M + 1) / 2) * (k + 1 : ℝ) * (r / 2) ^ 2) ≤ t) :
    let L := capAffineCLE (modelGrad η σ c) hr.ne' ht.ne'
    let b := -L (graphPoint (modelPhase η σ) c)
    hypersurfaceVerticalNbhd (modelPhase η σ) δ (hypersurfaceCube c r) ⊆
      {ξ | L ξ + b ∈ hypersurfaceCube 0 1} := by
  intro L b ξ hξ
  rw [mem_hypersurfaceVerticalNbhd_iff] at hξ
  rw [Set.mem_ofPred_eq, mem_hypersurfaceCube_iff]
  have hLb : L ξ + b = L (ξ - graphPoint (modelPhase η σ) c) := by
    simp [b, sub_eq_add_neg]
  rw [hLb]
  intro i
  simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [capAffineCLE_last, abs_mul, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht]
    have hhor_sub : hypersurfaceHorizProj (ξ - graphPoint (modelPhase η σ) c) =
        hypersurfaceHorizProj ξ - c := by ext j; simp
    have hlast_sub : (ξ - graphPoint (modelPhase η σ) c) (Fin.last (k + 1)) =
        ξ (Fin.last (k + 1)) - modelPhase η σ c := by simp
    rw [hhor_sub, hlast_sub]
    have htay := abs_modelPhase_taylor_error_le hη hσ c (hypersurfaceHorizProj ξ)
    have hnorm_sq : ‖hypersurfaceHorizProj ξ - c‖ ^ 2 ≤ (k + 1 : ℝ) * (r / 2) ^ 2 := by
      have h1 := norm_sub_le_sqrt_mul_half_of_mem_cube hr.le hξ.1
      calc ‖hypersurfaceHorizProj ξ - c‖ ^ 2
          ≤ (Real.sqrt (k + 1 : ℕ) * (r / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (k + 1 : ℝ) * (r / 2) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
    have hsplit : ξ (Fin.last (k + 1)) - modelPhase η σ c -
          ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫ =
        (ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
          (modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ c -
            ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫) := by ring
    rw [hsplit]
    calc |(ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)) +
            (modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ c -
              ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫)|
        ≤ |ξ (Fin.last (k + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)| +
            |modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ c -
              ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫| := abs_add_le _ _
      _ ≤ δ + ((M + 1) / 2) * ‖hypersurfaceHorizProj ξ - c‖ ^ 2 := add_le_add hξ.2 htay
      _ ≤ δ + ((M + 1) / 2) * ((k + 1 : ℝ) * (r / 2) ^ 2) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hnorm_sq (by linarith [hη.1])) _
      _ ≤ t * (1 / 2) := by linarith
  · rw [capAffineCLE_castSucc, WithLp.ofLp_sub, Pi.sub_apply, graphPoint_castSucc,
      abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, show r * (1 / 2) = r / 2 by ring]
    exact mem_hypersurfaceCube_iff.mp hξ.1 j

/-- Every dual affine box `x₀ + adjointCLE (capAffineCLE (∇φ(c)) hr ht) (Q(m, 1))` lies inside
the infinite cylinder `infTube (x₀ + adjointCLE L m) (modelUnitNormal η σ c) (r⁻¹ * √(k + 1))`. -/
lemma dualBox_subset_infTube {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (c : EuclideanSpace ℝ (Fin (k + 1))) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin (k + 1 + 1))) (m : Fin (k + 2) → ℤ) :
    let L := capAffineCLE (modelGrad η σ c) hr.ne' ht.ne'
    (fun w ↦ x₀ + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1 ⊆
      infTube (x₀ + adjointCLE L (sepIV m)) (modelUnitNormal η σ c)
        (r⁻¹ * Real.sqrt (k + 1 : ℝ)) := by
  intro L y ⟨w, hw, hy⟩
  rw [← hy]
  let u := w - sepIV m
  have hu : u ∈ hypersurfaceCube 0 1 := by
    rw [mem_hypersurfaceCube_iff]
    intro i
    simpa [u] using mem_hypersurfaceCube_iff.mp hw i
  let s : ℝ := -(t⁻¹ * u (Fin.last (k + 1))) * ‖modelRawNormal η σ c‖
  refine ⟨s, ?_⟩
  have hsub : x₀ + adjointCLE L w - (x₀ + adjointCLE L (sepIV m) + s • modelUnitNormal η σ c) =
      adjointCLE L u - s • modelUnitNormal η σ c := by
    have hwu : w = sepIV m + u := by simp [u]
    rw [hwu, map_add]; abel
  rw [hsub]
  have hsmul : s • modelUnitNormal η σ c =
      (-(t⁻¹ * u (Fin.last (k + 1)))) • modelRawNormal η σ c := by
    rw [modelUnitNormal, smul_smul]
    congr 1
    dsimp [s]
    rw [mul_assoc, mul_inv_cancel₀ (norm_modelRawNormal_pos η σ c).ne', mul_one]
  rw [hsmul]
  have hadj := adjointCLE_capAffineCLE_apply (modelGrad η σ c) hr.ne' ht.ne' u
  have hsq : ‖adjointCLE L u - (-(t⁻¹ * u (Fin.last (k + 1)))) • modelRawNormal η σ c‖ ^ 2 ≤
      (r⁻¹ * Real.sqrt (k + 1 : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hlast : (adjointCLE L u - (-(t⁻¹ * u (Fin.last (k + 1)))) • modelRawNormal η σ c)
        (Fin.last (k + 1)) = 0 := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        modelRawNormal_last]
      change adjointCLE (capAffineCLE (modelGrad η σ c) hr.ne' ht.ne') u (Fin.last (k + 1)) - _ = 0
      rw [hadj.2]; ring
    have hcast : ∀ i : Fin (k + 1),
        (adjointCLE L u - (-(t⁻¹ * u (Fin.last (k + 1)))) • modelRawNormal η σ c) i.castSucc =
          r⁻¹ * u i.castSucc := fun i ↦ by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        modelRawNormal_castSucc]
      change adjointCLE (capAffineCLE (modelGrad η σ c) hr.ne' ht.ne') u i.castSucc - _ = _
      rw [hadj.1 i]; ring
    simp_rw [hlast, hcast, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
    calc ∑ i : Fin (k + 1), (r⁻¹ * u i.castSucc) ^ 2
        ≤ ∑ _ : Fin (k + 1), (r⁻¹ * (1 / 2)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hui : |u i.castSucc| ≤ 1 / 2 := by
              simpa using mem_hypersurfaceCube_iff.mp hu i.castSucc
            have h1 : |r⁻¹ * u i.castSucc| ≤ r⁻¹ * (1 / 2) := by
              rw [abs_mul, abs_inv, abs_of_pos hr]
              exact mul_le_mul_of_nonneg_left hui (inv_nonneg.mpr hr.le)
            rw [← sq_abs (r⁻¹ * u i.castSucc)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (k + 1 : ℝ) * (r⁻¹ * (1 / 2)) ^ 2 := by simp
      _ ≤ (r⁻¹ * Real.sqrt (k + 1 : ℝ)) ^ 2 := by
            conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))]
            nlinarith [sq_nonneg r⁻¹]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

end CapAffineGeometry

/-! ### Section 4: Partial Cube Tilings, Volume Packing, and Tree Repartitioning -/

section PartialTilings

/-- A partial cube tiling at scale `r > 0`: finite family of closed `r`-cubes contained in
`[-2, 2]^m` with pairwise disjoint interiors. -/
def IsPartialCubeTiling (m : ℕ) (r : ℝ) (S : Finset (EuclideanSpace ℝ (Fin m))) : Prop :=
  0 < r ∧ (∀ c ∈ S, hypersurfaceCube c r ⊆ {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| ≤ 2}) ∧
    ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
      Disjoint (interior (hypersurfaceCube c₁ r)) (interior (hypersurfaceCube c₂ r))

/-- Definitional characterization of `IsPartialCubeTiling m r S`. -/
lemma isPartialCubeTiling_iff {m : ℕ} {r : ℝ} {S : Finset (EuclideanSpace ℝ (Fin m))} :
    IsPartialCubeTiling m r S ↔
      0 < r ∧
        (∀ c ∈ S, hypersurfaceCube c r ⊆ {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| ≤ 2}) ∧
        ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
          Disjoint (interior (hypersurfaceCube c₁ r)) (interior (hypersurfaceCube c₂ r)) :=
  Iff.rfl

/-- Every full hypersurface cube tiling `IsHypersurfaceCubeTiling m r 𝓣` is a partial cube tiling.
-/
lemma IsHypersurfaceCubeTiling.isPartialCubeTiling {m : ℕ} {r : ℝ}
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsHypersurfaceCubeTiling m r 𝓣) :
    IsPartialCubeTiling m r 𝓣 :=
  ⟨h𝓣.1, h𝓣.2.2.1, h𝓣.2.2.2⟩

/-- Any sub-collection `S₁ ⊆ S₂` of a partial cube tiling is again a partial cube tiling. -/
lemma IsPartialCubeTiling.subset {m : ℕ} {r : ℝ} {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin m))}
    (hS₂ : IsPartialCubeTiling m r S₂) (hsub : S₁ ⊆ S₂) : IsPartialCubeTiling m r S₁ :=
  ⟨hS₂.1, fun c hc ↦ hS₂.2.1 c (hsub hc),
    fun c₁ hc₁ c₂ hc₂ hne ↦ hS₂.2.2 c₁ (hsub hc₁) c₂ (hsub hc₂) hne⟩

/-- The singleton `{0}` forms a partial `r`-cube tiling in `[-2, 2]^m` whenever `0 < r ≤ 4`. -/
lemma isPartialCubeTiling_singleton_zero {m : ℕ} {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 4) :
    IsPartialCubeTiling m r {0} := by
  refine ⟨hr, fun c hc x hx i ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
  · rw [Finset.mem_singleton] at hc
    subst hc
    have hi := mem_hypersurfaceCube_iff.mp hx i
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at hi
    linarith
  · rw [Finset.mem_singleton] at hc₁ hc₂
    exact absurd (hc₁.trans hc₂.symm) hne

/-- No collection forms a partial `r`-cube tiling when the scale `r` is nonpositive. -/
lemma not_isPartialCubeTiling_of_nonpos (m : ℕ) {r : ℝ} (hr : r ≤ 0)
    (S : Finset (EuclideanSpace ℝ (Fin m))) : ¬ IsPartialCubeTiling m r S :=
  fun h ↦ not_lt.mpr hr h.1

/-- The unit cube centered at `(3, …, 3)` in `ℝ^{m + 1}` fails `IsPartialCubeTiling` because its
center lies outside `[-2, 2]^{m + 1}`. -/
lemma not_isPartialCubeTiling_outside (m : ℕ) :
    ¬ IsPartialCubeTiling (m + 1) 1 {WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (3 : ℝ))} := by
  intro h
  let c : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (3 : ℝ))
  have hc_mem : c ∈ hypersurfaceCube c 1 := by
    rw [mem_hypersurfaceCube_iff]
    intro i
    norm_num
  have hsub := h.2.1 c (Finset.mem_singleton_self c) hc_mem 0
  have hc0 : c 0 = 3 := rfl
  rw [hc0] at hsub
  norm_num at hsub

/-- Volume upper bound `#S ≤ (4 / r)^m` for any partial `r`-cube tiling in `[-2, 2]^m`. -/
theorem IsPartialCubeTiling.card_le_four_div_pow {m : ℕ} {r : ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin m))} (hS : IsPartialCubeTiling m r S) :
    (S.card : ℝ) ≤ (4 / r) ^ m := by
  have hr : 0 < r := hS.1
  have hrm : 0 < r ^ m := pow_pos hr m
  have hsub : (⋃ c ∈ S, interior (hypersurfaceCube c r)) ⊆
      hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4 :=
    Set.iUnion₂_subset fun c hc _ hx i ↦ by
      simpa [show (4 : ℝ) / 2 = 2 by norm_num] using hS.2.1 c hc (interior_subset hx) i
  have hvol : (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) ≤ ENNReal.ofReal ((4 : ℝ) ^ m) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m)
        = ∑ c ∈ S, volume (interior (hypersurfaceCube c r)) := by
            simp [volume_interior_hypersurfaceCube _ hr.le]
      _ = volume (⋃ c ∈ S, interior (hypersurfaceCube c r)) :=
            (measure_biUnion_finset hS.2.2 fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4) := measure_mono hsub
      _ = ENNReal.ofReal ((4 : ℝ) ^ m) := volume_hypersurfaceCube 0 (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  rw [div_pow, le_div_iff₀ hrm]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol

/-- Volume packing bound: the number of `c ∈ S` whose `A * r`-enlarged cube meets a target cube
`Q(c₀, R)` is at most `((R + (A + 1) * r) / r)^m`. -/
theorem IsPartialCubeTiling.card_filter_inter_cube_le {m : ℕ} {r : ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin m))} (hS : IsPartialCubeTiling m r S)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (c₀ : EuclideanSpace ℝ (Fin m))
    (T : Finset (EuclideanSpace ℝ (Fin m))) (hTS : T ⊆ S)
    (hT : ∀ c ∈ T, (hypersurfaceCube c (A * r) ∩ hypersurfaceCube c₀ R).Nonempty) :
    (T.card : ℝ) ≤ ((R + (A + 1) * r) / r) ^ m := by
  have hr : 0 < r := hS.1
  have hrm : 0 < r ^ m := pow_pos hr m
  have hS' := hS.subset hTS
  have hsub : (⋃ c ∈ T, interior (hypersurfaceCube c r)) ⊆
      hypersurfaceCube c₀ (R + (A + 1) * r) := by
    refine Set.iUnion₂_subset fun c hc x hx ↦ ?_
    obtain ⟨y, hyc, hy0⟩ := hT c hc
    rw [mem_hypersurfaceCube_iff]
    intro i
    have hxc := mem_hypersurfaceCube_iff.mp (interior_subset hx) i
    have hyc' := mem_hypersurfaceCube_iff.mp hyc i
    have hy0' := mem_hypersurfaceCube_iff.mp hy0 i
    calc |x i - c₀ i| = |(x i - c i) + (c i - y i) + (y i - c₀ i)| := by ring_nf
      _ ≤ |x i - c i| + |c i - y i| + |y i - c₀ i| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = |x i - c i| + |y i - c i| + |y i - c₀ i| := by rw [abs_sub_comm (c i) (y i)]
      _ ≤ r / 2 + A * r / 2 + R / 2 := add_le_add (add_le_add hxc hyc') hy0'
      _ = (R + (A + 1) * r) / 2 := by ring
  have hvol : (T.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) ≤
      ENNReal.ofReal ((R + (A + 1) * r) ^ m) := by
    calc (T.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m)
        = ∑ c ∈ T, volume (interior (hypersurfaceCube c r)) := by
            simp [volume_interior_hypersurfaceCube _ hr.le]
      _ = volume (⋃ c ∈ T, interior (hypersurfaceCube c r)) :=
            (measure_biUnion_finset hS'.2.2 fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (hypersurfaceCube c₀ (R + (A + 1) * r)) := measure_mono hsub
      _ = ENNReal.ofReal ((R + (A + 1) * r) ^ m) :=
            volume_hypersurfaceCube c₀ (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  rw [div_pow, le_div_iff₀ hrm]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol

/-- Trivial Hölder $\ell^p(L^p)$ decoupling bound:
`‖∑ c ∈ S, f c‖_{L^p} ≤ (#S)^{1 - 1 / p} (∑ c ∈ S, ‖f c‖_{L^p}^p)^{1 / p}` for all `1 ≤ p`. -/
theorem hypersurfaceDecouplingBound_trivial {ι : Type*} {d : ℕ} (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p : ℝ} (hp : 1 ≤ p) :
    HypersurfaceDecouplingBound S f p p ((S.card : ℝ) ^ (1 - 1 / p)) := by
  rw [hypersurfaceDecouplingBound_iff]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [eLpNorm_zero]
  have hp_pos : 0 < p := by linarith
  have htri : eLpNorm (∑ c ∈ S, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) (ENNReal.ofReal p) volume ≤
      ∑ c ∈ S, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume :=
    eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)
  refine htri.trans ?_
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  have hfin : ∀ c ∈ S,
      eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    fun c _ ↦ ((f c).eLpNorm_lt_top (ENNReal.ofReal p) volume).ne
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hp_gt, by dsimp [q]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt).ne']; ring⟩
  let a : ι → ℝ := fun c ↦
    (eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume).toReal
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq (f := a) (g := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ zero_le_one)
  have h1 : (∑ _ ∈ S, (1 : ℝ) ^ q) ^ (1 / q) = (S.card : ℝ) ^ (1 - 1 / p) := by
    simp only [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; dsimp [q]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt).ne']
  simp only [mul_one, h1] at hhold
  have hlhs_eq : ∑ c ∈ S, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (∑ c ∈ S, a c) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun c hc ↦ (ENNReal.ofReal_toReal (hfin c hc)).symm
  have hrhs_eq : ENNReal.ofReal ((S.card : ℝ) ^ (1 - 1 / p)) *
        (∑ c ∈ S, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p) =
      ENNReal.ofReal ((∑ c ∈ S, a c ^ p) ^ (1 / p) * (S.card : ℝ) ^ (1 - 1 / p)) := by
    rw [mul_comm _ ((S.card : ℝ) ^ (1 - 1 / p)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p]
    congr 2
    exact Finset.sum_congr rfl fun c hc ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ENNReal.ofReal_toReal (hfin c hc)]
  rw [hlhs_eq, hrhs_eq]
  exact ENNReal.ofReal_le_ofReal hhold

/-- Two-level tree repartitioning for $\ell^p(L^p)$ decoupling: if an outer family over `I`
decouples with constant `C₁` and each fiber `J.filter (fun j ↦ π j = i)` decouples with constant
`C₂`, then `J` decouples with constant `C₁ * C₂`. -/
theorem hypersurfaceDecouplingBound_repartition {ι κ : Type*} {d : ℕ} [DecidableEq ι]
    (I : Finset ι) (J : Finset κ) (π : κ → ι) (hπ : ∀ j ∈ J, π j ∈ I)
    (f : κ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p C₁ C₂ : ℝ} (hp : 0 < p) (hC₁ : 0 ≤ C₁)
    (houter : HypersurfaceDecouplingBound I
      (fun i ↦ ∑ j ∈ J.filter fun j ↦ π j = i, f j) p p C₁)
    (hinner : ∀ i ∈ I, HypersurfaceDecouplingBound (J.filter fun j ↦ π j = i) f p p C₂) :
    HypersurfaceDecouplingBound J f p p (C₁ * C₂) := by
  rw [hypersurfaceDecouplingBound_iff] at houter ⊢
  have hsum_eq : (∑ j ∈ J, (f j : EuclideanSpace ℝ (Fin d) → ℂ)) =
      ∑ i ∈ I, ((∑ j ∈ J.filter fun j ↦ π j = i, f j : 𝓢(_, ℂ)) : _ → ℂ) := by
    have h1 := (Finset.sum_fiberwise_of_maps_to hπ
      (fun j ↦ (f j : EuclideanSpace ℝ (Fin d) → ℂ))).symm
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    ext x; simp
  rw [hsum_eq]
  refine houter.trans ?_
  have hfib : ∀ i ∈ I,
      eLpNorm ((∑ j ∈ J.filter fun j ↦ π j = i, f j : 𝓢(_, ℂ)) : _ → ℂ)
          (ENNReal.ofReal p) volume ^ p ≤
        ENNReal.ofReal C₂ ^ p *
          ∑ j ∈ J.filter fun j ↦ π j = i,
            eLpNorm (f j : _ → ℂ) (ENNReal.ofReal p) volume ^ p := fun i hi ↦ by
    have hi' := (hypersurfaceDecouplingBound_iff).mp (hinner i hi)
    have heq : ((∑ j ∈ J.filter fun j ↦ π j = i, f j : 𝓢(_, ℂ)) : _ → ℂ) =
        ∑ j ∈ J.filter fun j ↦ π j = i, (f j : _ → ℂ) := by ext x; simp
    rw [heq]
    calc eLpNorm (∑ j ∈ J.filter fun j ↦ π j = i, (f j : _ → ℂ)) (ENNReal.ofReal p) volume ^ p
        ≤ (ENNReal.ofReal C₂ *
            (∑ j ∈ J.filter fun j ↦ π j = i,
              eLpNorm (f j : _ → ℂ) (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hi' hp.le
      _ = ENNReal.ofReal C₂ ^ p *
            ∑ j ∈ J.filter fun j ↦ π j = i,
              eLpNorm (f j : _ → ℂ) (ENNReal.ofReal p) volume ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  calc ENNReal.ofReal C₁ *
        (∑ i ∈ I, eLpNorm ((∑ j ∈ J.filter fun j ↦ π j = i, f j : 𝓢(_, ℂ)) : _ → ℂ)
          (ENNReal.ofReal p) volume ^ p) ^ (1 / p)
      ≤ ENNReal.ofReal C₁ *
          (∑ i ∈ I, ENNReal.ofReal C₂ ^ p *
            ∑ j ∈ J.filter fun j ↦ π j = i,
              eLpNorm (f j : _ → ℂ) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
          gcongr with i hi; exact hfib i hi
    _ = ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₂ ^ p *
            ∑ j ∈ J, eLpNorm (f j : _ → ℂ) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hπ]
    _ = ENNReal.ofReal (C₁ * C₂) *
          (∑ j ∈ J, eLpNorm (f j : _ → ℂ) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp.ne', ENNReal.rpow_one, ← mul_assoc, ENNReal.ofReal_mul hC₁]

/-- Dropping zero pieces from a decoupling index set leaves `HypersurfaceDecouplingBound`
invariant. -/
theorem hypersurfaceDecouplingBound_of_subset {ι : Type*} {d : ℕ} {S₁ S₂ : Finset ι}
    (hsub : S₁ ⊆ S₂) (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hzero : ∀ c ∈ S₂, c ∉ S₁ → f c = 0) {p q C : ℝ} (hq : 0 < q)
    (hb : HypersurfaceDecouplingBound S₁ f p q C) :
    HypersurfaceDecouplingBound S₂ f p q C := by
  rw [hypersurfaceDecouplingBound_iff] at hb ⊢
  have h1 : (∑ c ∈ S₂, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) =
      ∑ c ∈ S₁, (f c : EuclideanSpace ℝ (Fin d) → ℂ) :=
    (Finset.sum_subset hsub fun c hc hnot ↦ by simp [hzero c hc hnot]).symm
  have h2 : ∑ c ∈ S₂, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q =
      ∑ c ∈ S₁, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q :=
    (Finset.sum_subset hsub fun c hc hnot ↦ by
      simp [hzero c hc hnot, ENNReal.zero_rpow_of_pos hq]).symm
  rw [h1, h2]; exact hb

end PartialTilings

end MeasureTheory
