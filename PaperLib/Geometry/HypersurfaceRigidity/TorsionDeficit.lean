module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Almost-CMC Functionals, Torsion Potentials, Tangential Gradients, and Frobenius Norms

Scale-invariant almost-CMC functionals (`referenceMeanCurvature`, `cmcDeficit`, `bubblingRatio`),
Dirichlet torsion potentials (`IsTorsionPotential`, `ballTorsionPotential`), the Heintze–Karcher
integral and deficit, tangential gradients, hypersurface `C^k`-diffeomorphisms, and Frobenius norms.

## Main declarations

* `HypersurfaceRigidity.referenceMeanCurvature`, `HypersurfaceRigidity.cmcDeficit`,
  `HypersurfaceRigidity.bubblingRatio`,
  `HypersurfaceRigidity.IsC2BoundedOpen.cmcDeficit_eq_zero_iff`:
  almost-CMC functionals, dilation laws, disjoint-ball bubbling ratios, and zero-deficit
  equivalence.
* `HypersurfaceRigidity.IsTorsionPotential`, `HypersurfaceRigidity.ballTorsionPotential`,
  `HypersurfaceRigidity.isTorsionPotential_ballTorsionPotential`,
  `HypersurfaceRigidity.heintzeKarcherIntegral`, `HypersurfaceRigidity.heintzeKarcherDeficit`,
  `HypersurfaceRigidity.heintzeKarcherDeficit_le_cmcDeficit`:
  torsion potentials, explicit ball verification, and Heintze–Karcher deficit bounds.
* `HypersurfaceRigidity.tangentialGrad`, `HypersurfaceRigidity.tangentialGrad_eq_of_eqOn_sphere`,
  `HypersurfaceRigidity.IsHypersurfaceDiffeo`, `HypersurfaceRigidity.frobeniusNormSq`,
  `HypersurfaceRigidity.frobeniusNorm`, `HypersurfaceRigidity.opNorm_le_frobeniusNorm`:
  tangential gradients, hypersurface diffeomorphisms, and Frobenius norms.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

private lemma hasFDerivAt_inv_succ_smul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (c x : E) : HasFDerivAt (fun y : E ↦ (n + 1 : ℝ)⁻¹ • (y - c))
      ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
  ((hasFDerivAt_id x).sub_const c).const_smul (n + 1 : ℝ)⁻¹

/-! ### Reference mean curvature `H_0`, CMC deficit `δ(Ω)`, and bubbling ratio `𝒬(Ω)` -/

section AlmostCMCFunctionals
variable (n : ℕ) (Ω : Set Euc[n + 1])
/-- The reference mean curvature `H_0(Ω) = n P(Ω) / ((n + 1) |Ω|)` of `Ω ⊆ ℝ^{n+1}`. -/
noncomputable def referenceMeanCurvature : ℝ :=
  (n : ℝ) * euclideanPerimeter n Ω / ((n + 1 : ℝ) * euclideanVolume n Ω)

lemma referenceMeanCurvature_def : referenceMeanCurvature n Ω =
    (n : ℝ) * euclideanPerimeter n Ω / ((n + 1 : ℝ) * euclideanVolume n Ω) := rfl

/-- Positive dilation `Ω ↦ r • Ω` scales the reference mean curvature by `r⁻¹`. -/
theorem referenceMeanCurvature_smul {r : ℝ} (hr : 0 < r) :
    referenceMeanCurvature n (r • Ω) = r⁻¹ * referenceMeanCurvature n Ω := by
  rw [referenceMeanCurvature_def, referenceMeanCurvature_def, euclideanPerimeter_smul n Ω hr,
    euclideanVolume_smul n Ω hr, pow_succ, show (n : ℝ) * (r ^ n * euclideanPerimeter n Ω) /
      ((n + 1 : ℝ) * (r ^ n * r * euclideanVolume n Ω)) = (r ^ n * ((n : ℝ) *
        euclideanPerimeter n Ω)) / (r ^ n * (r * ((n + 1 : ℝ) * euclideanVolume n Ω))) by ring,
    mul_div_mul_left _ _ (pow_ne_zero n hr.ne'), div_mul_eq_div_div_swap, div_eq_inv_mul]

/-- The scale-invariant almost-CMC deficit `δ(Ω) = sup_{x ∈ ∂Ω} |H(x) / H_0(Ω) - 1|`. -/
noncomputable def cmcDeficit (H : Euc[n + 1] → ℝ) : ℝ :=
  sSup ((fun x ↦ |H x / referenceMeanCurvature n Ω - 1|) '' frontier Ω)

lemma cmcDeficit_def (H : Euc[n + 1] → ℝ) :
    cmcDeficit n Ω H = sSup ((fun x ↦ |H x / referenceMeanCurvature n Ω - 1|) '' frontier Ω) := rfl

/-- The almost-CMC deficit is always nonnegative. -/
theorem cmcDeficit_nonneg (H : Euc[n + 1] → ℝ) : 0 ≤ cmcDeficit n Ω H :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- The almost-CMC deficit is invariant under positive dilations. -/
theorem cmcDeficit_smul {r : ℝ} (hr : 0 < r) (H : Euc[n + 1] → ℝ) :
    cmcDeficit n (r • Ω) (fun y ↦ r⁻¹ * H (r⁻¹ • y)) = cmcDeficit n Ω H := by
  rw [cmcDeficit_def, cmcDeficit_def, frontier_smul_of_pos hr, referenceMeanCurvature_smul n Ω hr]
  congr 1; ext t; simp only [mem_image, mem_smul_set]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by
      simpa [inv_smul_smul₀ hr.ne', mul_div_mul_left _ _ (inv_ne_zero hr.ne')] using h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨r • x, ⟨x, hx, rfl⟩, by
      simpa [inv_smul_smul₀ hr.ne', mul_div_mul_left _ _ (inv_ne_zero hr.ne')] using h⟩⟩

/-- The scale-invariant bubbling ratio `𝒬(Ω) = (P(Ω) / P(B))^(n+1) * (|B_1| / |Ω|)^n`. -/
noncomputable def bubblingRatio : ℝ :=
  (euclideanPerimeter n Ω / unitBallPerimeter n) ^ (n + 1) *
    (unitBallVolume n / euclideanVolume n Ω) ^ n

lemma bubblingRatio_def : bubblingRatio n Ω =
    (euclideanPerimeter n Ω / unitBallPerimeter n) ^ (n + 1) *
      (unitBallVolume n / euclideanVolume n Ω) ^ n := rfl

/-- The bubbling ratio is always nonnegative. -/
theorem bubblingRatio_nonneg : 0 ≤ bubblingRatio n Ω :=
  mul_nonneg
    (pow_nonneg (div_nonneg (euclideanPerimeter_nonneg n Ω) (unitBallPerimeter_pos n).le) _)
    (pow_nonneg (div_nonneg (unitBallVolume_pos n).le (euclideanVolume_nonneg n Ω)) _)

/-- The bubbling ratio is invariant under positive dilations. -/
theorem bubblingRatio_smul {r : ℝ} (hr : 0 < r) : bubblingRatio n (r • Ω) = bubblingRatio n Ω := by
  rw [bubblingRatio_def, bubblingRatio_def, euclideanPerimeter_smul n Ω hr,
    euclideanVolume_smul n Ω hr, mul_div_assoc, mul_pow, ← pow_mul, div_mul_eq_div_div_swap,
    div_pow (unitBallVolume n / euclideanVolume n Ω), ← pow_mul, mul_comm (n + 1) n]
  field_simp [pow_ne_zero (n * (n + 1)) hr.ne']
end AlmostCMCFunctionals

/-- The reference mean curvature is strictly positive when `n ≥ 1`, `P(Ω) > 0`, and `|Ω| > 0`. -/
theorem referenceMeanCurvature_pos {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    (hP : 0 < euclideanPerimeter n Ω) (hV : 0 < euclideanVolume n Ω) :
    0 < referenceMeanCurvature n Ω :=
  div_pos (mul_pos (Nat.cast_pos.mpr hn) hP) (mul_pos (by positivity) hV)

/-- Every `C^2` bounded open set in `ℝ^{n+1}` (`n ≥ 1`) has strictly positive `H_0(Ω)`. -/
theorem IsC2BoundedOpen.referenceMeanCurvature_pos {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    (hΩ : IsC2BoundedOpen n Ω) : 0 < referenceMeanCurvature n Ω :=
  HypersurfaceRigidity.referenceMeanCurvature_pos hn hΩ.euclideanPerimeter_pos
    hΩ.euclideanVolume_pos

/-- The reference mean curvature of `Metric.ball c r` (`r > 0`) equals `n / r`. -/
theorem referenceMeanCurvature_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    referenceMeanCurvature n (ball c r) = (n : ℝ) / r := by
  rw [referenceMeanCurvature_def, euclideanPerimeter_ball_eq n c hr,
    euclideanVolume_ball_eq n c hr, unitBallPerimeter_eq_succ_mul_unitBallVolume, pow_succ]
  field_simp [(by positivity : (n + 1 : ℝ) ≠ 0), (unitBallVolume_pos n).ne',
    pow_ne_zero n hr.ne', hr.ne']

/-- Minkowski and position-divergence identities with constant `H_c` imply `H_c = H_0(Ω)`. -/
theorem referenceMeanCurvature_eq_const_of_minkowski (n : ℕ) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H_c : ℝ} (hV : 0 < euclideanVolume n Ω)
    (hmink : ∫ x in frontier Ω, H_c * inner ℝ x (ν x) ∂μHE[n] = (n : ℝ) * euclideanPerimeter n Ω)
    (hdiv : ∫ x in frontier Ω, inner ℝ x (ν x) ∂μHE[n] = (n + 1 : ℝ) * euclideanVolume n Ω) :
    H_c = referenceMeanCurvature n Ω := by
  rw [integral_const_mul, hdiv] at hmink
  rw [referenceMeanCurvature_def, eq_div_iff (mul_pos (by positivity) hV).ne']; exact hmink

/-- On a domain with compact nonempty boundary and continuous `H`, `δ(Ω) = 0` iff `H = H_0(Ω)`. -/
theorem cmcDeficit_eq_zero_iff (n : ℕ) {Ω : Set Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hcomp : IsCompact (frontier Ω)) (hne : (frontier Ω).Nonempty)
    (hcont : ContinuousOn H (frontier Ω)) (hH₀ : referenceMeanCurvature n Ω ≠ 0) :
    cmcDeficit n Ω H = 0 ↔ ∀ x ∈ frontier Ω, H x = referenceMeanCurvature n Ω := by
  let g : Euc[n + 1] → ℝ := fun x ↦ |H x / referenceMeanCurvature n Ω - 1|
  have hbdd : BddAbove (g '' frontier Ω) :=
    (hcomp.image_of_continuousOn (((hcont.div_const _).sub continuousOn_const).abs)).bddAbove
  refine ⟨fun h0 x hx ↦ (div_eq_one_iff_eq hH₀).mp (sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (h0 ▸ le_csSup hbdd ⟨x, hx, rfl⟩) (abs_nonneg _)))), fun hconst ↦ ?_⟩
  have himg : g '' frontier Ω = {0} := by
    ext t; simp only [mem_image, mem_singleton_iff]
    refine ⟨fun ⟨x, hx, h⟩ ↦ by simp [← h, g, hconst x hx, div_self hH₀], fun ht ↦ ?_⟩
    rcases hne with ⟨x, hx⟩; exact ⟨x, hx, by simp [ht, g, hconst x hx, div_self hH₀]⟩
  rw [cmcDeficit_def, himg, csSup_singleton]

/-- On any `C^2` bounded open set (`n ≥ 1`) with mean curvature `H`, `δ(Ω) = 0` iff `H = H_0(Ω)`
along `frontier Ω` (with zero extra continuity or positivity binders). -/
theorem IsC2BoundedOpen.cmcDeficit_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H) :
    cmcDeficit n Ω H = 0 ↔ ∀ x ∈ frontier Ω, H x = referenceMeanCurvature n Ω :=
  HypersurfaceRigidity.cmcDeficit_eq_zero_iff n hΩ.isCompact_frontier hΩ.frontier_nonempty
    (hH.continuousOn_frontier hΩ) (hΩ.referenceMeanCurvature_pos hn).ne'

/-- Every open Euclidean ball of positive radius has bubbling ratio `1`. -/
@[simp] theorem bubblingRatio_ball (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    bubblingRatio n (ball c r) = 1 := by
  rw [bubblingRatio_def, euclideanPerimeter_ball_eq n c hr, euclideanVolume_ball_eq n c hr,
    mul_div_cancel_right₀ _ (unitBallPerimeter_pos n).ne', div_mul_eq_div_div_swap,
    div_self (unitBallVolume_pos n).ne', one_div, ← pow_mul, inv_pow, ← pow_mul,
    mul_comm (n + 1) n, mul_inv_cancel₀ (pow_ne_zero _ hr.ne')]

/-- A finite union of `J.card` strictly separated equal open balls has bubbling ratio `J.card`. -/
theorem bubblingRatio_disjoint_equal_balls {ι : Type*} (n : ℕ) (J : Finset ι)
    (z : ι → Euc[n + 1]) {r : ℝ} (hJ : J.Nonempty) (hr : 0 < r)
    (hdisj : Set.Pairwise (J : Set ι) fun i j ↦ 2 * r < dist (z i) (z j)) :
    bubblingRatio n (⋃ j ∈ J, ball (z j) r) = (J.card : ℝ) := by
  have hdisj_cl : Set.Pairwise (J : Set ι)
      (Function.onFun Disjoint fun j ↦ closure (ball (z j) r)) := fun i hi j hj hij ↦ by
    change Disjoint (closure (ball (z i) r)) (closure (ball (z j) r))
    rw [closure_ball _ hr.ne', closure_ball _ hr.ne', Set.disjoint_left]
    intro y hyi hyj; rw [mem_closedBall] at hyi hyj
    linarith [hdisj hi hj hij, dist_comm (z i) y ▸ dist_triangle (z i) y (z j)]
  have hP : euclideanPerimeter n (⋃ j ∈ J, ball (z j) r) =
      (J.card : ℝ) * (r ^ n * unitBallPerimeter n) := by
    rw [euclideanPerimeter_biUnion_of_disjoint_closure n J _ hdisj_cl
      (fun j _ ↦ measure_frontier_ball_ne_top n (z j) hr)]; simp [euclideanPerimeter_ball_eq n _ hr]
  have hV : euclideanVolume n (⋃ j ∈ J, ball (z j) r) =
      (J.card : ℝ) * (r ^ (n + 1) * unitBallVolume n) := by
    rw [euclideanVolume_biUnion_of_disjoint n J _
      (hdisj_cl.mono' fun _ _ h ↦ h.mono subset_closure subset_closure)
      (fun _ _ ↦ measurableSet_ball) (fun _ _ ↦ measure_ball_lt_top.ne)]
    simp [euclideanVolume_ball_eq n _ hr]
  rw [bubblingRatio_def, hP, hV,
    show (J.card : ℝ) * (r ^ n * unitBallPerimeter n) / unitBallPerimeter n = (J.card : ℝ) * r ^ n
      by field_simp [(unitBallPerimeter_pos n).ne'],
    show unitBallVolume n / ((J.card : ℝ) * (r ^ (n + 1) * unitBallVolume n)) =
      ((J.card : ℝ) * r ^ (n + 1))⁻¹ by field_simp [(unitBallVolume_pos n).ne'],
    mul_pow, ← pow_mul, inv_pow, mul_pow, ← pow_mul, mul_comm (n + 1) n, mul_inv, pow_succ]
  field_simp [pow_ne_zero n (Nat.cast_ne_zero (R := ℝ).mpr hJ.card_pos.ne'),
    pow_ne_zero (n * (n + 1)) hr.ne']

/-! ### Torsion potential, Ros–Reilly ball verification, and Heintze–Karcher deficit -/

/-- Dirichlet torsion potential on `Ω`: `C^2` on `Ω`, continuous on `closure Ω`, `Δ f = 1` in `Ω`,
and `f = 0` on `frontier Ω`. -/
def IsTorsionPotential {n : ℕ} (Ω : Set Euc[n + 1]) (f : Euc[n + 1] → ℝ) : Prop :=
  ContDiffOn ℝ 2 f Ω ∧ ContinuousOn f (closure Ω) ∧
    (∀ x ∈ Ω, Laplacian.laplacian f x = 1) ∧ (∀ x ∈ frontier Ω, f x = 0)

lemma isTorsionPotential_iff {n : ℕ} (Ω : Set Euc[n + 1]) (f : Euc[n + 1] → ℝ) :
    IsTorsionPotential Ω f ↔ ContDiffOn ℝ 2 f Ω ∧ ContinuousOn f (closure Ω) ∧
      (∀ x ∈ Ω, Laplacian.laplacian f x = 1) ∧ (∀ x ∈ frontier Ω, f x = 0) := Iff.rfl

section BallTorsion
variable (n : ℕ) (c : Euc[n + 1]) (r : ℝ)
/-- Explicit radial torsion potential `(‖x - c‖^2 - r^2) / (2 (n + 1))` of `Metric.ball c r`. -/
noncomputable def ballTorsionPotential (x : Euc[n + 1]) : ℝ :=
  (‖x - c‖ ^ 2 - r ^ 2) / (2 * (n + 1 : ℝ))

lemma ballTorsionPotential_def :
    ballTorsionPotential n c r = fun x ↦ (‖x - c‖ ^ 2 - r ^ 2) / (2 * (n + 1 : ℝ)) := rfl

@[simp] lemma ballTorsionPotential_apply (x : Euc[n + 1]) :
    ballTorsionPotential n c r x = (‖x - c‖ ^ 2 - r ^ 2) / (2 * (n + 1 : ℝ)) := rfl

/-- The gradient of the ball torsion potential is `(n + 1)⁻¹ • (x - c)`. -/
theorem gradient_ballTorsionPotential (x : Euc[n + 1]) :
    gradient (ballTorsionPotential n c r) x = (n + 1 : ℝ)⁻¹ • (x - c) := by
  have hfd : HasFDerivAt (ballTorsionPotential n c r)
      (InnerProductSpace.toDual ℝ Euc[n + 1] ((n + 1 : ℝ)⁻¹ • (x - c))) x := by
    have h1 := ((hasFDerivAt_norm_sub_sq c x).sub_const (r ^ 2)).mul_const (2 * (n + 1 : ℝ))⁻¹
    rw [show (fun y ↦ (‖y - c‖ ^ 2 - r ^ 2) * (2 * (n + 1 : ℝ))⁻¹) =
      ballTorsionPotential n c r from funext fun _ ↦ (div_eq_mul_inv _ _).symm] at h1
    convert h1 using 1; ext v; simp; field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- The Hessian of `ballTorsionPotential` equals `(n + 1)⁻¹ • id` (Ros–Reilly equality case). -/
theorem fderiv_gradient_ballTorsionPotential (x : Euc[n + 1]) :
    fderiv ℝ (gradient (ballTorsionPotential n c r)) x =
      (n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Euc[n + 1] := by
  rw [funext (gradient_ballTorsionPotential n c r)]
  exact (hasFDerivAt_inv_succ_smul_sub n c x).fderiv

/-- The ball torsion potential satisfies `Δ f = 1` everywhere on `ℝ^{n+1}`. -/
theorem laplacian_ballTorsionPotential (x : Euc[n + 1]) :
    Laplacian.laplacian (ballTorsionPotential n c r) x = 1 := by
  have h2fd : HasFDerivAt (fderiv ℝ (ballTorsionPotential n c r))
      ((InnerProductSpace.toDual ℝ Euc[n + 1]).toContinuousLinearMap.comp
        ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ Euc[n + 1])) x := by
    rw [show fderiv ℝ (ballTorsionPotential n c r) = fun y ↦
      InnerProductSpace.toDual ℝ Euc[n + 1] ((n + 1 : ℝ)⁻¹ • (y - c)) by
        ext y v; rw [← toDual_gradient, gradient_ballTorsionPotential]]
    exact (InnerProductSpace.toDual ℝ Euc[n + 1]).toContinuousLinearMap.hasFDerivAt.comp x
      (hasFDerivAt_inv_succ_smul_sub n c x)
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (ballTorsionPotential n c r) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) x]
  simp_rw [iteratedFDeriv_two_apply, h2fd.fderiv]
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0)]
end BallTorsion

/-- On `Metric.sphere c r`, `‖∇ f‖ = r / (n + 1)` for the ball torsion potential. -/
theorem norm_gradient_ballTorsionPotential_on_sphere (n : ℕ) (c : Euc[n + 1]) {r : ℝ}
    {x : Euc[n + 1]} (hx : x ∈ sphere c r) :
    ‖gradient (ballTorsionPotential n c r) x‖ = r / (n + 1 : ℝ) := by
  rw [gradient_ballTorsionPotential, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n + 1 : ℝ))),
    mem_sphere_iff_norm.mp hx, inv_mul_eq_div]

/-- On `Metric.ball c r` with `r > 0`, `ballTorsionPotential n c r` solves the torsion PDE. -/
theorem isTorsionPotential_ballTorsionPotential (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    IsTorsionPotential (ball c r) (ballTorsionPotential n c r) := by
  have hcd : ContDiff ℝ 2 (ballTorsionPotential n c r) :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _
  refine ⟨hcd.contDiffOn, hcd.continuous.continuousOn,
    fun x _ ↦ laplacian_ballTorsionPotential n c r x, fun x hx ↦ ?_⟩
  rw [frontier_ball c hr.ne', mem_sphere_iff_norm] at hx; simp [ballTorsionPotential_apply, hx]

/-- The zero function is not a torsion potential on any open ball of positive radius. -/
theorem not_isTorsionPotential_zero (n : ℕ) (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r) :
    ¬ IsTorsionPotential (ball c r) 0 := fun h ↦ by
  have h1 : Laplacian.laplacian (fun _ : Euc[n + 1] ↦ (0 : ℝ)) c = 1 := h.2.2.1 c (mem_ball_self hr)
  rw [InnerProductSpace.laplacian_const] at h1; norm_num at h1

section HeintzeKarcher
variable (n : ℕ) (Ω : Set Euc[n + 1]) (H : Euc[n + 1] → ℝ)
/-- The Heintze–Karcher integral `∫_{∂Ω} (n / H) dℋ^n`. -/
noncomputable def heintzeKarcherIntegral : ℝ := ∫ x in frontier Ω, (n : ℝ) / H x ∂μHE[n]

lemma heintzeKarcherIntegral_def :
    heintzeKarcherIntegral n Ω H = ∫ x in frontier Ω, (n : ℝ) / H x ∂μHE[n] := rfl

/-- The Heintze–Karcher deficit `η(Ω) = 1 - (n + 1) |Ω| / ∫_{∂Ω} (n / H) dℋ^n`. -/
noncomputable def heintzeKarcherDeficit : ℝ :=
  1 - (n + 1 : ℝ) * euclideanVolume n Ω / heintzeKarcherIntegral n Ω H

lemma heintzeKarcherDeficit_def : heintzeKarcherDeficit n Ω H =
    1 - (n + 1 : ℝ) * euclideanVolume n Ω / heintzeKarcherIntegral n Ω H := rfl
end HeintzeKarcher

/-- When the Heintze–Karcher integral is positive, `η(Ω) ≥ 0` iff `(n + 1) |Ω| ≤ ∫_{∂Ω} n / H`. -/
theorem heintzeKarcherDeficit_nonneg_iff (n : ℕ) {Ω : Set Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hI : 0 < heintzeKarcherIntegral n Ω H) :
    0 ≤ heintzeKarcherDeficit n Ω H ↔
      (n + 1 : ℝ) * euclideanVolume n Ω ≤ heintzeKarcherIntegral n Ω H := by
  rw [heintzeKarcherDeficit_def, sub_nonneg, div_le_one hI]

/-- When the Heintze–Karcher integral is positive, `η(Ω) = 0` iff `∫_{∂Ω} n / H = (n + 1) |Ω|`. -/
theorem heintzeKarcherDeficit_eq_zero_iff (n : ℕ) {Ω : Set Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hI : 0 < heintzeKarcherIntegral n Ω H) :
    heintzeKarcherDeficit n Ω H = 0 ↔
      heintzeKarcherIntegral n Ω H = (n + 1 : ℝ) * euclideanVolume n Ω := by
  rw [heintzeKarcherDeficit_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq hI.ne', eq_comm]

/-- Whenever `n ≥ 1`, `|Ω| > 0`, `P(Ω) > 0`, `n / H` is integrable on `∂Ω`, the normalized
oscillation is bounded above, and `δ(Ω) < 1`, we have `η(Ω) ≤ δ(Ω)`. -/
theorem heintzeKarcherDeficit_le_cmcDeficit (n : ℕ) (hn : 1 ≤ n) {Ω : Set Euc[n + 1]}
    {H : Euc[n + 1] → ℝ} (hV : 0 < euclideanVolume n Ω) (hP : 0 < euclideanPerimeter n Ω)
    (hInt : IntegrableOn (fun x ↦ (n : ℝ) / H x) (frontier Ω) μHE[n])
    (hBdd : BddAbove ((fun x ↦ |H x / referenceMeanCurvature n Ω - 1|) '' frontier Ω))
    (hδ : cmcDeficit n Ω H < 1) :
    heintzeKarcherDeficit n Ω H ≤ cmcDeficit n Ω H := by
  set H₀ : ℝ := referenceMeanCurvature n Ω; set δ : ℝ := cmcDeficit n Ω H
  have hH₀ : 0 < H₀ := referenceMeanCurvature_pos hn hP hV; have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ
  have h1pδ : 0 < 1 + δ := by linarith [cmcDeficit_nonneg n Ω H]
  have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ ↦ c) (frontier Ω) μHE[n] :=
    fun _ ↦ integrableOn_const (hs := (ENNReal.toReal_pos_iff.mp hP).2.ne)
  have hH_abs : ∀ x ∈ frontier Ω, |H x / H₀ - 1| ≤ δ := fun x hx ↦ le_csSup hBdd ⟨x, hx, rfl⟩
  have hH_lower : ∀ x ∈ frontier Ω, (1 - δ) * H₀ ≤ H x := fun x hx ↦
    (le_div_iff₀ hH₀).mp (by linarith [(abs_le.mp (hH_abs x hx)).1])
  have hH_upper : ∀ x ∈ frontier Ω, H x ≤ (1 + δ) * H₀ := fun x hx ↦
    (div_le_iff₀ hH₀).mp (by linarith [(abs_le.mp (hH_abs x hx)).2])
  have hI_le : heintzeKarcherIntegral n Ω H ≤ ((n + 1 : ℝ) * euclideanVolume n Ω) / (1 - δ) := by
    have hmono := setIntegral_mono_on hInt (hconst_int ((n : ℝ) / ((1 - δ) * H₀)))
      isClosed_frontier.measurableSet fun x hx ↦
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (mul_pos h1mδ hH₀) (hH_lower x hx)
    rw [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono; refine hmono.trans_eq ?_
    rw [← euclideanPerimeter_def]; simp only [H₀, referenceMeanCurvature_def]
    field_simp [(Nat.cast_pos.mpr hn).ne', (by positivity : (n + 1 : ℝ) ≠ 0), hV.ne', hP.ne',
      h1mδ.ne']
  have hI_pos : 0 < heintzeKarcherIntegral n Ω H := by
    have hmono := setIntegral_mono_on (hconst_int ((n : ℝ) / ((1 + δ) * H₀))) hInt
      isClosed_frontier.measurableSet fun x hx ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg n)
        (lt_of_lt_of_le (mul_pos h1mδ hH₀) (hH_lower x hx)) (hH_upper x hx)
    rw [setIntegral_const, Measure.real_def, smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos hP (div_pos (Nat.cast_pos.mpr hn) (mul_pos h1pδ hH₀))) hmono
  rw [heintzeKarcherDeficit_def]
  linarith [(le_div_iff₀ hI_pos).mpr (by linarith [(le_div_iff₀ h1mδ).mp hI_le] :
    (1 - δ) * heintzeKarcherIntegral n Ω H ≤ (n + 1 : ℝ) * euclideanVolume n Ω)]

/-! ### Tangential gradient, hypersurface diffeomorphisms, and Frobenius norm -/

section TangentialGrad
variable {n : ℕ} (ν : Euc[n + 1] → Euc[n + 1])
/-- The tangential gradient `∇_τ f(x) = ∇ f(x) - ⟨∇ f(x), ν(x)⟩ ν(x)` of `f` along `ν`. -/
noncomputable def tangentialGrad (f : Euc[n + 1] → ℝ) (x : Euc[n + 1]) : Euc[n + 1] :=
  gradient f x - inner ℝ (gradient f x) (ν x) • ν x

lemma tangentialGrad_def (f : Euc[n + 1] → ℝ) (x : Euc[n + 1]) :
    tangentialGrad ν f x = gradient f x - inner ℝ (gradient f x) (ν x) • ν x := rfl

/-- The tangential gradient of a constant function vanishes everywhere. -/
@[simp] theorem tangentialGrad_const (c : ℝ) (x : Euc[n + 1]) :
    tangentialGrad ν (fun _ ↦ c) x = 0 := by simp [tangentialGrad_def]

/-- The tangential gradient of the zero function vanishes everywhere. -/
@[simp] theorem tangentialGrad_zero (x : Euc[n + 1]) :
    tangentialGrad ν 0 x = 0 := tangentialGrad_const ν 0 x
end TangentialGrad

section TangentialGradProps
variable {n : ℕ} {ν : Euc[n + 1] → Euc[n + 1]} {f : Euc[n + 1] → ℝ} {x : Euc[n + 1]}
/-- Whenever `‖ν x‖ = 1`, the tangential gradient at `x` is orthogonal to `ν x`. -/
theorem inner_tangentialGrad_normal (hν : ‖ν x‖ = 1) :
    inner ℝ (tangentialGrad ν f x) (ν x) = 0 := by
  simp [tangentialGrad_def, inner_sub_left, real_inner_smul_left, hν]

/-- Whenever `‖ν x‖ = 1`, `‖tangentialGrad ν f x‖ ≤ ‖gradient f x‖`. -/
theorem norm_tangentialGrad_le (hν : ‖ν x‖ = 1) : ‖tangentialGrad ν f x‖ ≤ ‖gradient f x‖ := by
  have hsq : ‖gradient f x‖ ^ 2 =
      ‖tangentialGrad ν f x‖ ^ 2 + ‖inner ℝ (gradient f x) (ν x) • ν x‖ ^ 2 := by
    conv_lhs => rw [show gradient f x = tangentialGrad ν f x + inner ℝ (gradient f x) (ν x) • ν x
      by simp [tangentialGrad_def]]
    rw [norm_add_sq_real, real_inner_smul_right, inner_tangentialGrad_normal hν]; ring
  nlinarith [norm_nonneg (tangentialGrad ν f x), norm_nonneg (gradient f x),
    sq_nonneg ‖inner ℝ (gradient f x) (ν x) • ν x‖]
end TangentialGradProps

/-- Two functions differentiable at `x ∈ Metric.sphere c r` (`r > 0`) that agree on the sphere
have the same tangential gradient with respect to the outward radial unit normal. -/
theorem tangentialGrad_eq_of_eqOn_sphere {n : ℕ} (c : Euc[n + 1]) {r : ℝ} (hr : 0 < r)
    {x : Euc[n + 1]} (hx : x ∈ sphere c r) {f g : Euc[n + 1] → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hfg : EqOn f g (sphere c r)) :
    tangentialGrad (fun y ↦ r⁻¹ • (y - c)) f x = tangentialGrad (fun y ↦ r⁻¹ • (y - c)) g x := by
  let ν : Euc[n + 1] → Euc[n + 1] := fun y ↦ r⁻¹ • (y - c)
  have hxc : ‖x - c‖ = r := mem_sphere_iff_norm.mp hx
  have hν : ‖ν x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hxc, inv_mul_cancel₀ hr.ne']
  let h := f - g; let v := tangentialGrad ν h x
  have hh_grad : HasGradientAt h (gradient f x - gradient g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasGradientAt.sub hg.hasGradientAt
  have hv_perp : inner ℝ (x - c) v = 0 := by
    have h0 := inner_tangentialGrad_normal (f := h) hν
    rw [show ν x = r⁻¹ • (x - c) from rfl, real_inner_smul_right, real_inner_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hr.ne')
  have hfr : x ∈ frontier (ball c r) := by rwa [frontier_ball c hr.ne']
  rcases ball_defining_fn c hr hfr with ⟨hcd, -, hφfr, hg_ne⟩
  rcases exists_frontier_curve_tangent hfr isOpen_univ (mem_univ x) hcd hφfr hg_ne
    (by rw [(hasGradientAt_norm_sub_sq_sub c r x).gradient, real_inner_smul_left, hv_perp,
          mul_zero]) with ⟨γ, hγ0, hγfr, hγd⟩
  have hfd : HasFDerivAt h (InnerProductSpace.toDual ℝ _ (gradient h x)) (γ 0) :=
    hγ0.symm ▸ hh_grad.gradient ▸ hasGradientAt_iff_hasFDerivAt.mp hh_grad
  have hcomp : HasDerivAt (h ∘ γ) (inner ℝ (gradient h x) v) 0 :=
    (hfd.comp_hasDerivAt 0 hγd).congr_deriv InnerProductSpace.toDual_apply_apply
  have hev : (h ∘ γ) =ᶠ[𝓝 0] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [hγfr] with t ht
    rw [frontier_ball c hr.ne'] at ht; exact sub_eq_zero.mpr (hfg ht)
  have hinner0 : inner ℝ (gradient h x) v = 0 :=
    hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  rw [show gradient h x = v + inner ℝ (gradient h x) (ν x) • ν x by simp [v, tangentialGrad_def],
    inner_add_left, real_inner_smul_left, real_inner_comm v (ν x),
    show inner ℝ v (ν x) = 0 from inner_tangentialGrad_normal (f := h) hν,
    real_inner_self_eq_norm_sq] at hinner0
  have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  apply sub_eq_zero.mp
  calc tangentialGrad ν f x - tangentialGrad ν g x
      = (gradient f x - gradient g x) - inner ℝ (gradient f x - gradient g x) (ν x) • ν x := by
        simp [tangentialGrad_def, inner_sub_left, sub_smul]; abel
    _ = v := by simp [v, tangentialGrad_def, hh_grad.gradient]
    _ = 0 := hv0

section HypersurfaceDiffeo
variable {n : ℕ}
/-- A `C^k`-diffeomorphism `F` between hypersurfaces `S₁` and `S₂` via ambient open extensions. -/
def IsHypersurfaceDiffeo (k : WithTop ℕ∞) (S₁ S₂ : Set Euc[n + 1])
    (F : Euc[n + 1] → Euc[n + 1]) : Prop :=
  ∃ (W₁ W₂ : Set Euc[n + 1]) (G : Euc[n + 1] → Euc[n + 1]),
    IsOpen W₁ ∧ S₁ ⊆ W₁ ∧ IsOpen W₂ ∧ S₂ ⊆ W₂ ∧ ContDiffOn ℝ k F W₁ ∧ ContDiffOn ℝ k G W₂ ∧
    MapsTo F S₁ S₂ ∧ MapsTo G S₂ S₁ ∧ LeftInvOn G F S₁ ∧ RightInvOn G F S₂

lemma isHypersurfaceDiffeo_iff (k : WithTop ℕ∞) (S₁ S₂ : Set Euc[n + 1])
    (F : Euc[n + 1] → Euc[n + 1]) :
    IsHypersurfaceDiffeo k S₁ S₂ F ↔ ∃ (W₁ W₂ : Set Euc[n + 1]) (G : Euc[n + 1] → Euc[n + 1]),
      IsOpen W₁ ∧ S₁ ⊆ W₁ ∧ IsOpen W₂ ∧ S₂ ⊆ W₂ ∧ ContDiffOn ℝ k F W₁ ∧ ContDiffOn ℝ k G W₂ ∧
      MapsTo F S₁ S₂ ∧ MapsTo G S₂ S₁ ∧ LeftInvOn G F S₁ ∧ RightInvOn G F S₂ := Iff.rfl

/-- The identity map is a `C^k`-diffeomorphism from any hypersurface `S` to itself. -/
theorem isHypersurfaceDiffeo_id (k : WithTop ℕ∞) (S : Set Euc[n + 1]) :
    IsHypersurfaceDiffeo k S S id :=
  ⟨univ, univ, id, isOpen_univ, subset_univ S, isOpen_univ, subset_univ S,
    contDiff_id.contDiffOn, contDiff_id.contDiffOn, mapsTo_id S, mapsTo_id S,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A `C^k`-diffeomorphism between `S₁` and `S₂` restricts to a bijection `S₁ → S₂`. -/
theorem IsHypersurfaceDiffeo.bijOn {k : WithTop ℕ∞} {S₁ S₂ : Set Euc[n + 1]}
    {F : Euc[n + 1] → Euc[n + 1]} (h : IsHypersurfaceDiffeo k S₁ S₂ F) : BijOn F S₁ S₂ := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hF, hG, hl, hr⟩; exact InvOn.bijOn ⟨hl, hr⟩ hF hG

/-- A `C^k`-diffeomorphism between `S₁` and `S₂` induces a homeomorphism `S₁ ≃ₜ S₂`. -/
theorem IsHypersurfaceDiffeo.nonempty_homeomorph {k : WithTop ℕ∞} {S₁ S₂ : Set Euc[n + 1]}
    {F : Euc[n + 1] → Euc[n + 1]} (h : IsHypersurfaceDiffeo k S₁ S₂ F) : Nonempty (S₁ ≃ₜ S₂) := by
  rcases h with ⟨_, _, G, _, hS₁, _, hS₂, hFcd, hGcd, hF, hG, hl, hr⟩
  exact ⟨⟨⟨fun x ↦ ⟨F x.val, hF x.property⟩, fun y ↦ ⟨G y.val, hG y.property⟩, fun x ↦ Subtype.ext
      (hl x.property),
    fun y ↦ Subtype.ext (hr y.property)⟩, (hFcd.continuousOn.mono hS₁).domRestrict.subtype_mk _,
    (hGcd.continuousOn.mono hS₂).domRestrict.subtype_mk _⟩⟩
end HypersurfaceDiffeo

section FrobeniusNorm
variable {d : ℕ} (A : Euc[d] →L[ℝ] Euc[d])
/-- The squared Frobenius norm `∑ i, ‖A e_i‖^2` of a continuous linear endomorphism of `ℝ^d`. -/
noncomputable def frobeniusNormSq : ℝ := ∑ i : Fin d, ‖A e[i]‖ ^ 2

lemma frobeniusNormSq_def : frobeniusNormSq A = ∑ i : Fin d, ‖A e[i]‖ ^ 2 := rfl

/-- The Frobenius norm `√(∑ i, ‖A e_i‖^2)` of a continuous linear endomorphism of `ℝ^d`. -/
noncomputable def frobeniusNorm : ℝ := Real.sqrt (frobeniusNormSq A)

lemma frobeniusNorm_def : frobeniusNorm A = Real.sqrt (frobeniusNormSq A) := rfl

/-- The squared Frobenius norm is always nonnegative. -/
theorem frobeniusNormSq_nonneg : 0 ≤ frobeniusNormSq A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Frobenius norm is always nonnegative. -/
theorem frobeniusNorm_nonneg : 0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

/-- The square of the Frobenius norm equals `frobeniusNormSq`. -/
theorem sq_frobeniusNorm : frobeniusNorm A ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

/-- The operator norm of a linear endomorphism of `ℝ^d` is bounded above by its Frobenius norm. -/
theorem opNorm_le_frobeniusNorm : ‖A‖ ≤ frobeniusNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound A (frobeniusNorm_nonneg A) fun x ↦ ?_
  have hle : ‖A x‖ ≤ ∑ i : Fin d, |x i| * ‖A e[i]‖ := by
    conv_lhs => rw [show x = ∑ i : Fin d, x i • e[i] by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hsq : ‖A x‖ ^ 2 ≤ (frobeniusNorm A * ‖x‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ |x i|) (fun i ↦ ‖A e[i]‖)).trans_eq (by
        rw [show ∑ i : Fin d, |x i| ^ 2 = ‖x‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp,
          ← frobeniusNormSq_def, ← sq_frobeniusNorm]; ring))
  nlinarith [norm_nonneg (A x), mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x)]
end FrobeniusNorm

/-- The squared Frobenius norm of the zero operator is `0`. -/
@[simp] theorem frobeniusNormSq_zero {d : ℕ} : frobeniusNormSq (0 : Euc[d] →L[ℝ] Euc[d]) = 0 := by
  simp [frobeniusNormSq_def]

/-- The Frobenius norm of the zero operator is `0`. -/
@[simp] theorem frobeniusNorm_zero {d : ℕ} : frobeniusNorm (0 : Euc[d] →L[ℝ] Euc[d]) = 0 := by
  simp [frobeniusNorm_def]

/-- The squared Frobenius norm of `c • id` on `ℝ^d` equals `d * c^2`. -/
theorem frobeniusNormSq_smul_id {d : ℕ} (c : ℝ) :
    frobeniusNormSq (c • ContinuousLinearMap.id ℝ Euc[d]) = d * c ^ 2 := by
  simp [frobeniusNormSq_def, norm_smul]

/-- The Frobenius norm of `c • id` on `ℝ^d` equals `√d * |c|`. -/
theorem frobeniusNorm_smul_id {d : ℕ} (c : ℝ) :
    frobeniusNorm (c • ContinuousLinearMap.id ℝ Euc[d]) = Real.sqrt d * |c| := by
  rw [frobeniusNorm_def, frobeniusNormSq_smul_id, Real.sqrt_mul (Nat.cast_nonneg d),
    Real.sqrt_sq_eq_abs]

end HypersurfaceRigidity
