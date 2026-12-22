module

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Geometry.AffineDifferentialGeometry.PlaneCurve
public import PaperLib.Geometry.Euclidean.PlanarCurve

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Affine Curve-Shortening Flow

Classical geometric and analytic theory of the planar affine curve-shortening flow
$\langle \partial_t \Gamma, N \rangle = \mathrm{cbrt}(\kappa)$ on `EuclideanSpace ℝ (Fin 2)`
following G. Sapiro and A. Tannenbaum (1993, 1994) and F. Cao, *Geometric Curve Evolution and Image
Processing*, Lecture Notes in Mathematics 1805, Springer (2003), built directly on
`Real.signedCbrt`, `EuclideanGeometry.planarUnitNormal`, and
`EuclideanGeometry.planarSignedCurvature`:
1. **Equiaffine–Euclidean bridge and Monge graph curvature**: identification of
   `Affine.planarDetForm` with `EuclideanGeometry.planarCross`
   (`Affine.planarDetForm_eq_planarCross`), of `EuclideanGeometry.planarSignedCurvature` with
   `Affine.affineWronskian` (`Affine.planarSignedCurvature_eq_affineWronskian`), and Monge graph
   curvature formulas (`Affine.planarSignedCurvature_graph`,
   `Affine.planarSignedCurvature_graph_rpow`).
2. **Affine curve-shortening flow**: `Affine.IsAffineCurveShorteningFlow`, equivalence with the
   parameter-metric-free determinant law $\det(\Gamma_u, \Gamma_t) = \mathrm{cbrt}(W(\Gamma))$
   (`Affine.isAffineCurveShorteningFlow_iff_planarDetForm`), equivariance under unimodular affine
   maps (`Affine.IsAffineCurveShorteningFlow.affineMap_comp` and
   `Affine.isAffineCurveShorteningFlow_affineEquiv_comp_iff`), and the graphical parabolic PDE
   $f_t = \mathrm{cbrt}(f_{xx})$ (`Affine.isAffineCurveShorteningFlow_graph_iff`).
3. **Canonical solutions and sharpness**: translating parabolas
   (`Affine.isAffineCurveShorteningFlow_parabola`), homothetically shrinking circles with finite
   extinction time $\frac{3}{4} r_0^{4/3}$ (`Affine.isAffineCurveShorteningFlow_shrinkingCircle`,
   `Affine.shrinkingCircle_zero_and_extinction`), stationary lines, and non-existence for
   non-stationary translating lines (`Affine.not_isAffineCurveShorteningFlow_translating_line`).

## Main declarations

- `Affine.planarDetForm_eq_planarCross`, `Affine.affineWronskian_planarDetForm_eq_planarCross`,
  `Affine.planarSignedCurvature_eq_affineWronskian`, `Affine.planarSignedCurvature_graph`,
  `Affine.planarSignedCurvature_graph_rpow`.
- `Affine.IsAffineCurveShorteningFlow`, `Affine.isAffineCurveShorteningFlow_iff_planarDetForm`,
  `Affine.IsAffineCurveShorteningFlow.affineMap_comp`,
  `Affine.isAffineCurveShorteningFlow_affineEquiv_comp_iff`,
  `Affine.isAffineCurveShorteningFlow_graph_iff`.
- `Affine.isAffineCurveShorteningFlow_parabola`,
  `Affine.deriv_time_parabola_flow`,
  `Affine.planarSignedCurvature_parabola_pos`,
  `Affine.isAffineCurveShorteningFlow_shrinkingCircle`,
  `Affine.shrinkingCircle_zero_and_extinction`,
  `Affine.isAffineCurveShorteningFlow_stationary_line`,
  `Affine.not_isAffineCurveShorteningFlow_translating_line`.

## References

* Günter Rote, Moritz Rüber, Morteza Saghafian, *Grid Peeling of Parabolas*, arXiv:2402.15787
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace Topology

namespace Affine

section PlanarBridgeAndGraphCurvature

private def stdBasis0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def stdBasis1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma toLp_vec2_eq_smul (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) = a • stdBasis0 + b • stdBasis1 := by
  ext i; fin_cases i <;> simp [stdBasis0, stdBasis1]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_fin2]; ring_nf

private lemma inner_stdBasis1_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪stdBasis1, v⟫_ℝ = v 1 := by
  rw [inner_fin2]; simp [stdBasis1]

private lemma hasDerivAt_toLp_vec2 {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) s := by
  rw [show (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2))) =
      fun x ↦ f x • stdBasis0 + g x • stdBasis1 from funext fun x ↦ toLp_vec2_eq_smul (f x) (g x),
    toLp_vec2_eq_smul f' g']
  exact (hf.smul_const stdBasis0).add (hg.smul_const stdBasis1)

private lemma contDiffAt_toLp_vec2 {n : WithTop ℕ∞} {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hg : ContDiffAt ℝ n g s) :
    ContDiffAt ℝ n (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2))) s := by
  rw [show (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2))) =
      fun x ↦ f x • stdBasis0 + g x • stdBasis1 from funext fun x ↦ toLp_vec2_eq_smul (f x) (g x)]
  exact (hf.smul contDiffAt_const).add (hg.smul contDiffAt_const)

private lemma deriv_graph_vec2 {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun s ↦ (WithLp.toLp 2 ![s, f s] : EuclideanSpace ℝ (Fin 2))) x =
      WithLp.toLp 2 ![1, deriv f x] :=
  (hasDerivAt_toLp_vec2 (hasDerivAt_id x) hf.hasDerivAt).deriv

private lemma deriv_deriv_graph_vec2 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun s ↦ (WithLp.toLp 2 ![s, f s] : EuclideanSpace ℝ (Fin 2)))) x =
      WithLp.toLp 2 ![0, deriv (deriv f) x] := by
  have hev : deriv (fun s ↦ (WithLp.toLp 2 ![s, f s] : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝 x]
      fun s ↦ WithLp.toLp 2 ![1, deriv f s] := by
    filter_upwards [hf.eventually (by simp)] with s hs
    exact deriv_graph_vec2 ((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
      one_ne_zero)
  have hdf' : DifferentiableAt ℝ (deriv f) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact hev.deriv_eq.trans (hasDerivAt_toLp_vec2 (hasDerivAt_const x 1) hdf'.hasDerivAt).deriv

/-- The canonical planar determinant form `Affine.planarDetForm ![u, v]` coincides with the
Euclidean planar cross product `EuclideanGeometry.planarCross u v`. -/
theorem planarDetForm_eq_planarCross (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![u, v] = EuclideanGeometry.planarCross u v := by
  rw [planarDetForm_apply, EuclideanGeometry.planarCross_def]

/-- The affine Wronskian with respect to `Affine.planarDetForm` equals
`EuclideanGeometry.planarCross (deriv γ u) (deriv (deriv γ) u)`. -/
theorem affineWronskian_planarDetForm_eq_planarCross
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    affineWronskian planarDetForm γ u =
      EuclideanGeometry.planarCross (deriv γ u) (deriv (deriv γ) u) := by
  rw [affineWronskian_apply, planarDetForm_eq_planarCross]

/-- Bridge between Euclidean signed curvature and the affine Wronskian of `Affine.planarDetForm`:
$\kappa(\gamma)(u) = W_{\det}(\gamma)(u) / \lVert \gamma'(u) \rVert^3$. -/
theorem planarSignedCurvature_eq_affineWronskian (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanGeometry.planarSignedCurvature γ u =
      affineWronskian planarDetForm γ u / ‖deriv γ u‖ ^ 3 := by
  rw [EuclideanGeometry.planarSignedCurvature_def, affineWronskian_planarDetForm_eq_planarCross]

private lemma inner_planarUnitNormal_right (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, EuclideanGeometry.planarUnitNormal γ u⟫_ℝ =
      planarDetForm ![deriv γ u, v] / ‖deriv γ u‖ := by
  rw [EuclideanGeometry.planarUnitNormal_def, EuclideanGeometry.planarUnitTangent_def,
    EuclideanGeometry.rot90_smul, inner_smul_right, real_inner_comm,
    ← EuclideanGeometry.planarCross_eq_inner_rot90, ← planarDetForm_eq_planarCross, inv_mul_eq_div]

/-- Signed Euclidean curvature of a $C^2$ Monge graph $s \mapsto (s, f(s))$ at $x$:
$\kappa = f''(x) / (\sqrt{1 + f'(x)^2})^3$. -/
theorem planarSignedCurvature_graph {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    EuclideanGeometry.planarSignedCurvature (fun s ↦ WithLp.toLp 2 ![s, f s]) x =
      deriv (deriv f) x / (Real.sqrt (1 + (deriv f x) ^ 2)) ^ 3 := by
  have hdf : DifferentiableAt ℝ f x :=
    (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  rw [planarSignedCurvature_eq_affineWronskian, affineWronskian_apply, deriv_graph_vec2 hdf,
    deriv_deriv_graph_vec2 hf, planarDetForm_apply, norm_fin2]
  simp

/-- Real-power form of Monge graph signed curvature:
$\kappa = f''(x) / (1 + f'(x)^2)^{3/2}$. -/
theorem planarSignedCurvature_graph_rpow {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    EuclideanGeometry.planarSignedCurvature (fun s ↦ WithLp.toLp 2 ![s, f s]) x =
      deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) := by
  rw [planarSignedCurvature_graph hf, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul (by positivity)]
  norm_num

end PlanarBridgeAndGraphCurvature

section FlowAndEquivariance

/-- A time-indexed family of planar curves $\Gamma : \mathbb{R} \to \mathbb{R} \to \mathbb{R}^2$
satisfies the *planar affine curve-shortening flow* on time set $I$ and parameter set $U$ if for
all $t \in I$ and $u \in U$, $u \mapsto \Gamma(t, u)$ is $C^2$ and regular at $u$,
$\tau \mapsto \Gamma(\tau, u)$ is differentiable at $t$, and the normal velocity equals
$\mathrm{cbrt}(\kappa(\Gamma_t)(u))$. -/
def IsAffineCurveShorteningFlow (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (I U : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ u ∈ U, ContDiffAt ℝ 2 (Γ t) u ∧ deriv (Γ t) u ≠ 0 ∧
    DifferentiableAt ℝ (fun τ ↦ Γ τ u) t ∧
    ⟪deriv (fun τ ↦ Γ τ u) t, EuclideanGeometry.planarUnitNormal (Γ t) u⟫_ℝ =
      Real.signedCbrt (EuclideanGeometry.planarSignedCurvature (Γ t) u)

/-- Definitional unfolding of `Affine.IsAffineCurveShorteningFlow`. -/
lemma isAffineCurveShorteningFlow_def (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (I U : Set ℝ) :
    IsAffineCurveShorteningFlow Γ I U =
      (∀ t ∈ I, ∀ u ∈ U, ContDiffAt ℝ 2 (Γ t) u ∧ deriv (Γ t) u ≠ 0 ∧
        DifferentiableAt ℝ (fun τ ↦ Γ τ u) t ∧
        ⟪deriv (fun τ ↦ Γ τ u) t, EuclideanGeometry.planarUnitNormal (Γ t) u⟫_ℝ =
          Real.signedCbrt (EuclideanGeometry.planarSignedCurvature (Γ t) u)) := by rfl

/-- Pointwise characterization of `Affine.IsAffineCurveShorteningFlow`. -/
@[simp, grind =] lemma isAffineCurveShorteningFlow_iff
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ} :
    IsAffineCurveShorteningFlow Γ I U ↔
      ∀ t ∈ I, ∀ u ∈ U, ContDiffAt ℝ 2 (Γ t) u ∧ deriv (Γ t) u ≠ 0 ∧
        DifferentiableAt ℝ (fun τ ↦ Γ τ u) t ∧
        ⟪deriv (fun τ ↦ Γ τ u) t, EuclideanGeometry.planarUnitNormal (Γ t) u⟫_ℝ =
          Real.signedCbrt (EuclideanGeometry.planarSignedCurvature (Γ t) u) := by rfl

/-- Spatial $C^2$ regularity at $(t, u)$ along `Affine.IsAffineCurveShorteningFlow`. -/
lemma IsAffineCurveShorteningFlow.contDiffAt {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ}
    (h : IsAffineCurveShorteningFlow Γ I U) {t u : ℝ} (ht : t ∈ I) (hu : u ∈ U) :
    ContDiffAt ℝ 2 (Γ t) u := (h t ht u hu).1

/-- Spatial immersion regularity $\partial_u \Gamma(t, u) \neq 0$ along the flow. -/
lemma IsAffineCurveShorteningFlow.deriv_ne_zero {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {I U : Set ℝ} (h : IsAffineCurveShorteningFlow Γ I U) {t u : ℝ} (ht : t ∈ I) (hu : u ∈ U) :
    deriv (Γ t) u ≠ 0 := (h t ht u hu).2.1

/-- Time differentiability at $(t, u)$ along `Affine.IsAffineCurveShorteningFlow`. -/
lemma IsAffineCurveShorteningFlow.differentiableAt_time
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ}
    (h : IsAffineCurveShorteningFlow Γ I U) {t u : ℝ} (ht : t ∈ I) (hu : u ∈ U) :
    DifferentiableAt ℝ (fun τ ↦ Γ τ u) t := (h t ht u hu).2.2.1

/-- Normal-velocity evolution law $\langle \partial_t \Gamma, N \rangle = \mathrm{cbrt}(\kappa)$ at
$(t, u)$. -/
lemma IsAffineCurveShorteningFlow.inner_planarUnitNormal_eq
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ}
    (h : IsAffineCurveShorteningFlow Γ I U) {t u : ℝ} (ht : t ∈ I) (hu : u ∈ U) :
    ⟪deriv (fun τ ↦ Γ τ u) t, EuclideanGeometry.planarUnitNormal (Γ t) u⟫_ℝ =
      Real.signedCbrt (EuclideanGeometry.planarSignedCurvature (Γ t) u) := (h t ht u hu).2.2.2

/-- Monotonicity of `Affine.IsAffineCurveShorteningFlow` under domain restriction. -/
lemma IsAffineCurveShorteningFlow.mono {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {I I' U U' : Set ℝ} (h : IsAffineCurveShorteningFlow Γ I U)
    (hI : I' ⊆ I) (hU : U' ⊆ U) : IsAffineCurveShorteningFlow Γ I' U' :=
  fun t ht u hu ↦ h t (hI ht) u (hU hu)

/-- At points of nonnegative signed curvature, the normal velocity along
`Affine.IsAffineCurveShorteningFlow` equals $\kappa(\Gamma_t)(u)^{1/3}$. -/
theorem IsAffineCurveShorteningFlow.inner_planarUnitNormal_of_nonneg
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ}
    (h : IsAffineCurveShorteningFlow Γ I U) {t u : ℝ} (ht : t ∈ I) (hu : u ∈ U)
    (hκ : 0 ≤ EuclideanGeometry.planarSignedCurvature (Γ t) u) :
    ⟪deriv (fun τ ↦ Γ τ u) t, EuclideanGeometry.planarUnitNormal (Γ t) u⟫_ℝ =
      (EuclideanGeometry.planarSignedCurvature (Γ t) u) ^ (1 / 3 : ℝ) :=
  (h.inner_planarUnitNormal_eq ht hu).trans (Real.signedCbrt_of_nonneg hκ)

/-- **Affine Wronskian formulation of planar affine curve-shortening flow**: the Euclidean factors
$\lVert \partial_u \Gamma \rVert$ cancel identically, so `Affine.IsAffineCurveShorteningFlow` is
equivalent to the purely equiaffine determinant equation
$\det(\partial_u \Gamma, \partial_t \Gamma) = \mathrm{cbrt}(W(\Gamma_t)(u))$. -/
theorem isAffineCurveShorteningFlow_iff_planarDetForm
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ} :
    IsAffineCurveShorteningFlow Γ I U ↔
      ∀ t ∈ I, ∀ u ∈ U, ContDiffAt ℝ 2 (Γ t) u ∧ deriv (Γ t) u ≠ 0 ∧
        DifferentiableAt ℝ (fun τ ↦ Γ τ u) t ∧
        planarDetForm ![deriv (Γ t) u, deriv (fun τ ↦ Γ τ u) t] =
          Real.signedCbrt (affineWronskian planarDetForm (Γ t) u) := by
  refine forall₂_congr fun t _ ↦ forall₂_congr fun u _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hreg ↦ and_congr_right fun _ ↦ ?_
  rw [inner_planarUnitNormal_right, planarSignedCurvature_eq_affineWronskian, Real.signedCbrt_div,
    Real.signedCbrt_cube, div_left_inj₀ (norm_ne_zero_iff.mpr hreg)]

/-- **Equiaffine equivariance**: `Affine.IsAffineCurveShorteningFlow` is preserved under
post-composition by any unimodular affine map $A : \mathbb{R}^2 \to_{\mathrm{aff}} \mathbb{R}^2$
($\det A_{\mathrm{lin}} = 1$). -/
theorem IsAffineCurveShorteningFlow.affineMap_comp
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ}
    (hΓ : IsAffineCurveShorteningFlow Γ I U)
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : LinearMap.det A.linear = 1) :
    IsAffineCurveShorteningFlow (fun t u ↦ A (Γ t u)) I U := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hA_smooth : ∀ n : WithTop ℕ∞, ContDiff ℝ n (A : EuclideanSpace ℝ (Fin 2) → _) := fun n ↦ by
    rw [A.decomp]; exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const
  rw [isAffineCurveShorteningFlow_iff_planarDetForm] at hΓ ⊢
  intro t ht u hu
  obtain ⟨hC2, hreg, hdiff_t, hdet_eq⟩ := hΓ t ht u hu
  have hdiff_u : DifferentiableAt ℝ (Γ t) u :=
    (hC2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hd_u : deriv (A ∘ Γ t) u = A.linear (deriv (Γ t) u) := deriv_affineMap_comp A hdiff_u
  have hd_t : deriv (A ∘ fun τ ↦ Γ τ u) t = A.linear (deriv (fun τ ↦ Γ τ u) t) :=
    deriv_affineMap_comp A hdiff_t
  refine ⟨(hA_smooth 2).contDiffAt.comp u hC2, ?_,
    (hA_smooth 1).differentiable one_ne_zero |>.differentiableAt.comp t hdiff_t, ?_⟩
  · change deriv (A ∘ Γ t) u ≠ 0
    rw [hd_u]; intro hzero
    have hpull := alternatingTwoForm_comp_linearMap hfin planarDetForm A.linear
      (deriv (Γ t) u) (EuclideanGeometry.rot90 (deriv (Γ t) u))
    rw [hzero, hdet, one_mul, planarDetForm_eq_planarCross, planarDetForm_eq_planarCross,
      EuclideanGeometry.planarCross_zero_left, EuclideanGeometry.planarCross_self_rot90] at hpull
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg) hpull.symm
  · change planarDetForm ![deriv (A ∘ Γ t) u, deriv (A ∘ fun τ ↦ Γ τ u) t] =
      Real.signedCbrt (affineWronskian planarDetForm (A ∘ Γ t) u)
    rw [hd_u, hd_t, alternatingTwoForm_comp_linearMap hfin planarDetForm A.linear, hdet, one_mul,
      affineWronskian_affineMap_comp_of_det_eq_one hfin planarDetForm hdet hC2, hdet_eq]

/-- Equivalence invariance of `Affine.IsAffineCurveShorteningFlow` under unimodular affine
equivalences $A : \mathbb{R}^2 \simeq_{\mathrm{aff}} \mathbb{R}^2$ with $\det A_{\mathrm{lin}} = 1$.
-/
theorem isAffineCurveShorteningFlow_affineEquiv_comp_iff
    {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {I U : Set ℝ}
    {A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hdet : LinearMap.det (A.linear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = 1) :
    IsAffineCurveShorteningFlow (fun t u ↦ A (Γ t u)) I U ↔
      IsAffineCurveShorteningFlow Γ I U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affineMap_comp (A := A.toAffineMap) hdet⟩
  have hdet_symm : LinearMap.det (A.symm.linear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = 1 := by
    have hcomp : (A.linear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _).comp
        (A.symm.linear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = LinearMap.id := by ext v i; simp
    have hmul := congrArg LinearMap.det hcomp
    rwa [LinearMap.det_comp, LinearMap.det_id, hdet, one_mul] at hmul
  simpa using h.affineMap_comp (A := A.symm.toAffineMap) hdet_symm

/-- **Graphical PDE of planar affine curve-shortening flow**: a time-dependent Monge graph
$(t, x) \mapsto (x, f(t, x))$ satisfies `Affine.IsAffineCurveShorteningFlow` on $I \times U$ if and
only if $f(t, \cdot)$ is $C^2$ at $x$, $f(\cdot, x)$ is differentiable at $t$, and
$\partial_t f(t, x) = \mathrm{cbrt}(\partial_{xx} f(t, x))$ for all $t \in I$ and $x \in U$. -/
theorem isAffineCurveShorteningFlow_graph_iff {f : ℝ → ℝ → ℝ} {I U : Set ℝ} :
    IsAffineCurveShorteningFlow (fun t x ↦ WithLp.toLp 2 ![x, f t x]) I U ↔
      ∀ t ∈ I, ∀ x ∈ U, ContDiffAt ℝ 2 (f t) x ∧
        DifferentiableAt ℝ (fun τ ↦ f τ x) t ∧
        deriv (fun τ ↦ f τ x) t = Real.signedCbrt (deriv (deriv (f t)) x) := by
  rw [isAffineCurveShorteningFlow_iff_planarDetForm]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ⟨fun ⟨hC2, _, hdiff_t, hpde⟩ ↦ ?_,
    fun ⟨hfC2, hf_t, hpde⟩ ↦ ?_⟩
  · have hfC2 : ContDiffAt ℝ 2 (f t) x := by
      have hcomp := (innerSL ℝ stdBasis1).contDiff.contDiffAt.comp x hC2
      rwa [show (innerSL ℝ stdBasis1) ∘ (fun s ↦ (WithLp.toLp 2 ![s, f t s] :
        EuclideanSpace ℝ (Fin 2))) = f t from funext fun _ ↦ inner_stdBasis1_apply _] at hcomp
    have hf_t : DifferentiableAt ℝ (fun τ ↦ f τ x) t := by
      have hcomp := (innerSL ℝ stdBasis1).differentiableAt.comp t hdiff_t
      rwa [show (innerSL ℝ stdBasis1) ∘ (fun τ ↦ (WithLp.toLp 2 ![x, f τ x] :
        EuclideanSpace ℝ (Fin 2))) = fun τ ↦ f τ x from
          funext fun _ ↦ inner_stdBasis1_apply _] at hcomp
    have hdf_x : DifferentiableAt ℝ (f t) x :=
      (hfC2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hd_t : deriv (fun τ ↦ (WithLp.toLp 2 ![x, f τ x] : EuclideanSpace ℝ (Fin 2))) t =
        WithLp.toLp 2 ![0, deriv (fun τ ↦ f τ x) t] :=
      (hasDerivAt_toLp_vec2 (hasDerivAt_const t x) hf_t.hasDerivAt).deriv
    rw [deriv_graph_vec2 hdf_x, hd_t, affineWronskian_apply, deriv_graph_vec2 hdf_x,
      deriv_deriv_graph_vec2 hfC2, planarDetForm_apply, planarDetForm_apply] at hpde
    exact ⟨hfC2, hf_t, by simpa using hpde⟩
  · have hdf_x : DifferentiableAt ℝ (f t) x :=
      (hfC2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
    have hd_t : HasDerivAt (fun τ ↦ (WithLp.toLp 2 ![x, f τ x] : EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![0, deriv (fun τ ↦ f τ x) t]) t :=
      hasDerivAt_toLp_vec2 (hasDerivAt_const t x) hf_t.hasDerivAt
    refine ⟨contDiffAt_toLp_vec2 contDiffAt_id hfC2, ?_, hd_t.differentiableAt, ?_⟩
    · rw [deriv_graph_vec2 hdf_x]; intro h0
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    · rw [deriv_graph_vec2 hdf_x, hd_t.deriv, affineWronskian_apply, deriv_graph_vec2 hdf_x,
        deriv_deriv_graph_vec2 hfC2, planarDetForm_apply, planarDetForm_apply]
      simpa using hpde

end FlowAndEquivariance

section CanonicalSolutionsAndSharpness

private lemma hasDerivAt_quad (a b d s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a * u ^ 2 / 2 + b * u + d) (a * s + b) s := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u * u) (s + s) s :=
    (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun u : ℝ ↦ a * (u * u) / 2) (a * s) s :=
    ((hsq.const_mul a).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ b * u) b s :=
    ((hasDerivAt_id' s).const_mul b).congr_deriv (by ring)
  have hsum : HasDerivAt (fun u : ℝ ↦ (a * (u * u) / 2 + b * u) + d) (a * s + b) s :=
    ((HasDerivAt.add h1 h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).add_const d
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by dsimp; ring)

private lemma deriv_deriv_quad (a b d x : ℝ) :
    deriv (deriv (fun s : ℝ ↦ a * s ^ 2 / 2 + b * s + d)) x = a := by
  rw [show deriv (fun s : ℝ ↦ a * s ^ 2 / 2 + b * s + d) = fun s ↦ a * s + b from
    funext fun s ↦ (hasDerivAt_quad a b d s).deriv]
  exact (((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (by ring) |>.deriv

private lemma hasDerivAt_const_add_mul (C k t : ℝ) : HasDerivAt (fun τ : ℝ ↦ C + τ * k) k t :=
  (((hasDerivAt_id t).mul_const k).const_add C).congr_deriv (by ring)

/-- **Translating parabola soliton**: for $a \ge 0$ and $b, c \in \mathbb{R}$, the family
$\Gamma(t, x) = (x, \frac{1}{2} a x^2 + b x + c + t a^{1/3})$ is a global eternal solution of
`Affine.IsAffineCurveShorteningFlow` on $\mathbb{R} \times \mathbb{R}$. -/
theorem isAffineCurveShorteningFlow_parabola {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    IsAffineCurveShorteningFlow
      (fun t x ↦ WithLp.toLp 2 ![x, a * x ^ 2 / 2 + b * x + c + t * a ^ (1 / 3 : ℝ)])
      univ univ := by
  rw [isAffineCurveShorteningFlow_graph_iff]; intro t _ x _
  have hC2 : ContDiff ℝ 2 (fun s : ℝ ↦ a * s ^ 2 / 2 + b * s + c + t * a ^ (1 / 3 : ℝ)) :=
    (((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).add
      (contDiff_const.mul contDiff_id)).add contDiff_const |>.add contDiff_const
  have hdt := hasDerivAt_const_add_mul (a * x ^ 2 / 2 + b * x + c) (a ^ (1 / 3 : ℝ)) t
  refine ⟨hC2.contDiffAt, hdt.differentiableAt, ?_⟩
  rw [hdt.deriv, show (fun s : ℝ ↦ a * s ^ 2 / 2 + b * s + c + t * a ^ (1 / 3 : ℝ)) =
    fun s ↦ a * s ^ 2 / 2 + b * s + (c + t * a ^ (1 / 3 : ℝ)) from funext fun _ ↦ by ring,
    deriv_deriv_quad, Real.signedCbrt_of_nonneg ha]

/-- Constant vertical velocity $(0, a^{1/3})$ of the translating parabola flow. -/
theorem deriv_time_parabola_flow (a b c t x : ℝ) :
    deriv (fun τ ↦ (WithLp.toLp 2 ![x, a * x ^ 2 / 2 + b * x + c + τ * a ^ (1 / 3 : ℝ)] :
      EuclideanSpace ℝ (Fin 2))) t = WithLp.toLp 2 ![0, a ^ (1 / 3 : ℝ)] :=
  (hasDerivAt_toLp_vec2 (hasDerivAt_const t x)
    (hasDerivAt_const_add_mul (a * x ^ 2 / 2 + b * x + c) (a ^ (1 / 3 : ℝ)) t)).deriv

/-- For $a > 0$, every time slice of the translating parabola flow has strictly positive signed
Euclidean curvature everywhere. -/
theorem planarSignedCurvature_parabola_pos {a : ℝ} (ha : 0 < a) (b c t x : ℝ) :
    0 < EuclideanGeometry.planarSignedCurvature
      (fun s ↦ WithLp.toLp 2 ![s, a * s ^ 2 / 2 + b * s + c + t * a ^ (1 / 3 : ℝ)]) x := by
  have hC2 : ContDiff ℝ 2 (fun s : ℝ ↦ a * s ^ 2 / 2 + b * s + c + t * a ^ (1 / 3 : ℝ)) :=
    (((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).add
      (contDiff_const.mul contDiff_id)).add contDiff_const |>.add contDiff_const
  rw [planarSignedCurvature_graph_rpow hC2.contDiffAt,
    show (fun s : ℝ ↦ a * s ^ 2 / 2 + b * s + c + t * a ^ (1 / 3 : ℝ)) =
      fun s ↦ a * s ^ 2 / 2 + b * s + (c + t * a ^ (1 / 3 : ℝ)) from funext fun _ ↦ by ring,
    deriv_deriv_quad]
  positivity

/-- **Homothetically shrinking circle**: for any initial radius $r_0 > 0$, the family
$\Gamma(t, \theta) = (r_0^{4/3} - \frac{4}{3} t)^{3/4} (\cos\theta, \sin\theta)$ satisfies
`Affine.IsAffineCurveShorteningFlow` on $(-\infty, \frac{3}{4} r_0^{4/3}) \times \mathbb{R}$,
with positive extinction time $\frac{3}{4} r_0^{4/3} > 0$. -/
theorem isAffineCurveShorteningFlow_shrinkingCircle {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsAffineCurveShorteningFlow
      (fun t θ ↦ ((r₀ ^ (4 / 3 : ℝ) - 4 / 3 * t) ^ (3 / 4 : ℝ)) •
        WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
      (Iio (3 / 4 * r₀ ^ (4 / 3 : ℝ))) univ ∧
      (0 : ℝ) ∈ Iio (3 / 4 * r₀ ^ (4 / 3 : ℝ)) := by
  refine ⟨?_, mem_Iio.mpr (by positivity)⟩
  rw [isAffineCurveShorteningFlow_iff_planarDetForm]; intro t ht θ _
  have hq_pos : 0 < r₀ ^ (4 / 3 : ℝ) - 4 / 3 * t := by
    have ht' : t < 3 / 4 * r₀ ^ (4 / 3 : ℝ) := ht; linarith
  set q : ℝ := r₀ ^ (4 / 3 : ℝ) - 4 / 3 * t
  set R : ℝ := q ^ (3 / 4 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hq_pos _
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2 ![Real.cos s, Real.sin s]
  have hc_C2 : ContDiffAt ℝ 2 c θ :=
    contDiffAt_toLp_vec2 Real.contDiff_cos.contDiffAt Real.contDiff_sin.contDiffAt
  have hd1 : deriv (fun s ↦ R • c s) =
      fun s ↦ R • WithLp.toLp 2 ![-Real.sin s, Real.cos s] :=
    funext fun s ↦ ((hasDerivAt_toLp_vec2 (Real.hasDerivAt_cos s)
      (Real.hasDerivAt_sin s)).const_smul R).deriv
  have hd2 : deriv (deriv (fun s ↦ R • c s)) θ =
      R • WithLp.toLp 2 ![-Real.cos θ, -Real.sin θ] := by
    rw [hd1]; exact ((hasDerivAt_toLp_vec2 (Real.hasDerivAt_sin θ).neg
      (Real.hasDerivAt_cos θ)).const_smul R).deriv
  have hq_deriv : HasDerivAt (fun τ : ℝ ↦ r₀ ^ (4 / 3 : ℝ) - 4 / 3 * τ) (-4 / 3) t :=
    (((hasDerivAt_id t).const_mul (4 / 3)).const_sub (r₀ ^ (4 / 3 : ℝ))).congr_deriv (by ring)
  have hR_deriv : HasDerivAt (fun τ : ℝ ↦ (r₀ ^ (4 / 3 : ℝ) - 4 / 3 * τ) ^ (3 / 4 : ℝ))
      (-(q ^ (-1 / 4 : ℝ))) t := by
    refine (hq_deriv.rpow_const (Or.inl hq_pos.ne')).congr_deriv ?_
    rw [show (3 / 4 : ℝ) - 1 = -1 / 4 by norm_num]; ring
  have hdt := hR_deriv.smul_const (c θ)
  refine ⟨hc_C2.const_smul R, ?_, hdt.differentiableAt, ?_⟩
  · rw [hd1]; intro h0
    rcases smul_eq_zero.mp h0 with hR0 | hv0
    · exact hR_pos.ne' hR0
    · have hs : -Real.sin θ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv0
      have hc0 : Real.cos θ = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv0
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [show Real.sin θ = 0 by linarith, hc0] at hsc; norm_num at hsc
  · rw [affineWronskian_apply, hd2, hd1, hdt.deriv, planarDetForm_apply, planarDetForm_apply]
    simp only [c, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlhs : R * -Real.sin θ * (-(q ^ (-1 / 4 : ℝ)) * Real.sin θ) -
        R * Real.cos θ * (-(q ^ (-1 / 4 : ℝ)) * Real.cos θ) = q ^ (1 / 2 : ℝ) := by
      calc R * -Real.sin θ * (-(q ^ (-1 / 4 : ℝ)) * Real.sin θ) -
            R * Real.cos θ * (-(q ^ (-1 / 4 : ℝ)) * Real.cos θ)
          = R * q ^ (-1 / 4 : ℝ) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = q ^ (1 / 2 : ℝ) := by
            rw [Real.sin_sq_add_cos_sq, mul_one, ← Real.rpow_add hq_pos]; norm_num
    have hrhs_in : R * -Real.sin θ * (R * -Real.sin θ) -
        R * Real.cos θ * (R * -Real.cos θ) = R ^ 2 := by
      calc R * -Real.sin θ * (R * -Real.sin θ) - R * Real.cos θ * (R * -Real.cos θ)
          = R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [hlhs, hrhs_in, Real.signedCbrt_of_nonneg (sq_nonneg R), ← Real.rpow_natCast R 2,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
    norm_num

/-- For initial radius $r_0 > 0$, the shrinking-circle solution has positive extinction time
$T = \frac{3}{4} r_0^{4/3} > 0$ and starts at $t = 0$ on the circle of radius $r_0$. -/
theorem shrinkingCircle_zero_and_extinction {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (0 : ℝ) ∈ Iio (3 / 4 * r₀ ^ (4 / 3 : ℝ)) ∧
      ∀ θ : ℝ, ((r₀ ^ (4 / 3 : ℝ) - 4 / 3 * (0 : ℝ)) ^ (3 / 4 : ℝ)) •
        (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) =
        r₀ • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  refine ⟨mem_Iio.mpr (by positivity), fun θ ↦ ?_⟩
  congr 1; rw [mul_zero, sub_zero, ← Real.rpow_mul hr₀.le]; norm_num

/-- Every stationary straight line $(t, x) \mapsto (x, m x + c)$ satisfies
`Affine.IsAffineCurveShorteningFlow` on $\mathbb{R} \times \mathbb{R}$ with zero normal velocity. -/
theorem isAffineCurveShorteningFlow_stationary_line (m c : ℝ) :
    IsAffineCurveShorteningFlow (fun _ x ↦ WithLp.toLp 2 ![x, m * x + c]) univ univ := by
  simpa using isAffineCurveShorteningFlow_parabola (le_refl 0) m c

/-- **Sharpness / non-existence for non-stationary translating lines**: for $v \neq 0$, the
translating straight line $(t, x) \mapsto (x, m x + c + v t)$ does not satisfy
`Affine.IsAffineCurveShorteningFlow` on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_isAffineCurveShorteningFlow_translating_line (m c : ℝ) {v : ℝ} (hv : v ≠ 0) :
    ¬ IsAffineCurveShorteningFlow (fun t x ↦ WithLp.toLp 2 ![x, m * x + c + v * t]) univ univ := by
  rw [isAffineCurveShorteningFlow_graph_iff]; intro h
  obtain ⟨_, _, hpde⟩ := h 0 (mem_univ 0) 0 (mem_univ 0)
  have hdt : deriv (fun τ : ℝ ↦ m * 0 + c + v * τ) 0 = v :=
    (((hasDerivAt_id (0 : ℝ)).const_mul v).const_add (m * 0 + c) |>.congr_deriv (by ring)).deriv
  rw [hdt, show (fun s : ℝ ↦ m * s + c + v * 0) = fun s ↦ 0 * s ^ 2 / 2 + m * s + c from
    funext fun _ ↦ by ring, deriv_deriv_quad, Real.signedCbrt_zero] at hpde
  exact hv hpde

end CanonicalSolutionsAndSharpness

end Affine
