module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.DualCurvature.Basic
public import PaperLib.Geometry.Convex.RadialArea

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hausdorff Continuity of Dual Curvature Functionals and Aleksandrov's Variational Lemma

This module develops origin convex bodies, Hausdorff continuity of radial/support functions,
dual mixed volume, and dual mixed entropy, and Aleksandrov's radial variational lemma for
linearly perturbed Wulff shapes $[h_K + t f]$:

- **Origin convex bodies (`Convex.IsOriginConvexBody`)**: compact convex sets containing $0$ in
  their interior, closed-ball sandwiching, conversions to `Convex.IsStarBody` and `ConvexBody E`,
  positive support/radial bounds, and Wulff-shape constructors.
- **Hausdorff stability and continuity**: quantitative Hausdorff-metric Lipschitz bounds for
  `Convex.supportFun` and `Convex.radialFun`, uniform convergence on the unit sphere, and filter
  continuity of `Convex.dualMixedVolume` and `Convex.dualMixedEntropy`.
- **Aleksandrov radial variational lemma (`Convex.wulffPerturb`)**: uniform ball bounds, uniform
  radial Lipschitz estimate near $t = 0$, and the pointwise derivative
  $\left.\frac{d}{dt}\right|_{t=0} \rho_{[h_K + t f]}(u) = \rho_K(u) \frac{f(v_0)}{h_K(v_0)}$
  (with $\log$ and $q$-th power forms) when $v_0$ is the unique supporting unit normal at
  `radialBoundaryMap K u`, plus `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations

- `Convex.IsOriginConvexBody`, `Convex.isOriginConvexBody_iff`,
  `Convex.IsOriginConvexBody.zero_mem`, `Convex.IsOriginConvexBody.nonempty`,
  `Convex.IsOriginConvexBody.isClosed`, `Convex.IsOriginConvexBody.toConvexBody`,
  `Convex.IsOriginConvexBody.toConvexBody_def`, `Convex.IsOriginConvexBody.coe_toConvexBody`,
  `Convex.IsOriginConvexBody.mem_toConvexBody_iff`, `Convex.isOriginConvexBody_toConvexBody_iff`,
  `Convex.IsOriginConvexBody.isBounded`, `Convex.IsOriginConvexBody.isStarBody`,
  `Convex.IsOriginConvexBody.exists_closedBall_subset`,
  `Convex.IsOriginConvexBody.exists_subset_closedBall`,
  `Convex.IsOriginConvexBody.exists_closedBall_subset_and_subset_closedBall`,
  `Convex.isOriginConvexBody_of_closedBall_subset_of_subset_closedBall`,
  `Convex.isOriginConvexBody_closedBall`, `Convex.supportFun_le_of_subset_closedBall`,
  `Convex.le_supportFun_of_closedBall_subset`, `Convex.IsOriginConvexBody.supportFun_pos`,
  `Convex.continuous_supportFun_sphere`, `Convex.isOriginConvexBody_wulffShape_of_bounds`,
  `Convex.isOriginConvexBody_wulffShape`
- `Convex.abs_supportFun_sub_le_hausdorffDist`, `Convex.abs_supportFun_sub_le_dist`,
  `Convex.abs_radialFun_wulffShape_sub_le`, `Convex.abs_radialFun_sub_le_dist`,
  `Convex.eventually_closedBall_subset_and_subset_closedBall_of_tendsto`,
  `Convex.eventually_isOriginConvexBody_of_tendsto`,
  `Convex.tendstoUniformly_supportFun_of_tendsto`, `Convex.tendstoUniformly_radialFun_of_tendsto`,
  `Convex.tendsto_dualMixedVolume_of_tendsto`, `Convex.tendsto_dualMixedEntropy_of_tendsto`,
  `Convex.tendstoUniformly_radialFun_of_tendsto_hausdorffDist`,
  `Convex.tendsto_dualMixedVolume_of_tendsto_hausdorffDist`,
  `Convex.tendsto_dualMixedEntropy_of_tendsto_hausdorffDist`
- `Convex.wulffPerturb`, `Convex.wulffPerturb_def`, `Convex.mem_wulffPerturb_iff`,
  `Convex.wulffPerturb_zero`, `Convex.exists_bounds_wulffPerturb`,
  `Convex.eventually_isOriginConvexBody_wulffPerturb`,
  `Convex.exists_lipschitz_two_radialFun_wulffPerturb`,
  `Convex.exists_lipschitz_radialFun_wulffPerturb`, `Convex.tendsto_radialFun_wulffPerturb`,
  `Convex.hasDerivAt_radialFun_wulffPerturb`, `Convex.hasDerivAt_log_radialFun_wulffPerturb`,
  `Convex.hasDerivAt_rpow_radialFun_wulffPerturb`
- `Convex.isOriginConvexBody_closedBall_finTwo`,
  `Convex.not_isOriginConvexBody_shifted_closedBall_finTwo`,
  `Convex.hasDerivAt_radialFun_wulffPerturb_closedBall_finTwo`,
  `Convex.hasDerivAt_rpow_radialFun_wulffPerturb_closedBall_finTwo`,
  `Convex.tendsto_dualMixedVolume_closedBall_finTwo`
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Private analytic helpers -/

private lemma sphere_ne_zero {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := by
  intro h0; simpa [h0] using norm_eq_of_mem_sphere u

private lemma sphere_norm_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 :=
  norm_eq_of_mem_sphere u

private lemma exists_pos_abs_le_sphere {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) : ∃ M > 0, ∀ v, |f v| ≤ M := by
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hemp | hne
  · exact ⟨1, zero_lt_one, fun v ↦ hemp.elim v⟩
  · have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let ⟨v₀⟩ := hne
    obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMaxOn ⟨v₀, mem_univ v₀⟩ hf.abs.continuousOn
    exact ⟨max |f w| 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun v ↦ (hw (mem_univ v)).trans (le_max_left _ _)⟩

private lemma closedBall_subset_wulffShape_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : sphere (0 : E) 1 → ℝ} {r : ℝ} (hf : ∀ u, r ≤ f u) :
    closedBall (0 : E) r ⊆ wulffShape f :=
  fun x hx u ↦ (real_inner_le_norm x u.val).trans <|
    (by simpa [sphere_norm_one u] using hx : ‖x‖ * ‖u.val‖ ≤ r).trans (hf u)

private lemma wulffShape_subset_closedBall_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : sphere (0 : E) 1 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ u, f u ≤ R) : wulffShape f ⊆ closedBall (0 : E) R := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp [hR]
  · let u : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]⟩
    have hinner : ⟪x, u.val⟫ = ‖x‖ := by
      change ⟪x, ‖x‖⁻¹ • x⟫ = ‖x‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀), one_mul]
    exact mem_closedBall_zero_iff.mpr (hinner ▸ (Iff.mp mem_wulffShape_iff hx u).trans (hf u))

private lemma rpow_le_max_of_mem_Icc {r R x : ℝ} (hr : 0 < r) (hx : x ∈ Icc r R) (a : ℝ) :
    x ^ a ≤ max (r ^ a) (R ^ a) := by
  rcases le_or_gt 0 a with ha | ha
  · exact (rpow_le_rpow (hr.le.trans hx.1) hx.2 ha).trans (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos hr hx.1 ha.le).trans (le_max_left _ _)

private lemma abs_rpow_sub_rpow_le_of_mem_Icc {r R : ℝ} (hr : 0 < r) (q : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc r R) (hy₂ : y₂ ∈ Icc r R) :
    |y₁ ^ q - y₂ ^ q| ≤ (|q| * max (r ^ (q - 1)) (R ^ (q - 1))) * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦
      (hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hr hx.1).ne')).hasDerivWithinAt)
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (rpow_pos_of_pos (lt_of_lt_of_le hr hx.1) (q - 1))]
      exact mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc hr hx (q - 1)) (abs_nonneg q))
    hy₂ hy₁

private lemma abs_log_sub_log_le_of_mem_Icc {r R : ℝ} (hr : 0 < r)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc r R) (hy₂ : y₂ ∈ Icc r R) :
    |Real.log y₁ - Real.log y₂| ≤ r⁻¹ * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦
      (Real.hasDerivAt_log (lt_of_lt_of_le hr hx.1).ne').hasDerivWithinAt)
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr hx.1))]
      exact (inv_le_inv₀ (lt_of_lt_of_le hr hx.1) hr).mpr hx.1)
    hy₂ hy₁

private lemma tendsto_integral_of_tendstoUniformly {ι α : Type*} {l : Filter ι}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {F : ι → α → ℝ} {G : α → ℝ}
    (hF_int : ∀ᶠ m in l, Integrable (F m) μ) (hG_int : Integrable G μ)
    (hunif : TendstoUniformly F G l) :
    Tendsto (fun m ↦ ∫ u, F m u ∂μ) l (𝓝 (∫ u, G u ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hμ : μ univ = 0
  · exact hF_int.mono fun m _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ, hε]
  · have hμ_pos : 0 < μ.real univ := ENNReal.toReal_pos hμ (measure_lt_top μ univ).ne
    filter_upwards [hF_int, (Metric.tendstoUniformly_iff.mp hunif) _
      (div_pos hε (mul_pos two_pos hμ_pos))] with m hm_int hm_unif
    have hsub : ‖∫ u, F m u ∂μ - ∫ u, G u ∂μ‖ ≤ ε / 2 := calc
      ‖∫ u, F m u ∂μ - ∫ u, G u ∂μ‖
          = ‖∫ u, (F m u - G u) ∂μ‖ := by rw [integral_sub hm_int hG_int]
      _ ≤ ∫ u, ‖F m u - G u‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / (2 * μ.real univ)) ∂μ := integral_mono (hm_int.sub hG_int).norm
            (integrable_const _) fun u ↦ ((dist_comm (G u) (F m u)).symm ▸ hm_unif u).le
      _ = ε / 2 := by rw [integral_const, smul_eq_mul, mul_comm]; field_simp [hμ_pos.ne']
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    exact hsub.trans_lt (half_lt_self hε)

private lemma integrable_sphere_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure E).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Section 1: Origin convex bodies (`Convex.IsOriginConvexBody`) and ball bounds -/

section IsOriginConvexBody

/-- A subset $K \subseteq E$ of a real topological vector space is an *origin convex body* if it
is compact, convex, and contains the origin $0$ in its interior. -/
@[mk_iff]
structure IsOriginConvexBody {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (K : Set E) : Prop where
  /-- An origin convex body is compact. -/ isCompact : IsCompact K
  /-- An origin convex body is convex. -/ convex : Convex ℝ K
  /-- An origin convex body contains `0` in its interior. -/
  zero_mem_interior : (0 : E) ∈ interior K

section TVS

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] {K : Set E}

/-- Every origin convex body contains `0`. -/
theorem IsOriginConvexBody.zero_mem (hK : IsOriginConvexBody K) : (0 : E) ∈ K :=
  interior_subset hK.zero_mem_interior

/-- Every origin convex body is nonempty. -/
theorem IsOriginConvexBody.nonempty (hK : IsOriginConvexBody K) : K.Nonempty := ⟨0, hK.zero_mem⟩

/-- Every origin convex body in a `T2Space` is closed. -/
theorem IsOriginConvexBody.isClosed [T2Space E] (hK : IsOriginConvexBody K) : IsClosed K :=
  hK.isCompact.isClosed

/-- Convert an origin convex body `K : Set E` into a bundled `ConvexBody E`. -/
def IsOriginConvexBody.toConvexBody (hK : IsOriginConvexBody K) : ConvexBody E :=
  ⟨K, hK.convex, hK.isCompact, hK.nonempty⟩

/-- Definitional unfolding of `Convex.IsOriginConvexBody.toConvexBody`. -/
theorem IsOriginConvexBody.toConvexBody_def (hK : IsOriginConvexBody K) :
    hK.toConvexBody = ⟨K, hK.convex, hK.isCompact, hK.nonempty⟩ := rfl

@[simp, grind =]
theorem IsOriginConvexBody.coe_toConvexBody (hK : IsOriginConvexBody K) :
    (hK.toConvexBody : Set E) = K := rfl

@[simp, grind =]
theorem IsOriginConvexBody.mem_toConvexBody_iff (hK : IsOriginConvexBody K) {x : E} :
    x ∈ hK.toConvexBody ↔ x ∈ K := Iff.rfl

/-- A `ConvexBody E` has an origin convex body carrier iff `0 ∈ interior (K : Set E)`. -/
@[simp, grind =]
theorem isOriginConvexBody_toConvexBody_iff (K : ConvexBody E) :
    IsOriginConvexBody (K : Set E) ↔ (0 : E) ∈ interior (K : Set E) :=
  ⟨fun h ↦ h.zero_mem_interior, fun h ↦ ⟨K.isCompact, K.convex, h⟩⟩

end TVS

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Every origin convex body is bounded. -/
theorem IsOriginConvexBody.isBounded (hK : IsOriginConvexBody K) : Bornology.IsBounded K :=
  hK.isCompact.isBounded

/-- Every origin convex body in a real normed space is a star body (`Convex.IsStarBody`). -/
theorem IsOriginConvexBody.isStarBody (hK : IsOriginConvexBody K) : IsStarBody K :=
  isStarBody_of_isCompact_convex hK.isCompact hK.convex hK.zero_mem_interior

/-- Every origin convex body contains a positive-radius closed ball centered at `0`. -/
theorem IsOriginConvexBody.exists_closedBall_subset (hK : IsOriginConvexBody K) :
    ∃ r > 0, closedBall (0 : E) r ⊆ K :=
  Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hK.zero_mem_interior)

/-- Every origin convex body is contained in a positive-radius closed ball centered at `0`. -/
theorem IsOriginConvexBody.exists_subset_closedBall (hK : IsOriginConvexBody K) :
    ∃ R > 0, K ⊆ closedBall (0 : E) R :=
  let ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  ⟨R, hR, fun x hx ↦ mem_closedBall_zero_iff.mpr (hKR x hx)⟩

/-- Every origin convex body is sandwiched between two centered closed balls of positive radii. -/
theorem IsOriginConvexBody.exists_closedBall_subset_and_subset_closedBall
    (hK : IsOriginConvexBody K) :
    ∃ r > 0, ∃ R ≥ r, closedBall (0 : E) r ⊆ K ∧ K ⊆ closedBall (0 : E) R := by
  obtain ⟨r, hr, hrK⟩ := hK.exists_closedBall_subset
  obtain ⟨R₀, _, hKR₀⟩ := hK.exists_subset_closedBall
  exact ⟨r, hr, max R₀ r, le_max_right R₀ r, hrK,
    hKR₀.trans (closedBall_subset_closedBall (le_max_left R₀ r))⟩

/-- A closed convex set sandwiched between centered closed balls (`r > 0`) in a proper space is an
origin convex body. -/
theorem isOriginConvexBody_of_closedBall_subset_of_subset_closedBall [ProperSpace E]
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) {r R : ℝ} (hr : 0 < r)
    (hrK : closedBall (0 : E) r ⊆ K) (hKR : K ⊆ closedBall (0 : E) R) : IsOriginConvexBody K :=
  ⟨(isCompact_closedBall (0 : E) R).of_isClosed_subset hKcl hKR, hKconv,
    interior_mono hrK (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr))⟩

/-- Every centered closed ball of positive radius in a proper normed space is an origin convex
body. -/
theorem isOriginConvexBody_closedBall [ProperSpace E] {r : ℝ} (hr : 0 < r) :
    IsOriginConvexBody (closedBall (0 : E) r) :=
  isOriginConvexBody_of_closedBall_subset_of_subset_closedBall isClosed_closedBall
    (convex_closedBall 0 r) hr Subset.rfl Subset.rfl

private lemma radialFun_le_of_subset_closedBall {L : Set E} (hL : IsCompact L) (h0 : (0 : E) ∈ L)
    {R : ℝ} (hLR : L ⊆ closedBall (0 : E) R) (u : sphere (0 : E) 1) : radialFun L u.val ≤ R := by
  simpa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (radialFun_nonneg L _),
    sphere_norm_one u] using hLR (radialFun_smul_mem hL h0 (sphere_ne_zero u))

private lemma le_radialFun_of_closedBall_subset {L : Set E} (hL : IsCompact L) {r : ℝ}
    (hr : 0 ≤ r) (hrL : closedBall (0 : E) r ⊆ L) (u : sphere (0 : E) 1) : r ≤ radialFun L u.val :=
  le_csSup (bddAbove_radialSet hL (sphere_ne_zero u)) ⟨hr, hrL <| by
    simp [norm_smul, Real.norm_of_nonneg hr, sphere_norm_one u]⟩

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Upper support-function bound from outer ball containment. -/
theorem supportFun_le_of_subset_closedBall {K : Set E} (hKne : K.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hKR : K ⊆ closedBall (0 : E) R) (u : E) : supportFun K u ≤ R * ‖u‖ :=
  (supportFun_mono hKne isBounded_closedBall hKR u).trans_eq (supportFun_closedBall hR u)

/-- Lower support-function bound from inner ball containment. -/
theorem le_supportFun_of_closedBall_subset {K : Set E} (hKbdd : Bornology.IsBounded K) {r : ℝ}
    (hr : 0 ≤ r) (hrK : closedBall (0 : E) r ⊆ K) (u : E) : r * ‖u‖ ≤ supportFun K u :=
  (supportFun_closedBall hr u).symm.trans_le
    (supportFun_mono (nonempty_closedBall.mpr hr) hKbdd hrK u)

/-- The support function of an origin convex body is strictly positive at every nonzero vector. -/
theorem IsOriginConvexBody.supportFun_pos {K : Set E} (hK : IsOriginConvexBody K) {u : E}
    (hu : u ≠ 0) : 0 < supportFun K u :=
  let ⟨_, hr, hrK⟩ := hK.exists_closedBall_subset
  lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hu))
    (le_supportFun_of_closedBall_subset hK.isBounded hr.le hrK u)

/-- Continuity of `u ↦ supportFun K u.1` on the unit sphere for any nonempty bounded set `K`. -/
theorem continuous_supportFun_sphere {K : Set E} (hKne : K.Nonempty)
    (hKbdd : Bornology.IsBounded K) :
    Continuous (fun u : sphere (0 : E) 1 ↦ supportFun K u.val) := by
  obtain ⟨R, hR_pos, hKR⟩ := hKbdd.exists_pos_norm_le
  have hdir : ∀ a b : sphere (0 : E) 1, supportFun K a.val - supportFun K b.val ≤ R * dist a b :=
    fun a b ↦ sub_le_iff_le_add'.mpr <| (supportFun_le_iff hKne hKbdd).mpr fun x hx ↦ calc
      ⟪x, a.val⟫ = ⟪x, b.val⟫ + ⟪x, a.val - b.val⟫ := by rw [inner_sub_right]; ring
      _ ≤ supportFun K b.val + ‖x‖ * ‖a.val - b.val‖ :=
          add_le_add (inner_le_supportFun hKbdd hx b.val) (real_inner_le_norm x _)
      _ ≤ supportFun K b.val + R * dist a b := by
          gcongr; exacts [hKR x hx, by rw [Subtype.dist_eq, dist_eq_norm]]
  exact (LipschitzWith.of_dist_le_mul (K := ⟨R, hR_pos.le⟩) fun u v ↦ by
    change |supportFun K u.val - supportFun K v.val| ≤ R * dist u v
    exact abs_sub_le_iff.mpr ⟨hdir u v, by simpa [dist_comm] using hdir v u⟩).continuous

/-- The Wulff shape of a spherical function in `[r, R]` (`r > 0`) is an origin convex body. -/
theorem isOriginConvexBody_wulffShape_of_bounds [ProperSpace E] {f : sphere (0 : E) 1 → ℝ}
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hf_r : ∀ v, r ≤ f v) (hf_R : ∀ v, f v ≤ R) :
    IsOriginConvexBody (wulffShape f) :=
  isOriginConvexBody_of_closedBall_subset_of_subset_closedBall (isClosed_wulffShape f)
    (convex_wulffShape f) hr (closedBall_subset_wulffShape_aux hf_r)
    (wulffShape_subset_closedBall_aux hR hf_R)

/-- The Wulff shape of a continuous strictly positive spherical function is an origin convex
body. -/
theorem isOriginConvexBody_wulffShape [ProperSpace E] {f : sphere (0 : E) 1 → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ v, 0 < f v) : IsOriginConvexBody (wulffShape f) :=
  ⟨isCompact_wulffShape hf_cont, convex_wulffShape f, zero_mem_interior_wulffShape hf_cont hf_pos⟩

private lemma exists_inner_radialBoundaryMap_wulffShape_eq [ProperSpace E]
    {f : sphere (0 : E) 1 → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ v, 0 < f v)
    (u : sphere (0 : E) 1) :
    ∃ v : sphere (0 : E) 1, ⟪radialBoundaryMap (wulffShape f) u, v.val⟫ = f v := by
  have hW : IsOriginConvexBody (wulffShape f) := isOriginConvexBody_wulffShape hf_cont hf_pos
  let x := radialBoundaryMap (wulffShape f) u
  have hx_mem : x ∈ wulffShape f := radialFun_smul_mem hW.isCompact hW.zero_mem (sphere_ne_zero u)
  have hx_front : x ∈ frontier (wulffShape f) :=
    (range_radialBoundaryMap_of_isStarBody hW.isStarBody).symm ▸ mem_range_self u
  by_contra! hne
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMinOn ⟨u, mem_univ u⟩
    (hf_cont.sub (continuous_const.inner continuous_subtypeVal)).continuousOn
  have hε : 0 < f v₀ - ⟪x, v₀.val⟫ :=
    sub_pos.mpr (lt_of_le_of_ne (Iff.mp mem_wulffShape_iff hx_mem v₀) (hne v₀))
  refine hx_front.2 (mem_interior.mpr ⟨ball x _, fun y hy v ↦ ?_, isOpen_ball, mem_ball_self hε⟩)
  have hyx : ⟪y - x, v.val⟫ < f v₀ - ⟪x, v₀.val⟫ :=
      (real_inner_le_norm (y - x) v.val).trans_lt <| by
    simpa [sphere_norm_one v, dist_eq_norm] using mem_ball.mp hy
  have hmin : f v₀ - ⟪x, v₀.val⟫ ≤ f v - ⟪x, v.val⟫ := hv₀ (mem_univ v)
  rw [inner_sub_left] at hyx; linarith

end InnerProduct

end IsOriginConvexBody

/-! ### Section 2: Hausdorff stability and continuity of dual mixed volume and entropy -/

section HausdorffContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions of nonempty compact sets are `‖u‖`-Lipschitz in `hausdorffDist`. -/
theorem abs_supportFun_sub_le_hausdorffDist {K L : Set E} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hLc : IsCompact L) (hLne : L.Nonempty) (u : E) :
    |supportFun K u - supportFun L u| ≤ hausdorffDist K L * ‖u‖ := by
  have hdir : ∀ A B : Set E, IsCompact A → A.Nonempty → IsCompact B → B.Nonempty →
      supportFun A u - supportFun B u ≤ hausdorffDist A B * ‖u‖ := fun A B hAc hAne hBc hBne ↦ by
    have hne_top := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne
      hAc.isBounded hBc.isBounded
    refine sub_le_iff_le_add'.mpr <| (supportFun_le_iff hAne hAc.isBounded).mpr fun x hx ↦ ?_
    obtain ⟨y, hy, hdist⟩ := hBc.exists_infDist_eq_dist hBne x
    have hxy : ‖x - y‖ ≤ hausdorffDist A B :=
      dist_eq_norm x y ▸ hdist ▸ infDist_le_hausdorffDist_of_mem hx hne_top
    calc ⟪x, u⟫ = ⟪y, u⟫ + ⟪x - y, u⟫ := by rw [inner_sub_left]; ring
      _ ≤ supportFun B u + ‖x - y‖ * ‖u‖ :=
          add_le_add (inner_le_supportFun hBc.isBounded hy u) (real_inner_le_norm (x - y) u)
      _ ≤ supportFun B u + hausdorffDist A B * ‖u‖ := by gcongr
  exact abs_sub_le_iff.mpr ⟨hdir K L hKc hKne hLc hLne,
    by simpa [hausdorffDist_comm] using hdir L K hLc hLne hKc hKne⟩

/-- On the unit sphere, `|supportFun (K : Set E) u.1 - supportFun (L : Set E) u.1| ≤ dist K L`. -/
theorem abs_supportFun_sub_le_dist (K L : ConvexBody E) (u : sphere (0 : E) 1) :
    |supportFun (K : Set E) u.val - supportFun (L : Set E) u.val| ≤ dist K L := by
  simpa [sphere_norm_one u, ConvexBody.hausdorffDist_coe] using
    abs_supportFun_sub_le_hausdorffDist K.isCompact K.nonempty L.isCompact L.nonempty u.val

private lemma radialFun_wulffShape_sub_le_of_inner_eq {f₁ : sphere (0 : E) 1 → ℝ}
    (hW₁ : IsOriginConvexBody (wulffShape f₁)) {K₂ : Set E} {u v : sphere (0 : E) 1} {c : ℝ}
    (hc : 0 < c) (hinner : ⟪radialBoundaryMap K₂ u, v.val⟫ = c) :
    radialFun (wulffShape f₁) u.val - radialFun K₂ u.val ≤
        (radialFun K₂ u.val / c) * (f₁ v - c) := by
  have hle₁ : radialFun (wulffShape f₁) u.val * ⟪u.val, v.val⟫ ≤ f₁ v := by
    have hmem := radialFun_smul_mem hW₁.isCompact hW₁.zero_mem (sphere_ne_zero u)
    simpa [radialBoundaryMap_def, real_inner_smul_left] using (mem_wulffShape_iff.mp hmem) v
  have heq₂ : radialFun K₂ u.val * ⟪u.val, v.val⟫ = c := by
    simpa [radialBoundaryMap_def, real_inner_smul_left] using hinner
  have hmul : radialFun (wulffShape f₁) u.val * c ≤ radialFun K₂ u.val * f₁ v := calc
    radialFun (wulffShape f₁) u.val * c
        = radialFun K₂ u.val * (radialFun (wulffShape f₁) u.val * ⟪u.val, v.val⟫) := by
            rw [← heq₂]; ring
    _ ≤ radialFun K₂ u.val * f₁ v := mul_le_mul_of_nonneg_left hle₁ (radialFun_nonneg K₂ u.val)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

private lemma radialFun_wulffShape_sub_le [ProperSpace E]
    {f₁ f₂ : sphere (0 : E) 1 → ℝ} (hf₂_cont : Continuous f₂)
    {r R ε : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hf₁_r : ∀ v, r ≤ f₁ v) (hf₁_R : ∀ v, f₁ v ≤ R)
    (hf₂_r : ∀ v, r ≤ f₂ v) (hf₂_R : ∀ v, f₂ v ≤ R)
    (hle : ∀ v, f₁ v - f₂ v ≤ ε) (u : sphere (0 : E) 1) :
    radialFun (wulffShape f₁) u.val - radialFun (wulffShape f₂) u.val ≤ (R / r) * ε := by
  have hW₁ := isOriginConvexBody_wulffShape_of_bounds hr hR hf₁_r hf₁_R
  have hW₂ := isOriginConvexBody_wulffShape_of_bounds hr hR hf₂_r hf₂_R
  obtain ⟨v, hv_inner⟩ :=
    exists_inner_radialBoundaryMap_wulffShape_eq hf₂_cont (fun w ↦ lt_of_lt_of_le hr (hf₂_r w)) u
  have hρ₂_le : radialFun (wulffShape f₂) u.val ≤ R := radialFun_le_of_subset_closedBall
    hW₂.isCompact hW₂.zero_mem (wulffShape_subset_closedBall_aux hR hf₂_R) u
  calc radialFun (wulffShape f₁) u.val - radialFun (wulffShape f₂) u.val
      ≤ (radialFun (wulffShape f₂) u.val / f₂ v) * (f₁ v - f₂ v) :=
        radialFun_wulffShape_sub_le_of_inner_eq hW₁ (lt_of_lt_of_le hr (hf₂_r v)) hv_inner
    _ ≤ (radialFun (wulffShape f₂) u.val / f₂ v) * ε := mul_le_mul_of_nonneg_left (hle v)
        (div_nonneg (radialFun_nonneg _ _) (lt_of_lt_of_le hr (hf₂_r v)).le)
    _ ≤ (R / r) * ε := mul_le_mul_of_nonneg_right (div_le_div₀ hR hρ₂_le hr (hf₂_r v)) hε

/-- Uniform radial stability of Wulff shapes for continuous spherical functions in `[r, R]`. -/
theorem abs_radialFun_wulffShape_sub_le [ProperSpace E]
    {f₁ f₂ : sphere (0 : E) 1 → ℝ} (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    {r R ε : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hf₁_r : ∀ v, r ≤ f₁ v) (hf₁_R : ∀ v, f₁ v ≤ R) (hf₂_r : ∀ v, r ≤ f₂ v)
    (hf₂_R : ∀ v, f₂ v ≤ R) (hdiff : ∀ v, |f₁ v - f₂ v| ≤ ε) (u : sphere (0 : E) 1) :
    |radialFun (wulffShape f₁) u.val - radialFun (wulffShape f₂) u.val| ≤ (R / r) * ε :=
  abs_sub_le_iff.mpr
    ⟨radialFun_wulffShape_sub_le hf₂_cont hr hR hε hf₁_r hf₁_R hf₂_r hf₂_R
        (fun v ↦ (le_abs_self _).trans (hdiff v)) u,
      radialFun_wulffShape_sub_le hf₁_cont hr hR hε hf₂_r hf₂_R hf₁_r hf₁_R
        (fun v ↦ by rw [← neg_sub]; exact (neg_le_abs _).trans (hdiff v)) u⟩

/-- Quantitative radial stability in Hausdorff distance for convex bodies sandwiched between
`closedBall 0 r` and `closedBall 0 R` (`0 < r`, `0 ≤ R`). -/
theorem abs_radialFun_sub_le_dist [ProperSpace E] {K L : ConvexBody E}
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hrK : closedBall (0 : E) r ⊆ (K : Set E)) (hKR : (K : Set E) ⊆ closedBall (0 : E) R)
    (hrL : closedBall (0 : E) r ⊆ (L : Set E)) (hLR : (L : Set E) ⊆ closedBall (0 : E) R)
    (u : sphere (0 : E) 1) :
    |radialFun (K : Set E) u.val - radialFun (L : Set E) u.val| ≤ (R / r) * dist K L := by
  nth_rw 1 [← wulffShape_supportFun_eq K.isCompact K.convex K.nonempty]
  nth_rw 1 [← wulffShape_supportFun_eq L.isCompact L.convex L.nonempty]
  exact abs_radialFun_wulffShape_sub_le (continuous_supportFun_sphere K.nonempty K.isBounded)
    (continuous_supportFun_sphere L.nonempty L.isBounded) hr hR dist_nonneg
    (fun v ↦ by simpa [sphere_norm_one v] using
      le_supportFun_of_closedBall_subset K.isBounded hr.le hrK v.val)
    (fun v ↦ by simpa [sphere_norm_one v] using
      supportFun_le_of_subset_closedBall K.nonempty hR hKR v.val)
    (fun v ↦ by simpa [sphere_norm_one v] using
      le_supportFun_of_closedBall_subset L.isBounded hr.le hrL v.val)
    (fun v ↦ by simpa [sphere_norm_one v] using
      supportFun_le_of_subset_closedBall L.nonempty hR hLR v.val)
    (fun v ↦ abs_supportFun_sub_le_dist K L v) u

/-- Eventual uniform centered closed-ball bounds under `Kseq → K` with `0 ∈ interior K`. -/
theorem eventually_closedBall_subset_and_subset_closedBall_of_tendsto [ProperSpace E]
    {ι : Type*} {l : Filter ι} {Kseq : ι → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq l (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ r > 0, ∃ R ≥ r, ∀ᶠ m in l,
      closedBall (0 : E) r ⊆ (Kseq m : Set E) ∧ (Kseq m : Set E) ⊆ closedBall (0 : E) R := by
  have hK : IsOriginConvexBody (K : Set E) := ⟨K.isCompact, K.convex, h0⟩
  obtain ⟨r₀, hr₀, R₀, _, hrK, hKR⟩ := hK.exists_closedBall_subset_and_subset_closedBall
  refine ⟨r₀ / 2, half_pos hr₀, R₀ + r₀ / 2, by linarith,
    ((Metric.tendsto_nhds.mp htend) (r₀ / 2) (half_pos hr₀)).mono fun m hm ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · rw [← wulffShape_supportFun_eq (Kseq m).isCompact (Kseq m).convex (Kseq m).nonempty]
    refine closedBall_subset_wulffShape_aux fun v ↦ ?_
    have hKv_r : r₀ ≤ supportFun (K : Set E) v.val := by
      simpa [sphere_norm_one v] using le_supportFun_of_closedBall_subset K.isBounded hr₀.le hrK
          v.val
    linarith [(abs_sub_le_iff.mp (abs_supportFun_sub_le_dist (Kseq m) K v)).2]
  · obtain ⟨y, hy, hxy⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
    have hxy_lt : dist x y < r₀ / 2 :=
      hxy ▸ (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top).trans_lt
        (by simpa [ConvexBody.hausdorffDist_coe] using hm)
    have hyR₀ : ‖y‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hKR hy)
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ = dist x y + ‖y‖ := by rw [dist_eq_norm]
      _ ≤ R₀ + r₀ / 2 := by linarith

/-- Under `Kseq → K` with `0 ∈ interior K`, eventually `Kseq m` is an origin convex body. -/
theorem eventually_isOriginConvexBody_of_tendsto [ProperSpace E]
    {ι : Type*} {l : Filter ι} {Kseq : ι → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq l (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∀ᶠ m in l, IsOriginConvexBody (Kseq m : Set E) := by
  obtain ⟨r, hr, _, _, hev⟩ :=
    eventually_closedBall_subset_and_subset_closedBall_of_tendsto htend h0
  exact hev.mono fun m hm ↦ ⟨(Kseq m).isCompact, (Kseq m).convex,
    interior_mono hm.1 (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr))⟩

/-- Uniform convergence of support functions on `sphere 0 1` under Hausdorff convergence. -/
theorem tendstoUniformly_supportFun_of_tendsto {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E} (htend : Tendsto Kseq l (𝓝 K)) :
    TendstoUniformly (fun m (u : sphere (0 : E) 1) ↦ supportFun (Kseq m : Set E) u.val)
      (fun u ↦ supportFun (K : Set E) u.val) l := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp htend ε hε).mono
    fun m hm u ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]; exact (abs_supportFun_sub_le_dist (Kseq m) K u).trans_lt hm

/-- Uniform convergence of radial functions on `sphere 0 1` under `Kseq → K` with `0 ∈ int K`. -/
theorem tendstoUniformly_radialFun_of_tendsto [ProperSpace E] {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq l (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E)) :
    TendstoUniformly (fun m (u : sphere (0 : E) 1) ↦ radialFun (Kseq m : Set E) u.val)
      (fun u ↦ radialFun (K : Set E) u.val) l := by
  have hK : IsOriginConvexBody (K : Set E) := ⟨K.isCompact, K.convex, h0⟩
  obtain ⟨r₀, hr₀, R₀, hR₀_ge, hrK, hKR⟩ := hK.exists_closedBall_subset_and_subset_closedBall
  obtain ⟨r₁, hr₁, R₁, _, hev⟩ :=
    eventually_closedBall_subset_and_subset_closedBall_of_tendsto htend h0
  let r := min r₀ r₁; let R := max R₀ R₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hR_pos : 0 < R := lt_of_lt_of_le hr₀ (hR₀_ge.trans (le_max_left R₀ R₁))
  have hRr_pos : 0 < R / r := div_pos hR_pos hr
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hev, Metric.tendsto_nhds.mp htend (ε / (R / r)) (div_pos hε hRr_pos)] with
    m hm hdist u
  rw [Real.dist_eq, abs_sub_comm]
  calc |radialFun (Kseq m : Set E) u.val - radialFun (K : Set E) u.val|
      ≤ (R / r) * dist (Kseq m) K := abs_radialFun_sub_le_dist hr hR_pos.le
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hm.1)
        (hm.2.trans (closedBall_subset_closedBall (le_max_right _ _)))
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hrK)
        (hKR.trans (closedBall_subset_closedBall (le_max_left _ _))) u
    _ < (R / r) * (ε / (R / r)) := mul_lt_mul_of_pos_left hdist hRr_pos
    _ = ε := mul_div_cancel₀ ε hRr_pos.ne'

section FiniteDimContinuity

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

private lemma tendsto_sphere_integral_of_radial_lip {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq l (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E))
    (φ : sphere (0 : E) 1 → ℝ → ℝ)
    (hF_int : ∀ᶠ m in l, Integrable (fun u ↦ φ u (radialFun (Kseq m : Set E) u.val))
      (volume : Measure E).toSphere)
    (hG_int : Integrable (fun u ↦ φ u (radialFun (K : Set E) u.val))
      (volume : Measure E).toSphere)
    (hlip : ∀ r R : ℝ, 0 < r → r ≤ R → ∃ C ≥ 0, ∀ u : sphere (0 : E) 1, ∀ y₁ ∈ Icc r R,
      ∀ y₂ ∈ Icc r R, |φ u y₁ - φ u y₂| ≤ C * |y₁ - y₂|) :
    Tendsto (fun m ↦ ∫ u : sphere (0 : E) 1, φ u (radialFun (Kseq m : Set E) u.val)
        ∂(volume : Measure E).toSphere) l
      (𝓝 (∫ u : sphere (0 : E) 1, φ u (radialFun (K : Set E) u.val)
        ∂(volume : Measure E).toSphere)) := by
  have hK : IsOriginConvexBody (K : Set E) := ⟨K.isCompact, K.convex, h0⟩
  obtain ⟨r₀, hr₀, R₀, hR₀_ge, hrK, hKR⟩ := hK.exists_closedBall_subset_and_subset_closedBall
  obtain ⟨r₁, hr₁, R₁, _, hev⟩ :=
    eventually_closedBall_subset_and_subset_closedBall_of_tendsto htend h0
  let r := min r₀ r₁; let R := max R₀ R₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨C, hC_nonneg, hC_lip⟩ :=
    hlip r R hr ((min_le_left r₀ r₁).trans (hR₀_ge.trans (le_max_left R₀ R₁)))
  have hC_pos : 0 < C + 1 := by linarith
  refine tendsto_integral_of_tendstoUniformly hF_int hG_int
    (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_)
  filter_upwards [hev,
    Metric.tendstoUniformly_iff.mp (tendstoUniformly_radialFun_of_tendsto htend h0)
      (ε / (C + 1)) (div_pos hε hC_pos)] with m hm hrad u
  have hK_mem : radialFun (K : Set E) u.val ∈ Icc r R :=
    ⟨le_radialFun_of_closedBall_subset K.isCompact hr.le
        ((closedBall_subset_closedBall (min_le_left _ _)).trans hrK) u,
      radialFun_le_of_subset_closedBall K.isCompact hK.zero_mem
        (hKR.trans (closedBall_subset_closedBall (le_max_left _ _))) u⟩
  have hKm_mem : radialFun (Kseq m : Set E) u.val ∈ Icc r R :=
    ⟨le_radialFun_of_closedBall_subset (Kseq m).isCompact hr.le
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hm.1) u,
      radialFun_le_of_subset_closedBall (Kseq m).isCompact (hm.1 (mem_closedBall_self hr₁.le))
        (hm.2.trans (closedBall_subset_closedBall (le_max_right _ _))) u⟩
  have hrad_lt : |radialFun (Kseq m : Set E) u.val - radialFun (K : Set E) u.val| < ε / (C +
      1) := by
    simpa [Real.dist_eq, abs_sub_comm] using hrad u
  rw [Real.dist_eq, abs_sub_comm]
  calc |φ u (radialFun (Kseq m : Set E) u.val) - φ u (radialFun (K : Set E) u.val)|
      ≤ C * |radialFun (Kseq m : Set E) u.val - radialFun (K : Set E) u.val| :=
        hC_lip u _ hKm_mem _ hK_mem
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hrad_lt.le hC_nonneg
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Continuity of `dualMixedVolume q (Kseq m) Q` under `Kseq → K` in `ConvexBody E` when
`0 ∈ interior (K : Set E)` and `Q` is a star body. -/
theorem tendsto_dualMixedVolume_of_tendsto {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq l (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E))
    {Q : Set E} (hQ : IsStarBody Q) (q : ℝ) :
    Tendsto (fun m ↦ dualMixedVolume q (Kseq m : Set E) Q) l
      (𝓝 (dualMixedVolume q (K : Set E) Q)) := by
  have hK : IsOriginConvexBody (K : Set E) := ⟨K.isCompact, K.convex, h0⟩
  obtain ⟨rQ, hrQ, hrQ_sub⟩ := hQ.exists_closedBall_subset
  obtain ⟨RQ, _, hRQ_sub⟩ := hQ.exists_subset_closedBall
  let φ : sphere (0 : E) 1 → ℝ → ℝ :=
    fun u y ↦ y ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)
  have ht := tendsto_sphere_integral_of_radial_lip htend h0 φ
    ((eventually_isOriginConvexBody_of_tendsto htend h0).mono fun _ hm ↦
      integrable_radialFun_rpow_mul hm.isStarBody hQ q)
    (integrable_radialFun_rpow_mul hK.isStarBody hQ q) fun r R hr _ ↦ by
      let CQ := max (rQ ^ ((Module.finrank ℝ E : ℝ) - q)) (RQ ^ ((Module.finrank ℝ E : ℝ) - q))
      refine ⟨CQ * (|q| * max (r ^ (q - 1)) (R ^ (q - 1))), by positivity, fun u y₁ hy₁ y₂ hy₂ ↦ ?_⟩
      have hQ_mem : radialFun Q u.val ∈ Icc rQ RQ :=
        ⟨le_radialFun_of_closedBall_subset hQ.isCompact hrQ.le hrQ_sub u,
          radialFun_le_of_subset_closedBall hQ.isCompact hQ.zero_mem hRQ_sub u⟩
      calc |φ u y₁ - φ u y₂|
          = |y₁ ^ q - y₂ ^ q| * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q) := by
            dsimp [φ]; rw [← sub_mul, abs_mul, abs_of_nonneg (rpow_nonneg (radialFun_nonneg Q _) _)]
        _ ≤ (|q| * max (r ^ (q - 1)) (R ^ (q - 1)) * |y₁ - y₂|) * CQ := mul_le_mul
            (abs_rpow_sub_rpow_le_of_mem_Icc hr q hy₁ hy₂) (rpow_le_max_of_mem_Icc hrQ hQ_mem _)
            (rpow_nonneg (radialFun_nonneg Q _) _) (by positivity)
        _ = (CQ * (|q| * max (r ^ (q - 1)) (R ^ (q - 1)))) * |y₁ - y₂| := by ring
  simpa [dualMixedVolume_def, φ] using ht.const_mul (Module.finrank ℝ E : ℝ)⁻¹

/-- Continuity of `dualMixedEntropy (Kseq m) Q` under `Kseq → K` in `ConvexBody E` when
`0 ∈ interior (K : Set E)` and `Q` is a star body. -/
theorem tendsto_dualMixedEntropy_of_tendsto {ι : Type*} {l : Filter ι}
    {Kseq : ι → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq l (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E))
    {Q : Set E} (hQ : IsStarBody Q) :
    Tendsto (fun m ↦ dualMixedEntropy (Kseq m : Set E) Q) l
      (𝓝 (dualMixedEntropy (K : Set E) Q)) := by
  have hK : IsOriginConvexBody (K : Set E) := ⟨K.isCompact, K.convex, h0⟩
  obtain ⟨RQ, _, hRQ_sub⟩ := hQ.exists_subset_closedBall
  let φ : sphere (0 : E) 1 → ℝ → ℝ :=
    fun u y ↦ Real.log (y / radialFun Q u.val) * radialFun Q u.val ^ Module.finrank ℝ E
  have hcont_entr : ∀ {L : Set E}, IsStarBody L →
      Integrable (fun u ↦ φ u (radialFun L u.val)) (volume : Measure E).toSphere := fun hL ↦
    integrable_sphere_of_continuous <| Continuous.mul
      ((hL.continuous_radialFun.div hQ.continuous_radialFun fun u ↦
        (hQ.radialFun_pos (sphere_ne_zero u)).ne').log fun u ↦
        (div_pos (hL.radialFun_pos (sphere_ne_zero u))
          (hQ.radialFun_pos (sphere_ne_zero u))).ne') (hQ.continuous_radialFun.pow _)
  have ht := tendsto_sphere_integral_of_radial_lip htend h0 φ
    ((eventually_isOriginConvexBody_of_tendsto htend h0).mono fun _ hm ↦ hcont_entr hm.isStarBody)
    (hcont_entr hK.isStarBody) fun r R hr _ ↦ by
      refine ⟨r⁻¹ * RQ ^ Module.finrank ℝ E, by positivity, fun u y₁ hy₁ y₂ hy₂ ↦ ?_⟩
      have hQ_pos : 0 < radialFun Q u.val := hQ.radialFun_pos (sphere_ne_zero u)
      have hlog_eq : Real.log (y₁ / radialFun Q u.val) - Real.log (y₂ / radialFun Q u.val) =
          Real.log y₁ - Real.log y₂ := by
        rw [Real.log_div (lt_of_lt_of_le hr hy₁.1).ne' hQ_pos.ne',
          Real.log_div (lt_of_lt_of_le hr hy₂.1).ne' hQ_pos.ne']; ring
      have hQ_le : radialFun Q u.val ^ Module.finrank ℝ E ≤ RQ ^ Module.finrank ℝ E :=
        pow_le_pow_left₀ hQ_pos.le
          (radialFun_le_of_subset_closedBall hQ.isCompact hQ.zero_mem hRQ_sub u) _
      calc |φ u y₁ - φ u y₂|
          = |Real.log y₁ - Real.log y₂| * radialFun Q u.val ^ Module.finrank ℝ E := by
            dsimp [φ]
            rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hQ_pos.le _), hlog_eq]
        _ ≤ (r⁻¹ * |y₁ - y₂|) * RQ ^ Module.finrank ℝ E :=
            mul_le_mul (abs_log_sub_log_le_of_mem_Icc hr hy₁ hy₂)
              hQ_le (pow_nonneg hQ_pos.le _) (by positivity)
        _ = (r⁻¹ * RQ ^ Module.finrank ℝ E) * |y₁ - y₂| := by ring
  simpa [dualMixedEntropy_def, φ] using ht.const_mul (Module.finrank ℝ E : ℝ)⁻¹

end FiniteDimContinuity

section SetHausdorffCorollaries

private lemma tendsto_toConvexBody_of_tendsto_hausdorffDist {ι : Type*} {l : Filter ι}
    {Kseq : ι → Set E} {K : Set E}
    (hKm : ∀ m, IsOriginConvexBody (Kseq m)) (hK : IsOriginConvexBody K)
    (htend : Tendsto (fun m ↦ hausdorffDist (Kseq m) K) l (𝓝 0)) :
    Tendsto (fun m ↦ (hKm m).toConvexBody) l (𝓝 hK.toConvexBody) := by
  rw [Metric.tendsto_nhds] at htend ⊢
  refine fun ε hε ↦ (htend ε hε).mono fun m hm ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg] at hm
  rwa [← ConvexBody.hausdorffDist_coe]

/-- Uniform convergence of radial functions on `sphere 0 1` along `hausdorffDist (Kseq m) K → 0`. -/
theorem tendstoUniformly_radialFun_of_tendsto_hausdorffDist [ProperSpace E]
    {ι : Type*} {l : Filter ι} {Kseq : ι → Set E} {K : Set E}
    (hKm : ∀ m, IsOriginConvexBody (Kseq m)) (hK : IsOriginConvexBody K)
    (htend : Tendsto (fun m ↦ hausdorffDist (Kseq m) K) l (𝓝 0)) :
    TendstoUniformly (fun m (u : sphere (0 : E) 1) ↦ radialFun (Kseq m) u.val)
      (fun u ↦ radialFun K u.val) l :=
  tendstoUniformly_radialFun_of_tendsto
    (tendsto_toConvexBody_of_tendsto_hausdorffDist hKm hK htend) hK.zero_mem_interior

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- Continuity of `dualMixedVolume q (Kseq m) Q` along `hausdorffDist (Kseq m) K → 0`. -/
theorem tendsto_dualMixedVolume_of_tendsto_hausdorffDist {ι : Type*} {l : Filter ι}
    {Kseq : ι → Set E} {K : Set E}
    (hKm : ∀ m, IsOriginConvexBody (Kseq m)) (hK : IsOriginConvexBody K)
    (htend : Tendsto (fun m ↦ hausdorffDist (Kseq m) K) l (𝓝 0))
    {Q : Set E} (hQ : IsStarBody Q) (q : ℝ) :
    Tendsto (fun m ↦ dualMixedVolume q (Kseq m) Q) l (𝓝 (dualMixedVolume q K Q)) :=
  tendsto_dualMixedVolume_of_tendsto
    (tendsto_toConvexBody_of_tendsto_hausdorffDist hKm hK htend) hK.zero_mem_interior hQ q

/-- Continuity of `dualMixedEntropy (Kseq m) Q` along `hausdorffDist (Kseq m) K → 0`. -/
theorem tendsto_dualMixedEntropy_of_tendsto_hausdorffDist {ι : Type*} {l : Filter ι}
    {Kseq : ι → Set E} {K : Set E}
    (hKm : ∀ m, IsOriginConvexBody (Kseq m)) (hK : IsOriginConvexBody K)
    (htend : Tendsto (fun m ↦ hausdorffDist (Kseq m) K) l (𝓝 0))
    {Q : Set E} (hQ : IsStarBody Q) :
    Tendsto (fun m ↦ dualMixedEntropy (Kseq m) Q) l (𝓝 (dualMixedEntropy K Q)) :=
  tendsto_dualMixedEntropy_of_tendsto
    (tendsto_toConvexBody_of_tendsto_hausdorffDist hKm hK htend) hK.zero_mem_interior hQ

end SetHausdorffCorollaries

end HausdorffContinuity

/-! ### Section 3: Aleksandrov radial variational lemma for Wulff shapes -/

section AleksandrovVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linearly perturbed Wulff shape `[h_K + t f]` for `K ⊆ E`, `f : sphere 0 1 → ℝ`, `t : ℝ`. -/
def wulffPerturb (K : Set E) (f : sphere (0 : E) 1 → ℝ) (t : ℝ) : Set E :=
  wulffShape (fun v ↦ supportFun K v.val + t * f v)

/-- Definitional unfolding of `Convex.wulffPerturb`. -/
theorem wulffPerturb_def (K : Set E) (f : sphere (0 : E) 1 → ℝ) (t : ℝ) :
    wulffPerturb K f t = wulffShape (fun v ↦ supportFun K v.val + t * f v) := rfl

@[simp, grind =]
theorem mem_wulffPerturb_iff {K : Set E} {f : sphere (0 : E) 1 → ℝ} {t : ℝ} {x : E} :
    x ∈ wulffPerturb K f t ↔
      ∀ v : sphere (0 : E) 1, ⟪x, v.val⟫ ≤ supportFun K v.val + t * f v := Iff.rfl

@[simp, grind =]
theorem wulffPerturb_zero [CompleteSpace E] {K : Set E} (hKc : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) (f : sphere (0 : E) 1 → ℝ) :
    wulffPerturb K f 0 = K := by simp [wulffPerturb_def, hKc, hconv, hne]

section ProperSpaceVariation

variable [ProperSpace E]

private lemma exists_Ioo_supportFun_add_mul_mem_Icc {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∃ δ > 0, ∃ r > 0, ∃ R ≥ r, ∀ t ∈ Ioo (-δ) δ,
      ∀ v : sphere (0 : E) 1, supportFun K v.val + t * f v ∈ Icc r R := by
  obtain ⟨r₀, hr₀, R₀, hR₀_ge, hrK, hKR⟩ := hK.exists_closedBall_subset_and_subset_closedBall
  obtain ⟨M, hM_pos, hfM⟩ := exists_pos_abs_le_sphere hf
  refine ⟨r₀ / (2 * M), div_pos hr₀ (mul_pos two_pos hM_pos), r₀ / 2, half_pos hr₀,
    R₀ + r₀ / 2, by linarith, fun t ht v ↦ ?_⟩
  have hhr : r₀ ≤ supportFun K v.val := by
    simpa [sphere_norm_one v] using le_supportFun_of_closedBall_subset hK.isBounded hr₀.le hrK v.val
  have hhR : supportFun K v.val ≤ R₀ := by
    simpa [sphere_norm_one v] using
      supportFun_le_of_subset_closedBall hK.nonempty (hr₀.trans_le hR₀_ge).le hKR v.val
  have htmul : |t * f v| < r₀ / 2 := by
    rw [abs_mul]
    calc |t| * |f v| ≤ |t| * M := mul_le_mul_of_nonneg_left (hfM v) (abs_nonneg t)
      _ < (r₀ / (2 * M)) * M := mul_lt_mul_of_pos_right (abs_lt.mpr ht) hM_pos
      _ = r₀ / 2 := by field_simp
  exact ⟨by linarith [(abs_lt.mp htmul).1], by linarith [(abs_lt.mp htmul).2]⟩

/-- Uniform ball bounds and `IsOriginConvexBody` for `wulffPerturb K f t` on `|t| < δ`. -/
theorem exists_bounds_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∃ δ > 0, ∃ r > 0, ∃ R ≥ r, ∀ t : ℝ, |t| < δ →
      IsOriginConvexBody (wulffPerturb K f t) ∧
        closedBall (0 : E) r ⊆ wulffPerturb K f t ∧
        wulffPerturb K f t ⊆ closedBall (0 : E) R := by
  obtain ⟨δ, hδ, r, hr, R, hR_ge, hmem⟩ := exists_Ioo_supportFun_add_mul_mem_Icc hK hf
  exact ⟨δ, hδ, r, hr, R, hR_ge, fun t ht ↦ by
    have ht' := abs_lt.mp ht; rw [wulffPerturb_def]
    exact ⟨isOriginConvexBody_wulffShape_of_bounds hr (hr.le.trans hR_ge)
        (fun v ↦ (hmem t ht' v).1) (fun v ↦ (hmem t ht' v).2),
      closedBall_subset_wulffShape_aux (fun v ↦ (hmem t ht' v).1),
      wulffShape_subset_closedBall_aux (hr.le.trans hR_ge) (fun v ↦ (hmem t ht' v).2)⟩⟩

/-- `wulffPerturb K f t` is an origin convex body for `t` sufficiently close to `0`. -/
theorem eventually_isOriginConvexBody_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∀ᶠ t in 𝓝 0, IsOriginConvexBody (wulffPerturb K f t) := by
  obtain ⟨δ, hδ, _, _, _, _, h⟩ := exists_bounds_wulffPerturb hK hf
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  exact (h t (abs_lt.mpr ht)).1

/-- Uniform two-parameter Lipschitz bound in `t` for `radialFun (wulffPerturb K f t) u.1`. -/
theorem exists_lipschitz_two_radialFun_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∃ C > 0, ∃ δ > 0, ∀ t s : ℝ, |t| < δ → |s| < δ → ∀ u : sphere (0 : E) 1,
      |radialFun (wulffPerturb K f t) u.val - radialFun (wulffPerturb K f s) u.val| ≤
        C * |t - s| := by
  obtain ⟨δ, hδ, r, hr, R, hR_ge, hmem⟩ := exists_Ioo_supportFun_add_mul_mem_Icc hK hf
  obtain ⟨M, hM, hfM⟩ := exists_pos_abs_le_sphere hf
  have hR_pos : 0 < R := hr.trans_le hR_ge
  refine ⟨R / r * M, by positivity, δ, hδ, fun t s ht hs u ↦ ?_⟩
  have hcont : ∀ τ : ℝ, Continuous (fun v : sphere (0 : E) 1 ↦ supportFun K v.val + τ * f v) :=
    fun τ ↦ (continuous_supportFun_sphere hK.nonempty hK.isBounded).add (continuous_const.mul hf)
  have hdiff : ∀ v : sphere (0 : E) 1,
      |(supportFun K v.val + t * f v) - (supportFun K v.val + s * f v)| ≤ M * |t - s| := fun v ↦ by
    rw [show (supportFun K v.val + t * f v) - (supportFun K v.val + s * f v) =
        (t - s) * f v by ring,
      abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfM v) (abs_nonneg _)
  rw [wulffPerturb_def, wulffPerturb_def]
  exact (abs_radialFun_wulffShape_sub_le (hcont t) (hcont s) hr hR_pos.le
    (mul_nonneg hM.le (abs_nonneg _)) (fun v ↦ (hmem t (abs_lt.mp ht) v).1)
    (fun v ↦ (hmem t (abs_lt.mp ht) v).2) (fun v ↦ (hmem s (abs_lt.mp hs) v).1)
    (fun v ↦ (hmem s (abs_lt.mp hs) v).2) hdiff u).trans_eq (by ring)

/-- Uniform Lipschitz bound at `0` for `radialFun (wulffPerturb K f t) u.1 - radialFun K u.1`. -/
theorem exists_lipschitz_radialFun_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ u : sphere (0 : E) 1,
      |radialFun (wulffPerturb K f t) u.val - radialFun K u.val| ≤ C * |t| := by
  obtain ⟨C, hC, δ, hδ, h⟩ := exists_lipschitz_two_radialFun_wulffPerturb hK hf
  exact ⟨C, hC, δ, hδ, fun t ht u ↦ by
    simpa [wulffPerturb_zero hK.isCompact hK.convex hK.nonempty] using
      h t 0 ht (by simpa using hδ) u⟩

/-- Continuity at `t = 0` of `t ↦ radialFun (wulffPerturb K f t) u.1`. -/
theorem tendsto_radialFun_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) (u : sphere (0 : E) 1) :
    Tendsto (fun t ↦ radialFun (wulffPerturb K f t) u.val) (𝓝 0) (𝓝 (radialFun K u.val)) := by
  obtain ⟨C, _, δ, hδ, h⟩ := exists_lipschitz_radialFun_wulffPerturb hK hf
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (by simpa using (continuous_id.abs.tendsto 0).const_mul C)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  simpa [Real.norm_eq_abs] using h t (abs_lt.mpr ht) u

private lemma tendsto_sphere_of_tendsto_supportFun_sub_inner {K : Set E}
    (hK : IsOriginConvexBody K) {u v₀ : sphere (0 : E) 1}
    (hv₀ : ∀ v : sphere (0 : E) 1, ⟪radialBoundaryMap K u, v.val⟫ = supportFun K v.val ↔ v = v₀)
    {ι : Type*} {l : Filter ι} {v : ι → sphere (0 : E) 1}
    (htend : Tendsto (fun i ↦ supportFun K (v i).val -
        ⟪radialBoundaryMap K u, (v i).val⟫) l (𝓝 0)) :
    Tendsto v l (𝓝 v₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Φ : sphere (0 : E) 1 → ℝ := fun w ↦ supportFun K w.val - ⟪radialBoundaryMap K u, w.val⟫
  have hΦ_cont : Continuous Φ := (continuous_supportFun_sphere hK.nonempty hK.isBounded).sub
    (continuous_const.inner continuous_subtypeVal)
  have hΦ_pos : ∀ w : sphere (0 : E) 1, w ≠ v₀ → 0 < Φ w := fun w hw ↦
    sub_pos.mpr (lt_of_le_of_ne (inner_le_supportFun hK.isBounded
      (radialFun_smul_mem hK.isCompact hK.zero_mem (sphere_ne_zero u)) w.val)
      fun heq ↦ hw ((hv₀ w).mp heq))
  rcases ({w : sphere (0 : E) 1 | ε ≤ dist w v₀}).eq_empty_or_nonempty with hemp | hne
  · exact Filter.Eventually.of_forall fun i ↦ lt_of_not_ge fun hge ↦
      by have hi : v i ∈ {w | ε ≤ dist w v₀} := hge; rw [hemp] at hi; exact notMem_empty _ hi
  · have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.exists_isMinOn
        hne hΦ_cont.continuousOn
    have hw₀_ne : w₀ ≠ v₀ := fun h ↦ by subst h; exact not_lt_of_ge hw₀_mem (by simpa using hε)
    exact (htend.eventually (gt_mem_nhds (hΦ_pos w₀ hw₀_ne))).mono fun i hi ↦
      lt_of_not_ge fun hge ↦ not_lt_of_ge (hw₀_min hge) hi

/-- **Aleksandrov Radial Variational Lemma**: if `K` is an origin convex body, `f` is continuous
on the unit sphere, and `v₀` is the unique supporting unit normal of `K` at
`radialBoundaryMap K u`, then
$$\left.\frac{d}{dt}\right|_{t=0} \rho_{[h_K + t f]}(u) =
  \rho_K(u) \frac{f(v_0)}{h_K(v_0)}.$$ -/
theorem hasDerivAt_radialFun_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) {u v₀ : sphere (0 : E) 1}
    (hv₀ : ∀ v : sphere (0 : E) 1, ⟪radialBoundaryMap K u, v.val⟫ = supportFun K v.val ↔ v = v₀) :
    HasDerivAt (fun t ↦ radialFun (wulffPerturb K f t) u.val)
      (radialFun K u.val * (f v₀ / supportFun K v₀.val)) 0 := by
  classical
  obtain ⟨δ, hδ, r, hr, R, hR_ge, hmem⟩ := exists_Ioo_supportFun_add_mul_mem_Icc hK hf
  obtain ⟨M, _, hfM⟩ := exists_pos_abs_le_sphere hf
  have hK0 : wulffPerturb K f 0 = K := wulffPerturb_zero hK.isCompact hK.convex hK.nonempty f
  have hcont_t : ∀ t : ℝ, Continuous (fun w : sphere (0 : E) 1 ↦ supportFun K w.val + t * f w) :=
    fun t ↦ (continuous_supportFun_sphere hK.nonempty hK.isBounded).add (continuous_const.mul hf)
  let v : ℝ → sphere (0 : E) 1 := fun t ↦
    if ht : |t| < δ then (exists_inner_radialBoundaryMap_wulffShape_eq (hcont_t t)
      (fun w ↦ lt_of_lt_of_le hr (hmem t (abs_lt.mp ht) w).1) u).choose else v₀
  have hv_inner : ∀ t : ℝ, |t| < δ → ⟪radialBoundaryMap (wulffPerturb K f t) u, (v t).val⟫ =
      supportFun K (v t).val + t * f (v t) := fun t ht ↦ by
    simp only [v, ht, ↓reduceDIte, wulffPerturb_def]
    exact (exists_inner_radialBoundaryMap_wulffShape_eq (hcont_t t)
      (fun w ↦ lt_of_lt_of_le hr (hmem t (abs_lt.mp ht) w).1) u).choose_spec
  have hρ_tend := tendsto_radialFun_wulffPerturb hK hf u
  have hv_tend : Tendsto v (𝓝 0) (𝓝 v₀) := by
    refine tendsto_sphere_of_tendsto_supportFun_sub_inner hK hv₀ (squeeze_zero_norm' ?_ <| by
      simpa using (tendsto_sub_nhds_zero_iff.mpr hρ_tend).abs.add
        ((continuous_id.abs.tendsto (0 : ℝ)).mul_const M))
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    have hvt := hv_inner t (abs_lt.mpr ht)
    simp only [radialBoundaryMap_def, real_inner_smul_left] at hvt
    have hinner_le : |⟪u.val, (v t).val⟫| ≤ 1 := by
      simpa [sphere_norm_one u, sphere_norm_one (v t)] using abs_real_inner_le_norm u.val (v t).val
    rw [Real.norm_eq_abs, show supportFun K (v t).val - ⟪radialBoundaryMap K u, (v t).val⟫ =
        (radialFun (wulffPerturb K f t) u.val - radialFun K u.val) * ⟪u.val, (v t).val⟫ -
            t * f (v t) by
      simp only [radialBoundaryMap_def, real_inner_smul_left]; linarith]
    have h1 := mul_le_mul_of_nonneg_left hinner_le
      (abs_nonneg (radialFun (wulffPerturb K f t) u.val - radialFun K u.val))
    have h2 := mul_le_mul_of_nonneg_left (hfM (v t)) (abs_nonneg t)
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]; linarith)
  let D : ℝ → ℝ := fun t ↦ radialFun (wulffPerturb K f t) u.val *
    (f (v t) / (supportFun K (v t).val + t * f (v t)))
  let D₀ : ℝ := radialFun K u.val * (f v₀ / supportFun K v₀.val)
  have hD_tend : Tendsto D (𝓝 0) (𝓝 D₀) := by
    have hnum : Tendsto (fun t ↦ f (v t)) (𝓝 0) (𝓝 (f v₀)) := (hf.tendsto v₀).comp hv_tend
    have hden : Tendsto (fun t ↦ supportFun K (v t).val + t * f (v t)) (𝓝 0)
        (𝓝 (supportFun K v₀.val)) := by
      simpa using (((continuous_supportFun_sphere hK.nonempty hK.isBounded).tendsto v₀).comp
        hv_tend).add ((continuous_id.tendsto 0).mul hnum)
    exact hρ_tend.mul (hnum.div hden (hK.supportFun_pos (sphere_ne_zero v₀)).ne')
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa using (tendsto_sub_nhds_zero_iff.mpr hD_tend).abs)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  have hWt : IsOriginConvexBody (wulffPerturb K f t) := wulffPerturb_def K f t ▸
    isOriginConvexBody_wulffShape_of_bounds hr (hr.le.trans hR_ge)
      (fun w ↦ (hmem t ht w).1) (fun w ↦ (hmem t ht w).2)
  have hupper : radialFun (wulffPerturb K f t) u.val - radialFun K u.val - t * D₀ ≤ 0 := by
    have h1 := radialFun_wulffShape_sub_le_of_inner_eq (by rwa [← wulffPerturb_def])
      (hK.supportFun_pos (sphere_ne_zero v₀)) ((hv₀ v₀).mpr rfl)
    rw [← wulffPerturb_def] at h1
    linarith [h1, show (radialFun K u.val / supportFun K v₀.val) *
      (supportFun K v₀.val + t * f v₀ - supportFun K v₀.val) = t * D₀ by dsimp [D₀]; ring]
  have hlower : t * (D t - D₀) ≤
      radialFun (wulffPerturb K f t) u.val - radialFun K u.val - t * D₀ := by
    have h2 := radialFun_wulffShape_sub_le_of_inner_eq (by
        rwa [wulffShape_supportFun_eq hK.isCompact hK.convex hK.nonempty])
      (lt_of_lt_of_le hr (hmem t ht (v t)).1) (hv_inner t (abs_lt.mpr ht))
    rw [wulffShape_supportFun_eq hK.isCompact hK.convex hK.nonempty] at h2
    linarith [h2, show (radialFun (wulffPerturb K f t) u.val / (supportFun K (v t).val +
        t * f (v t))) *
      (supportFun K (v t).val - (supportFun K (v t).val + t * f (v t))) = -t * D t by
      dsimp [D]; ring]
  have habs_le : |radialFun (wulffPerturb K f t) u.val - radialFun K u.val - t * D₀| ≤
      |t| * |D t - D₀| := by
    rw [← abs_mul, abs_of_nonpos hupper]; exact (neg_le_neg hlower).trans (neg_le_abs _)
  simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul, hK0]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · exact (inv_mul_le_iff₀ (abs_pos.mpr ht0)).mpr habs_le

/-- Logarithmic form of Aleksandrov's radial variational lemma:
$$\left.\frac{d}{dt}\right|_{t=0} \log \rho_{[h_K + t f]}(u) = \frac{f(v_0)}{h_K(v_0)}.$$ -/
theorem hasDerivAt_log_radialFun_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) {u v₀ : sphere (0 : E) 1}
    (hv₀ : ∀ v : sphere (0 : E) 1, ⟪radialBoundaryMap K u, v.val⟫ = supportFun K v.val ↔ v = v₀) :
    HasDerivAt (fun t ↦ Real.log (radialFun (wulffPerturb K f t) u.val))
      (f v₀ / supportFun K v₀.val) 0 := by
  have hK0 : wulffPerturb K f 0 = K := wulffPerturb_zero hK.isCompact hK.convex hK.nonempty f
  have hρ_pos : 0 < radialFun K u.val := hK.isStarBody.radialFun_pos (sphere_ne_zero u)
  refine ((hasDerivAt_radialFun_wulffPerturb hK hf hv₀).log
    (by rw [hK0]; exact hρ_pos.ne')).congr_deriv (by rw [hK0]; field_simp [hρ_pos.ne'])

/-- Power form of Aleksandrov's radial variational lemma for any `q : ℝ`:
$$\left.\frac{d}{dt}\right|_{t=0} \rho_{[h_K + t f]}(u)^q =
  q \, \rho_K(u)^q \frac{f(v_0)}{h_K(v_0)}.$$ -/
theorem hasDerivAt_rpow_radialFun_wulffPerturb {K : Set E} (hK : IsOriginConvexBody K)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) {u v₀ : sphere (0 : E) 1}
    (hv₀ : ∀ v : sphere (0 : E) 1, ⟪radialBoundaryMap K u, v.val⟫ = supportFun K v.val ↔ v = v₀)
    (q : ℝ) :
    HasDerivAt (fun t ↦ radialFun (wulffPerturb K f t) u.val ^ q)
      (q * radialFun K u.val ^ q * (f v₀ / supportFun K v₀.val)) 0 := by
  have hK0 : wulffPerturb K f 0 = K := wulffPerturb_zero hK.isCompact hK.convex hK.nonempty f
  have hρ_pos : 0 < radialFun K u.val := hK.isStarBody.radialFun_pos (sphere_ne_zero u)
  refine ((hasDerivAt_radialFun_wulffPerturb hK hf hv₀).rpow_const (p := q)
    (Or.inl (by rw [hK0]; exact hρ_pos.ne'))).congr_deriv ?_
  rw [hK0]
  have hrpow : radialFun K u.val ^ (q - 1) * radialFun K u.val = radialFun K u.val ^ q := by
    simpa using (rpow_add_one hρ_pos.ne' (q - 1)).symm
  calc radialFun K u.val * (f v₀ / supportFun K v₀.val) * q * radialFun K u.val ^ (q - 1)
      = q * (radialFun K u.val ^ (q - 1) * radialFun K u.val) * (f v₀ / supportFun K v₀.val) :=
          by ring
    _ = q * radialFun K u.val ^ q * (f v₀ / supportFun K v₀.val) := by rw [hrpow]

end ProperSpaceVariation

end AleksandrovVariation

/-! ### Section 4: Positive, negative, and variational witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness: `closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` is an origin convex body. -/
theorem isOriginConvexBody_closedBall_finTwo :
    IsOriginConvexBody (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isOriginConvexBody_closedBall zero_lt_one

/-- Negative witness: `closedBall (single 0 2) 1` in `EuclideanSpace ℝ (Fin 2)` is compact and
convex with nonempty interior, yet is not an origin convex body (`0 ∉ interior`). -/
theorem not_isOriginConvexBody_shifted_closedBall_finTwo :
    ¬ IsOriginConvexBody (closedBall (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1) := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1 := h.zero_mem
  rw [mem_closedBall, dist_zero_left, PiLp.norm_single] at h0; norm_num at h0

private lemma closedBall_one_unique_normal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : sphere (0 : E) 1) :
    ⟪radialBoundaryMap (closedBall (0 : E) 1) u, v.val⟫ =
        supportFun (closedBall (0 : E) 1) v.val ↔ v = u := by
  rw [radialBoundaryMap_def, radialFun_closedBall zero_le_one (sphere_norm_one u), one_smul,
    supportFun_closedBall zero_le_one v.val, sphere_norm_one v, mul_one]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ by
    rw [real_inner_self_eq_norm_mul_norm, sphere_norm_one, mul_one]⟩
  have hsq : ‖u.val - v.val‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, sphere_norm_one u, sphere_norm_one v, h]; ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.val - v.val‖]))).symm

/-- Variational witness on `EuclideanSpace ℝ (Fin 2)`: perturbing `closedBall 0 1` by the constant
function `1` on `sphere 0 1` has radial derivative `1` at `0`. -/
theorem hasDerivAt_radialFun_wulffPerturb_closedBall_finTwo
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasDerivAt (fun t ↦ radialFun (wulffPerturb (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ ↦ (1 : ℝ)) t) u.val) 1 0 := by
  simpa [radialFun_closedBall zero_le_one (sphere_norm_one u),
    supportFun_closedBall zero_le_one u.val, sphere_norm_one u] using
    hasDerivAt_radialFun_wulffPerturb isOriginConvexBody_closedBall_finTwo
      (continuous_const : Continuous (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ)))
      (closedBall_one_unique_normal u)

/-- Power variational witness on `EuclideanSpace ℝ (Fin 2)`: perturbing `closedBall 0 1` by `1`
has $q$-th power radial derivative `q` at `0`. -/
theorem hasDerivAt_rpow_radialFun_wulffPerturb_closedBall_finTwo
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (q : ℝ) :
    HasDerivAt (fun t ↦ radialFun (wulffPerturb (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ ↦ (1 : ℝ)) t) u.val ^ q) q 0 := by
  simpa [radialFun_closedBall zero_le_one (sphere_norm_one u),
    supportFun_closedBall zero_le_one u.val, sphere_norm_one u] using
    hasDerivAt_rpow_radialFun_wulffPerturb isOriginConvexBody_closedBall_finTwo
      (continuous_const : Continuous (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ)))
      (closedBall_one_unique_normal u) q

/-- Continuity witness on `EuclideanSpace ℝ (Fin 2)`: the dual mixed volume of closed balls of
radius `1 + 1 / (m + 1)` with the unit ball converges to `volume.real (closedBall 0 1)`. -/
theorem tendsto_dualMixedVolume_closedBall_finTwo (q : ℝ) :
    Tendsto (fun m : ℕ ↦ dualMixedVolume q
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + (m + 1 : ℝ)⁻¹))
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      atTop (𝓝 (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
  let K₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
  let c : ℕ → ℝ := fun m ↦ 1 + (m + 1 : ℝ)⁻¹
  have hc_pos : ∀ m : ℕ, 0 < c m := fun m ↦ by dsimp [c]; positivity
  have hc_tend : Tendsto c atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [c, one_div] using tendsto_const_nhds.add h0
  have htend : Tendsto (fun m ↦ c m • K₀) atTop (𝓝 K₀) := by
    simpa using hc_tend.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ K₀) atTop (𝓝 K₀))
  have hcoe : ∀ m : ℕ, ((c m • K₀ : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = closedBall (0 : EuclideanSpace ℝ (Fin 2)) (c m) :=
    fun m ↦ by
      ext x
      rw [ConvexBody.coe_smul, ConvexBody.coe_closedBall, mem_smul_set_iff_inv_smul_mem₀
        (hc_pos m).ne', mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hc_pos m).le), inv_mul_le_iff₀ (hc_pos m), mul_one]
  simpa [K₀, hcoe, dualMixedVolume_self_eq_volumeReal q (isStarBody_closedBall zero_lt_one)] using
    tendsto_dualMixedVolume_of_tendsto htend
      (by simpa [K₀] using isOriginConvexBody_closedBall_finTwo.zero_mem_interior)
      (isStarBody_closedBall zero_lt_one) q

end Witnesses

end Convex

end
