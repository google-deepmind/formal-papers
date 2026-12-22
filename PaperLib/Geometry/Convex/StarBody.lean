module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Star Bodies, Radial Functions, Radial Homeomorphisms, and Sphere Transitivity

This module develops the theory of star bodies, radial functions, canonical radial homeomorphisms,
and linear-isometry invariance in real normed spaces, together with orthogonal sphere transitivity
in real inner product spaces:

- **Radial functions (`Convex.radialFun`)**: for a subset $L \subseteq E$ of a real normed space
  $E$ and $u \in E$, $\rho_L(u) = \sup \{c \ge 0 \mid c u \in L\}$, with upper-boundedness for
  compact sets, nonnegativity, supremum attainment (`Convex.radialFun_smul_mem`), ray and point
  membership characterizations (`Convex.smul_mem_iff_le_radialFun`,
  `Convex.mem_iff_norm_le_radialFun`), strict positivity when $0 \in \mathrm{int}(L)$, closed-ball
  evaluation, intersection identity $\rho_{L_1 \cap L_2}(u) = \min(\rho_{L_1}(u), \rho_{L_2}(u))$,
  and positive $(-1)$-homogeneity.
- **Star bodies (`Convex.IsStarBody`, `StarBody E`)**: compact subsets $L \subseteq E$ star-shaped
  at $0$ with $0 \in \mathrm{int}(L)$ and continuous radial function on the unit sphere; interior
  characterization in proper spaces (`Convex.zero_mem_interior_iff_forall_radialFun_pos`), closed
  balls, binary intersections, inner and outer ball containment, uniqueness from radial functions,
  star bodies from positive continuous sphere functions (`Convex.starSetOfSphereFun`), and the
  bundled `StarBody E` meet-semilattice (`SetLike`, `PartialOrder`, `SemilatticeInf`,
  `StarBody.closedBall`).
- **Canonical radial homeomorphisms (`Convex.radialScaleFromBall`, `Convex.radialScaleToBall`,
  `Convex.IsStarBody.homeomorphUnitBall`)**: explicit radial scaling maps and the bundled
  homeomorphism $\overline{B}(0, 1) \simeq_t L$ fixing $0$ and preserving radial segments from $0$.
- **Linear isometry invariance and sphere transitivity**: preservation of radial functions and star
  bodies under linear isometric equivalences (`Convex.radialFun_image_linearIsometryEquiv`,
  `Convex.IsStarBody.image_linearIsometryEquiv`) and sphere transitivity via Householder
  reflections (`Convex.exists_linearIsometryEquiv_apply_eq`).
- **Non-vacuity and non-tautology witnesses on $\mathbb{R}$**: `Convex.isStarBody_closedBall_real`,
  `Convex.not_isStarBody_empty`, `Convex.not_isStarBody_univ`, and
  `Convex.not_isStarBody_closedBall_two_one`.

## Main declarations

- `Convex.radialFun`, `Convex.radialFun_def`, `Convex.bddAbove_radialSet`,
  `Convex.radialFun_nonneg`, `Convex.radialFun_smul_mem`, `Convex.smul_mem_iff_le_radialFun`,
  `Convex.mem_iff_norm_le_radialFun`, `Convex.radialFun_pos_of_zero_mem_interior`,
  `Convex.radialFun_closedBall`, `Convex.radialFun_inter`, `Convex.radialFun_smul_pos`.
- `Convex.IsStarBody`, `Convex.zero_mem_interior_iff_forall_radialFun_pos`,
  `Convex.isStarBody_closedBall`, `Convex.IsStarBody.inter`,
  `Convex.IsStarBody.exists_closedBall_subset`, `Convex.IsStarBody.exists_subset_closedBall`,
  `Convex.IsStarBody.eq_of_radialFun_eq`, `Convex.starSetOfSphereFun`,
  `Convex.radialFun_starSetOfSphereFun`, `Convex.isStarBody_starSetOfSphereFun`.
- `StarBody`, `StarBody.instSetLike`, `StarBody.instPartialOrder`, `StarBody.instMin`,
  `StarBody.instSemilatticeInf`, `StarBody.closedBall`.
- `Convex.radialScaleFromBall`, `Convex.radialScaleToBall`,
  `Convex.IsStarBody.homeomorphUnitBall`.
- `Convex.radialFun_image_linearIsometryEquiv`, `Convex.IsStarBody.image_linearIsometryEquiv`,
  `Convex.exists_linearIsometryEquiv_apply_eq`.
- `Convex.isStarBody_closedBall_real`, `Convex.not_isStarBody_empty`,
  `Convex.not_isStarBody_univ`, `Convex.not_isStarBody_closedBall_two_one`.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology Pointwise

/-! ### Private analytic helpers -/

private lemma norm_unit_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_smul_unit_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma inv_norm_smul_pos_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (x : E) : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul, mul_comm t⁻¹ ‖x‖⁻¹,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private lemma ne_zero_of_mem_sphere_one {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

private lemma eq_empty_of_starConvex_zero_not_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Set E} (hstar : StarConvex ℝ (0 : E) L) (h0 : (0 : E) ∉ L) : L = ∅ := by
  ext y
  exact ⟨fun hy ↦ (h0 (hstar.mem ⟨y, hy⟩)).elim, False.elim⟩

private lemma segment_zero_eq_setOf_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    segment ℝ (0 : E) x = {y : E | ∃ t ∈ Icc (0 : ℝ) 1, t • x = y} := by
  rw [segment_eq_image']
  ext y
  simp [mem_image]

private lemma continuousOn_toSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousOn (fun x : E ↦ ‖x‖⁻¹ • x) ({0}ᶜ : Set E) :=
  (continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul continuousOn_id

private lemma continuous_radialMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {φ : E → ℝ} (hφ_sph : ContinuousOn φ (sphere (0 : E) 1))
    (hf_zero : f 0 = 0) (hf_ne : ∀ x ≠ 0, f x = φ (‖x‖⁻¹ • x) • x)
    (hbound : ∃ C > 0, ∀ x ≠ 0, ‖f x‖ ≤ C * ‖x‖) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨C, hC_pos, hC⟩ := hbound
    refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    rw [hf_zero, dist_zero_right]
    by_cases hy0 : y = 0
    · simpa [hy0, hf_zero] using hε
    · calc ‖f y‖ ≤ C * ‖y‖ := hC y hy0
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hy hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · have hcont : ContinuousOn (fun y : E ↦ φ (‖y‖⁻¹ • y) • y) ({0}ᶜ : Set E) :=
      (hφ_sph.comp continuousOn_toSphere fun _ hy ↦
        mem_sphere_zero_iff_norm.mpr (norm_unit_smul hy)).smul continuousOn_id
    refine (hcont.continuousAt (isOpen_ne.mem_nhds hx)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hf_ne y hy).symm

namespace Convex

/-! ### Radial functions -/

section RadialFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial function $\rho_L(u) = \sup \{c \ge 0 \mid c u \in L\}$ of a subset $L \subseteq E$
in direction $u \in E$. -/
noncomputable def radialFun (L : Set E) (u : E) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ c • u ∈ L}

/-- Definitional unfolding of `Convex.radialFun`. -/
theorem radialFun_def (L : Set E) (u : E) :
    radialFun L u = sSup {c : ℝ | 0 ≤ c ∧ c • u ∈ L} :=
  rfl

/-- For a compact set $L \subseteq E$ and $u \ne 0$, the ray-parameter set
$\{c \ge 0 \mid c u \in L\}$ is bounded above. -/
theorem bddAbove_radialSet {L : Set E} (hL : IsCompact L) {u : E} (hu : u ≠ 0) :
    BddAbove {c : ℝ | 0 ≤ c ∧ c • u ∈ L} := by
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall (0 : E)
  refine ⟨R / ‖u‖, fun c hc ↦ ?_⟩
  have hnorm : ‖c • u‖ ≤ R := mem_closedBall_zero_iff.mp (hR hc.2)
  rw [norm_smul, Real.norm_of_nonneg hc.1] at hnorm
  exact (le_div_iff₀ (norm_pos_iff.mpr hu)).mpr hnorm

/-- The radial function $\rho_L(u)$ is always nonnegative. -/
theorem radialFun_nonneg (L : Set E) (u : E) : 0 ≤ radialFun L u :=
  Real.sSup_nonneg fun _ hc ↦ hc.1

/-- The radial function of the empty set vanishes identically. -/
@[simp, grind =]
theorem radialFun_empty (u : E) : radialFun (∅ : Set E) u = 0 := by
  have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ (∅ : Set E)} = ∅ := by ext c; simp
  rw [radialFun_def, hset, Real.sSup_empty]

/-- For a compact set $L \subseteq E$ containing $0$ and $u \ne 0$, the supremum $\rho_L(u)$ is
attained: $\rho_L(u) \cdot u \in L$. -/
theorem radialFun_smul_mem {L : Set E} (hL : IsCompact L) (h0 : (0 : E) ∈ L)
    {u : E} (hu : u ≠ 0) : radialFun L u • u ∈ L := by
  set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ c • u ∈ L}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using h0⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hL.isClosed.preimage (continuous_id.smul continuous_const))
  exact (hS_closed.csSup_mem hS_ne (bddAbove_radialSet hL hu)).2

/-- For a compact set $L \subseteq E$ star-shaped at $0$ with $0 \in L$, $u \ne 0$, and $c \ge 0$,
we have $c u \in L \iff c \le \rho_L(u)$. -/
theorem smul_mem_iff_le_radialFun {L : Set E} (hL : IsCompact L) (hstar : StarConvex ℝ (0 : E) L)
    (h0 : (0 : E) ∈ L) {u : E} (hu : u ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    c • u ∈ L ↔ c ≤ radialFun L u := by
  refine ⟨fun hcu ↦ le_csSup (bddAbove_radialSet hL hu) ⟨hc, hcu⟩, fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le (radialFun_nonneg L u) with hr0 | hrpos
  · simpa [le_antisymm (hle.trans hr0.symm.le) hc] using h0
  · have hmem := hstar.smul_mem (radialFun_smul_mem hL h0 hu)
      (div_nonneg hc hrpos.le) ((div_le_one hrpos).mpr hle)
    rwa [smul_smul, div_mul_cancel₀ _ hrpos.ne'] at hmem

/-- For a compact set $L \subseteq E$ star-shaped at $0$ and any nonzero vector $x \ne 0$, we have
$x \in L \iff \|x\| \le \rho_L(\|x\|^{-1} x)$. -/
theorem mem_iff_norm_le_radialFun {L : Set E} (hL : IsCompact L) (hstar : StarConvex ℝ (0 : E) L)
    {x : E} (hx : x ≠ 0) : x ∈ L ↔ ‖x‖ ≤ radialFun L (‖x‖⁻¹ • x) := by
  by_cases h0 : (0 : E) ∈ L
  · have hu := ne_zero_of_mem_sphere_one (mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx))
    have hiff := smul_mem_iff_le_radialFun hL hstar h0 hu (norm_nonneg x)
    rwa [norm_smul_unit_eq_self hx] at hiff
  · rw [eq_empty_of_starConvex_zero_not_mem hstar h0, radialFun_empty]
    simp [hx]

/-- If $L \subseteq E$ is compact with $0 \in \mathrm{int}(L)$, then $\rho_L(u) > 0$ for every
$u \ne 0$. -/
theorem radialFun_pos_of_zero_mem_interior {L : Set E} (hL : IsCompact L)
    (h0 : (0 : E) ∈ interior L) {u : E} (hu : u ≠ 0) : 0 < radialFun L u := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hc_pos : 0 < r / ‖u‖ := div_pos hr_pos hu_pos
  have hc_mem : (r / ‖u‖) • u ∈ L := hr_sub (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le,
      div_mul_cancel₀ _ hu_pos.ne'])
  exact lt_of_lt_of_le hc_pos (le_csSup (bddAbove_radialSet hL hu) ⟨hc_pos.le, hc_mem⟩)

/-- On the closed ball $\overline{B}(0, r)$ ($r \ge 0$), the radial function equals $r$ on every
unit vector $u$ with $\|u\| = 1$. -/
@[simp, grind =]
theorem radialFun_closedBall {r : ℝ} (hr : 0 ≤ r) {u : E} (hu : ‖u‖ = 1) :
    radialFun (closedBall (0 : E) r) u = r := by
  have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ closedBall (0 : E) r} = Icc 0 r := by
    ext c
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff]
    exact and_congr_right fun hc ↦ by rw [norm_smul, Real.norm_of_nonneg hc, hu, mul_one]
  rw [radialFun_def, hset, csSup_Icc hr]

/-- For compact sets $L_1, L_2 \subseteq E$ star-shaped at $0$ and $u \ne 0$, the radial function of
their intersection is the pointwise minimum:
$\rho_{L_1 \cap L_2}(u) = \min(\rho_{L_1}(u), \rho_{L_2}(u))$. -/
theorem radialFun_inter {L₁ L₂ : Set E} (hL₁ : IsCompact L₁) (hstar₁ : StarConvex ℝ (0 : E) L₁)
    (hL₂ : IsCompact L₂) (hstar₂ : StarConvex ℝ (0 : E) L₂) {u : E} (hu : u ≠ 0) :
    radialFun (L₁ ∩ L₂) u = min (radialFun L₁ u) (radialFun L₂ u) := by
  by_cases h0₁ : (0 : E) ∈ L₁
  · by_cases h0₂ : (0 : E) ∈ L₂
    · have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ L₁ ∩ L₂} =
          Icc 0 (min (radialFun L₁ u) (radialFun L₂ u)) := by
        ext c
        simp only [mem_ofPred_eq, mem_inter_iff]
        exact and_congr_right fun hc ↦ by
          rw [smul_mem_iff_le_radialFun hL₁ hstar₁ h0₁ hu hc,
            smul_mem_iff_le_radialFun hL₂ hstar₂ h0₂ hu hc, le_min_iff]
      rw [radialFun_def, hset, csSup_Icc (le_min (radialFun_nonneg L₁ u) (radialFun_nonneg L₂ u))]
    · rw [eq_empty_of_starConvex_zero_not_mem hstar₂ h0₂, inter_empty, radialFun_empty,
        min_eq_right (radialFun_nonneg L₁ u)]
  · rw [eq_empty_of_starConvex_zero_not_mem hstar₁ h0₁, empty_inter, radialFun_empty,
      min_eq_left (radialFun_nonneg L₂ u)]

/-- Positive $(-1)$-homogeneity of the radial function: for $t > 0$,
$\rho_L(t u) = t^{-1} \rho_L(u)$. -/
theorem radialFun_smul_pos (L : Set E) {t : ℝ} (ht : 0 < t) (u : E) :
    radialFun L (t • u) = t⁻¹ * radialFun L u := by
  have hset : {c : ℝ | 0 ≤ c ∧ c • (t • u) ∈ L} = t⁻¹ • {d : ℝ | 0 ≤ d ∧ d • u ∈ L} := by
    ext c
    simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨hc, hmem⟩
      exact ⟨c * t, ⟨mul_nonneg hc ht.le, by rwa [mul_smul]⟩,
        by rw [mul_comm c t, inv_mul_cancel_left₀ ht.ne']⟩
    · rintro ⟨d, ⟨hd, hmem⟩, rfl⟩
      exact ⟨mul_nonneg (inv_nonneg.mpr ht.le) hd,
        by rwa [smul_smul, mul_comm t⁻¹ d, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]⟩
  rw [radialFun_def, hset, radialFun_def]
  exact Real.sSup_smul_of_nonneg (inv_nonneg.mpr ht.le) {d : ℝ | 0 ≤ d ∧ d • u ∈ L}

end RadialFun

/-! ### Star bodies (`Convex.IsStarBody`) -/

section IsStarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset $L \subseteq E$ of a real normed space is a *star body* if it is compact, star-shaped
at the origin $0$, contains $0$ in its interior, and has a continuous radial function on the unit
sphere $\mathbb{S}_E = \{u \in E \mid \|u\| = 1\}$. -/
@[mk_iff]
structure IsStarBody (L : Set E) : Prop where
  /-- A star body is compact. -/
  isCompact : IsCompact L
  /-- A star body is star-shaped at the origin `0`. -/
  starConvex : StarConvex ℝ (0 : E) L
  /-- A star body contains the origin `0` in its interior. -/
  zero_mem_interior : (0 : E) ∈ interior L
  /-- The radial function of a star body is continuous on the unit sphere. -/
  continuous_radialFun : Continuous (fun u : sphere (0 : E) 1 ↦ radialFun L u.val)

namespace IsStarBody

variable {L L₁ L₂ : Set E}

/-- Every star body is closed. -/
theorem isClosed (hL : IsStarBody L) : IsClosed L := hL.isCompact.isClosed

/-- Every star body is bounded. -/
theorem isBounded (hL : IsStarBody L) : Bornology.IsBounded L := hL.isCompact.isBounded

/-- Every star body contains the origin `0`. -/
theorem zero_mem (hL : IsStarBody L) : (0 : E) ∈ L := interior_subset hL.zero_mem_interior

/-- Every star body is nonempty (it contains `0`). -/
theorem nonempty (hL : IsStarBody L) : L.Nonempty := ⟨0, hL.zero_mem⟩

/-- The radial function of a star body is strictly positive on every nonzero vector. -/
theorem radialFun_pos (hL : IsStarBody L) {u : E} (hu : u ≠ 0) : 0 < radialFun L u :=
  radialFun_pos_of_zero_mem_interior hL.isCompact hL.zero_mem_interior hu

/-- Every star body contains a positive-radius closed ball centered at `0`. -/
theorem exists_closedBall_subset (hL : IsStarBody L) :
    ∃ r > 0, closedBall (0 : E) r ⊆ L :=
  Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hL.zero_mem_interior)

/-- Every star body is contained in a positive-radius closed ball centered at `0`. -/
theorem exists_subset_closedBall (hL : IsStarBody L) :
    ∃ R > 0, L ⊆ closedBall (0 : E) R := by
  obtain ⟨R, hR_pos, hR⟩ := hL.isBounded.exists_pos_norm_le
  exact ⟨R, hR_pos, fun x hx ↦ mem_closedBall_zero_iff.mpr (hR x hx)⟩

/-- Two star bodies with equal radial functions on the unit sphere are equal. -/
theorem eq_of_radialFun_eq (h₁ : IsStarBody L₁) (h₂ : IsStarBody L₂)
    (heq : ∀ u : sphere (0 : E) 1, radialFun L₁ u.val = radialFun L₂ u.val) : L₁ = L₂ := by
  ext x
  by_cases hx : x = 0
  · subst hx; exact ⟨fun _ ↦ h₂.zero_mem, fun _ ↦ h₁.zero_mem⟩
  · rw [mem_iff_norm_le_radialFun h₁.isCompact h₁.starConvex hx,
      mem_iff_norm_le_radialFun h₂.isCompact h₂.starConvex hx,
      heq ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx)⟩]

/-- The intersection of two star bodies is a star body. -/
theorem inter (h₁ : IsStarBody L₁) (h₂ : IsStarBody L₂) : IsStarBody (L₁ ∩ L₂) where
  isCompact := h₁.isCompact.inter_right h₂.isClosed
  starConvex := h₁.starConvex.inter h₂.starConvex
  zero_mem_interior := by rw [interior_inter]; exact ⟨h₁.zero_mem_interior, h₂.zero_mem_interior⟩
  continuous_radialFun := by
    have hfun : (fun u : sphere (0 : E) 1 ↦ radialFun (L₁ ∩ L₂) u.val) =
        fun u : sphere (0 : E) 1 ↦ min (radialFun L₁ u.val) (radialFun L₂ u.val) :=
      funext fun u ↦ radialFun_inter h₁.isCompact h₁.starConvex h₂.isCompact h₂.starConvex
        (ne_zero_of_mem_sphere_one u.property)
    rw [hfun]
    exact h₁.continuous_radialFun.min h₂.continuous_radialFun

/-- The radial function of a star body is continuous on $E \setminus \{0\}$. -/
theorem continuousOn_radialFun (hL : IsStarBody L) :
    ContinuousOn (radialFun L) ({0}ᶜ : Set E) := by
  have hrad_sph : ContinuousOn (radialFun L) (sphere (0 : E) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hL.continuous_radialFun
  have hcomp : ContinuousOn (fun x : E ↦ ‖x‖⁻¹ * radialFun L (‖x‖⁻¹ • x)) ({0}ᶜ : Set E) :=
    (continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx).mul
      (hrad_sph.comp continuousOn_toSphere fun _ hx ↦
        mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx))
  refine hcomp.congr fun x hx ↦ ?_
  have h := radialFun_smul_pos L (norm_pos_iff.mpr hx) (‖x‖⁻¹ • x)
  rwa [norm_smul_unit_eq_self hx] at h

end IsStarBody

/-- In a proper real normed space $E$, a compact set $L \subseteq E$ star-shaped at $0 \in L$ with
continuous radial function on the unit sphere contains $0$ in its interior if and only if its
radial function is strictly positive on the entire unit sphere. -/
theorem zero_mem_interior_iff_forall_radialFun_pos [ProperSpace E]
    {L : Set E} (hL : IsCompact L) (hstar : StarConvex ℝ (0 : E) L) (h0 : (0 : E) ∈ L)
    (hcont : Continuous (fun u : sphere (0 : E) 1 ↦ radialFun L u.val)) :
    (0 : E) ∈ interior L ↔ ∀ u : sphere (0 : E) 1, 0 < radialFun L u.val := by
  refine ⟨fun hint u ↦
    radialFun_pos_of_zero_mem_interior hL hint (ne_zero_of_mem_sphere_one u.property),
    fun hpos ↦ ?_⟩
  by_cases hne : (sphere (0 : E) 1).Nonempty
  · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hne_univ : (univ : Set (sphere (0 : E) 1)).Nonempty :=
      let ⟨u, hu⟩ := hne; ⟨⟨u, hu⟩, trivial⟩
    obtain ⟨u₀, -, hu₀_min⟩ := isCompact_univ.exists_isMinOn hne_univ hcont.continuousOn
    have hsub : closedBall (0 : E) (radialFun L u₀.val) ⊆ L := by
      intro x hx
      by_cases hx0 : x = 0
      · rwa [hx0]
      · rw [mem_iff_norm_le_radialFun hL hstar hx0]
        exact (mem_closedBall_zero_iff.mp hx).trans
          (hu₀_min (mem_univ ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx0)⟩))
    exact interior_mono hsub (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 (hpos u₀)))
  · have huniv : L = univ := by
      ext x
      simp only [mem_univ, iff_true]
      by_cases hx0 : x = 0
      · rwa [hx0]
      · exact (hne ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx0)⟩).elim
    rw [huniv, interior_univ]
    trivial

/-- In a proper real normed space, every closed ball $\overline{B}(0, r)$ of positive radius $r > 0$
is a star body. -/
theorem isStarBody_closedBall [ProperSpace E] {r : ℝ} (hr : 0 < r) :
    IsStarBody (closedBall (0 : E) r) where
  isCompact := isCompact_closedBall 0 r
  starConvex := (convex_closedBall (0 : E) r).starConvex (mem_closedBall_self hr.le)
  zero_mem_interior := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr)
  continuous_radialFun := by
    have hfun : (fun u : sphere (0 : E) 1 ↦ radialFun (closedBall (0 : E) r) u.val) = fun _ ↦ r :=
      funext fun u ↦ radialFun_closedBall hr.le (mem_sphere_zero_iff_norm.mp u.property)
    rw [hfun]
    exact continuous_const

/-- The star-shaped set $L_f = \{0\} \cup \{x \ne 0 \mid \|x\| \le f(\|x\|^{-1} x)\}$ determined by
a real-valued function $f$ on the unit sphere $\mathbb{S}_E$. -/
def starSetOfSphereFun (f : sphere (0 : E) 1 → ℝ) : Set E :=
  {x : E | ∀ u : sphere (0 : E) 1, x = ‖x‖ • u.val → ‖x‖ ≤ f u}

/-- Definitional unfolding of `Convex.starSetOfSphereFun`. -/
theorem starSetOfSphereFun_def (f : sphere (0 : E) 1 → ℝ) :
    starSetOfSphereFun f = {x : E | ∀ u : sphere (0 : E) 1, x = ‖x‖ • u.val → ‖x‖ ≤ f u} :=
  rfl

/-- Membership criterion for `Convex.starSetOfSphereFun`. -/
@[simp, grind =]
theorem mem_starSetOfSphereFun {f : sphere (0 : E) 1 → ℝ} {x : E} :
    x ∈ starSetOfSphereFun f ↔ ∀ u : sphere (0 : E) 1, x = ‖x‖ • u.val → ‖x‖ ≤ f u :=
  Iff.rfl

/-- The origin `0` belongs to `starSetOfSphereFun f` whenever `f` is nonnegative. -/
theorem zero_mem_starSetOfSphereFun {f : sphere (0 : E) 1 → ℝ} (hf : ∀ u, 0 ≤ f u) :
    (0 : E) ∈ starSetOfSphereFun f :=
  fun u _ ↦ by simpa using hf u

/-- The radial function of `starSetOfSphereFun f` on the unit sphere recovers `f` whenever `f` is
nonnegative. -/
@[simp, grind =]
theorem radialFun_starSetOfSphereFun {f : sphere (0 : E) 1 → ℝ} (hf : ∀ u, 0 ≤ f u)
    (u : sphere (0 : E) 1) : radialFun (starSetOfSphereFun f) u.val = f u := by
  have hu_norm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hset : {c : ℝ | 0 ≤ c ∧ c • u.val ∈ starSetOfSphereFun f} = Icc 0 (f u) := by
    ext c
    simp only [mem_ofPred_eq, mem_starSetOfSphereFun]
    refine and_congr_right fun hc ↦ ?_
    have hnorm : ‖c • u.val‖ = c := by rw [norm_smul, Real.norm_of_nonneg hc, hu_norm, mul_one]
    refine ⟨fun h ↦ by simpa [hnorm] using h u (by rw [hnorm]), fun hle v hv ↦ ?_⟩
    rcases hc.eq_or_lt with rfl | hc_pos
    · simpa using hf v
    · rw [hnorm] at hv ⊢
      rwa [← Subtype.ext (smul_right_injective E hc_pos.ne' hv)]
  rw [radialFun_def, hset, csSup_Icc (hf u)]

/-- In a proper real normed space, a continuous strictly positive function on the unit sphere
defines a star body `starSetOfSphereFun f`. -/
theorem isStarBody_starSetOfSphereFun [ProperSpace E] {f : sphere (0 : E) 1 → ℝ}
    (hf : Continuous f) (hpos : ∀ u, 0 < f u) : IsStarBody (starSetOfSphereFun f) := by
  classical
  have hnonneg : ∀ u, 0 ≤ f u := fun u ↦ (hpos u).le
  have hstar : StarConvex ℝ (0 : E) (starSetOfSphereFun f) := by
    rw [starConvex_zero_iff]
    intro x hx a ha0 ha1 u hu
    rcases ha0.eq_or_lt with rfl | ha_pos
    · simpa using hnonneg u
    · by_cases hx0 : x = 0
      · simpa [hx0] using hnonneg u
      · have hnorm_ax : ‖a • x‖ = a * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
        rw [hnorm_ax, mul_smul] at hu
        rw [hnorm_ax]
        exact (mul_le_of_le_one_left (norm_nonneg x) ha1).trans
          (hx u (smul_right_injective E ha_pos.ne' hu))
  have hbdd : Bornology.IsBounded (starSetOfSphereFun f) := by
    by_cases hne : (sphere (0 : E) 1).Nonempty
    · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      have hne_univ : (univ : Set (sphere (0 : E) 1)).Nonempty :=
        let ⟨u, hu⟩ := hne; ⟨⟨u, hu⟩, trivial⟩
      obtain ⟨u₀, -, hu₀_max⟩ := isCompact_univ.exists_isMaxOn hne_univ hf.continuousOn
      refine (isBounded_closedBall (x := (0 : E)) (r := f u₀)).subset fun x hx ↦ ?_
      rw [mem_closedBall_zero_iff]
      by_cases hx0 : x = 0
      · simpa [hx0] using hnonneg u₀
      · let ux : sphere (0 : E) 1 :=
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx0)⟩
        exact (hx ux (norm_smul_unit_eq_self hx0).symm).trans (hu₀_max (mem_univ ux))
    · refine (isBounded_closedBall (x := (0 : E)) (r := 0)).subset fun x _ ↦ ?_
      rw [mem_closedBall_zero_iff]
      by_cases hx0 : x = 0
      · simp [hx0]
      · exact (hne ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx0)⟩).elim
  have hclosed : IsClosed (starSetOfSphereFun f) := by
    refine IsSeqClosed.isClosed fun seq x hseq htend u hu ↦ ?_
    by_cases hx0 : x = 0
    · simpa [hx0] using hnonneg u
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu_val : u.val = ‖x‖⁻¹ • x := by
        calc u.val = ‖x‖⁻¹ • (‖x‖ • u.val) := (inv_smul_smul₀ hnorm_pos.ne' u.val).symm
          _ = ‖x‖⁻¹ • x := congrArg (‖x‖⁻¹ • ·) hu.symm
      have hev_ne : ∀ᶠ n in atTop, seq n ≠ 0 := htend.eventually (isOpen_ne.mem_nhds hx0)
      have htend_norm : Tendsto (fun n ↦ ‖seq n‖) atTop (𝓝 ‖x‖) := htend.norm
      have htend_unit : Tendsto (fun n ↦ ‖seq n‖⁻¹ • seq n) atTop (𝓝 u.val) := by
        rw [hu_val]
        exact (htend_norm.inv₀ hnorm_pos.ne').smul htend
      let uSeq : ℕ → sphere (0 : E) 1 := fun n ↦
        if h : seq n ≠ 0 then
          ⟨‖seq n‖⁻¹ • seq n, mem_sphere_zero_iff_norm.mpr (norm_unit_smul h)⟩
        else u
      have htend_uSeq : Tendsto uSeq atTop (𝓝 u) := by
        rw [tendsto_subtype_rng]
        refine htend_unit.congr' ?_
        filter_upwards [hev_ne] with n hn
        simp [uSeq, hn]
      have hle : ∀ᶠ n in atTop, ‖seq n‖ ≤ f (uSeq n) := by
        filter_upwards [hev_ne] with n hn
        exact hseq n (uSeq n) (by simp [uSeq, hn, norm_smul_unit_eq_self hn])
      exact le_of_tendsto_of_tendsto htend_norm ((hf.tendsto u).comp htend_uSeq) hle
  have hcpt : IsCompact (starSetOfSphereFun f) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ radialFun (starSetOfSphereFun f) u.val) := by
    have hfun : (fun u : sphere (0 : E) 1 ↦ radialFun (starSetOfSphereFun f) u.val) = f :=
      funext fun u ↦ radialFun_starSetOfSphereFun hnonneg u
    rw [hfun]
    exact hf
  have hint : (0 : E) ∈ interior (starSetOfSphereFun f) := by
    rw [zero_mem_interior_iff_forall_radialFun_pos hcpt hstar
      (zero_mem_starSetOfSphereFun hnonneg) hcont]
    intro u
    rw [radialFun_starSetOfSphereFun hnonneg u]
    exact hpos u
  exact ⟨hcpt, hstar, hint, hcont⟩

end IsStarBody

end Convex

/-! ### Bundled star bodies (`StarBody`) -/

/-- A bundled star body in a real normed space $E$: a compact subset of $E$ star-shaped at $0$
with $0$ in its interior and continuous radial function on the unit sphere. -/
@[ext]
structure StarBody (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying subset of `E`. -/
  carrier : Set E
  /-- Proof that `carrier` is a star body. -/
  isStarBody : Convex.IsStarBody carrier

namespace StarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `SetLike` instance identifying each bundled star body with its underlying set in $E$. -/
instance instSetLike : SetLike (StarBody E) E where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

@[simp]
theorem coe_mk (s : Set E) (hs : Convex.IsStarBody s) :
    ((⟨s, hs⟩ : StarBody E) : Set E) = s := rfl

@[simp]
theorem mem_mk {s : Set E} {hs : Convex.IsStarBody s} {x : E} :
    x ∈ (⟨s, hs⟩ : StarBody E) ↔ x ∈ s := Iff.rfl

/-- Inclusion partial order on bundled star bodies `StarBody E`. -/
instance instPartialOrder : PartialOrder (StarBody E) := .ofSetLike (StarBody E)

/-- Order comparison on `StarBody E` is subset inclusion of carriers. -/
theorem le_iff_subset {L₁ L₂ : StarBody E} : L₁ ≤ L₂ ↔ (L₁ : Set E) ⊆ (L₂ : Set E) := Iff.rfl

/-- Binary intersection on `StarBody E`, serving as meet `⊓`. -/
instance instMin : Min (StarBody E) where
  min L₁ L₂ := ⟨(L₁ : Set E) ∩ (L₂ : Set E), L₁.isStarBody.inter L₂.isStarBody⟩

/-- Meet-semilattice structure on `StarBody E` given by binary intersection. -/
instance instSemilatticeInf : SemilatticeInf (StarBody E) where
  toPartialOrder := instPartialOrder
  inf := (· ⊓ ·)
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h₁ h₂ := subset_inter h₁ h₂

@[simp, grind =]
theorem coe_inf (L₁ L₂ : StarBody E) : ((L₁ ⊓ L₂ : StarBody E) : Set E) = (L₁ : Set E) ∩ L₂ := rfl

@[simp, grind =]
theorem mem_inf {L₁ L₂ : StarBody E} {x : E} : x ∈ L₁ ⊓ L₂ ↔ x ∈ L₁ ∧ x ∈ L₂ := Iff.rfl

/-- The carrier of a bundled star body is compact. -/
theorem isCompact (L : StarBody E) : IsCompact (L : Set E) := L.isStarBody.isCompact

/-- The carrier of a bundled star body is star-shaped at `0`. -/
theorem starConvex (L : StarBody E) : StarConvex ℝ (0 : E) (L : Set E) := L.isStarBody.starConvex

/-- The carrier of a bundled star body contains `0` in its interior. -/
theorem zero_mem_interior (L : StarBody E) : (0 : E) ∈ interior (L : Set E) :=
  L.isStarBody.zero_mem_interior

/-- The carrier of a bundled star body contains `0`. -/
theorem zero_mem (L : StarBody E) : (0 : E) ∈ L := L.isStarBody.zero_mem

/-- The closed ball $\overline{B}(0, r)$ of positive radius $r > 0$ in a proper real normed space,
bundled as a `StarBody E`. -/
def closedBall [ProperSpace E] (r : ℝ) (hr : 0 < r) : StarBody E where
  carrier := Metric.closedBall (0 : E) r
  isStarBody := Convex.isStarBody_closedBall hr

/-- Definitional unfolding of `StarBody.closedBall`. -/
theorem closedBall_def [ProperSpace E] (r : ℝ) (hr : 0 < r) :
    closedBall (E := E) r hr = ⟨Metric.closedBall (0 : E) r, Convex.isStarBody_closedBall hr⟩ := rfl

@[simp, grind =]
theorem coe_closedBall [ProperSpace E] (r : ℝ) (hr : 0 < r) :
    ((closedBall (E := E) r hr : StarBody E) : Set E) = Metric.closedBall (0 : E) r := rfl

@[simp, grind =]
theorem mem_closedBall [ProperSpace E] {r : ℝ} (hr : 0 < r) {x : E} :
    x ∈ closedBall (E := E) r hr ↔ ‖x‖ ≤ r := mem_closedBall_zero_iff

end StarBody

namespace Convex

/-! ### Canonical radial homeomorphisms onto the closed unit ball -/

section RadialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial scaling map from the closed unit ball to a subset $L \subseteq E$, sending $0$ to
$0$ and $x \ne 0$ to $\rho_L(\|x\|^{-1} x) \cdot x$. -/
noncomputable def radialScaleFromBall (L : Set E) (x : E) : E :=
  if ‖x‖ = 0 then 0 else radialFun L (‖x‖⁻¹ • x) • x

/-- Definitional unfolding of `Convex.radialScaleFromBall`. -/
theorem radialScaleFromBall_def (L : Set E) (x : E) :
    radialScaleFromBall L x = if ‖x‖ = 0 then 0 else radialFun L (‖x‖⁻¹ • x) • x := rfl

@[simp, grind =]
theorem radialScaleFromBall_zero (L : Set E) : radialScaleFromBall L (0 : E) = 0 := by
  simp [radialScaleFromBall_def]

theorem radialScaleFromBall_of_ne_zero (L : Set E) {x : E} (hx : x ≠ 0) :
    radialScaleFromBall L x = radialFun L (‖x‖⁻¹ • x) • x := by
  simp [radialScaleFromBall_def, norm_eq_zero, hx]

/-- The inverse radial scaling map from a subset $L \subseteq E$ to the closed unit ball, sending
$0$ to $0$ and $y \ne 0$ to $\rho_L(\|y\|^{-1} y)^{-1} \cdot y$. -/
noncomputable def radialScaleToBall (L : Set E) (y : E) : E :=
  if ‖y‖ = 0 then 0 else (radialFun L (‖y‖⁻¹ • y))⁻¹ • y

/-- Definitional unfolding of `Convex.radialScaleToBall`. -/
theorem radialScaleToBall_def (L : Set E) (y : E) :
    radialScaleToBall L y = if ‖y‖ = 0 then 0 else (radialFun L (‖y‖⁻¹ • y))⁻¹ • y := rfl

@[simp, grind =]
theorem radialScaleToBall_zero (L : Set E) : radialScaleToBall L (0 : E) = 0 := by
  simp [radialScaleToBall_def]

theorem radialScaleToBall_of_ne_zero (L : Set E) {y : E} (hy : y ≠ 0) :
    radialScaleToBall L y = (radialFun L (‖y‖⁻¹ • y))⁻¹ • y := by
  simp [radialScaleToBall_def, norm_eq_zero, hy]

/-- Positive homogeneity of `radialScaleFromBall`: for $t \ge 0$,
$\beta_L(t x) = t \cdot \beta_L(x)$. -/
theorem radialScaleFromBall_smul (L : Set E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    radialScaleFromBall L (t • x) = t • radialScaleFromBall L x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · by_cases hx : x = 0
    · simp [hx]
    · rw [radialScaleFromBall_of_ne_zero L (smul_ne_zero ht_pos.ne' hx),
        radialScaleFromBall_of_ne_zero L hx, inv_norm_smul_pos_smul ht_pos x, smul_comm]

/-- Positive homogeneity of `radialScaleToBall`: for $t \ge 0$,
$\alpha_L(t y) = t \cdot \alpha_L(y)$. -/
theorem radialScaleToBall_smul (L : Set E) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    radialScaleToBall L (t • y) = t • radialScaleToBall L y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · by_cases hy : y = 0
    · simp [hy]
    · rw [radialScaleToBall_of_ne_zero L (smul_ne_zero ht_pos.ne' hy),
        radialScaleToBall_of_ne_zero L hy, inv_norm_smul_pos_smul ht_pos y, smul_comm]

/-- `radialScaleFromBall L` maps the radial segment $[0, x]$ onto $[0, \beta_L(x)]$. -/
theorem image_radialScaleFromBall_segment (L : Set E) (x : E) :
    radialScaleFromBall L '' segment ℝ (0 : E) x =
      segment ℝ (0 : E) (radialScaleFromBall L x) := by
  ext z
  simp only [segment_zero_eq_setOf_smul, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, by rw [← h, radialScaleFromBall_smul L ht.1 x]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t • x, ⟨t, ht, rfl⟩, by rw [radialScaleFromBall_smul L ht.1 x, h]⟩⟩

/-- `radialScaleToBall L` maps the radial segment $[0, y]$ onto $[0, \alpha_L(y)]$. -/
theorem image_radialScaleToBall_segment (L : Set E) (y : E) :
    radialScaleToBall L '' segment ℝ (0 : E) y =
      segment ℝ (0 : E) (radialScaleToBall L y) := by
  ext z
  simp only [segment_zero_eq_setOf_smul, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, by rw [← h, radialScaleToBall_smul L ht.1 y]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t • y, ⟨t, ht, rfl⟩, by rw [radialScaleToBall_smul L ht.1 y, h]⟩⟩

namespace IsStarBody

variable {L : Set E}

/-- `radialScaleToBall L` is a left inverse to `radialScaleFromBall L` for any star body $L$. -/
theorem radialScaleToBall_radialScaleFromBall (hL : IsStarBody L) (x : E) :
    radialScaleToBall L (radialScaleFromBall L x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hr := hL.radialFun_pos
      (ne_zero_of_mem_sphere_one (mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx)))
    have hfx : radialScaleFromBall L x ≠ 0 := by
      rw [radialScaleFromBall_of_ne_zero L hx]; exact smul_ne_zero hr.ne' hx
    rw [radialScaleToBall_of_ne_zero L hfx, radialScaleFromBall_of_ne_zero L hx,
      inv_norm_smul_pos_smul hr x, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- `radialScaleToBall L` is a right inverse to `radialScaleFromBall L` for any star body $L$. -/
theorem radialScaleFromBall_radialScaleToBall (hL : IsStarBody L) (y : E) :
    radialScaleFromBall L (radialScaleToBall L y) = y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hr := hL.radialFun_pos
      (ne_zero_of_mem_sphere_one (mem_sphere_zero_iff_norm.mpr (norm_unit_smul hy)))
    have hinv : 0 < (radialFun L (‖y‖⁻¹ • y))⁻¹ := inv_pos.mpr hr
    have hfy : radialScaleToBall L y ≠ 0 := by
      rw [radialScaleToBall_of_ne_zero L hy]; exact smul_ne_zero hinv.ne' hy
    rw [radialScaleFromBall_of_ne_zero L hfy, radialScaleToBall_of_ne_zero L hy,
      inv_norm_smul_pos_smul hinv y, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- `radialScaleFromBall L` maps the closed unit ball $\overline{B}(0, 1)$ into $L$. -/
theorem mapsTo_radialScaleFromBall (hL : IsStarBody L) :
    MapsTo (radialScaleFromBall L) (closedBall (0 : E) 1) L := by
  intro x hx
  by_cases hx0 : x = 0
  · simpa [hx0] using hL.zero_mem
  · have hr := hL.radialFun_pos
      (ne_zero_of_mem_sphere_one (mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx0)))
    have hfx : radialScaleFromBall L x ≠ 0 := by
      rw [radialScaleFromBall_of_ne_zero L hx0]; exact smul_ne_zero hr.ne' hx0
    rw [mem_iff_norm_le_radialFun hL.isCompact hL.starConvex hfx,
      radialScaleFromBall_of_ne_zero L hx0, inv_norm_smul_pos_smul hr x,
      norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)

/-- `radialScaleToBall L` maps a star body $L$ into the closed unit ball $\overline{B}(0, 1)$. -/
theorem mapsTo_radialScaleToBall (hL : IsStarBody L) :
    MapsTo (radialScaleToBall L) L (closedBall (0 : E) 1) := by
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hr := hL.radialFun_pos
      (ne_zero_of_mem_sphere_one (mem_sphere_zero_iff_norm.mpr (norm_unit_smul hy0)))
    rw [mem_closedBall_zero_iff, radialScaleToBall_of_ne_zero L hy0, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
    exact (mem_iff_norm_le_radialFun hL.isCompact hL.starConvex hy0).mp hy

/-- `radialScaleFromBall L` is continuous on the whole ambient space $E$ for any star body $L$. -/
theorem continuous_radialScaleFromBall (hL : IsStarBody L) :
    Continuous (radialScaleFromBall L) := by
  have hrad_sph : ContinuousOn (radialFun L) (sphere (0 : E) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hL.continuous_radialFun
  refine continuous_radialMul hrad_sph (radialScaleFromBall_zero L)
    (fun _ hx ↦ radialScaleFromBall_of_ne_zero L hx) ?_
  obtain ⟨R, hR_pos, hR_sub⟩ := hL.exists_subset_closedBall
  refine ⟨R, hR_pos, fun y hy ↦ ?_⟩
  have hu := ne_zero_of_mem_sphere_one (mem_sphere_zero_iff_norm.mpr (norm_unit_smul hy))
  have hr_le : radialFun L (‖y‖⁻¹ • y) ≤ R := by
    have hmem := hR_sub (radialFun_smul_mem hL.isCompact hL.zero_mem hu)
    rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (radialFun_nonneg L _),
      norm_unit_smul hy, mul_one] at hmem
  rw [radialScaleFromBall_of_ne_zero L hy, norm_smul, Real.norm_of_nonneg (radialFun_nonneg L _)]
  exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg y)

/-- `radialScaleToBall L` is continuous on the whole ambient space $E$ for any star body $L$. -/
theorem continuous_radialScaleToBall (hL : IsStarBody L) :
    Continuous (radialScaleToBall L) := by
  have hrad_sph : ContinuousOn (radialFun L) (sphere (0 : E) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hL.continuous_radialFun
  refine continuous_radialMul
    (hrad_sph.inv₀ fun _ hu ↦ (hL.radialFun_pos (ne_zero_of_mem_sphere_one hu)).ne')
    (radialScaleToBall_zero L) (fun _ hy ↦ radialScaleToBall_of_ne_zero L hy) ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := hL.exists_closedBall_subset
  refine ⟨r⁻¹, inv_pos.mpr hr_pos, fun z hz ↦ ?_⟩
  have hu := ne_zero_of_mem_sphere_one (mem_sphere_zero_iff_norm.mpr (norm_unit_smul hz))
  have hr_le : r ≤ radialFun L (‖z‖⁻¹ • z) := by
    have hmem : r • (‖z‖⁻¹ • z) ∈ L := hr_sub (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le,
        norm_unit_smul hz, mul_one])
    exact (smul_mem_iff_le_radialFun hL.isCompact hL.starConvex hL.zero_mem hu hr_pos.le).mp hmem
  have hrad_pos : 0 < radialFun L (‖z‖⁻¹ • z) := lt_of_lt_of_le hr_pos hr_le
  rw [radialScaleToBall_of_ne_zero L hz, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hrad_pos.le)]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hrad_pos hr_pos).mpr hr_le) (norm_nonneg z)

/-- The canonical radial homeomorphism $\overline{B}(0, 1) \simeq_t L$ from the closed unit ball
onto a star body $L \subseteq E$. -/
noncomputable def homeomorphUnitBall (hL : IsStarBody L) : closedBall (0 : E) 1 ≃ₜ L where
  toFun x := ⟨radialScaleFromBall L x.val, hL.mapsTo_radialScaleFromBall x.property⟩
  invFun y := ⟨radialScaleToBall L y.val, hL.mapsTo_radialScaleToBall y.property⟩
  left_inv x := Subtype.ext (hL.radialScaleToBall_radialScaleFromBall x.val)
  right_inv y := Subtype.ext (hL.radialScaleFromBall_radialScaleToBall y.val)
  continuous_toFun := (hL.continuous_radialScaleFromBall.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (hL.continuous_radialScaleToBall.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem coe_homeomorphUnitBall_apply (hL : IsStarBody L) (x : closedBall (0 : E) 1) :
    (hL.homeomorphUnitBall x : E) = radialScaleFromBall L x.val := rfl

@[simp, grind =]
theorem coe_homeomorphUnitBall_symm_apply (hL : IsStarBody L) (y : L) :
    (hL.homeomorphUnitBall.symm y : E) = radialScaleToBall L y.val := rfl

/-- `homeomorphUnitBall` fixes the origin `0`. -/
theorem coe_homeomorphUnitBall_zero (hL : IsStarBody L) :
    (hL.homeomorphUnitBall ⟨0, mem_closedBall_self zero_le_one⟩ : E) = 0 :=
  radialScaleFromBall_zero L

/-- `homeomorphUnitBall.symm` fixes the origin `0`. -/
theorem coe_homeomorphUnitBall_symm_zero (hL : IsStarBody L) :
    (hL.homeomorphUnitBall.symm ⟨0, hL.zero_mem⟩ : E) = 0 :=
  radialScaleToBall_zero L

theorem coe_homeomorphUnitBall_of_ne_zero (hL : IsStarBody L) {x : closedBall (0 : E) 1}
    (hx : (x : E) ≠ 0) :
    (hL.homeomorphUnitBall x : E) = radialFun L (‖(x : E)‖⁻¹ • (x : E)) • (x : E) :=
  radialScaleFromBall_of_ne_zero L hx

theorem coe_homeomorphUnitBall_symm_of_ne_zero (hL : IsStarBody L) {y : L}
    (hy : (y : E) ≠ 0) :
    (hL.homeomorphUnitBall.symm y : E) = (radialFun L (‖(y : E)‖⁻¹ • (y : E)))⁻¹ • (y : E) :=
  radialScaleToBall_of_ne_zero L hy

/-- `homeomorphUnitBall` commutes with scalar multiplication by $t \in [0, 1]$. -/
theorem coe_homeomorphUnitBall_smul (hL : IsStarBody L) (x : closedBall (0 : E) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (hL.homeomorphUnitBall
      ⟨t • x.val,
        ((convex_closedBall (0 : E) 1).starConvex
          (mem_closedBall_self zero_le_one)).smul_mem x.property ht.1 ht.2⟩ : E) =
      t • (hL.homeomorphUnitBall x : E) :=
  radialScaleFromBall_smul L ht.1 x.val

/-- `homeomorphUnitBall.symm` commutes with scalar multiplication by $t \in [0, 1]$. -/
theorem coe_homeomorphUnitBall_symm_smul (hL : IsStarBody L) (y : L)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (hL.homeomorphUnitBall.symm ⟨t • y.val, hL.starConvex.smul_mem y.property ht.1 ht.2⟩ : E) =
      t • (hL.homeomorphUnitBall.symm y : E) :=
  radialScaleToBall_smul L ht.1 y.val

/-- `homeomorphUnitBall` maps every radial segment $[0, x]$ in $\overline{B}(0, 1)$ onto the
radial segment $[0, \beta_L(x)]$ in $L$. -/
theorem image_coe_homeomorphUnitBall_segment (hL : IsStarBody L) (x : closedBall (0 : E) 1) :
    (fun p : closedBall (0 : E) 1 ↦ (hL.homeomorphUnitBall p : E)) ''
        {p : closedBall (0 : E) 1 | (p : E) ∈ segment ℝ (0 : E) x.val} =
      segment ℝ (0 : E) (hL.homeomorphUnitBall x : E) := by
  have hstarB := (convex_closedBall (0 : E) 1).starConvex (mem_closedBall_self zero_le_one)
  have hsub : Subtype.val '' {p : closedBall (0 : E) 1 | (p : E) ∈ segment ℝ (0 : E) x.val} =
      segment ℝ (0 : E) x.val := by
    ext z
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp, fun hz ↦ ⟨⟨z, hstarB.segment_subset x.property hz⟩, hz,
      rfl⟩⟩
  calc (fun p : closedBall (0 : E) 1 ↦ (hL.homeomorphUnitBall p : E)) ''
        {p : closedBall (0 : E) 1 | (p : E) ∈ segment ℝ (0 : E) x.val}
      = radialScaleFromBall L ''
          (Subtype.val '' {p : closedBall (0 : E) 1 | (p : E) ∈ segment ℝ (0 : E) x.val}) := by
        rw [image_image]; rfl
    _ = radialScaleFromBall L '' segment ℝ (0 : E) x.val := by rw [hsub]
    _ = segment ℝ (0 : E) (hL.homeomorphUnitBall x : E) :=
        image_radialScaleFromBall_segment L x.val

/-- `homeomorphUnitBall.symm` maps every radial segment $[0, y]$ in $L$ onto the radial segment
$[0, \alpha_L(y)]$ in $\overline{B}(0, 1)$. -/
theorem image_coe_homeomorphUnitBall_symm_segment (hL : IsStarBody L) (y : L) :
    (fun q : L ↦ (hL.homeomorphUnitBall.symm q : E)) ''
        {q : L | (q : E) ∈ segment ℝ (0 : E) y.val} =
      segment ℝ (0 : E) (hL.homeomorphUnitBall.symm y : E) := by
  have hsub : Subtype.val '' {q : L | (q : E) ∈ segment ℝ (0 : E) y.val} =
      segment ℝ (0 : E) y.val := by
    ext z
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨q, hq, hqeq⟩ ↦ hqeq ▸ hq,
      fun hz ↦ ⟨⟨z, hL.starConvex.segment_subset y.property hz⟩, hz, rfl⟩⟩
  calc (fun q : L ↦ (hL.homeomorphUnitBall.symm q : E)) ''
        {q : L | (q : E) ∈ segment ℝ (0 : E) y.val}
      = radialScaleToBall L '' (Subtype.val '' {q : L | (q : E) ∈ segment ℝ (0 : E) y.val}) := by
        rw [image_image]; rfl
    _ = radialScaleToBall L '' segment ℝ (0 : E) y.val := by rw [hsub]
    _ = segment ℝ (0 : E) (hL.homeomorphUnitBall.symm y : E) :=
        image_radialScaleToBall_segment L y.val

end IsStarBody

end RadialHomeomorph

/-! ### Linear isometry invariance and orthogonal sphere transitivity -/

section LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivariance of the radial function under linear isometric equivalences:
$\rho_{T(L)}(u) = \rho_L(T^{-1} u)$. -/
@[simp, grind =]
theorem radialFun_image_linearIsometryEquiv (L : Set E) (T : E ≃ₗᵢ[ℝ] E) (u : E) :
    radialFun (T '' L) u = radialFun L (T.symm u) := by
  have hset : {c : ℝ | 0 ≤ c ∧ c • u ∈ T '' L} = {c : ℝ | 0 ≤ c ∧ c • T.symm u ∈ L} := by
    ext c
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx, hTx⟩ ↦ ?_, fun hmem ↦
      ⟨c • T.symm u, hmem, by rw [map_smul, T.apply_symm_apply]⟩⟩
    have hx' : x = c • T.symm u := by rw [← T.symm_apply_apply x, hTx, map_smul]
    rwa [← hx']
  rw [radialFun_def, hset, radialFun_def]

/-- The image of a star body under a linear isometric equivalence is a star body. -/
theorem IsStarBody.image_linearIsometryEquiv {L : Set E} (hL : IsStarBody L) (T : E ≃ₗᵢ[ℝ] E) :
    IsStarBody (T '' L) where
  isCompact := hL.isCompact.image T.continuous
  starConvex := by simpa [map_zero] using hL.starConvex.linear_image T.toLinearMap
  zero_mem_interior := by
    change (0 : E) ∈ interior (T.toHomeomorph '' L)
    rw [← T.toHomeomorph.image_interior]
    exact ⟨0, hL.zero_mem_interior, map_zero T⟩
  continuous_radialFun := by
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
      fun u ↦ ⟨T.symm u.val, by simp [mem_sphere_zero_iff_norm.mp u.property]⟩
    have hfun : (fun u : sphere (0 : E) 1 ↦ radialFun (T '' L) u.val) =
        (fun u : sphere (0 : E) 1 ↦ radialFun L u.val) ∘ g :=
      funext fun u ↦ radialFun_image_linearIsometryEquiv L T u.val
    rw [hfun]
    exact hL.continuous_radialFun.comp
      ((T.symm.continuous.comp continuous_subtypeVal).subtype_mk _)

end LinearIsometryEquiv

section SphereTransitivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Orthogonal sphere transitivity via Householder reflection**: in any real inner product space,
any two vectors $u, v \in E$ of equal norm are related by a linear isometric equivalence
$T : E \simeq_{\mathrm{li}} E$ with $T u = v$. -/
theorem exists_linearIsometryEquiv_apply_eq {u v : E} (h : ‖u‖ = ‖v‖) :
    ∃ T : E ≃ₗᵢ[ℝ] E, T u = v :=
  ⟨Submodule.reflection (ℝ ∙ (u - v))ᗮ, Submodule.reflection_sub h⟩

end SphereTransitivity

/-! ### Non-vacuity and non-tautology witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Non-vacuity witness: the closed unit ball $\overline{B}(0, 1) \subseteq \mathbb{R}$ is a star
body. -/
theorem isStarBody_closedBall_real : IsStarBody (closedBall (0 : ℝ) 1) :=
  isStarBody_closedBall zero_lt_one

/-- Non-tautology witness: the empty set $\emptyset \subseteq \mathbb{R}$ is not a star body. -/
theorem not_isStarBody_empty : ¬ IsStarBody (∅ : Set ℝ) := fun h ↦ h.zero_mem

/-- Non-tautology witness: the whole line $\mathbb{R}$ is not a star body (it is not compact). -/
theorem not_isStarBody_univ : ¬ IsStarBody (univ : Set ℝ) := by
  intro h
  obtain ⟨R, hR_pos, hR⟩ := h.exists_subset_closedBall
  have hmem : R + 1 ∈ closedBall (0 : ℝ) R := hR (mem_univ (R + 1))
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by linarith)] at hmem
  linarith

/-- Non-tautology witness: the shifted closed ball $\overline{B}(2, 1) \subseteq \mathbb{R}$ is not
a star body because it does not contain $0$. -/
theorem not_isStarBody_closedBall_two_one : ¬ IsStarBody (closedBall (2 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ closedBall (2 : ℝ) 1 := h.zero_mem
  rw [mem_closedBall, Real.dist_eq] at h0
  norm_num at h0

end Witnesses

end Convex
