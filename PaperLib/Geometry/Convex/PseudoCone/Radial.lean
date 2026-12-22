module

public import PaperLib.Geometry.Convex.PseudoCone.Basic

import Mathlib.Analysis.Convex.Continuous

/-!
# Radial Functions and Support–Radial Duality of $C$-Pseudo-Cones

This module develops the radial function geometry and support–radial duality of $C$-pseudo-cones
in real inner product spaces over `Mathlib`, `TauCeti`, and `PaperLib`:

- **Radial domain and radial function**: `Convex.radialConeDomain` ($C_K$), `Convex.omegaConeSet`
  ($\Omega_{C, K}$), and `Convex.pseudoRadialFun` ($\varrho_K$), with domain inclusions, attainment
  and boundary characterization, positive $(-1)$-homogeneity, concavity of $1/\varrho_K$, and
  interior / spherical continuity.
- **Outer unit normals**: `Convex.IsPseudoOuterNormal`, polar-cone inclusion, support-function
  characterization, and Hahn–Banach existence at boundary points of closed convex sets with
  nonempty interior.
- **Support–radial duality**: exact supremum representation of `pseudoSupportFun` over `omegaCone C`
  (`Convex.pseudoSupportFun_eq_sSup_omegaCone`) and infimum/minimum characterization of
  $1/\varrho_K(v)$ via `absPseudoSupportFun` (`Convex.isLeast_inv_pseudoRadialFun`,
  `Convex.inv_pseudoRadialFun_eq_div_iff_isPseudoOuterNormal`).
- **$\mathbb{R}^2$ witnesses**: explicit radial-domain and radial-function witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.radialConeDomain`, `Convex.radialConeDomain_def`, `Convex.mem_radialConeDomain`,
  `Convex.radialConeDomain_subset_cone`, `Convex.omegaConeSet`, `Convex.omegaConeSet_def`,
  `Convex.mem_omegaConeSet`, `Convex.pseudoRadialFun`, `Convex.pseudoRadialFun_def`,
  `Convex.pseudoRadialFun_nonneg`.
- `Convex.interior_cone_subset_radialConeDomain`, `Convex.omegaCone_subset_omegaConeSet`,
  `Convex.omegaConeSet_subset_closure_omegaCone`, `Convex.exists_smul_eq_pseudoRadialFun`,
  `Convex.smul_mem_iff_pseudoRadialFun_le`, `Convex.pseudoRadialFun_smul_pos`,
  `Convex.pseudoRadialFun_set_smul`, `Convex.smul_mem_radialConeDomain_of_pos`,
  `Convex.add_mem_radialConeDomain`, `Convex.convex_radialConeDomain`,
  `Convex.concaveOn_inv_pseudoRadialFun`, `Convex.continuousOn_inv_pseudoRadialFun_interior`,
  `Convex.continuousOn_pseudoRadialFun_interior`, `Convex.continuousOn_pseudoRadialFun_omegaCone`.
- `Convex.IsPseudoOuterNormal`, `Convex.isPseudoOuterNormal_def`,
  `Convex.isPseudoOuterNormal_iff`, `Convex.IsPseudoOuterNormal.mem_polarCone`,
  `Convex.IsPseudoOuterNormal.mem_closure_omegaDualCone`,
  `Convex.IsPseudoOuterNormal.eq_pseudoSupportFun`,
  `Convex.isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun`,
  `Convex.exists_isPseudoOuterNormal`.
- `Convex.pseudoSupportFun_eq_sSup_omegaCone`,
  `Convex.inv_pseudoRadialFun_mul_absPseudoSupportFun_le`,
  `Convex.inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff`,
  `Convex.exists_mem_closure_omegaDualCone_inv_pseudoRadialFun_eq`,
  `Convex.isLeast_inv_pseudoRadialFun`,
  `Convex.inv_pseudoRadialFun_eq_sInf_div_absPseudoSupportFun`,
  `Convex.inv_pseudoRadialFun_eq_div_iff_isPseudoOuterNormal`.
- `Convex.mem_radialConeDomain_shiftedQuadrantFinTwo_diag`,
  `Convex.notMem_radialConeDomain_shiftedQuadrantFinTwo`,
  `Convex.pseudoRadialFun_shiftedQuadrantFinTwo_diag`.

## References

* Rolf Schneider, *A weighted Minkowski theorem for pseudo-cones*, arXiv:2310.19562 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

private lemma sphere_mem_polarCone_of_mem_closure_omegaDualCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) : u.val ∈ polarCone C :=
  closure_minimal (s := omegaDualCone C)
    (t := (Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' (polarCone C : Set E))
    (fun _ hw ↦ Set.mem_preimage.mpr (interior_subset (mem_omegaDualCone.mp hw)))
    ((polarCone C).isClosed.preimage continuous_subtypeVal) hu

private lemma unitOfNeZero_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma nontrivial_of_isPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsPseudoCone K) : Nontrivial E := by
  obtain ⟨y, hy⟩ := hK.nonempty
  exact ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma exists_mem_omegaCone_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) : (omegaCone C).Nonempty := by
  obtain ⟨p, hp⟩ := hint
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
    obtain ⟨w, hw0⟩ := exists_ne (0 : E)
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let x := (r / (2 * ‖w‖)) • w
    have hx_ne : x ≠ 0 := smul_ne_zero (div_pos hr (mul_pos two_pos hnorm)).ne' hw0
    have hx_int : x ∈ interior (C : Set E) := hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm.ne']
      linarith
    exact ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (unitOfNeZero_norm hx_ne)⟩,
      smul_mem_interior_cone (inv_pos.mpr (norm_pos_iff.mpr hx_ne)) hx_int⟩
  · exact ⟨⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr (unitOfNeZero_norm hp0)⟩,
      smul_mem_interior_cone (inv_pos.mpr (norm_pos_iff.mpr hp0)) hp⟩

/-! ### Section 1: Radial domain and radial function -/

section RadialFunctionBasic

/-- The **radial domain** $C_K = \{y \in C \mid \exists r > 0,\, r y \in K\}$ of `K` in `C`. -/
def radialConeDomain {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (C : ProperCone ℝ E) (K : Set E) : Set E :=
  {y ∈ (C : Set E) | ∃ r : ℝ, 0 < r ∧ r • y ∈ K}

/-- Definitional unfolding of `Convex.radialConeDomain`. -/
theorem radialConeDomain_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (C : ProperCone ℝ E) (K : Set E) :
    radialConeDomain C K = {y ∈ (C : Set E) | ∃ r : ℝ, 0 < r ∧ r • y ∈ K} := rfl

@[simp, grind =]
theorem mem_radialConeDomain {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {C : ProperCone ℝ E} {K : Set E} {y : E} :
    y ∈ radialConeDomain C K ↔ y ∈ C ∧ ∃ r : ℝ, 0 < r ∧ r • y ∈ K := Iff.rfl

/-- The radial domain `radialConeDomain C K` is contained in `C`. -/
theorem radialConeDomain_subset_cone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (C : ProperCone ℝ E) (K : Set E) :
    radialConeDomain C K ⊆ (C : Set E) :=
  fun _ hy ↦ hy.1

/-- The **spherical radial domain** $\Omega_{C, K} = C_K \cap S_E$. -/
def omegaConeSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ProperCone ℝ E) (K : Set E) : Set (Metric.sphere (0 : E) 1) :=
  {v | v.val ∈ radialConeDomain C K}

/-- Definitional unfolding of `Convex.omegaConeSet`. -/
theorem omegaConeSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ProperCone ℝ E) (K : Set E) :
    omegaConeSet C K = {v : Metric.sphere (0 : E) 1 | v.val ∈ radialConeDomain C K} := rfl

@[simp, grind =]
theorem mem_omegaConeSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {K : Set E} {v : Metric.sphere (0 : E) 1} :
    v ∈ omegaConeSet C K ↔ v.val ∈ radialConeDomain C K := Iff.rfl

/-- The **radial function** $\varrho_K(y) = \inf \{r > 0 \mid r y \in K\}$ of `K`. -/
noncomputable def pseudoRadialFun {E : Type*} [SMul ℝ E] (K : Set E) (y : E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r • y ∈ K}

/-- Definitional unfolding of `Convex.pseudoRadialFun`. -/
theorem pseudoRadialFun_def {E : Type*} [SMul ℝ E] (K : Set E) (y : E) :
    pseudoRadialFun K y = sInf {r : ℝ | 0 < r ∧ r • y ∈ K} := rfl

/-- The radial function `pseudoRadialFun K y` is always nonnegative. -/
theorem pseudoRadialFun_nonneg {E : Type*} [SMul ℝ E] (K : Set E) (y : E) :
    0 ≤ pseudoRadialFun K y :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

end RadialFunctionBasic

section RadialFunctionProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a $C$-pseudo-cone `K`, the interior of `C` is contained in `radialConeDomain C K`. -/
theorem interior_cone_subset_radialConeDomain {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) : interior (C : Set E) ⊆ radialConeDomain C K := by
  intro y hy
  refine ⟨interior_subset hy, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hK.nonempty
  have hcont : Continuous fun s : ℝ ↦ y - s • x₀ :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hnhds : (fun s : ℝ ↦ y - s • x₀) ⁻¹' interior (C : Set E) ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hy))
  obtain ⟨δ, hδ, h⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp hnhds
  set s := δ / 2
  have hs_pos : 0 < s := half_pos hδ
  have hs_mem := h ⟨by linarith, by linarith⟩
  refine ⟨s⁻¹, inv_pos.mpr hs_pos, ?_⟩
  have hmem : s⁻¹ • y = x₀ + s⁻¹ • (y - s • x₀) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
  rw [hmem]
  exact hK.add_mem_of_mem_cone hx₀ (C.smul_mem (interior_subset hs_mem) (inv_pos.mpr hs_pos).le)

/-- For a $C$-pseudo-cone `K`, `omegaCone C ⊆ omegaConeSet C K`. -/
theorem omegaCone_subset_omegaConeSet {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    omegaCone C ⊆ omegaConeSet C K :=
  fun _ hv ↦ interior_cone_subset_radialConeDomain hK hv

/-- When `interior C` is nonempty, `omegaConeSet C K ⊆ closure (omegaCone C)`. -/
theorem omegaConeSet_subset_closure_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hint : (interior (C : Set E)).Nonempty) : omegaConeSet C K ⊆ closure (omegaCone C) := by
  rw [closure_omegaCone_eq hint]
  exact fun _ hv ↦ hv.1

/-- On `radialConeDomain C K`, the infimum defining `pseudoRadialFun K y` is positive, attained,
and places `pseudoRadialFun K y • y` on `frontier K`. -/
theorem exists_smul_eq_pseudoRadialFun {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {y : E} (hy : y ∈ radialConeDomain C K) :
    0 < pseudoRadialFun K y ∧ pseudoRadialFun K y • y ∈ K ∧
      pseudoRadialFun K y • y ∈ frontier K := by
  set S : Set ℝ := {r : ℝ | 0 < r ∧ r • y ∈ K}
  set S₀ : Set ℝ := {r : ℝ | 0 ≤ r ∧ r • y ∈ K}
  have hS_eq : S = S₀ := by
    ext r; simp only [S, S₀, mem_ofPred_eq]; constructor
    · exact fun h ↦ ⟨h.1.le, h.2⟩
    · rintro ⟨hr, hrK⟩
      refine ⟨lt_of_le_of_ne hr ?_, hrK⟩
      rintro rfl; simp only [zero_smul] at hrK; exact hK.zero_notMem hrK
  have hS_ne : S.Nonempty := hy.2
  have hS₀_closed : IsClosed S₀ :=
    isClosed_Ici.inter (hK.isClosed.preimage (continuous_id.smul continuous_const))
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1.le⟩
  have hmem : pseudoRadialFun K y ∈ S := by
    rw [pseudoRadialFun_def]
    have h0 := hS₀_closed.csInf_mem (hS_eq ▸ hS_ne) (hS_eq ▸ hS_bdd)
    rwa [← hS_eq] at h0
  refine ⟨hmem.1, hmem.2, subset_closure hmem.2, fun hint ↦ ?_⟩
  have hcont : Continuous fun r : ℝ ↦ r • y := continuous_id.smul continuous_const
  have hnhds := hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set r := max (pseudoRadialFun K y / 2) (pseudoRadialFun K y - δ / 2)
  have hr_pos : 0 < r := lt_max_of_lt_left (half_pos hmem.1)
  have hr_lt : r < pseudoRadialFun K y := max_lt (half_lt_self hmem.1) (by linarith)
  have hr_ball : r ∈ Metric.ball (pseudoRadialFun K y) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right (pseudoRadialFun K y / 2) (pseudoRadialFun K y - δ / 2)]
  have hr_mem : r • y ∈ K := interior_subset (hball hr_ball)
  exact hr_lt.not_ge (csInf_le hS_bdd ⟨hr_pos, hr_mem⟩)

/-- Ray-membership characterization: for `y ∈ radialConeDomain C K` and `r > 0`,
`r • y ∈ K ↔ pseudoRadialFun K y ≤ r`. -/
theorem smul_mem_iff_pseudoRadialFun_le {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K)
    {y : E} (hy : y ∈ radialConeDomain C K) {r : ℝ} (hr : 0 < r) :
    r • y ∈ K ↔ pseudoRadialFun K y ≤ r := by
  refine ⟨fun hrK ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr, hrK⟩, fun hle ↦ ?_⟩
  obtain ⟨hpos, hmem, _⟩ := exists_smul_eq_pseudoRadialFun hK hy
  have hmul : 1 ≤ r / pseudoRadialFun K y := (one_le_div hpos).mpr hle
  have heq : (r / pseudoRadialFun K y) • (pseudoRadialFun K y • y) = r • y := by
    rw [smul_smul, div_mul_cancel₀ _ hpos.ne']
  exact heq ▸ hK.smul_mem_of_one_le hmem hmul

/-- Positive $(-1)$-homogeneity of `pseudoRadialFun` in the direction argument. -/
theorem pseudoRadialFun_smul_pos {c : ℝ} (hc : 0 < c) (K : Set E) (y : E) :
    pseudoRadialFun K (c • y) = c⁻¹ * pseudoRadialFun K y := by
  have himg : {r : ℝ | 0 < r ∧ r • (c • y) ∈ K} = c⁻¹ • {s : ℝ | 0 < s ∧ s • y ∈ K} := by
    ext r; simp only [mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]; constructor
    · rintro ⟨hr, hrK⟩
      refine ⟨r * c, ⟨mul_pos hr hc, by rwa [smul_smul] at hrK⟩, ?_⟩
      field_simp [hc.ne']
    · rintro ⟨s, ⟨hs, hsK⟩, rfl⟩
      refine ⟨mul_pos (inv_pos.mpr hc) hs, ?_⟩
      rwa [smul_smul, show c⁻¹ * s * c = s by field_simp [hc.ne']]
  rw [pseudoRadialFun_def, pseudoRadialFun_def, himg,
    Real.sInf_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul]

/-- Positive scaling of `pseudoRadialFun` in the set argument. -/
theorem pseudoRadialFun_set_smul {c : ℝ} (hc : 0 < c) (K : Set E) (y : E) :
    pseudoRadialFun (c • K) y = c * pseudoRadialFun K y := by
  have himg : {r : ℝ | 0 < r ∧ r • y ∈ c • K} = c • {s : ℝ | 0 < s ∧ s • y ∈ K} := by
    ext r; simp only [mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]; constructor
    · rintro ⟨hr, x, hx, hxeq⟩
      refine ⟨r / c, ⟨div_pos hr hc, ?_⟩, mul_div_cancel₀ r hc.ne'⟩
      have hsm : (r / c) • y = x := smul_right_injective E hc.ne'
        (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc.ne', hxeq])
      rwa [hsm]
    · rintro ⟨s, ⟨hs, hsK⟩, rfl⟩
      exact ⟨mul_pos hc hs, s • y, hsK, smul_smul c s y⟩
  rw [pseudoRadialFun_def, pseudoRadialFun_def, himg, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- Positive scaling invariance of `radialConeDomain C K`. -/
theorem smul_mem_radialConeDomain_of_pos {C : ProperCone ℝ E} {K : Set E}
    {y : E} (hy : y ∈ radialConeDomain C K) {c : ℝ} (hc : 0 < c) :
    c • y ∈ radialConeDomain C K := by
  obtain ⟨hyC, r, hr, hrK⟩ := hy
  refine ⟨C.smul_mem hyC hc.le, r / c, div_pos hr hc, ?_⟩
  rwa [smul_smul, div_mul_cancel₀ _ hc.ne']

/-- When `K` is convex, `radialConeDomain C K` is closed under addition. -/
theorem add_mem_radialConeDomain {C : ProperCone ℝ E} {K : Set E} (hK : Convex ℝ K)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ radialConeDomain C K) (hy₂ : y₂ ∈ radialConeDomain C K) :
    y₁ + y₂ ∈ radialConeDomain C K := by
  obtain ⟨hy₁C, r₁, hr₁, hr₁K⟩ := hy₁
  obtain ⟨hy₂C, r₂, hr₂, hr₂K⟩ := hy₂
  refine ⟨C.add_mem hy₁C hy₂C, (r₁⁻¹ + r₂⁻¹)⁻¹, by positivity, ?_⟩
  set t := (r₁⁻¹ + r₂⁻¹)⁻¹
  have h1 : 0 ≤ t / r₁ := by positivity
  have h2 : 0 ≤ t / r₂ := by positivity
  have hsum : t / r₁ + t / r₂ = 1 := by
    dsimp [t]; rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, inv_mul_cancel₀ (by positivity)]
  have heq : t • (y₁ + y₂) = (t / r₁) • (r₁ • y₁) + (t / r₂) • (r₂ • y₂) := by
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hr₁.ne', div_mul_cancel₀ _ hr₂.ne']
  rw [heq]
  exact hK hr₁K hr₂K h1 h2 hsum

/-- For a pseudo-cone `K`, `radialConeDomain C K` is convex. -/
theorem convex_radialConeDomain {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K) :
    Convex ℝ (radialConeDomain C K) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa [show a = 1 by linarith] using hy₁
  exact add_mem_radialConeDomain hK.convex
    (smul_mem_radialConeDomain_of_pos hy₁ ha_pos) (smul_mem_radialConeDomain_of_pos hy₂ hb_pos)

/-- For a pseudo-cone `K`, `y ↦ (pseudoRadialFun K y)⁻¹` is concave on `radialConeDomain C K`. -/
theorem concaveOn_inv_pseudoRadialFun {C : ProperCone ℝ E} {K : Set E} (hK : IsPseudoCone K) :
    ConcaveOn ℝ (radialConeDomain C K) (fun y ↦ (pseudoRadialFun K y)⁻¹) := by
  refine ⟨convex_radialConeDomain hK, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith]
  obtain ⟨hr₁, hr₁K, _⟩ := exists_smul_eq_pseudoRadialFun hK hy₁
  obtain ⟨hr₂, hr₂K, _⟩ := exists_smul_eq_pseudoRadialFun hK hy₂
  set r₁ := pseudoRadialFun K y₁
  set r₂ := pseudoRadialFun K y₂
  set denom := a * r₁⁻¹ + b * r₂⁻¹
  have hdenom_pos : 0 < denom := by positivity
  set t := denom⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hdenom_pos
  have heq : t • (a • y₁ + b • y₂) =
      (t * a / r₁) • (r₁ • y₁) + (t * b / r₂) • (r₂ • y₂) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      div_mul_cancel₀ _ hr₁.ne', div_mul_cancel₀ _ hr₂.ne']
  have hsum : t * a / r₁ + t * b / r₂ = 1 := by
    dsimp [t, denom]; field_simp [hr₁.ne', hr₂.ne', hdenom_pos.ne']
  have ht_mem : t • (a • y₁ + b • y₂) ∈ K := by
    rw [heq]
    exact hK.convex hr₁K hr₂K (by positivity) (by positivity) hsum
  have hy_mem : a • y₁ + b • y₂ ∈ radialConeDomain C K :=
    convex_radialConeDomain hK hy₁ hy₂ ha hb hab
  have hle : pseudoRadialFun K (a • y₁ + b • y₂) ≤ t :=
    (smul_mem_iff_pseudoRadialFun_le hK hy_mem ht_pos).mp ht_mem
  have hpos_sum := (exists_smul_eq_pseudoRadialFun hK hy_mem).1
  simpa only [smul_eq_mul, t, denom, inv_inv] using
    (inv_le_inv₀ ht_pos hpos_sum).mpr hle

/-- In finite dimensions, `y ↦ (pseudoRadialFun K y)⁻¹` is continuous on `interior C`. -/
theorem continuousOn_inv_pseudoRadialFun_interior [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    ContinuousOn (fun y ↦ (pseudoRadialFun K y)⁻¹) (interior (C : Set E)) :=
  (concaveOn_inv_pseudoRadialFun hK.isPseudoCone).continuousOn_interior.mono
    (interior_maximal (interior_cone_subset_radialConeDomain hK) isOpen_interior)

/-- In finite dimensions, `pseudoRadialFun K` is continuous on `interior C`. -/
theorem continuousOn_pseudoRadialFun_interior [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    ContinuousOn (pseudoRadialFun K) (interior (C : Set E)) := by
  have hinv := continuousOn_inv_pseudoRadialFun_interior hK
  have hne : ∀ y ∈ interior (C : Set E), (pseudoRadialFun K y)⁻¹ ≠ 0 := fun y hy ↦
    inv_ne_zero (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (interior_cone_subset_radialConeDomain hK hy)).1.ne'
  exact (hinv.inv₀ hne).congr fun _ _ ↦ (inv_inv _).symm

/-- In finite dimensions, `pseudoRadialFun K` is continuous on `omegaCone C`. -/
theorem continuousOn_pseudoRadialFun_omegaCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    ContinuousOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.val) (omegaCone C) :=
  (continuousOn_pseudoRadialFun_interior hK).comp continuous_subtypeVal.continuousOn
    fun _ hv ↦ hv

end RadialFunctionProperties

/-! ### Section 2: Outer unit normals and support–radial duality -/

section OuterNormals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector `u` is an **outer unit normal** of `K` at `y ∈ frontier K` if
`⟪z - y, u⟫ ≤ 0` for all `z ∈ K`. -/
def IsPseudoOuterNormal (K : Set E) (y u : E) : Prop :=
  y ∈ frontier K ∧ ‖u‖ = 1 ∧ ∀ z ∈ K, ⟪z - y, u⟫ ≤ 0

/-- Definitional unfolding of `Convex.IsPseudoOuterNormal`. -/
theorem isPseudoOuterNormal_def (K : Set E) (y u : E) :
    IsPseudoOuterNormal K y u = (y ∈ frontier K ∧ ‖u‖ = 1 ∧ ∀ z ∈ K, ⟪z - y, u⟫ ≤ 0) := rfl

@[simp, grind =]
theorem isPseudoOuterNormal_iff {K : Set E} {y u : E} :
    IsPseudoOuterNormal K y u ↔ y ∈ frontier K ∧ ‖u‖ = 1 ∧ ∀ z ∈ K, ⟪z - y, u⟫ ≤ 0 := Iff.rfl

/-- An outer unit normal at `y` witnesses `y ∈ frontier K`. -/
theorem IsPseudoOuterNormal.mem_frontier {K : Set E} {y u : E} (h : IsPseudoOuterNormal K y u) :
    y ∈ frontier K := h.1

/-- An outer unit normal `u` has norm `1`. -/
theorem IsPseudoOuterNormal.norm_eq_one {K : Set E} {y u : E} (h : IsPseudoOuterNormal K y u) :
    ‖u‖ = 1 := h.2.1

/-- An outer unit normal satisfies `⟪z - y, u⟫ ≤ 0` for every `z ∈ K`. -/
theorem IsPseudoOuterNormal.inner_sub_le {K : Set E} {y u : E} (h : IsPseudoOuterNormal K y u)
    {z : E} (hz : z ∈ K) : ⟪z - y, u⟫ ≤ 0 := h.2.2 z hz

/-- For closed `K`, an outer unit normal basepoint `y` belongs to `K`. -/
theorem IsPseudoOuterNormal.mem {K : Set E} (hK : IsClosed K) {y u : E}
    (h : IsPseudoOuterNormal K y u) : y ∈ K :=
  hK.closure_eq ▸ frontier_subset_closure h.1

/-- An outer unit normal maximizes `⟪·, u⟫` on `K` at `y`. -/
theorem IsPseudoOuterNormal.inner_le {K : Set E} {y u : E} (h : IsPseudoOuterNormal K y u)
    {z : E} (hz : z ∈ K) : ⟪z, u⟫ ≤ ⟪y, u⟫ := by
  have h1 := h.inner_sub_le hz
  rw [inner_sub_left] at h1
  linarith

/-- Every outer unit normal of a $C$-pseudo-cone lies in `polarCone C`. -/
theorem IsPseudoOuterNormal.mem_polarCone [CompleteSpace E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {y u : E} (h : IsPseudoOuterNormal K y u) : u ∈ polarCone C := by
  rw [Convex.mem_polarCone]
  intro c hc
  have hyK : y ∈ K := h.mem hK.isClosed
  by_contra hpos
  push Not at hpos
  have h1 := h.inner_sub_le (hK.add_mem_of_mem_cone hyK (C.smul_mem hc zero_le_one))
  rw [add_sub_cancel_left, one_smul, real_inner_comm] at h1
  linarith

/-- For a salient cone `C` and $C$-pseudo-cone `K`, every outer unit normal lies in
`closure (omegaDualCone C)`. -/
theorem IsPseudoOuterNormal.mem_closure_omegaDualCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {K : Set E} (hK : IsCPseudoCone C K) {y u : E} (h : IsPseudoOuterNormal K y u) :
    (⟨u, mem_sphere_zero_iff_norm.mpr h.norm_eq_one⟩ : Metric.sphere (0 : E) 1) ∈
      closure (omegaDualCone C) := by
  rw [closure_omegaDualCone_eq hsal]
  exact h.mem_polarCone hK

/-- Any outer unit normal `u` of `K` at `y` attains `⟪y, u⟫ = pseudoSupportFun K u`. -/
theorem IsPseudoOuterNormal.eq_pseudoSupportFun [CompleteSpace E] {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {y u : E} (h : IsPseudoOuterNormal K y u) :
    ⟪y, u⟫ = pseudoSupportFun K u := by
  have huP := h.mem_polarCone hK
  refine le_antisymm ?_ ?_
  · rw [real_inner_comm]
    exact inner_le_pseudoSupportFun hK.subset huP (h.mem hK.isClosed)
  · rw [pseudoSupportFun_le_iff hK.nonempty hK.subset huP]
    intro z hz
    rw [real_inner_comm]
    exact h.inner_le hz

/-- On `frontier K`, `u ∈ closure (omegaDualCone C)` is an outer unit normal at `y` iff
`⟪y, u.1⟫ = pseudoSupportFun K u.1`. -/
theorem isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) {y : E} (hy : y ∈ frontier K)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    IsPseudoOuterNormal K y u.val ↔ ⟪y, u.val⟫ = pseudoSupportFun K u.val := by
  refine ⟨fun h ↦ h.eq_pseudoSupportFun hK, fun heq ↦ ⟨hy, norm_eq_of_mem_sphere u, ?_⟩⟩
  intro z hz
  rw [inner_sub_left, heq, sub_nonpos, real_inner_comm]
  exact inner_le_pseudoSupportFun hK.subset
    (sphere_mem_polarCone_of_mem_closure_omegaDualCone hu) hz

/-- Every boundary point of a closed convex set with nonempty interior admits an outer unit
normal. -/
theorem exists_isPseudoOuterNormal [CompleteSpace E] {K : Set E} (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hint : (interior K).Nonempty) {y : E} (hy : y ∈ frontier K) :
    ∃ u : E, IsPseudoOuterNormal K y u := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hy.2
  obtain ⟨c, hc⟩ := hint
  have hf_ne : f ≠ 0 := fun h0 ↦ by have hlt := hf c hc; simp [h0] at hlt
  have hcl : closure (interior K) = K := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨c, hc⟩, hclosed.closure_eq]
  have hf_le : ∀ z ∈ K, f z ≤ f y := fun z hz ↦
    le_on_closure (fun w hw ↦ (hf w hw).le) f.continuous.continuousOn continuousOn_const
      (hcl.symm ▸ hz)
  set v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv_ne : v ≠ 0 := fun hv0 ↦ hf_ne <| by
    simpa [v] using congrArg (InnerProductSpace.toDual ℝ E) hv0
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, hy, unitOfNeZero_norm hv_ne, fun z hz ↦ ?_⟩
  rw [real_inner_smul_right, inner_sub_left]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hvn_pos.le) ?_
  have h1 : ⟪z, v⟫ ≤ ⟪y, v⟫ := by
    rw [real_inner_comm]; nth_rw 2 [real_inner_comm]
    simpa [v, InnerProductSpace.toDual_symm_apply] using hf_le z hz
  exact sub_nonpos.mpr h1

end OuterNormals

section SupportRadialDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Support–radial duality (forward)**: for a $C$-pseudo-cone `K` (with `interior C` nonempty)
and `u ∈ closure (omegaDualCone C)`,
`pseudoSupportFun K u.1 = sSup ((fun v ↦ ⟪u.1, v.1⟫ * pseudoRadialFun K v.1) '' omegaCone C)`. -/
theorem pseudoSupportFun_eq_sSup_omegaCone {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) (hint : (interior (C : Set E)).Nonempty)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    pseudoSupportFun K u.val =
      sSup ((fun v : Metric.sphere (0 : E) 1 ↦ ⟪u.val, v.val⟫ * pseudoRadialFun K v.val) ''
        omegaCone C) := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hK.isPseudoCone
  have huP : u.val ∈ polarCone C := sphere_mem_polarCone_of_mem_closure_omegaDualCone hu
  set S : Set ℝ :=
    (fun v : Metric.sphere (0 : E) 1 ↦ ⟪u.val, v.val⟫ * pseudoRadialFun K v.val) '' omegaCone C
  have hS_ne : S.Nonempty := (exists_mem_omegaCone_of_nonempty hint).image _
  have hS_bdd : BddAbove S := ⟨0, by
    rintro _ ⟨v, hv, rfl⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mem_polarCone.mp huP v.val (interior_subset hv))
      (pseudoRadialFun_nonneg K v.val)⟩
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · rw [pseudoSupportFun_le_iff hK.nonempty hK.subset huP]
    intro y hy
    obtain ⟨p, hp⟩ := hK.interior_nonempty hint
    have hev : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) 1 → ⟪u.val, (1 - s) • y + s • p⟫ ≤ sSup S := by
      intro s hs
      set ys : E := (1 - s) • y + s • p
      have hys_intK : ys ∈ interior K :=
        hK.convex.combo_self_interior_mem_interior hy hp (sub_pos.mpr hs.2).le hs.1
          (sub_add_cancel 1 s)
      have hys_intC : ys ∈ interior (C : Set E) := interior_mono hK.subset hys_intK
      have hys_ne : ys ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ interior_subset hys_intK)
      have hnorm_pos : 0 < ‖ys‖ := norm_pos_iff.mpr hys_ne
      let vs : Metric.sphere (0 : E) 1 :=
        ⟨‖ys‖⁻¹ • ys, mem_sphere_zero_iff_norm.mpr (unitOfNeZero_norm hys_ne)⟩
      have hvs_mem : vs ∈ omegaCone C := smul_mem_interior_cone (inv_pos.mpr hnorm_pos) hys_intC
      have hrad_le : pseudoRadialFun K vs.val ≤ ‖ys‖ := by
        rw [← smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone
          (interior_cone_subset_radialConeDomain hK hvs_mem) hnorm_pos]
        change ‖ys‖ • (‖ys‖⁻¹ • ys) ∈ K
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        exact interior_subset hys_intK
      have hinner_nonpos : ⟪u.val, vs.val⟫ ≤ 0 :=
          mem_polarCone.mp huP vs.val (interior_subset hvs_mem)
      calc ⟪u.val, ys⟫ = ‖ys‖ * ⟪u.val, vs.val⟫ := by
            change ⟪u.val, ys⟫ = ‖ys‖ * ⟪u.val, ‖ys‖⁻¹ • ys⟫
            rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
        _ ≤ pseudoRadialFun K vs.val * ⟪u.val, vs.val⟫ :=
            mul_le_mul_of_nonpos_right hrad_le hinner_nonpos
        _ = ⟪u.val, vs.val⟫ * pseudoRadialFun K vs.val := mul_comm _ _
        _ ≤ sSup S := le_csSup hS_bdd ⟨vs, hvs_mem, rfl⟩
    have hcont : Continuous fun s : ℝ ↦ ⟪u.val, (1 - s) • y + s • p⟫ :=
      continuous_const.inner (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have htend : Tendsto (fun s : ℝ ↦ ⟪u.val, (1 - s) • y + s • p⟫) (𝓝[>] 0) (𝓝 ⟪u.val, y⟫) := by
      have h0 : (fun s : ℝ ↦ ⟪u.val, (1 - s) • y + s • p⟫) 0 = ⟪u.val, y⟫ := by simp
      exact h0 ▸ (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ hev s hs)
  · rintro _ ⟨v, hv, rfl⟩
    have hv_dom := interior_cone_subset_radialConeDomain hK hv
    have hmem := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom).2.1
    dsimp only
    rw [mul_comm, ← real_inner_smul_right]
    exact inner_le_pseudoSupportFun hK.subset huP hmem

/-- Cleared-denominator lower bound for support–radial duality:
`(pseudoRadialFun K v.1)⁻¹ * absPseudoSupportFun K u.1 ≤ |⟪v.1, u.1⟫|`. -/
theorem inv_pseudoRadialFun_mul_absPseudoSupportFun_le {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    (pseudoRadialFun K v.val)⁻¹ * absPseudoSupportFun K u.val ≤ |⟪v.val, u.val⟫| := by
  have huP : u.val ∈ polarCone C := sphere_mem_polarCone_of_mem_closure_omegaDualCone hu
  obtain ⟨hr_pos, hr_mem, _⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (interior_cone_subset_radialConeDomain hK hv)
  have hle : pseudoRadialFun K v.val * ⟪v.val, u.val⟫ ≤ pseudoSupportFun K u.val := by
    have h0 := inner_le_pseudoSupportFun hK.subset huP hr_mem
    rw [real_inner_smul_right] at h0
    rwa [real_inner_comm]
  have hnonpos : ⟪v.val, u.val⟫ ≤ 0 := by
    rw [real_inner_comm]; exact mem_polarCone.mp huP v.val (interior_subset hv)
  rw [absPseudoSupportFun_def, abs_of_nonpos hnonpos]
  calc (pseudoRadialFun K v.val)⁻¹ * (-pseudoSupportFun K u.val)
      ≤ (pseudoRadialFun K v.val)⁻¹ * (-(pseudoRadialFun K v.val * ⟪v.val, u.val⟫)) := by gcongr
    _ = -⟪v.val, u.val⟫ := by field_simp [hr_pos.ne']

/-- Equality holds in `inv_pseudoRadialFun_mul_absPseudoSupportFun_le` iff `u.1` is an outer unit
normal of `K` at `pseudoRadialFun K v.1 • v.1`. -/
theorem inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C)) :
    (pseudoRadialFun K v.val)⁻¹ * absPseudoSupportFun K u.val = |⟪v.val, u.val⟫| ↔
      IsPseudoOuterNormal K (pseudoRadialFun K v.val • v.val) u.val := by
  have huP : u.val ∈ polarCone C := sphere_mem_polarCone_of_mem_closure_omegaDualCone hu
  obtain ⟨hr_pos, _, hr_fr⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (interior_cone_subset_radialConeDomain hK hv)
  have hnonpos : ⟪v.val, u.val⟫ ≤ 0 := by
    rw [real_inner_comm]; exact mem_polarCone.mp huP v.val (interior_subset hv)
  rw [isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun hK hr_fr hu, absPseudoSupportFun_def,
    abs_of_nonpos hnonpos, real_inner_smul_left]
  constructor
  · intro heq
    have hmul := congrArg (pseudoRadialFun K v.val * ·) heq
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
    linarith
  · intro heq
    have : -pseudoSupportFun K u.val = -(pseudoRadialFun K v.val * ⟪v.val, u.val⟫) := by linarith
    rw [this, neg_mul_eq_mul_neg]
    field_simp [hr_pos.ne']

/-- Attainment of the minimum in support–radial duality: there exists
`u₀ ∈ closure (omegaDualCone C)` with `0 < absPseudoSupportFun K u₀.1` attaining
`(pseudoRadialFun K v.1)⁻¹ = |⟪v.1, u₀.1⟫| / absPseudoSupportFun K u₀.1` and serving as an outer
unit normal of `K` at `pseudoRadialFun K v.1 • v.1`. -/
theorem exists_mem_closure_omegaDualCone_inv_pseudoRadialFun_eq {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    ∃ u₀ ∈ closure (omegaDualCone C), 0 < absPseudoSupportFun K u₀.val ∧
      (pseudoRadialFun K v.val)⁻¹ = |⟪v.val, u₀.val⟫| / absPseudoSupportFun K u₀.val ∧
      IsPseudoOuterNormal K (pseudoRadialFun K v.val • v.val) u₀.val := by
  have hintC : (interior (C : Set E)).Nonempty := ⟨v.val, hv⟩
  obtain ⟨hr_pos, _, hr_fr⟩ := exists_smul_eq_pseudoRadialFun hK.isPseudoCone
    (interior_cone_subset_radialConeDomain hK hv)
  obtain ⟨u₀_vec, hu₀⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
    (hK.interior_nonempty hintC) hr_fr
  let u₀ : Metric.sphere (0 : E) 1 := ⟨u₀_vec, mem_sphere_zero_iff_norm.mpr hu₀.norm_eq_one⟩
  have hu₀_cl : u₀ ∈ closure (omegaDualCone C) := hu₀.mem_closure_omegaDualCone hsal hK
  have hu₀_P : u₀.val ∈ polarCone C := hu₀.mem_polarCone hK
  have hu₀_ne : u₀.val ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u₀; simp [h0] at h1
  have hv_int : v.val ∈ interior (polarCone (polarCone C) : Set E) := by
    rw [polarCone_polarCone]; exact hv
  have hinner_neg : ⟪v.val, u₀.val⟫ < 0 :=
      (interior_polarCone_iff (polarCone C) v.val).mp hv_int u₀.val
    hu₀_P hu₀_ne
  have habs_pos : 0 < absPseudoSupportFun K u₀.val := by
    rw [absPseudoSupportFun_def, ← hu₀.eq_pseudoSupportFun hK, real_inner_smul_left,
      neg_pos]
    exact mul_neg_of_pos_of_neg hr_pos hinner_neg
  have heq := (inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hK hv hu₀_cl).mpr hu₀
  refine ⟨u₀, hu₀_cl, habs_pos, ?_, hu₀⟩
  exact (eq_div_iff habs_pos.ne').mpr heq

/-- **Support–radial duality (reverse, `IsLeast` form)**: for `v ∈ omegaCone C`,
`(pseudoRadialFun K v.1)⁻¹` is the least element of the quotients
`|⟪v.1, u.1⟫| / absPseudoSupportFun K u.1` over `u ∈ closure (omegaDualCone C)` with
`0 < absPseudoSupportFun K u.1`. -/
theorem isLeast_inv_pseudoRadialFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    IsLeast {r : ℝ | ∃ u ∈ closure (omegaDualCone C), 0 < absPseudoSupportFun K u.val ∧
      r = |⟪v.val, u.val⟫| / absPseudoSupportFun K u.val} (pseudoRadialFun K v.val)⁻¹ := by
  obtain ⟨u₀, hu₀_cl, hu₀_pos, hu₀_eq, _⟩ :=
    exists_mem_closure_omegaDualCone_inv_pseudoRadialFun_eq hsal hK hv
  refine ⟨⟨u₀, hu₀_cl, hu₀_pos, hu₀_eq⟩, ?_⟩
  rintro _ ⟨u, hu_cl, hu_pos, rfl⟩
  exact (le_div_iff₀ hu_pos).mpr (inv_pseudoRadialFun_mul_absPseudoSupportFun_le hK hv hu_cl)

/-- **Support–radial duality (reverse, `sInf` form)**:
`(pseudoRadialFun K v.1)⁻¹` equals the infimum of `|⟪v.1, u.1⟫| / absPseudoSupportFun K u.1`
over `u ∈ closure (omegaDualCone C)` with `0 < absPseudoSupportFun K u.1`. -/
theorem inv_pseudoRadialFun_eq_sInf_div_absPseudoSupportFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C) :
    (pseudoRadialFun K v.val)⁻¹ =
      sInf {r : ℝ | ∃ u ∈ closure (omegaDualCone C), 0 < absPseudoSupportFun K u.val ∧
        r = |⟪v.val, u.val⟫| / absPseudoSupportFun K u.val} :=
  (isLeast_inv_pseudoRadialFun hsal hK hv).csInf_eq.symm

/-- Attainment of the minimum in support–radial duality characterizes outer unit normals of `K` at
`pseudoRadialFun K v.1 • v.1`. -/
theorem inv_pseudoRadialFun_eq_div_iff_isPseudoOuterNormal {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) {v : Metric.sphere (0 : E) 1} (hv : v ∈ omegaCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ closure (omegaDualCone C))
    (hpos : 0 < absPseudoSupportFun K u.val) :
    (pseudoRadialFun K v.val)⁻¹ = |⟪v.val, u.val⟫| / absPseudoSupportFun K u.val ↔
      IsPseudoOuterNormal K (pseudoRadialFun K v.val • v.val) u.val := by
  rw [eq_div_iff hpos.ne']
  exact inv_pseudoRadialFun_mul_absPseudoSupportFun_eq_iff hK hv hu

end SupportRadialDuality

/-! ### Section 3: Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

/-- Positive radial-domain witness: `(1, 1) ∈ radialConeDomain nonnegQuadrantFinTwo
shiftedQuadrantFinTwo`. -/
theorem mem_radialConeDomain_shiftedQuadrantFinTwo_diag :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] ∈
      radialConeDomain nonnegQuadrantFinTwo shiftedQuadrantFinTwo :=
  ⟨⟨by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩,
    1, zero_lt_one, by rw [one_smul]; exact ⟨le_rfl, le_rfl⟩⟩

/-- Negative radial-domain witness: `(-1, 1) ∉ radialConeDomain nonnegQuadrantFinTwo
shiftedQuadrantFinTwo`. -/
theorem notMem_radialConeDomain_shiftedQuadrantFinTwo :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 1] ∉
      radialConeDomain nonnegQuadrantFinTwo shiftedQuadrantFinTwo := by
  intro h
  have h0 : 0 ≤ ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 1]) 0 := h.1.1
  change (0 : ℝ) ≤ -1 at h0
  linarith

/-- Radial function of `shiftedQuadrantFinTwo` at `(1, 1)` equals `1`. -/
theorem pseudoRadialFun_shiftedQuadrantFinTwo_diag :
    pseudoRadialFun shiftedQuadrantFinTwo ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]) = 1 := by
  have hset : {r : ℝ | 0 < r ∧ r • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] ∈
      shiftedQuadrantFinTwo} = Set.Ici 1 := by
    ext r
    simp only [mem_ofPred_eq, mem_shiftedQuadrantFinTwo, PiLp.smul_apply, smul_eq_mul,
      Set.mem_Ici]
    have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]) 0 = 1 := rfl
    have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]) 1 = 1 := rfl
    rw [h0, h1, mul_one]
    exact ⟨fun h ↦ h.2.1, fun hr ↦ ⟨lt_of_lt_of_le zero_lt_one hr, hr, hr⟩⟩
  rw [pseudoRadialFun_def, hset, csInf_Ici]

end EuclideanFinTwoWitnesses

end Convex
