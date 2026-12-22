module

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import PaperLib.Geometry.Convex.PseudoCone.Convergence

/-!
# $C$-Determined Pseudo-Cones, Truncations, and Wulff Shapes in Cones

This module develops $C$-determined pseudo-cones, $\omega$-truncations, and cone Wulff shapes
over `PaperLib.Geometry.Convex.PseudoCone.Basic` and
`PaperLib.Geometry.Convex.PseudoCone.Convergence`, including stability of $\omega$-truncation
and continuity of Wulff shapes with respect to $C$-pseudo-cone convergence, the radial duality
formula for cone Wulff shapes, and explicit witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **$C$-determined pseudo-cones and $\omega$-truncation**:
  - `Convex.IsCDetermined`, `Convex.isCDetermined_def`, `Convex.isCDetermined_iff`,
    `Convex.IsCDetermined.isCPseudoCone`, `Convex.IsCDetermined.eq_inter`,
    `Convex.IsCDetermined.eq_coneTrunc`.
  - `Convex.coneTrunc`, `Convex.coneTrunc_def`, `Convex.mem_coneTrunc`,
    `Convex.subset_coneTrunc`, `Convex.isCPseudoCone_coneTrunc`,
    `Convex.pseudoSupportFun_coneTrunc_eq`, `Convex.absPseudoSupportFun_coneTrunc_eq`,
    `Convex.isCDetermined_coneTrunc`.
  - `Convex.exists_pos_le_absPseudoSupportFun_of_isCDetermined`,
    `Convex.isBounded_cone_diff_of_isCDetermined`,
    `Convex.tendstoPseudoCone_coneTrunc`.
- **Cone Wulff shapes and radial duality**:
  - `Convex.coneWulffShape`, `Convex.coneWulffShape_def`, `Convex.mem_coneWulffShape`,
    `Convex.coneTrunc_eq_coneWulffShape`, `Convex.coneWulffShape_smul_pos`,
    `Convex.isCPseudoCone_coneWulffShape`, `Convex.le_absPseudoSupportFun_coneWulffShape`,
    `Convex.coneWulffShape_absPseudoSupportFun_wulff`,
    `Convex.coneWulffShape_absPseudoSupportFun_eq`, `Convex.isCDetermined_coneWulffShape`.
  - `Convex.isLeast_coneWulffShape_ray`, `Convex.sInf_coneWulffShape_ray_eq_inv`,
    `Convex.isGreatest_inv_coneWulffShape_ray`, `Convex.isLeast_div_of_coneWulffShape`,
    `Convex.tendstoPseudoCone_coneWulffShape`.
- **Boundary localization**:
  - `Convex.revSphericalImage_coneTrunc_eq`.
- **$\mathbb{R}^2$ witnesses**:
  - `Convex.negDiagUnitFinTwo`, `Convex.mem_omegaDualCone_negDiagUnitFinTwo`,
    `Convex.diagWulffFinTwo`, `Convex.isCDetermined_diagWulffFinTwo`,
    `Convex.not_isCDetermined_shiftedQuadrantFinTwo`,
    `Convex.not_isCPseudoCone_coneWulffShape_zero_finTwo`.

## References

* Rolf Schneider, *A weighted Minkowski theorem for pseudo-cones*, arXiv:2310.19562 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isClosed_inner_le (v : E) (a : ℝ) : IsClosed {y : E | ⟪y, v⟫ ≤ a} :=
  isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma convex_inner_le (v : E) (a : ℝ) : Convex ℝ {y : E | ⟪y, v⟫ ≤ a} := by
  intro x hx y hy r s hr hs hrs
  change ⟪r • x + s • y, v⟫ ≤ a
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc r * ⟪x, v⟫ + s * ⟪y, v⟫ ≤ r * a + s * a :=
        add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs)
    _ = a := by rw [← add_mul, hrs, one_mul]

private lemma inner_sphere_le_norm (u : Metric.sphere (0 : E) 1) (y : E) : ⟪u.val, y⟫ ≤ ‖y‖ := by
  have h1 := (le_abs_self _).trans (abs_real_inner_le_norm u.val y)
  have hu1 : ‖u.val‖ = 1 := by simp
  rwa [hu1, one_mul] at h1

private lemma neg_norm_le_inner_sphere (u : Metric.sphere (0 : E) 1) (y : E) :
    -‖y‖ ≤ ⟪u.val, y⟫ := by
  have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm u.val y)
  have hu1 : ‖u.val‖ = 1 := by simp
  rw [hu1, one_mul] at h1
  linarith

private lemma recessionCone_subset_properCone {C : ProperCone ℝ E} {S : Set E}
    (hne : S.Nonempty) (hSC : S ⊆ (C : Set E)) :
    (Set.recessionCone ℝ S : Set E) ⊆ (C : Set E) := by
  intro w hw
  obtain ⟨x₀, hx₀⟩ := hne
  have hray : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • x₀ + w ∈ (C : Set E) := fun n ↦ by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hmem : x₀ + ((n : ℝ) + 1) • w ∈ S :=
      Set.mem_recessionCone.mp hw x₀ hx₀ ((n : ℝ) + 1) hpos.le
    have hCmem : ((n : ℝ) + 1)⁻¹ • (x₀ + ((n : ℝ) + 1) • w) ∈ (C : Set E) :=
      C.smul_mem (hSC hmem) (inv_nonneg.mpr hpos.le)
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hCmem
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x₀ + w) atTop (nhds w) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv.smul_const x₀).add tendsto_const_nhds
  exact C.isClosed.mem_of_tendsto hlim (Eventually.of_forall hray)

private lemma inner_pos_of_neg_mem_interior_polarCone_aux [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {y : E} (hy : y ∈ C) (hy0 : y ≠ 0) : 0 < ⟪y, v⟫ := by
  have hlt := (interior_polarCone_iff C (-v)).mp hv y hy hy0
  rw [inner_neg_left, real_inner_comm] at hlt
  linarith

end PrivateHelpers

/-! ### Section 1: $C$-determined pseudo-cones, $\omega$-truncation, and Wulff shapes -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set `K ⊆ E` is **$C$-determined by `ω`** if `K` is a $C$-pseudo-cone and equals the
intersection of `C` with its supporting halfspaces over `ω`:
$K = C \cap \bigcap_{u \in \omega} H^-(K, u)$. -/
def IsCDetermined (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1)) (K : Set E) : Prop :=
  IsCPseudoCone C K ∧ K = (C : Set E) ∩ ⋂ u ∈ ω, pseudoSupportHalfspace K u.val

/-- Definitional unfolding of `Convex.IsCDetermined`. -/
theorem isCDetermined_def (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1)) (K : Set E) :
    IsCDetermined C ω K =
      (IsCPseudoCone C K ∧ K = (C : Set E) ∩ ⋂ u ∈ ω, pseudoSupportHalfspace K u.val) := rfl

@[simp, grind =]
theorem isCDetermined_iff {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} {K : Set E} :
    IsCDetermined C ω K ↔
      IsCPseudoCone C K ∧ K = (C : Set E) ∩ ⋂ u ∈ ω, pseudoSupportHalfspace K u.val := Iff.rfl

/-- A $C$-determined set is a $C$-pseudo-cone. -/
theorem IsCDetermined.isCPseudoCone {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {K : Set E} (hK : IsCDetermined C ω K) : IsCPseudoCone C K := hK.1

/-- A $C$-determined set equals the intersection of `C` with its supporting halfspaces over `ω`. -/
theorem IsCDetermined.eq_inter {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {K : Set E} (hK : IsCDetermined C ω K) :
    K = (C : Set E) ∩ ⋂ u ∈ ω, pseudoSupportHalfspace K u.val := hK.2

/-- The **$\omega$-truncation** $K^{(\omega)} = C \cap \bigcap_{u \in \omega} H^-(K, u)$ of `K`
with respect to a proper cone `C` and a dual spherical set `ω`. -/
def coneTrunc (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1)) (K : Set E) : Set E :=
  (C : Set E) ∩ ⋂ u ∈ ω, pseudoSupportHalfspace K u.val

/-- Definitional unfolding of `Convex.coneTrunc`. -/
theorem coneTrunc_def (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1)) (K : Set E) :
    coneTrunc C ω K = (C : Set E) ∩ ⋂ u ∈ ω, pseudoSupportHalfspace K u.val := rfl

@[simp, grind =]
theorem mem_coneTrunc {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} {K : Set E}
    {y : E} :
    y ∈ coneTrunc C ω K ↔ y ∈ C ∧ ∀ u ∈ ω, ⟪y, u.val⟫ ≤ pseudoSupportFun K u.val := by
  simp [coneTrunc_def]

/-- A $C$-determined set equals its own $\omega$-truncation. -/
theorem IsCDetermined.eq_coneTrunc {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {K : Set E} (hK : IsCDetermined C ω K) : K = coneTrunc C ω K := hK.2

/-- The **Wulff shape in a cone**
$[h] = C \cap \bigcap_{u \in \omega} \{y \in E \mid \langle y, u \rangle \le -h(u)\}$
associated with `(C, ω, h)`. -/
def coneWulffShape (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h : Metric.sphere (0 : E) 1 → ℝ) : Set E :=
  (C : Set E) ∩ ⋂ u ∈ ω, {y : E | ⟪y, u.val⟫ ≤ -h u}

/-- Definitional unfolding of `Convex.coneWulffShape`. -/
theorem coneWulffShape_def (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h : Metric.sphere (0 : E) 1 → ℝ) :
    coneWulffShape C ω h = (C : Set E) ∩ ⋂ u ∈ ω, {y : E | ⟪y, u.val⟫ ≤ -h u} := rfl

@[simp, grind =]
theorem mem_coneWulffShape {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {h : Metric.sphere (0 : E) 1 → ℝ} {y : E} :
    y ∈ coneWulffShape C ω h ↔ y ∈ C ∧ ∀ u ∈ ω, ⟪y, u.val⟫ ≤ -h u := by
  simp [coneWulffShape_def]

/-- The $\omega$-truncation of `K` coincides with the cone Wulff shape of its unsigned support
function restricted to `ω`. -/
theorem coneTrunc_eq_coneWulffShape (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (K : Set E) :
    coneTrunc C ω K = coneWulffShape C ω (fun u ↦ absPseudoSupportFun K u.val) := by
  ext y
  simp [absPseudoSupportFun_def]

/-- Every $C$-determined set is recovered as the cone Wulff shape of its unsigned support
function. -/
theorem coneWulffShape_absPseudoSupportFun_eq {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} {K : Set E} (hK : IsCDetermined C ω K) :
    coneWulffShape C ω (fun u ↦ absPseudoSupportFun K u.val) = K := by
  rw [← coneTrunc_eq_coneWulffShape, ← hK.eq_coneTrunc]

/-- Positive homogeneity of cone Wulff shapes: $[c \cdot h] = c \cdot [h]$ for $c > 0$. -/
theorem coneWulffShape_smul_pos (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h : Metric.sphere (0 : E) 1 → ℝ) {c : ℝ} (hc : 0 < c) :
    coneWulffShape C ω (c • h) = c • coneWulffShape C ω h := by
  ext y; rw [mem_coneWulffShape, Set.mem_smul_set]
  constructor
  · rintro ⟨hyC, hyH⟩
    refine ⟨c⁻¹ • y, mem_coneWulffShape.mpr ⟨C.smul_mem hyC (inv_nonneg.mpr hc.le), fun u hu ↦ ?_⟩,
      smul_inv_smul₀ hc.ne' y⟩
    rw [real_inner_smul_left]
    have h1 : ⟪y, u.val⟫ ≤ -(c * h u) := by simpa [Pi.smul_apply] using hyH u hu
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    rwa [mul_neg, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hzC, hzH⟩ := mem_coneWulffShape.mp hz
    refine ⟨C.smul_mem hzC hc.le, fun u hu ↦ ?_⟩
    rw [real_inner_smul_left, Pi.smul_apply, smul_eq_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hzH u hu) hc.le

private lemma isClosed_coneWulffShape (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h : Metric.sphere (0 : E) 1 → ℝ) : IsClosed (coneWulffShape C ω h) := by
  rw [coneWulffShape_def]
  exact C.isClosed.inter (isClosed_biInter fun u _ ↦ isClosed_inner_le u.val (-h u))

private lemma convex_coneWulffShape (C : ProperCone ℝ E) (ω : Set (Metric.sphere (0 : E) 1))
    (h : Metric.sphere (0 : E) 1 → ℝ) : Convex ℝ (coneWulffShape C ω h) := by
  rw [coneWulffShape_def]
  exact C.convex.inter (convex_iInter fun u ↦ convex_iInter fun _ ↦ convex_inner_le u.val (-h u))

end Defs

/-! ### Section 2: General Hilbert-space properties of truncations and Wulff shapes -/

section CompleteSpaceProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Any subset `K ⊆ C` is contained in its $\omega$-truncation whenever every direction in `ω`
lies in `polarCone C`. -/
theorem subset_coneTrunc {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} {K : Set E}
    (hKC : K ⊆ (C : Set E)) (hω : ∀ u ∈ ω, u.val ∈ polarCone C) :
    K ⊆ coneTrunc C ω K := fun y hy ↦
  mem_coneTrunc.mpr ⟨hKC hy, fun u hu ↦ by
    rw [real_inner_comm]
    exact inner_le_pseudoSupportFun hKC (hω u hu) hy⟩

/-- The support function of `coneTrunc C ω K` agrees with that of `K` on `ω`. -/
theorem pseudoSupportFun_coneTrunc_eq {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {K : Set E} (hne : K.Nonempty) (hKC : K ⊆ (C : Set E)) (hω : ∀ u ∈ ω, u.val ∈ polarCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ ω) :
    pseudoSupportFun (coneTrunc C ω K) u.val = pseudoSupportFun K u.val := by
  have hsub : K ⊆ coneTrunc C ω K := subset_coneTrunc hKC hω
  have htruncC : coneTrunc C ω K ⊆ (C : Set E) := fun _ hy ↦ (mem_coneTrunc.mp hy).1
  refine le_antisymm ?_ ?_
  · exact (pseudoSupportFun_le_iff (hne.mono hsub) htruncC (hω u hu)).mpr fun y hy ↦ by
      rw [real_inner_comm]
      exact (mem_coneTrunc.mp hy).2 u hu
  · exact (pseudoSupportFun_le_iff hne hKC (hω u hu)).mpr fun y hy ↦
      inner_le_pseudoSupportFun htruncC (hω u hu) (hsub hy)

/-- The unsigned support function of `coneTrunc C ω K` agrees with that of `K` on `ω`. -/
theorem absPseudoSupportFun_coneTrunc_eq {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    {K : Set E} (hne : K.Nonempty) (hKC : K ⊆ (C : Set E)) (hω : ∀ u ∈ ω, u.val ∈ polarCone C)
    {u : Metric.sphere (0 : E) 1} (hu : u ∈ ω) :
    absPseudoSupportFun (coneTrunc C ω K) u.val = absPseudoSupportFun K u.val := by
  rw [absPseudoSupportFun_def, absPseudoSupportFun_def,
    pseudoSupportFun_coneTrunc_eq hne hKC hω hu]

/-- For a nonempty cone Wulff shape `[h]`, its unsigned support function dominates `h` on `ω`. -/
theorem le_absPseudoSupportFun_coneWulffShape {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} {h : Metric.sphere (0 : E) 1 → ℝ}
    (hne : (coneWulffShape C ω h).Nonempty) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ ω) (hu_pol : u.val ∈ polarCone C) :
    h u ≤ absPseudoSupportFun (coneWulffShape C ω h) u.val := by
  rw [absPseudoSupportFun_def, le_neg]
  exact (pseudoSupportFun_le_iff hne (fun _ hy ↦ (mem_coneWulffShape.mp hy).1) hu_pol).mpr
    fun y hy ↦ by
      rw [real_inner_comm]
      exact (mem_coneWulffShape.mp hy).2 u hu

/-- Idempotency of the cone Wulff shape: $[\overline{h}_{[h]}|_{\omega}] = [h]$ whenever `[h]` is
nonempty and every direction in `ω` lies in `polarCone C`. -/
theorem coneWulffShape_absPseudoSupportFun_wulff {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} {h : Metric.sphere (0 : E) 1 → ℝ}
    (hne : (coneWulffShape C ω h).Nonempty) (hω : ∀ u ∈ ω, u.val ∈ polarCone C) :
    coneWulffShape C ω (fun u ↦ absPseudoSupportFun (coneWulffShape C ω h) u.val) =
      coneWulffShape C ω h := by
  ext y
  simp only [mem_coneWulffShape]
  refine ⟨fun ⟨hyC, hy⟩ ↦ ⟨hyC, fun u hu ↦ ?_⟩, fun ⟨hyC, hy⟩ ↦ ⟨hyC, fun u hu ↦ ?_⟩⟩
  · exact (hy u hu).trans (neg_le_neg (le_absPseudoSupportFun_coneWulffShape hne hu (hω u hu)))
  · rw [absPseudoSupportFun_def, neg_neg, real_inner_comm]
    exact inner_le_pseudoSupportFun (fun _ hz ↦ (mem_coneWulffShape.mp hz).1) (hω u hu)
      (mem_coneWulffShape.mpr ⟨hyC, hy⟩)

end CompleteSpaceProps

/-! ### Section 3: Finite-dimensional properties of truncations and $C$-determined sets -/

section FiniteDimTrunc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: a nonempty cone Wulff shape `coneWulffShape C ω f` with `f > 0` on nonempty
`ω ⊆ omegaDualCone C` is a $C$-pseudo-cone. -/
private lemma isCPseudoCone_coneWulffShape_of_nonempty {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C)
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf_pos : ∀ u ∈ ω, 0 < f u)
    (hne : (coneWulffShape C ω f).Nonempty) :
    IsCPseudoCone C (coneWulffShape C ω f) := by
  have hsub : coneWulffShape C ω f ⊆ (C : Set E) := fun _ hy ↦ (mem_coneWulffShape.mp hy).1
  have h0 : (0 : E) ∉ coneWulffShape C ω f := by
    intro hmem
    obtain ⟨u₀, hu₀⟩ := hω_ne
    have hle := (mem_coneWulffShape.mp hmem).2 u₀ hu₀
    rw [inner_zero_left] at hle
    linarith [hf_pos u₀ hu₀]
  have hsmul : ∀ y ∈ coneWulffShape C ω f, ∀ r : ℝ, 1 ≤ r → r • y ∈ coneWulffShape C ω f := by
    intro y hy r hr
    obtain ⟨hyC, hyω⟩ := mem_coneWulffShape.mp hy
    refine mem_coneWulffShape.mpr ⟨C.smul_mem hyC (by linarith), fun u hu ↦ ?_⟩
    rw [real_inner_smul_left]
    have hfu : 0 < f u := hf_pos u hu
    nlinarith [hyω u hu]
  refine ⟨⟨hne, isClosed_coneWulffShape C ω f, convex_coneWulffShape C ω f, h0, hsmul⟩, ?_⟩
  ext w
  refine ⟨fun hw ↦ recessionCone_subset_properCone hne hsub hw, fun hw ↦ ?_⟩
  rw [Set.mem_recessionCone]
  intro y hy t ht
  obtain ⟨hyC, hyω⟩ := mem_coneWulffShape.mp hy
  refine mem_coneWulffShape.mpr ⟨C.add_mem hyC (C.smul_mem hw ht), fun u hu ↦ ?_⟩
  rw [inner_add_left, real_inner_smul_left]
  have hwu : ⟪w, u.val⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact mem_polarCone.mp (interior_subset (hω_sub hu)) w hw
  nlinarith [hyω u hu]

/-- For a $C$-pseudo-cone `K` and a nonempty subset `ω ⊆ omegaDualCone C`, the $\omega$-truncation
`coneTrunc C ω K` is a $C$-pseudo-cone. -/
theorem isCPseudoCone_coneTrunc {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C) {K : Set E} (hK : IsCPseudoCone C K) :
    IsCPseudoCone C (coneTrunc C ω K) := by
  rw [coneTrunc_eq_coneWulffShape]
  have hne : (coneWulffShape C ω (fun u ↦ absPseudoSupportFun K u.val)).Nonempty := by
    rw [← coneTrunc_eq_coneWulffShape]
    exact hK.nonempty.mono (subset_coneTrunc hK.subset fun u hu ↦ interior_subset (hω_sub hu))
  exact isCPseudoCone_coneWulffShape_of_nonempty hω_ne hω_sub
    (fun u hu ↦ absPseudoSupportFun_pos hK (hω_sub hu)) hne

/-- For a $C$-pseudo-cone `K` and a nonempty subset `ω ⊆ omegaDualCone C`, the $\omega$-truncation
`coneTrunc C ω K` is $C$-determined by `ω`. -/
theorem isCDetermined_coneTrunc {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)}
    (hω_ne : ω.Nonempty) (hω_sub : ω ⊆ omegaDualCone C) {K : Set E} (hK : IsCPseudoCone C K) :
    IsCDetermined C ω (coneTrunc C ω K) := by
  refine ⟨isCPseudoCone_coneTrunc hω_ne hω_sub hK, ?_⟩
  rw [← coneTrunc_def]
  ext y
  simp only [mem_coneTrunc]
  refine ⟨fun ⟨hyC, hy⟩ ↦ ⟨hyC, fun u hu ↦ ?_⟩, fun ⟨hyC, hy⟩ ↦ ⟨hyC, fun u hu ↦ ?_⟩⟩
  · rw [pseudoSupportFun_coneTrunc_eq hK.nonempty hK.subset
      (fun w hw ↦ interior_subset (hω_sub hw)) hu]
    exact hy u hu
  · rw [← pseudoSupportFun_coneTrunc_eq hK.nonempty hK.subset
      (fun w hw ↦ interior_subset (hω_sub hw)) hu]
    exact hy u hu

/-- On a compact subset `ω ⊆ omegaDualCone C`, the unsigned support function of any $C$-determined
pseudo-cone `L` is uniformly bounded away from zero. -/
theorem exists_pos_le_absPseudoSupportFun_of_isCDetermined
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} {L : Set E}
    (hω_cpt : IsCompact ω) (hω_sub : ω ⊆ omegaDualCone C) (hL : IsCDetermined C ω L) :
    ∃ m > 0, ∀ u ∈ ω, m ≤ absPseudoSupportFun L u.val := by
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · exact ⟨1, zero_lt_one, fun _ hu ↦ False.elim hu⟩
  have hcont : ContinuousOn (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun L u.val) ω :=
    (continuousOn_absPseudoSupportFun hL.isCPseudoCone.nonempty hL.isCPseudoCone.subset).comp
      continuous_subtypeVal.continuousOn (fun u hu ↦ hω_sub hu)
  obtain ⟨u₀, hu₀, hmin⟩ := hω_cpt.exists_isMinOn hω_ne hcont
  exact ⟨absPseudoSupportFun L u₀.val, absPseudoSupportFun_pos hL.isCPseudoCone (hω_sub hu₀),
    fun u hu ↦ hmin hu⟩

/-- If `L` is $C$-determined by a compact subset `ω ⊆ omegaDualCone C`, then `C \ L` is bounded. -/
theorem isBounded_cone_diff_of_isCDetermined
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} {L : Set E}
    (hω_cpt : IsCompact ω) (hω_sub : ω ⊆ omegaDualCone C) (hL : IsCDetermined C ω L) :
    Bornology.IsBounded ((C : Set E) \ L) := by
  obtain ⟨y₀, hy₀⟩ := hL.isCPseudoCone.nonempty
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hω_cpt hω_sub
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖y₀‖ / a)).subset fun y ⟨hyC, hyL⟩ ↦ ?_
  rw [hL.eq_coneTrunc, mem_coneTrunc] at hyL
  push Not at hyL
  obtain ⟨u, hu, hgt⟩ := hyL hyC
  have hlow : -‖y₀‖ ≤ pseudoSupportFun L u.val :=
    (neg_norm_le_inner_sphere u y₀).trans
      (inner_le_pseudoSupportFun hL.isCPseudoCone.subset (interior_subset (hω_sub hu)) hy₀)
  have hnorm : a * ‖y‖ ≤ ‖y₀‖ := by
    have h1 := ha_bound y hyC u hu
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀' ha).mpr hnorm

end FiniteDimTrunc

/-! ### Section 4: Cone Wulff shapes and radial duality -/

section FiniteDimWulff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a nonzero proper cone `C`, a nonempty compact set `ω ⊆ omegaDualCone C`, and a strictly
positive continuous function `h` on `ω`, the cone Wulff shape `coneWulffShape C ω h` is a
$C$-pseudo-cone. -/
theorem isCPseudoCone_coneWulffShape {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) :
    IsCPseudoCone C (coneWulffShape C ω h) := by
  obtain ⟨p, hpC, hp0⟩ := hC
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hω_cpt hω_sub
  obtain ⟨u₀, hu₀, hmax⟩ := hω_cpt.exists_isMaxOn hω_ne hh_cont
  have hM_pos : 0 < h u₀ := hh_pos u₀ hu₀
  have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  set c : ℝ := h u₀ / (a * ‖p‖)
  have hc_pos : 0 < c := div_pos hM_pos (mul_pos ha hp_norm)
  have hne : (coneWulffShape C ω h).Nonempty := by
    refine ⟨c • p, mem_coneWulffShape.mpr ⟨C.smul_mem hpC hc_pos.le, fun u hu ↦ ?_⟩⟩
    rw [real_inner_smul_left]
    have h1 : a * ‖p‖ ≤ -⟪p, u.val⟫ := ha_bound p hpC u hu
    have h2 : c * (a * ‖p‖) = h u₀ := by
      dsimp [c]
      field_simp [ha.ne', hp_norm.ne']
    have h3 : h u ≤ h u₀ := hmax hu
    nlinarith
  exact isCPseudoCone_coneWulffShape_of_nonempty hω_ne hω_sub hh_pos hne

/-- For a nonzero proper cone `C`, a nonempty compact set `ω ⊆ omegaDualCone C`, and a strictly
positive continuous function `h` on `ω`, `coneWulffShape C ω h` is $C$-determined by `ω`. -/
theorem isCDetermined_coneWulffShape {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u) :
    IsCDetermined C ω (coneWulffShape C ω h) := by
  have hW := isCPseudoCone_coneWulffShape hC hω_ne hω_cpt hω_sub hh_cont hh_pos
  refine ⟨hW, ?_⟩
  rw [← coneTrunc_def, coneTrunc_eq_coneWulffShape]
  exact (coneWulffShape_absPseudoSupportFun_wulff hW.nonempty
    fun u hu ↦ interior_subset (hω_sub hu)).symm

/-- Helper: exact ray characterization for a cone Wulff shape along any nonzero `v ∈ C`. -/
private lemma coneWulffShape_ray_eq_Ici {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : E} (hv : v ∈ C) (hv0 : v ≠ 0) :
    let m := sInf ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, u.val⟫| / h u) '' ω)
    0 < m ∧
      IsLeast ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, u.val⟫| / h u) '' ω) m ∧
      {r : ℝ | r • v ∈ coneWulffShape C ω h} = Set.Ici m⁻¹ := by
  set f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ |⟪v, u.val⟫| / h u
  have hf_cont : ContinuousOn f ω :=
    ((continuous_const.inner continuous_subtypeVal).abs.continuousOn).div hh_cont
      (fun u hu ↦ (hh_pos u hu).ne')
  obtain ⟨u₀, hu₀, hmin⟩ := hω_cpt.exists_isMinOn hω_ne hf_cont
  have hinner_neg : ∀ u ∈ ω, ⟪v, u.val⟫ < 0 := fun u hu ↦ by
    rw [real_inner_comm]
    exact (interior_polarCone_iff C u.val).mp (hω_sub hu) v hv hv0
  have hleast_f : IsLeast (f '' ω) (f u₀) :=
    ⟨⟨u₀, hu₀, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩
  have hm_eq : sInf (f '' ω) = f u₀ := hleast_f.csInf_eq
  have hm_pos : 0 < sInf (f '' ω) := by
    rw [hm_eq]
    exact div_pos (abs_pos.mpr (hinner_neg u₀ hu₀).ne) (hh_pos u₀ hu₀)
  refine ⟨hm_pos, hm_eq ▸ hleast_f, ?_⟩
  ext r
  simp only [Set.mem_ofPred_eq, mem_coneWulffShape, Set.mem_Ici]
  constructor
  · rintro ⟨_, hle⟩
    have h1 : r * ⟪v, u₀.val⟫ ≤ -h u₀ := by
      have := hle u₀ hu₀
      rwa [real_inner_smul_left] at this
    have habs : |⟪v, u₀.val⟫| = -⟪v, u₀.val⟫ := abs_of_neg (hinner_neg u₀ hu₀)
    have h2 : h u₀ ≤ r * |⟪v, u₀.val⟫| := by rw [habs]; linarith
    have hm_pos' : 0 < f u₀ := hm_eq ▸ hm_pos
    rw [hm_eq, inv_le_iff_one_le_mul₀' hm_pos']
    have hhu₀ : 0 < h u₀ := hh_pos u₀ hu₀
    have hmul : (|⟪v, u₀.val⟫| / h u₀) * r = (r * |⟪v, u₀.val⟫|) / h u₀ := by ring
    dsimp [f]
    rw [hmul, one_le_div hhu₀]
    exact h2
  · intro hr
    have hr_pos : 0 < r := (inv_pos.mpr hm_pos).trans_le hr
    refine ⟨C.smul_mem hv hr_pos.le, fun u hu ↦ ?_⟩
    rw [real_inner_smul_left]
    have habs : |⟪v, u.val⟫| = -⟪v, u.val⟫ := abs_of_neg (hinner_neg u hu)
    have hfu_ge : sInf (f '' ω) ≤ |⟪v, u.val⟫| / h u := by
      rw [hm_eq]
      exact hmin hu
    have hhu : 0 < h u := hh_pos u hu
    have h1 : h u * sInf (f '' ω) ≤ -⟪v, u.val⟫ := by
      rw [← habs, mul_comm]
      exact (le_div_iff₀ hhu).mp hfu_ge
    have h2 : 1 ≤ r * sInf (f '' ω) := (inv_le_iff_one_le_mul₀ hm_pos).mp hr
    have h3 : h u ≤ r * (-⟪v, u.val⟫) := by
      calc h u = h u * 1 := (mul_one _).symm
        _ ≤ h u * (r * sInf (f '' ω)) := mul_le_mul_of_nonneg_left h2 hhu.le
        _ = r * (h u * sInf (f '' ω)) := by ring
        _ ≤ r * (-⟪v, u.val⟫) := mul_le_mul_of_nonneg_left h1 hr_pos.le
    linarith

/-- The ray entry distance into `coneWulffShape C ω h` along any nonzero `v ∈ C` is attained and
equals the reciprocal of the minimum of `|⟪v, u⟫| / h u` over `u ∈ ω`. -/
theorem isLeast_coneWulffShape_ray {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : E} (hv : v ∈ C) (hv0 : v ≠ 0) :
    IsLeast {r : ℝ | r • v ∈ coneWulffShape C ω h}
      (sInf ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, u.val⟫| / h u) '' ω))⁻¹ := by
  obtain ⟨_, _, hIci⟩ := coneWulffShape_ray_eq_Ici hω_ne hω_cpt hω_sub hh_cont hh_pos hv hv0
  rw [hIci]
  exact isLeast_Ici

/-- **Radial formula for cone Wulff shapes**: along any nonzero `v ∈ C`,
$\inf \{r \in \mathbb{R} \mid r v \in [h]\} = \bigl(\inf_{u \in \omega}
|\langle v, u \rangle| / h(u)\bigr)^{-1}$. -/
theorem sInf_coneWulffShape_ray_eq_inv {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : E} (hv : v ∈ C) (hv0 : v ≠ 0) :
    sInf {r : ℝ | r • v ∈ coneWulffShape C ω h} =
      (sInf ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, u.val⟫| / h u) '' ω))⁻¹ :=
  (isLeast_coneWulffShape_ray hω_ne hω_cpt hω_sub hh_cont hh_pos hv hv0).csInf_eq

/-- **Reciprocal radial duality for cone Wulff shapes**: along any nonzero `v ∈ C`, the infimum
$\min_{u \in \omega} |\langle v, u \rangle| / h(u)$ is the greatest element of
$\{r^{-1} \mid r v \in [h]\}$. -/
theorem isGreatest_inv_coneWulffShape_ray {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : E} (hv : v ∈ C) (hv0 : v ≠ 0) :
    IsGreatest (Inv.inv '' {r : ℝ | r • v ∈ coneWulffShape C ω h})
      (sInf ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, u.val⟫| / h u) '' ω)) := by
  obtain ⟨hm_pos, _, hIci⟩ := coneWulffShape_ray_eq_Ici hω_ne hω_cpt hω_sub hh_cont hh_pos hv hv0
  set m : ℝ := sInf ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, u.val⟫| / h u) '' ω)
  rw [hIci]
  refine ⟨⟨m⁻¹, le_rfl, inv_inv m⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hm_pos) hr) hm_pos).mpr hr

/-- The minimum $\min_{u \in \omega} |\langle v, u \rangle| / h(u)$ is attained on `ω` and equals
the reciprocal of the ray entry distance into `coneWulffShape C ω h`. -/
theorem isLeast_div_of_coneWulffShape {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {h : Metric.sphere (0 : E) 1 → ℝ}
    (hh_cont : ContinuousOn h ω) (hh_pos : ∀ u ∈ ω, 0 < h u)
    {v : E} (hv : v ∈ C) (hv0 : v ≠ 0) :
    IsLeast ((fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, u.val⟫| / h u) '' ω)
      (sInf {r : ℝ | r • v ∈ coneWulffShape C ω h})⁻¹ := by
  obtain ⟨_, hleast, _⟩ := coneWulffShape_ray_eq_Ici hω_ne hω_cpt hω_sub hh_cont hh_pos hv hv0
  rw [sInf_coneWulffShape_ray_eq_inv hω_ne hω_cpt hω_sub hh_cont hh_pos hv hv0, inv_inv]
  exact hleast

end FiniteDimWulff

/-! ### Section 5: Convergence stability of truncations and Wulff shapes -/

section ConvergenceStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-sided Hausdorff approximation between capped cone Wulff shapes whose defining functions
differ by at most `δ` on `ω`. -/
private lemma exists_coneWulffShape_cap_dist_le {C : ProperCone ℝ E} {v : E}
    {ω : Set (Metric.sphere (0 : E) 1)} {a : ℝ} (ha : 0 < a)
    (ha_bound : ∀ y ∈ C, ∀ u ∈ ω, a * ‖y‖ ≤ -⟪y, u.val⟫)
    {t₀ t R δ : ℝ} (ht₀ : t₀ < t) (hδ : 0 ≤ δ) (hδ_lt : δ * ‖v‖ < a * (t - t₀))
    (hR_bound : ∀ y ∈ coneCap C v t, ‖y‖ ≤ R)
    {f g : Metric.sphere (0 : E) 1 → ℝ} (hf_zero : (0 : E) ∉ coneWulffShape C ω f)
    (hfg : ∀ u ∈ ω, |f u - g u| ≤ δ)
    {p : E} (hp : p ∈ coneWulffShape C ω f ∩ coneCap C v t₀)
    {y : E} (hy : y ∈ coneWulffShape C ω f ∩ coneCap C v t) :
    ∃ z ∈ coneWulffShape C ω g ∩ coneCap C v t,
      dist y z ≤ Real.sqrt (δ * ‖v‖ / (a * (t - t₀))) * (2 * R) + δ / a := by
  set η : ℝ := t - t₀; have hη : 0 < η := sub_pos.mpr ht₀
  set s : ℝ := δ * ‖v‖ / (a * η)
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hδ (norm_nonneg v)) (mul_pos ha hη).le
  have hs1 : s < 1 := (div_lt_one (mul_pos ha hη)).mpr hδ_lt
  set ε : ℝ := Real.sqrt s
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg s
  have hε1 : ε ≤ 1 := Real.sqrt_le_one.mpr hs1.le
  have hs_le_ε : s ≤ ε := by have hsq : ε * ε = s := Real.mul_self_sqrt hs0; nlinarith
  have hδv_le : δ * ‖v‖ / a ≤ ε * η := by
    have h1 : s * η = δ * ‖v‖ / a := by dsimp [s]; field_simp [ha.ne', hη.ne']
    nlinarith
  set y' : E := (1 - ε) • y + ε • p
  have hy'_mem : y' ∈ coneWulffShape C ω f :=
    convex_coneWulffShape C ω f hy.1 hp.1 (by linarith) hε0 (by ring)
  have hy'_C : y' ∈ C := (mem_coneWulffShape.mp hy'_mem).1
  have hy'_norm : 0 < ‖y'‖ := norm_pos_iff.mpr fun h0 ↦ hf_zero (h0 ▸ hy'_mem)
  have ha_y' : 0 < a * ‖y'‖ := mul_pos ha hy'_norm
  set r : ℝ := 1 + δ / (a * ‖y'‖)
  have hr_ge : 1 ≤ r := le_add_of_nonneg_right (div_nonneg hδ ha_y'.le)
  have hstep_norm : ‖r • y' - y'‖ = δ / a := by
    rw [show r • y' - y' = (δ / (a * ‖y'‖)) • y' by dsimp [r]; module,
      norm_smul, Real.norm_of_nonneg (div_nonneg hδ ha_y'.le)]
    field_simp [ha.ne', hy'_norm.ne']
  refine ⟨r • y', ⟨mem_coneWulffShape.mpr ⟨C.smul_mem hy'_C (by linarith), fun u hu ↦ ?_⟩,
    C.smul_mem hy'_C (by linarith), ?_⟩, ?_⟩
  · rw [real_inner_smul_left]
    have h1 : ⟪y', u.val⟫ ≤ -f u := (mem_coneWulffShape.mp hy'_mem).2 u hu
    have h2 : a * ‖y'‖ ≤ -⟪y', u.val⟫ := ha_bound y' hy'_C u hu
    have h3 : (δ / (a * ‖y'‖)) * ⟪y', u.val⟫ ≤ -δ := by
      have hmul := mul_le_mul_of_nonneg_left (show ⟪y', u.val⟫ ≤ -(a * ‖y'‖) by linarith)
        (div_nonneg hδ ha_y'.le)
      have hcalc : (δ / (a * ‖y'‖)) * -(a * ‖y'‖) = -δ := by field_simp [ha_y'.ne']
      linarith
    have h5 : g u - f u ≤ δ := (neg_sub (f u) (g u)) ▸ (neg_le_abs _).trans (hfg u hu)
    have h6 : r * ⟪y', u.val⟫ = ⟪y', u.val⟫ + (δ / (a * ‖y'‖)) * ⟪y', u.val⟫ := by dsimp [r]; ring
    linarith
  · have hy'_v : ⟪y', v⟫ ≤ t - ε * η := by
      dsimp [y', η]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [hy.2.2, hp.2.2]
    have hdiff_v : ⟪r • y' - y', v⟫ ≤ δ * ‖v‖ / a := by
      have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (r • y' - y') v)
      rwa [hstep_norm, div_mul_eq_mul_div] at hcs
    rw [inner_sub_left] at hdiff_v; linarith
  · have hy_y' : dist y y' ≤ ε * (2 * R) := by
      rw [dist_eq_norm, show y - y' = ε • (y - p) by dsimp [y']; module,
        norm_smul, Real.norm_of_nonneg hε0]
      have hdiff : ‖y - p‖ ≤ 2 * R := (norm_sub_le y p).trans
        (by linarith [hR_bound y hy.2, hR_bound p (coneCap_mono C v ht₀.le hp.2)])
      exact mul_le_mul_of_nonneg_left hdiff hε0
    have hy'_ry' : dist y' (r • y') = δ / a := by rwa [dist_comm, dist_eq_norm]
    exact (dist_triangle y y' (r • y')).trans (by linarith)

/-- Shared Hausdorff convergence engine for capped cone Wulff shapes under uniform convergence of
defining functions on `ω`. -/
private lemma tendsto_hausdorffDist_coneWulffShape_inter_coneCap
    {C : ProperCone ℝ E} {v : E} (hv0 : v ≠ 0)
    {ω : Set (Metric.sphere (0 : E) 1)} {a : ℝ} (ha : 0 < a)
    (ha_bound : ∀ y ∈ C, ∀ u ∈ ω, a * ‖y‖ ≤ -⟪y, u.val⟫)
    {t₀ t R : ℝ} (ht₀ : t₀ < t) (hR : 0 < R) (hR_bound : ∀ y ∈ coneCap C v t, ‖y‖ ≤ R)
    {fseq : ℕ → Metric.sphere (0 : E) 1 → ℝ} {f₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hfseq_zero : ∀ j, (0 : E) ∉ coneWulffShape C ω (fseq j))
    (hf₀_zero : (0 : E) ∉ coneWulffShape C ω f₀)
    (hp_seq : ∀ j, (coneWulffShape C ω (fseq j) ∩ coneCap C v t₀).Nonempty)
    (hp₀ : (coneWulffShape C ω f₀ ∩ coneCap C v t₀).Nonempty)
    (hunif : ∀ δ > 0, ∀ᶠ j in atTop, ∀ u ∈ ω, |fseq j u - f₀ u| ≤ δ) :
    Tendsto
      (fun j ↦ hausdorffDist (coneWulffShape C ω (fseq j) ∩ coneCap C v t)
        (coneWulffShape C ω f₀ ∩ coneCap C v t))
      atTop (nhds 0) := by
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hη : 0 < t - t₀ := sub_pos.mpr ht₀
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ₁ : ℝ := a * (t - t₀) / (2 * ‖v‖)
  set δ₂ : ℝ := a * ε / 4
  set δ₃ : ℝ := (a * (t - t₀) / ‖v‖) * (ε / (8 * R)) ^ 2
  set δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_lt : δ * ‖v‖ < a * (t - t₀) := by
    have hle : δ ≤ δ₁ := min_le_left _ _
    have hmul : δ₁ * ‖v‖ = a * (t - t₀) / 2 := by dsimp [δ₁]; field_simp [hv_norm.ne']
    nlinarith
  have hterm₁ : Real.sqrt (δ * ‖v‖ / (a * (t - t₀))) * (2 * R) ≤ ε / 4 := by
    have hle : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hdiv : δ * ‖v‖ / (a * (t - t₀)) ≤ (ε / (8 * R)) ^ 2 := by
      have hcalc : δ₃ * ‖v‖ / (a * (t - t₀)) = (ε / (8 * R)) ^ 2 := by
        dsimp [δ₃]; field_simp [ha.ne', hη.ne', hv_norm.ne']
      calc δ * ‖v‖ / (a * (t - t₀)) ≤ δ₃ * ‖v‖ / (a * (t - t₀)) := by gcongr
        _ = (ε / (8 * R)) ^ 2 := hcalc
    have hsqrt : Real.sqrt (δ * ‖v‖ / (a * (t - t₀))) ≤ ε / (8 * R) :=
      (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
    calc Real.sqrt (δ * ‖v‖ / (a * (t - t₀))) * (2 * R) ≤ (ε / (8 * R)) * (2 * R) := by gcongr
      _ = ε / 4 := by field_simp [hR.ne']; ring
  have hterm₂ : δ / a ≤ ε / 4 := by
    have hle : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    calc δ / a ≤ δ₂ / a := by gcongr
      _ = ε / 4 := by dsimp [δ₂]; field_simp [ha.ne']
  obtain ⟨p₀, hp₀_mem⟩ := hp₀
  filter_upwards [hunif δ hδ] with j hj
  obtain ⟨pj, hpj_mem⟩ := hp_seq j
  have hhd_le : hausdorffDist (coneWulffShape C ω (fseq j) ∩ coneCap C v t)
      (coneWulffShape C ω f₀ ∩ coneCap C v t) ≤
      Real.sqrt (δ * ‖v‖ / (a * (t - t₀))) * (2 * R) + δ / a := by
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      exact exists_coneWulffShape_cap_dist_le ha ha_bound ht₀ hδ.le hδ_lt hR_bound
        (hfseq_zero j) hj hpj_mem hx
    · intro y hy
      have hj' : ∀ u ∈ ω, |f₀ u - fseq j u| ≤ δ := fun u hu ↦
        abs_sub_comm (fseq j u) (f₀ u) ▸ hj u hu
      obtain ⟨z, hz, hdist⟩ := exists_coneWulffShape_cap_dist_le ha ha_bound ht₀ hδ.le hδ_lt
        hR_bound hf₀_zero hj' hp₀_mem hy
      exact ⟨z, hz, dist_comm y z ▸ hdist⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]; linarith

variable [FiniteDimensional ℝ E]

/-- **Stability of $\omega$-truncation**: if `Kseq` converges to `K₀` as $C$-pseudo-cones and
`ω ⊆ omegaDualCone C` is nonempty and compact, then `coneTrunc C ω (Kseq j)` converges to
`coneTrunc C ω K₀`. -/
theorem tendstoPseudoCone_coneTrunc {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E))
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) :
    TendstoPseudoCone C v (fun j ↦ coneTrunc C ω (Kseq j)) (coneTrunc C ω K₀) := by
  obtain ⟨z₀, hz₀⟩ := hK₀.nonempty
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have := inner_pos_of_neg_mem_interior_polarCone_aux hv (hK₀.subset hz₀)
      (fun hz ↦ hK₀.zero_notMem (hz ▸ hz₀))
    simp [h0] at this
  obtain ⟨t₀, ht₀, hcap_seq, hcap₀, hhd⟩ := hlim
  obtain ⟨R₀, _, hR₀_bound⟩ := (isCompact_coneCap hv t₀).isBounded.exists_pos_norm_le
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hω_cpt hω_sub
  set t₁ : ℝ := max (t₀ + 1) ((R₀ / a + 1) * ‖v‖)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsupport_cap : ∀ {K : Set E}, IsCPseudoCone C K → (K ∩ coneCap C v t₀).Nonempty →
      ∀ u ∈ ω, ∃ y ∈ K ∩ coneCap C v t₁, ⟪u.val, y⟫ = pseudoSupportFun K u.val := by
    intro K hK ⟨q, hqK, hqCap⟩ u hu
    obtain ⟨y, hyK, hy_eq⟩ := exists_mem_inner_eq_pseudoSupportFun hK (hω_sub hu)
    have hlow : -R₀ ≤ pseudoSupportFun K u.val :=
      (by linarith [neg_norm_le_inner_sphere u q, hR₀_bound q hqCap] : -R₀ ≤ ⟪u.val, q⟫).trans
        (inner_le_pseudoSupportFun hK.subset (interior_subset (hω_sub hu)) hqK)
    have hy_norm : ‖y‖ ≤ R₀ / a := by
      have h1 := ha_bound y (hK.subset hyK) u hu
      rw [real_inner_comm, hy_eq] at h1
      exact (le_div_iff₀' ha).mpr (by linarith)
    have hy_v : ⟪y, v⟫ ≤ t₁ := by
      have hcs : ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v)
      have h2 : (R₀ / a + 1) * ‖v‖ ≤ t₁ := le_max_right _ _
      nlinarith [norm_nonneg v]
    exact ⟨y, ⟨hyK, hK.subset hyK, hy_v⟩, hy_eq⟩
  have hsup_diff : ∀ j, ∀ u ∈ ω,
      |absPseudoSupportFun (Kseq j) u.val - absPseudoSupportFun K₀ u.val| ≤
        hausdorffDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) := by
    intro j u hu
    set A : Set E := Kseq j ∩ coneCap C v t₁
    set B : Set E := K₀ ∩ coneCap C v t₁
    have hbdd : Bornology.IsBounded (coneCap C v t₁) := (isCompact_coneCap hv t₁).isBounded
    have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
      ((hcap_seq j).mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_lt_t₁.le)))
      (hcap₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v ht₀_lt_t₁.le)))
      (hbdd.subset Set.inter_subset_right) (hbdd.subset Set.inter_subset_right)
    rw [absPseudoSupportFun_def, absPseudoSupportFun_def, neg_sub_neg, abs_sub_comm, abs_sub_le_iff]
    constructor
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨x, hxA, hx_eq⟩ := hsupport_cap (hKseq j) (hcap_seq j) u hu
      obtain ⟨y, hyB, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hxA (lt_add_of_pos_right _ hε) hfin
      have hy_le := inner_le_pseudoSupportFun hK₀.subset (interior_subset (hω_sub hu)) hyB.1
      have hcs := inner_sphere_le_norm u (x - y)
      rw [inner_sub_right] at hcs; rw [dist_eq_norm] at hxy; linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, hyB, hy_eq⟩ := hsupport_cap hK₀ hcap₀ u hu
      obtain ⟨x, hxA, hxy⟩ :=
        exists_dist_lt_of_hausdorffDist_lt' hyB (lt_add_of_pos_right _ hε) hfin
      have hx_le := inner_le_pseudoSupportFun (hKseq j).subset (interior_subset (hω_sub hu)) hxA.1
      have hcs := inner_sphere_le_norm u (y - x)
      rw [inner_sub_right] at hcs; rw [dist_eq_norm, norm_sub_rev] at hxy; linarith
  have hω_pol : ∀ u ∈ ω, u.val ∈ polarCone C := fun u hu ↦ interior_subset (hω_sub hu)
  have hsub_seq : ∀ j, Kseq j ⊆ coneTrunc C ω (Kseq j) :=
    fun j ↦ subset_coneTrunc (hKseq j).subset hω_pol
  have hsub₀ : K₀ ⊆ coneTrunc C ω K₀ := subset_coneTrunc hK₀.subset hω_pol
  refine ⟨t₁, ht₀.trans ht₀_lt_t₁,
    fun j ↦ (hcap_seq j).mono
      (Set.inter_subset_inter (hsub_seq j) (coneCap_mono C v ht₀_lt_t₁.le)),
    hcap₀.mono (Set.inter_subset_inter hsub₀ (coneCap_mono C v ht₀_lt_t₁.le)),
    fun t ht ↦ ?_⟩
  obtain ⟨R, hR, hR_bound⟩ := (isCompact_coneCap hv t).isBounded.exists_pos_norm_le
  have hfun_eq : (fun j ↦ hausdorffDist (coneTrunc C ω (Kseq j) ∩ coneCap C v t)
      (coneTrunc C ω K₀ ∩ coneCap C v t)) =
      (fun j ↦ hausdorffDist
        (coneWulffShape C ω (fun u ↦ absPseudoSupportFun (Kseq j) u.val) ∩ coneCap C v t)
        (coneWulffShape C ω (fun u ↦ absPseudoSupportFun K₀ u.val) ∩ coneCap C v t)) := by
    ext j; rw [coneTrunc_eq_coneWulffShape, coneTrunc_eq_coneWulffShape]
  rw [hfun_eq]
  refine tendsto_hausdorffDist_coneWulffShape_inter_coneCap hv0 ha ha_bound
    (ht₀_lt_t₁.trans_le ht) hR hR_bound
    (fun j ↦ coneTrunc_eq_coneWulffShape C ω (Kseq j) ▸
      (isCPseudoCone_coneTrunc hω_ne hω_sub (hKseq j)).zero_notMem)
    (coneTrunc_eq_coneWulffShape C ω K₀ ▸ (isCPseudoCone_coneTrunc hω_ne hω_sub hK₀).zero_notMem)
    (fun j ↦ coneTrunc_eq_coneWulffShape C ω (Kseq j) ▸
      (hcap_seq j).mono (Set.inter_subset_inter_left _ (hsub_seq j)))
    (coneTrunc_eq_coneWulffShape C ω K₀ ▸ hcap₀.mono (Set.inter_subset_inter_left _ hsub₀))
    (fun δ hδ ↦ ?_)
  filter_upwards [(Metric.tendsto_nhds.mp (hhd t₁ ht₀_lt_t₁.le)) δ hδ] with j hj u hu
  have hj_lt : hausdorffDist (Kseq j ∩ coneCap C v t₁) (K₀ ∩ coneCap C v t₁) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  exact (hsup_diff j u hu).trans hj_lt.le

/-- **Continuity of cone Wulff shapes**: if positive continuous functions `hseq j` on a nonempty
compact set `ω ⊆ omegaDualCone C` converge uniformly on `ω` to a positive continuous function
`h₀`, then `coneWulffShape C ω (hseq j)` converges to `coneWulffShape C ω h₀` as
$C$-pseudo-cones. -/
theorem tendstoPseudoCone_coneWulffShape {C : ProperCone ℝ E} (hC : ∃ p ∈ C, p ≠ 0)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_ne : ω.Nonempty) (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C)
    {hseq : ℕ → Metric.sphere (0 : E) 1 → ℝ} {h₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hhseq_cont : ∀ j, ContinuousOn (hseq j) ω)
    (hhseq_pos : ∀ j, ∀ u ∈ ω, 0 < hseq j u)
    (hh₀_cont : ContinuousOn h₀ ω)
    (hh₀_pos : ∀ u ∈ ω, 0 < h₀ u)
    (hunif : TendstoUniformlyOn hseq h₀ atTop ω) :
    TendstoPseudoCone C v (fun j ↦ coneWulffShape C ω (hseq j)) (coneWulffShape C ω h₀) := by
  obtain ⟨q, hqC, hq0⟩ := hC
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have := inner_pos_of_neg_mem_interior_polarCone_aux hv hqC hq0; simp [h0] at this
  obtain ⟨a, ha, ha_bound⟩ :=
    exists_pos_mul_norm_le_neg_inner_of_isCompact_subset_omegaDualCone hω_cpt hω_sub
  obtain ⟨u₀, hu₀, h₀_max⟩ := hω_cpt.exists_isMaxOn hω_ne hh₀_cont
  have hM₀_pos : 0 < h₀ u₀ := hh₀_pos u₀ hu₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one)
  have hmax_seq : ∀ j, ∃ M : ℝ, ∀ u ∈ ω, hseq j u ≤ M := fun j ↦ by
    obtain ⟨uj, _, hmaxj⟩ := hω_cpt.exists_isMaxOn hω_ne (hhseq_cont j)
    exact ⟨hseq j uj, fun u hu ↦ hmaxj hu⟩
  choose Mseq hMseq using hmax_seq
  set M : ℝ := max (h₀ u₀ + 1)
    ((Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) Mseq)
  have hM_ge_base : h₀ u₀ + 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hM_h₀ : ∀ u ∈ ω, h₀ u ≤ M := fun u hu ↦ by
    have hle : h₀ u ≤ h₀ u₀ := h₀_max hu; linarith
  have hM_hseq : ∀ j, ∀ u ∈ ω, hseq j u ≤ M := by
    intro j u hu
    by_cases hj : j < N
    · exact (hMseq j u hu).trans
        ((Finset.le_sup' Mseq (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).trans
          (le_max_right _ _))
    · push Not at hj
      have hdist := hN j hj u hu; rw [Real.dist_eq, abs_lt] at hdist
      have hle : h₀ u ≤ h₀ u₀ := h₀_max hu; linarith
  have hq_norm : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set c : ℝ := M / (a * ‖q‖)
  have hc_pos : 0 < c := div_pos hM_pos (mul_pos ha hq_norm)
  set p : E := c • q
  have hpC : p ∈ C := C.smul_mem hqC hc_pos.le
  have hp_inner : ∀ u ∈ ω, ⟪p, u.val⟫ ≤ -M := fun u hu ↦ by
    dsimp [p]; rw [real_inner_smul_left]
    have h1 := ha_bound q hqC u hu
    have h2 : c * (a * ‖q‖) = M := by dsimp [c]; field_simp [ha.ne', hq_norm.ne']
    nlinarith
  have hp_wulff₀ : p ∈ coneWulffShape C ω h₀ :=
    mem_coneWulffShape.mpr ⟨hpC, fun u hu ↦ (hp_inner u hu).trans (neg_le_neg (hM_h₀ u hu))⟩
  have hp_wulff_seq : ∀ j, p ∈ coneWulffShape C ω (hseq j) := fun j ↦
    mem_coneWulffShape.mpr ⟨hpC, fun u hu ↦ (hp_inner u hu).trans (neg_le_neg (hM_hseq j u hu))⟩
  have hpv_pos : 0 < ⟪p, v⟫ :=
    inner_pos_of_neg_mem_interior_polarCone_aux hv hpC (smul_ne_zero hc_pos.ne' hq0)
  set t₀ : ℝ := ⟪p, v⟫ + 1
  refine ⟨t₀, by linarith,
    fun j ↦ ⟨p, hp_wulff_seq j, hpC, by dsimp [t₀]; linarith⟩,
    ⟨p, hp_wulff₀, hpC, by dsimp [t₀]; linarith⟩, fun t ht ↦ ?_⟩
  obtain ⟨R, hR, hR_bound⟩ := (isCompact_coneCap hv t).isBounded.exists_pos_norm_le
  refine tendsto_hausdorffDist_coneWulffShape_inter_coneCap hv0 ha ha_bound
    (show ⟪p, v⟫ < t by dsimp [t₀] at ht; linarith) hR hR_bound
    (fun j hmem ↦ by
      obtain ⟨u₁, hu₁⟩ := hω_ne
      have hle := (mem_coneWulffShape.mp hmem).2 u₁ hu₁
      rw [inner_zero_left] at hle; linarith [hhseq_pos j u₁ hu₁])
    (fun hmem ↦ by
      obtain ⟨u₁, hu₁⟩ := hω_ne
      have hle := (mem_coneWulffShape.mp hmem).2 u₁ hu₁
      rw [inner_zero_left] at hle; linarith [hh₀_pos u₁ hu₁])
    (fun j ↦ ⟨p, hp_wulff_seq j, hpC, le_rfl⟩) ⟨p, hp_wulff₀, hpC, le_rfl⟩ (fun δ hδ ↦ ?_)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ] with j hj u hu
  have h1 := hj u hu; rw [Real.dist_eq, abs_sub_comm] at h1; exact h1.le

end ConvergenceStability

/-! ### Section 6: Boundary localization for truncations -/

section BoundaryLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mem_frontier_iff_mem_of_mem_pseudoSupportHyperplane [CompleteSpace E]
    {C : ProperCone ℝ E} {L : Set E} (hL : IsCPseudoCone C L)
    {u : Metric.sphere (0 : E) 1} (hu_pol : u.val ∈ polarCone C) {y : E}
    (hyH : y ∈ pseudoSupportHyperplane L u.val) : y ∈ frontier L ↔ y ∈ L := by
  refine ⟨fun hy ↦ hL.isClosed.frontier_subset hy, fun hy ↦ ⟨subset_closure hy, fun hy_int ↦ ?_⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  have hzL : y + (r / 2) • u.val ∈ L := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr).le, mem_sphere_zero_iff_norm.mp u.property, mul_one];
          linarith)
  have hle : ⟪u.val, y + (r / 2) • u.val⟫ ≤ pseudoSupportFun L u.val :=
    inner_le_pseudoSupportFun hL.subset hu_pol hzL
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp u.property, real_inner_comm, mem_pseudoSupportHyperplane.mp hyH]
        at hle
  linarith

/-- **Boundary localization for truncations**: if `K` is a $C$-pseudo-cone and `ω ⊆ interior β`
with `β ⊆ omegaDualCone C`, then the reverse spherical image of `ω` with respect to `K` coincides
with that of its `β`-truncation `coneTrunc C β K`. -/
theorem revSphericalImage_coneTrunc_eq [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {ω β : Set (Metric.sphere (0 : E) 1)}
    (hβ_sub : β ⊆ omegaDualCone C) (hω_sub : ω ⊆ interior β) :
    {y ∈ frontier K | ∃ u ∈ ω, y ∈ pseudoSupportHyperplane K u.val} =
      {y ∈ frontier (coneTrunc C β K) |
        ∃ u ∈ ω, y ∈ pseudoSupportHyperplane (coneTrunc C β K) u.val} := by
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · simp
  have hβ_ne : β.Nonempty := hω_ne.mono (hω_sub.trans interior_subset)
  have hβ_pol : ∀ u ∈ β, u.val ∈ polarCone C := fun u hu ↦ interior_subset (hβ_sub hu)
  have hL : IsCPseudoCone C (coneTrunc C β K) := isCPseudoCone_coneTrunc hβ_ne hβ_sub hK
  ext y; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy_fr, u, huω, hyH⟩
    have huβ : u ∈ β := interior_subset (hω_sub huω)
    have hyH_L : y ∈ pseudoSupportHyperplane (coneTrunc C β K) u.val := by
      rw [mem_pseudoSupportHyperplane,
        pseudoSupportFun_coneTrunc_eq hK.nonempty hK.subset hβ_pol huβ]
      exact mem_pseudoSupportHyperplane.mp hyH
    exact ⟨(mem_frontier_iff_mem_of_mem_pseudoSupportHyperplane hL (hβ_pol u huβ) hyH_L).mpr
      (subset_coneTrunc hK.subset hβ_pol (hK.isClosed.frontier_subset hy_fr)), u, huω, hyH_L⟩
  · rintro ⟨hy_fr, u, huω, hyH_L⟩
    have hu_int : u ∈ interior β := hω_sub huω
    have huβ : u ∈ β := interior_subset hu_int
    have hyL : y ∈ coneTrunc C β K := hL.isClosed.frontier_subset hy_fr
    have hyH_K : y ∈ pseudoSupportHyperplane K u.val := by
      rw [mem_pseudoSupportHyperplane]
      have h := mem_pseudoSupportHyperplane.mp hyH_L
      rwa [pseudoSupportFun_coneTrunc_eq hK.nonempty hK.subset hβ_pol huβ] at h
    have hyK : y ∈ K := by
      by_contra hyK
      obtain ⟨f, γ, hKf, hγy⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hyK
      set w : E := (InnerProductSpace.toDual ℝ E).symm f
      have hwK : ∀ z ∈ K, ⟪w, z⟫ < γ := fun z hz ↦ by simpa [w] using hKf z hz
      have hwy : γ < ⟪w, y⟫ := by simpa [w] using hγy
      let g : ℝ → E := fun t ↦ u.val + t • w
      have hg_cont : Continuous g := by fun_prop
      have hg0 : g 0 = u.val := by simp [g]
      have hnorm0 : ‖g 0‖ = 1 := by simp [hg0, mem_sphere_zero_iff_norm.mp u.property]
      have hev_ne : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≠ 0 := by
        filter_upwards [hg_cont.norm.continuousAt.eventually
          (Ioi_mem_nhds (by change (0 : ℝ) < ‖g 0‖; linarith [hnorm0]))] with t ht h0
        simp [h0] at ht
      obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := β))
      have huU : u.val ∈ U := by change u ∈ Subtype.val ⁻¹' U; rwa [hU_eq]
      have hunit_cont : ContinuousAt (fun t : ℝ ↦ ‖g t‖⁻¹ • g t) 0 :=
        (hg_cont.norm.continuousAt.inv₀ (by linarith [hnorm0])).smul hg_cont.continuousAt
      have hev_U : ∀ᶠ t in 𝓝 (0 : ℝ), ‖g t‖⁻¹ • g t ∈ U :=
        hunit_cont.eventually (hU_open.mem_nhds (by simpa [hg0, hnorm0] using huU))
      obtain ⟨ε, ⟨hε_ne, hε_U⟩, hε_pos⟩ :=
        (((hev_ne.and hev_U).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hε_norm_pos : 0 < ‖g ε‖ := norm_pos_iff.mpr hε_ne
      let u' : Metric.sphere (0 : E) 1 := ⟨‖g ε‖⁻¹ • g ε, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε_norm_pos.le),
          inv_mul_cancel₀ hε_norm_pos.ne']⟩
      have hu'_β : u' ∈ β := interior_subset (show u' ∈ interior β from hU_eq ▸ hε_U)
      have hsupp_le : pseudoSupportFun K u'.val ≤
          ‖g ε‖⁻¹ * (pseudoSupportFun K u.val + ε * γ) := by
        refine (pseudoSupportFun_le_iff hK.nonempty hK.subset (hβ_pol u' hu'_β)).mpr fun z hz ↦ ?_
        dsimp [u', g]; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
        have h1 : ⟪u.val, z⟫ ≤ pseudoSupportFun K u.val :=
          inner_le_pseudoSupportFun hK.subset (hβ_pol u huβ) hz
        have h2 : ε * ⟪w, z⟫ ≤ ε * γ := mul_le_mul_of_nonneg_left (hwK z hz).le hε_pos.le
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε_norm_pos.le)
      have hy_inner : ⟪y, u'.val⟫ = ‖g ε‖⁻¹ * (pseudoSupportFun K u.val + ε * ⟪w, y⟫) := by
        rw [real_inner_comm]; dsimp [u', g]
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
          real_inner_comm y u.val, mem_pseudoSupportHyperplane.mp hyH_K]
      have hy_le : ⟪y, u'.val⟫ ≤ pseudoSupportFun K u'.val := (mem_coneTrunc.mp hyL).2 u' hu'_β
      have hstrict : ‖g ε‖⁻¹ * (pseudoSupportFun K u.val + ε * γ) <
          ‖g ε‖⁻¹ * (pseudoSupportFun K u.val + ε * ⟪w, y⟫) :=
        mul_lt_mul_of_pos_left (by nlinarith) (inv_pos.mpr hε_norm_pos)
      linarith
    exact ⟨(mem_frontier_iff_mem_of_mem_pseudoSupportHyperplane hK (hβ_pol u huβ) hyH_K).mpr hyK,
      u, huω, hyH_K⟩

end BoundaryLocalization

/-! ### Section 7: Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoWitnesses

/-- The diagonal unit vector $(-\tfrac{1}{\sqrt{2}}, -\tfrac{1}{\sqrt{2}})$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def negDiagUnitFinTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change Real.sqrt ((-(Real.sqrt 2)⁻¹) ^ 2 + (-(Real.sqrt 2)⁻¹) ^ 2) = 1
    rw [neg_sq, hsq]; norm_num⟩

/-- Definitional unfolding of `Convex.negDiagUnitFinTwo`. -/
theorem negDiagUnitFinTwo_def :
    (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := rfl

private lemma inner_negDiagUnitFinTwo (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2))⟫ = -(Real.sqrt 2)⁻¹ * (y 0 + y 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) 0 * y 0 +
      (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) 1 * y 1 = -(Real.sqrt 2)⁻¹ * (y 0 + y 1)
  have h0 : (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) 0 = -(Real.sqrt 2)⁻¹ := rfl
  have h1 : (negDiagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) 1 = -(Real.sqrt 2)⁻¹ := rfl
  rw [h0, h1]; ring

/-- `negDiagUnitFinTwo` lies in `omegaDualCone nonnegQuadrantFinTwo`. -/
theorem mem_omegaDualCone_negDiagUnitFinTwo :
    negDiagUnitFinTwo ∈ omegaDualCone nonnegQuadrantFinTwo := by
  rw [mem_omegaDualCone, interior_polarCone_iff]
  intro y hy hy0
  rw [real_inner_comm, inner_negDiagUnitFinTwo]
  have hpos_sum : 0 < y 0 + y 1 := by
    rcases eq_or_lt_of_le hy.1 with h0 | h0
    · rcases eq_or_lt_of_le hy.2 with h1 | h1
      · exfalso; apply hy0; ext i; fin_cases i
        · exact h0.symm
        · exact h1.symm
      · linarith
    · linarith [hy.2]
  have hinv : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  nlinarith

/-- The cone Wulff shape of the constant function `1` on `{negDiagUnitFinTwo}` in
`nonnegQuadrantFinTwo`. -/
noncomputable def diagWulffFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  coneWulffShape nonnegQuadrantFinTwo {negDiagUnitFinTwo} (fun _ ↦ 1)

/-- Definitional unfolding of `Convex.diagWulffFinTwo`. -/
theorem diagWulffFinTwo_def :
    diagWulffFinTwo = coneWulffShape nonnegQuadrantFinTwo {negDiagUnitFinTwo} (fun _ ↦ 1) := rfl

/-- Positive witness: `diagWulffFinTwo` is `nonnegQuadrantFinTwo`-determined by
`{negDiagUnitFinTwo}`. -/
theorem isCDetermined_diagWulffFinTwo :
    IsCDetermined nonnegQuadrantFinTwo {negDiagUnitFinTwo} diagWulffFinTwo := by
  have hC : ∃ p ∈ nonnegQuadrantFinTwo, p ≠ 0 := by
    let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    refine ⟨p, ⟨by change (0 : ℝ) ≤ 1; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩, fun h0 ↦ ?_⟩
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    change (1 : ℝ) = 0 at this; norm_num at this
  exact isCDetermined_coneWulffShape hC (Set.singleton_nonempty _) isCompact_singleton
    (Set.singleton_subset_iff.mpr mem_omegaDualCone_negDiagUnitFinTwo)
    continuousOn_const (fun _ _ ↦ zero_lt_one)

/-- Negative witness: `shiftedQuadrantFinTwo` is a `nonnegQuadrantFinTwo`-pseudo-cone that is not
`nonnegQuadrantFinTwo`-determined by `{negDiagUnitFinTwo}`. -/
theorem not_isCDetermined_shiftedQuadrantFinTwo :
    ¬ IsCDetermined nonnegQuadrantFinTwo {negDiagUnitFinTwo} shiftedQuadrantFinTwo := by
  intro hdet
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hp : p ∈ shiftedQuadrantFinTwo :=
    mem_shiftedQuadrantFinTwo.mpr ⟨by change (1 : ℝ) ≤ 1; norm_num, by change (1 : ℝ) ≤ 1; norm_num⟩
  have hsup_ge : -(Real.sqrt 2)⁻¹ * 2 ≤
      pseudoSupportFun shiftedQuadrantFinTwo negDiagUnitFinTwo.val := by
    have h1 := inner_le_pseudoSupportFun isCPseudoCone_shiftedQuadrantFinTwo.subset
      (interior_subset mem_omegaDualCone_negDiagUnitFinTwo) hp
    rw [real_inner_comm, inner_negDiagUnitFinTwo] at h1
    have hp0 : p 0 = 1 := rfl; have hp1 : p 1 = 1 := rfl; rw [hp0, hp1] at h1; linarith
  let z : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
  have hz_trunc : z ∈ coneTrunc nonnegQuadrantFinTwo {negDiagUnitFinTwo} shiftedQuadrantFinTwo := by
    rw [mem_coneTrunc]
    refine ⟨⟨by change (0 : ℝ) ≤ 2; norm_num, by change (0 : ℝ) ≤ 0; norm_num⟩, fun u hu ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hu, inner_negDiagUnitFinTwo]
    have hz0 : z 0 = 2 := rfl; have hz1 : z 1 = 0 := rfl; rw [hz0, hz1]; linarith
  have hz1 : 1 ≤ z 1 := (mem_shiftedQuadrantFinTwo.mp (hdet.eq_coneTrunc.symm ▸ hz_trunc)).2
  have hz1_eq : z 1 = 0 := rfl; linarith

/-- Negative sharpness witness: the cone Wulff shape of the zero function contains `0` and
therefore fails to be a $C$-pseudo-cone. -/
theorem not_isCPseudoCone_coneWulffShape_zero_finTwo :
    ¬ IsCPseudoCone nonnegQuadrantFinTwo
      (coneWulffShape nonnegQuadrantFinTwo {negDiagUnitFinTwo} (fun _ ↦ 0)) := fun h ↦
  h.zero_notMem (mem_coneWulffShape.mpr ⟨nonnegQuadrantFinTwo.zero_mem, fun _ _ ↦ by simp⟩)

end EuclideanFinTwoWitnesses

end Convex
