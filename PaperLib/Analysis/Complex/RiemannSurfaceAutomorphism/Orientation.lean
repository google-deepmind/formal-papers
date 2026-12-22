module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Cover
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Morse.Generic.Relative

/-!
# Canonical Riemann Surface Orientations, Punctured Finite-CW Models, and Homological Degree Bridges

Constructs the canonical homological orientation `homologicalOrientation` on every Hausdorff
`1`-dimensional complex manifold (`C¹` Riemann surface), establishes finite CW type for compact
boundaryless smooth manifolds punctured at finitely many points (and hence for compact Riemann
surfaces and their finite punctures, yielding unconditional topological Riemann--Hurwitz and
Euler--Poincaré `χ = 2 - b₁` formulas), and bridges homological mapping degree and orientation
pullback `TauCeti.HomologicalOrientation.comap` with analytic degree of finite holomorphic maps
(`+1` per sheet) and orientation reversal (`deg = -1`) of anti-holomorphic involutions and
homeomorphisms.

## Main declarations

Under `namespace PaperLib.Analysis.Complex.RiemannSurface`:

* `HomologicalOrientation.ne_neg`, `HomologicalOrientation.localIndex_comap_homeomorph`,
  `HomologicalOrientation.comap_eq_of_forall_localIndex_eq_one`,
  `HomologicalOrientation.comap_eq_neg_of_forall_localIndex_eq_neg_one`,
  `HomologicalOrientation.degree_comap_homeomorph`,
  `HomologicalOrientation.comap_eq_iff_degree_eq_one`,
  `HomologicalOrientation.comap_eq_neg_iff_degree_eq_neg_one`: pointwise local-index and global
  mapping-degree characterizations of `TauCeti.HomologicalOrientation.comap` along homeomorphisms.
* `finiteCWType_compl_of_isManifold`: deleting any finite subset from a compact Hausdorff smooth
  boundaryless manifold leaves a space of `TauCeti.FiniteCWType`.
* `finiteCWType`, `finiteCWType_compl_of_finite`,
  `eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree`: unconditional finite CW models for
  compact Riemann surfaces and their finite punctures, and the resulting unconditional
  Riemann--Hurwitz Euler characteristic formula.
* `homologicalOrientation`, `homologicalOrientation_apply`,
  `eulerChar_eq_two_sub_finrank_singularHomology_one`: canonical `HomologicalOrientation S ℂ 2`
  induced by the holomorphic atlas (`Complex.orientation` in every chart) and unconditional
  `χ(S) = 2 - b₁(S; ℚ)` on compact connected Riemann surfaces.
* `localIndex_eq_one_of_localMultiplicity_eq_one`, `homologicalOrientation_comap_diffeomorph`,
  `homologicalOrientation_degree_finiteHolomorphicMap`: unramified local index `+1`, orientation
  preservation under biholomorphisms, and equality between homological degree and analytic
  `TauCeti.RiemannSurface.degree`.
* `IsAntiholomorphicAt`, `IsAntiholomorphic`, `homologicalOrientation_comap_of_isAntiholomorphic`,
  `homologicalOrientation_degree_of_isAntiholomorphic`, `isAntiholomorphic_onePointCongr_conjCLE`,
  `homologicalOrientation_comap_onePointCongr_conjCLE`,
  `homologicalOrientation_degree_onePointCongr_conjCLE`: chart-independent anti-holomorphic maps,
  orientation reversal (`comap = -o`) and degree `-1`, and benchmark evaluation on complex
  conjugation of `OnePoint ℂ`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Complex.RiemannSurface

open CategoryTheory Filter Function Metric Module Set TauCeti TauCeti.RiemannSurface Topology
open scoped Manifold ContDiff

/-! ### Section 1: Homological Orientation Pullback vs Mapping Degree for Homeomorphisms -/

namespace HomologicalOrientation

open TauCeti.HomologicalOrientation

section HomeomorphDegree

variable {M N E : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [ChartedSpace E N] {n : ℕ}

/-- A homological orientation on a nonempty `n`-manifold never equals its own negation. -/
theorem ne_neg [Nonempty M] (o : TauCeti.HomologicalOrientation M E n) (hE : finrank ℝ E = n) :
    o ≠ -o := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx0 : (o x).val = -((o x).val) := congrArg Subtype.val (DFunLike.congr_fun h x)
  have hx : (1 : ℤ) • (o x).val = (-1 : ℤ) • (o x).val := by
    rw [one_zsmul, neg_one_zsmul]
    exact hx0
  exact absurd (o.zsmul_left_injective hE x hx) (by decide)

/-- Pulling back `o'` along a homeomorphism `h : M ≃ₜ N` makes `h` have local index `1`
everywhere. -/
theorem localIndex_comap_homeomorph (o' : TauCeti.HomologicalOrientation N E n)
    (hE : finrank ℝ E = n) (h : M ≃ₜ N) (x : M) :
    (o'.comap h.isOpenEmbedding).localIndex o' ⟨h, h.continuous⟩ x = 1 := by
  refine ((o'.comap h.isOpenEmbedding).localIndex_eq_iff o' hE ⟨h, h.continuous⟩ rfl isOpen_univ
    (mem_univ x) (fun z _ hz ↦ h.injective hz)).2 ?_
  rw [one_zsmul]
  have hemb := h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hcomp :
      ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, mem_univ x⟩ n).symm
        ((o'.comap h.isOpenEmbedding) x)) =
      (hemb.localOrientationEquiv ⟨x, mem_univ x⟩ n).symm (o' (h x)) := by
    apply (hemb.localOrientationEquiv ⟨x, mem_univ x⟩ n).injective
    rw [Equiv.apply_symm_apply,
      ← IsOpenEmbedding.localOrientationEquiv_trans isOpen_univ.isOpenEmbedding_subtypeVal
        h.isOpenEmbedding,
      Equiv.trans_apply, Equiv.apply_symm_apply, localOrientationEquiv_comap_apply]
  rw [hcomp]
  exact hemb.localHomologyMap_localOrientationEquiv_symm ⟨x, mem_univ x⟩ (o' (h x)) _

/-- If a homeomorphism `h : M ≃ₜ N` has local index `1` at every point with respect to `o` and
`o'`, then `o'.comap h.isOpenEmbedding = o` (without connectedness or compactness). -/
theorem comap_eq_of_forall_localIndex_eq_one
    (o : TauCeti.HomologicalOrientation M E n) (o' : TauCeti.HomologicalOrientation N E n)
    (hE : finrank ℝ E = n) (h : M ≃ₜ N)
    (hidx : ∀ x : M, o.localIndex o' ⟨h, h.continuous⟩ x = 1) :
    o'.comap h.isOpenEmbedding = o := by
  ext x : 1
  apply Subtype.ext
  let o₁ := o'.comap h.isOpenEmbedding
  obtain ⟨c, hc⟩ := (isLocalOrientation_iff _ _ _).1 (o₁ x).property (o x).val
  have hfib : ∀ z ∈ (univ : Set M), (⟨h, h.continuous⟩ : C(M, N)) z = h x → z = x :=
    fun z _ hz ↦ h.injective hz
  have h1 := (o₁.localIndex_eq_iff o' hE ⟨h, h.continuous⟩ rfl isOpen_univ (mem_univ x) hfib).1
    (localIndex_comap_homeomorph o' hE h x)
  have h2 := (o.localIndex_eq_iff o' hE ⟨h, h.continuous⟩ rfl isOpen_univ (mem_univ x) hfib).1
    (hidx x)
  have hiso_smul :
      ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, mem_univ x⟩ n).symm
        (o x)).val =
      c • ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, mem_univ x⟩ n).symm
        (o₁ x)).val := by
    rw [IsOpenEmbedding.coe_localOrientationEquiv_symm,
      IsOpenEmbedding.coe_localOrientationEquiv_symm, ← hc, map_zsmul]
  rw [hiso_smul, map_zsmul, h1, one_zsmul] at h2
  have hc1 : c = 1 := o'.zsmul_left_injective hE ((⟨h, h.continuous⟩ : C(M, N)) x)
    (h2.trans (one_zsmul _).symm)
  rw [← hc, hc1, one_zsmul]

/-- If a homeomorphism `h : M ≃ₜ N` has local index `-1` at every point with respect to `o` and
`o'`, then `o'.comap h.isOpenEmbedding = -o` (without connectedness or compactness). -/
theorem comap_eq_neg_of_forall_localIndex_eq_neg_one
    (o : TauCeti.HomologicalOrientation M E n) (o' : TauCeti.HomologicalOrientation N E n)
    (hE : finrank ℝ E = n) (h : M ≃ₜ N)
    (hidx : ∀ x : M, o.localIndex o' ⟨h, h.continuous⟩ x = -1) :
    o'.comap h.isOpenEmbedding = -o := by
  refine comap_eq_of_forall_localIndex_eq_one (-o) o' hE h fun x ↦ ?_
  rw [o.localIndex_neg_left o' hE ⟨h, h.continuous⟩ x, hidx x, neg_neg]

/-- Pulling back `o'` along a homeomorphism `h : M ≃ₜ N` onto a nonempty preconnected manifold
gives homological mapping degree `1`. -/
theorem degree_comap_homeomorph [Nonempty M] [PreconnectedSpace N]
    (o' : TauCeti.HomologicalOrientation N E n) (hE : finrank ℝ E = n) (h : M ≃ₜ N) :
    (o'.comap h.isOpenEmbedding).degree o' hE ⟨h, h.continuous⟩ = 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hfib : (⟨h, h.continuous⟩ : C(M, N)) ⁻¹' {h x} = {x} := by
    ext z; simp [h.injective.eq_iff]
  rw [← (o'.comap h.isOpenEmbedding).localDegree_eq_degree o' hE hE h.isProperMap (h x),
    (o'.comap h.isOpenEmbedding).localDegree_eq_localIndex o' hE hE ⟨h, h.continuous⟩ hfib,
    localIndex_comap_homeomorph o' hE h x]

/-- For a homeomorphism `h : M ≃ₜ N` out of a connected manifold `M`, the pulled-back orientation
`o'.comap h.isOpenEmbedding` agrees with `o` if and only if `h` has homological degree `1`. -/
theorem comap_eq_iff_degree_eq_one [ConnectedSpace M]
    (o : TauCeti.HomologicalOrientation M E n) (o' : TauCeti.HomologicalOrientation N E n)
    (hE : finrank ℝ E = n) (h : M ≃ₜ N) :
    o'.comap h.isOpenEmbedding = o ↔ o.degree o' hE ⟨h, h.continuous⟩ = 1 := by
  have : ConnectedSpace N := h.surjective.connectedSpace h.continuous
  constructor
  · rintro rfl
    exact degree_comap_homeomorph o' hE h
  · intro hdeg
    rcases o.eq_or_eq_neg hE (o'.comap h.isOpenEmbedding) with heq | heq
    · exact heq
    · exfalso
      have hneg : (o'.comap h.isOpenEmbedding).degree o' hE ⟨h, h.continuous⟩ = -1 := by
        rw [heq, degree_neg_left o o' hE hE, hdeg]
      rw [degree_comap_homeomorph o' hE h] at hneg
      omega

/-- For a homeomorphism `h : M ≃ₜ N` out of a connected manifold `M`, the pulled-back orientation
`o'.comap h.isOpenEmbedding` equals `-o` if and only if `h` has homological degree `-1`. -/
theorem comap_eq_neg_iff_degree_eq_neg_one [ConnectedSpace M]
    (o : TauCeti.HomologicalOrientation M E n) (o' : TauCeti.HomologicalOrientation N E n)
    (hE : finrank ℝ E = n) (h : M ≃ₜ N) :
    o'.comap h.isOpenEmbedding = -o ↔ o.degree o' hE ⟨h, h.continuous⟩ = -1 := by
  rw [(comap_eq_iff_degree_eq_one (-o) o' hE h).trans ?_]
  rw [degree_neg_left o o' hE hE, neg_eq_iff_eq_neg]

end HomeomorphDegree

end HomologicalOrientation

/-! ### Section 2: Finite-CW Type of Compact Smooth Manifolds Punctured at Finite Sets -/

section PuncturedFiniteCW

section ModelQuadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def capModel (c z : E) : ℝ := 1 - ‖z - c‖ ^ 2

private theorem contDiff_capModel (c : E) : ContDiff ℝ ∞ (capModel c) :=
  contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)

private theorem hasFDerivAt_capModel (c z : E) :
    HasFDerivAt (capModel c) (-(2 : ℝ) • innerSL ℝ (z - c)) z := by
  unfold capModel
  have h1 : HasFDerivAt (fun w : E ↦ w - c) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const c
  have h2 : HasFDerivAt (fun w : E ↦ ‖w - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - c)) z := by
    have hc := (hasFDerivAt_id (z - c)).norm_sq.comp z h1
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, two_smul] using hc
  simpa [neg_smul] using h2.const_sub 1

private theorem fderiv_capModel_ne_zero {c z : E} (hz : z ≠ c) :
    fderiv ℝ (capModel c) z ≠ 0 := by
  rw [(hasFDerivAt_capModel c z).fderiv]
  intro h0
  have hv := ContinuousLinearMap.ext_iff.1 h0 (z - c)
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
    zero_apply] at hv
  have hpos : 0 < ‖z - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hz))
  linarith

private theorem isNondegenerateCriticalPoint_capModel [CompleteSpace E] (c : E) :
    IsNondegenerateCriticalPoint (capModel c) c := by
  have hsymm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip = innerSL ℝ := by
    ext u v; exact real_inner_comm u v
  have hinv : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).IsInvertible :=
    ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv, rfl⟩
  have h0 : IsNondegenerateCriticalPoint (fun w : E ↦ ‖w‖ ^ 2) 0 := by
    have h := ContinuousLinearMap.isNondegenerateCriticalPoint_apply_self_of_flip_eq_self
      (innerSL ℝ) hsymm hinv
    have hfun : (fun z : E ↦ (innerSL ℝ z) z) = fun w : E ↦ ‖w‖ ^ 2 := by
      funext w; exact real_inner_self_eq_norm_sq w
    rwa [← hfun]
  have hneg : IsNondegenerateCriticalPoint (-fun w : E ↦ ‖w‖ ^ 2) ((fun z : E ↦ z - c) c) := by
    simpa only [sub_self] using h0.neg
  have htr : HasFDerivAt (fun z : E ↦ z - c) (ContinuousLinearMap.id ℝ E) c :=
    (hasFDerivAt_id c).sub_const c
  have hsub : IsNondegenerateCriticalPoint (fun z : E ↦ -‖z - c‖ ^ 2) c := by
    have hc := hneg.comp (φ := fun z : E ↦ z - c)
      ((contDiff_id.sub contDiff_const).contDiffAt)
      (by rw [htr.fderiv]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩)
    simpa [Function.comp_def] using hc
  have hadd := (isNondegenerateCriticalPoint_add_const_iff (f := fun z : E ↦ -‖z - c‖ ^ 2)
    (x := c) 1).2 hsub
  refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [capModel]; ring

end ModelQuadratic

universe u

section IsolatingCaps

open scoped unitInterval

private theorem exists_isolatingCaps {E : Type*} [NormedAddCommGroup E] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {B : Set M}
    (hB : B.Finite) (hBne : B.Nonempty) :
    ∃ (W : M → Set M) (δ : ℝ),
      (∀ x, x ∈ W x ∧ IsOpen (W x)) ∧ B.PairwiseDisjoint W ∧ 0 < δ ∧ 3 * δ ≤ 1 ∧
      (∀ b : B, closedBall (chartAt E (b : M) b) (3 * δ) ⊆ (chartAt E (b : M)).target) ∧
      (∀ b : B, (chartAt E (b : M)).symm '' closedBall (chartAt E (b : M) b) (3 * δ) ⊆ W b) := by
  classical
  have := hB.to_subtype
  let := Fintype.ofFinite B
  have : Nonempty B := hBne.to_subtype
  obtain ⟨b₀⟩ := hBne.to_subtype
  obtain ⟨W, hW, hWd⟩ := hB.t2_separation
  have hrad (b : B) : ∃ r > 0, r ≤ 1 / 2 ∧ ball (chartAt E (b : M) b) (2 * r) ⊆
      (chartAt E (b : M)).target ∩ (chartAt E (b : M)).symm ⁻¹' W b := by
    obtain ⟨ε, hε, hεW⟩ := isOpen_iff.1 ((chartAt E (b : M)).isOpen_inter_preimage_symm (hW b).2)
      (chartAt E (b : M) b) ⟨(chartAt E (b : M)).map_source (mem_chart_source E _), by
        simpa [(chartAt E (b : M)).left_inv (mem_chart_source E _)] using (hW b).1⟩
    exact ⟨min (ε / 4) (1 / 2), by positivity, min_le_right _ _, fun z hz ↦
      hεW (ball_subset_ball (by linarith [min_le_left (ε / 4) (1 / 2)]) hz)⟩
  choose r hr₀ hr_half hrW using hrad
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff _).2 fun b _ ↦ hr₀ b
  have hrMin_le (b : B) : rMin ≤ r b := Finset.inf'_le r (Finset.mem_univ b)
  let δ : ℝ := rMin / 4
  have hδ : 0 < δ := by positivity
  have h3δ_lt (b : B) : 3 * δ < 2 * r b := by dsimp [δ]; linarith [hrMin_le b]
  refine ⟨W, δ, hW, hWd, hδ, by dsimp [δ]; linarith [hrMin_le b₀, hr_half b₀],
    fun b z hz ↦ (hrW b (closedBall_subset_ball (h3δ_lt b) hz)).1, ?_⟩
  rintro b _ ⟨z, hz, rfl⟩
  exact (hrW b (closedBall_subset_ball (h3δ_lt b) hz)).2

private abbrev capCenter (E : Type*) [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] {B : Set M} (b : B) : E := chartAt E (b : M) b

private abbrev ballM (E : Type*) [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] {B : Set M} (b : B) (s : ℝ) : Set M :=
  (chartAt E (b : M)).symm '' ball (capCenter E b) s

private abbrev cballM (E : Type*) [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] {B : Set M} (b : B) (s : ℝ) : Set M :=
  (chartAt E (b : M)).symm '' closedBall (capCenter E b) s

private abbrev capC (E : Type*) [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] (B : Set M) (δ : ℝ) : Set M := ⋃ b : B, cballM E b (δ / 2)

private abbrev capV (E : Type*) [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] (B : Set M) (δ : ℝ) : Set M := ⋃ b : B, ballM E b (2 * δ)

private abbrev capU₃ (E : Type*) [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] (B : Set M) (δ : ℝ) : Set M := ⋃ b : B, ballM E b (δ / 3)

private abbrev capUIn (E : Type*) [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] {B : Set M} (b : B) (δ : ℝ) : Set M := ballM E b δ \ {(b : M)}

private theorem isOpen_ballM {E : Type*} [NormedAddCommGroup E] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] {B : Set M} {δ : ℝ}
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (b : B) {s : ℝ} (hs : s ≤ 3 * δ) : IsOpen (ballM E b s) :=
  (chartAt E (b : M)).isOpen_image_symm_of_subset_target isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall hs)).trans (hK_sub_tgt b))

private theorem isClosed_cballM {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] {B : Set M} {δ : ℝ}
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (b : B) {s : ℝ} (hs : s ≤ 3 * δ) : IsClosed (cballM E b s) :=
  ((isCompact_closedBall (capCenter E b) s).image_of_continuousOn
    ((chartAt E (b : M)).continuousOn_symm.mono
      ((closedBall_subset_closedBall hs).trans (hK_sub_tgt b)))).isClosed

private theorem exists_bumpCapSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {B : Set M} [Finite B] {W : M → Set M} {δ : ℝ}
    (hWd : B.PairwiseDisjoint W) (hδ : 0 < δ) (h3δ_le_one : 3 * δ ≤ 1)
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (hK_sub_W : ∀ b : B, cballM E b (3 * δ) ⊆ W b) :
    ∃ f₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯,
      (∀ (b : B) {x : M}, x ∈ ballM E b (2 * δ) →
        f₀ x = capModel (capCenter E b) (chartAt E (b : M) x)) ∧
      (∀ {x : M}, x ∉ capC E B δ → f₀ x ≤ 1 - (δ / 2) ^ 2) ∧
      (∀ {b : B} {x : M}, x ∈ ballM E b (2 * δ) → x ≠ b → mvfderiv 𝓘(ℝ, E) f₀ x ≠ 0) ∧
      IsMorseOn 𝓘(ℝ, E) f₀ (capV E B δ) := by
  classical
  let := Fintype.ofFinite B
  let χ (b : B) : ContDiffBump (capCenter E b) := ⟨2 * δ, 3 * δ, by positivity, by linarith⟩
  let term (b : B) (x : M) : ℝ :=
    if x ∈ (chartAt E (b : M)).source then
      χ b (chartAt E (b : M) x) * capModel (capCenter E b) (chartAt E (b : M) x) else 0
  have hterm_zero_of_notMem (b : B) {x : M} (hx : x ∉ cballM E b (3 * δ)) : term b x = 0 := by
    dsimp only [term]; split_ifs with hxs
    · suffices χ b (chartAt E (b : M) x) = 0 by rw [this, zero_mul]
      apply (χ b).zero_of_le_dist; by_contra hlt; push Not at hlt
      exact hx ⟨chartAt E (b : M) x, mem_closedBall.2 hlt.le, (chartAt E (b : M)).left_inv hxs⟩
    · rfl
  have hterm_mem_W (b : B) {x : M} (hx : term b x ≠ 0) : x ∈ W b := by
    by_contra hxW; exact hx (hterm_zero_of_notMem b fun hmem ↦ hxW (hK_sub_W b hmem))
  have hterm_smooth (b : B) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (term b) := fun x ↦ by
    by_cases hxs : x ∈ (chartAt E (b : M)).source
    · have hcd : ContDiff ℝ ∞ (fun z : E ↦ χ b z * capModel (capCenter E b) z) :=
        (χ b).contDiff.mul (contDiff_capModel (capCenter E b))
      have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E (b : M)) x :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (b : M)) hxs
      exact (hcd.contMDiff.contMDiffAt.comp x hchart).congr_of_eventuallyEq
        (eventually_of_mem ((chartAt E (b : M)).open_source.mem_nhds hxs) fun y hy ↦ by
          simp [term, hy])
    · have hxK : x ∉ cballM E b (3 * δ) := by
        rintro ⟨z, hz, rfl⟩; exact hxs ((chartAt E (b : M)).map_target (hK_sub_tgt b hz))
      exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        ((isClosed_cballM hK_sub_tgt b le_rfl).isOpen_compl.mem_nhds hxK) fun y hy ↦
        hterm_zero_of_notMem b hy)
  let f₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x ↦ ∑ b : B, term b x, ContMDiff.sum fun b _ ↦ hterm_smooth b⟩
  have hf₀_on_ball (b : B) {x : M} (hx : x ∈ ballM E b (2 * δ)) :
      f₀ x = capModel (capCenter E b) (chartAt E (b : M) x) := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hzt : z ∈ (chartAt E (b : M)).target :=
      hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
    have hxs : (chartAt E (b : M)).symm z ∈ (chartAt E (b : M)).source :=
      (chartAt E (b : M)).map_target hzt
    have hxW : (chartAt E (b : M)).symm z ∈ W b :=
      hK_sub_W b ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz), rfl⟩
    change ∑ b' : B, term b' ((chartAt E (b : M)).symm z) = _
    rw [Finset.sum_eq_single b]
    · simp only [term, hxs, ↓reduceIte, (chartAt E (b : M)).right_inv hzt]
      rw [(χ b).one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
    · intro b' _ hb'; by_contra hne
      exact hb' (Subtype.ext (hWd.elim b'.property b.property
        (not_disjoint_iff.2 ⟨_, hterm_mem_W b' hne, hxW⟩)))
    · intro habs; exact absurd (Finset.mem_univ b) habs
  have hf₀_outside_C {x : M} (hx : x ∉ capC E B δ) : f₀ x ≤ 1 - (δ / 2) ^ 2 := by
    have hlt_one : (δ / 2) ^ 2 < 1 := by nlinarith [h3δ_le_one]
    by_cases hall : ∀ b : B, term b x = 0
    · change ∑ b : B, term b x ≤ _; rw [Finset.sum_eq_zero fun b _ ↦ hall b]; linarith
    · push Not at hall; obtain ⟨b, hb_ne⟩ := hall
      have hxW : x ∈ W b := hterm_mem_W b hb_ne
      have hsum : f₀ x = term b x := Finset.sum_eq_single b
        (fun b' _ hb' ↦ by by_contra hne; exact hb' (Subtype.ext (hWd.elim b'.property b.property
          (not_disjoint_iff.2 ⟨x, hterm_mem_W b' hne, hxW⟩))))
        (fun h ↦ absurd (Finset.mem_univ b) h)
      rw [hsum]
      have hxs : x ∈ (chartAt E (b : M)).source := by
        by_contra hns; exact hb_ne (by simp [term, hns])
      have hz_mem : chartAt E (b : M) x ∈ closedBall (capCenter E b) (3 * δ) := by
        by_contra hnm; exact hb_ne (hterm_zero_of_notMem b fun ⟨z, hz, hzx⟩ ↦ hnm (by
          rw [← hzx, (chartAt E (b : M)).right_inv (hK_sub_tgt b hz)]; exact hz))
      have hz_not : chartAt E (b : M) x ∉ closedBall (capCenter E b) (δ / 2) := fun hm ↦
        hx (mem_iUnion.2 ⟨b, chartAt E (b : M) x, hm, (chartAt E (b : M)).left_inv hxs⟩)
      have hnorm_gt : δ / 2 < ‖chartAt E (b : M) x - capCenter E b‖ := by
        simpa [mem_closedBall, dist_eq_norm] using hz_not
      have hnorm_le : ‖chartAt E (b : M) x - capCenter E b‖ ≤ 1 := by
        have hd := (mem_closedBall.1 hz_mem).trans h3δ_le_one; rwa [dist_eq_norm] at hd
      have hq_nonneg : 0 ≤ capModel (capCenter E b) (chartAt E (b : M) x) := by
        unfold capModel; nlinarith [norm_nonneg (chartAt E (b : M) x - capCenter E b)]
      have hq_le : capModel (capCenter E b) (chartAt E (b : M) x) ≤ 1 - (δ / 2) ^ 2 := by
        unfold capModel; linarith [pow_lt_pow_left₀ hnorm_gt (by positivity) two_ne_zero]
      simp only [term, hxs, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right (χ b).le_one hq_nonneg).trans (by linarith)
  have hf₀_mvfderiv_ne {b : B} {x : M} (hx : x ∈ ballM E b (2 * δ)) (hxb : x ≠ b) :
      mvfderiv 𝓘(ℝ, E) f₀ x ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := hx
    have hzt : z ∈ (chartAt E (b : M)).target :=
      hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
    have hxs : (chartAt E (b : M)).symm z ∈ (chartAt E (b : M)).source :=
      (chartAt E (b : M)).map_target hzt
    have hzc : z ≠ capCenter E b := fun heq ↦ hxb (by
      rw [heq]; exact (chartAt E (b : M)).left_inv (mem_chart_source E (b : M)))
    rw [ne_eq, mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (IsManifold.chart_mem_maximalAtlas (b : M)) hxs]
    have hz' : (chartAt E (b : M)).extend 𝓘(ℝ, E) ((chartAt E (b : M)).symm z) = z := by
      simp [(chartAt E (b : M)).right_inv hzt]
    have hev : (f₀ ∘ ((chartAt E (b : M)).extend 𝓘(ℝ, E)).symm) =ᶠ[𝓝
        ((chartAt E (b : M)).extend 𝓘(ℝ, E) ((chartAt E (b : M)).symm z))]
        capModel (capCenter E b) := by
      rw [hz']; filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hwt : w ∈ (chartAt E (b : M)).target :=
        hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe_symm, id_eq]
      rw [hf₀_on_ball b ⟨w, hw, rfl⟩, (chartAt E (b : M)).right_inv hwt]
    rw [hev.fderiv_eq, hz']; exact fderiv_capModel_ne_zero hzc
  refine ⟨f₀, hf₀_on_ball, hf₀_outside_C, hf₀_mvfderiv_ne, ?_⟩
  rw [isMorseOn_iff]; refine ⟨f₀.contMDiff.contMDiffOn, fun x hxV hxcrit ↦ ?_⟩
  obtain ⟨b, hxb⟩ := mem_iUnion.1 hxV
  by_cases heq : x = b
  · subst heq; rw [isManifoldNondegenerateCriticalPoint_iff]
    have hcb : extChartAt 𝓘(ℝ, E) (b : M) b = capCenter E b := by simp [capCenter]
    have hev : (f₀ ∘ (extChartAt 𝓘(ℝ, E) (b : M)).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) (b : M) b)]
        capModel (capCenter E b) := by
      rw [hcb]
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 2 * δ))] with w hw
      have hwt : w ∈ (chartAt E (b : M)).target :=
        hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
      simp only [Function.comp_apply, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, id_eq]
      rw [hf₀_on_ball b ⟨w, hw, rfl⟩, (chartAt E (b : M)).right_inv hwt]
    rw [hcb] at hev ⊢
    exact (isNondegenerateCriticalPoint_capModel (capCenter E b)).congr_of_eventuallyEq hev.symm
  · exfalso; refine hf₀_mvfderiv_ne hxb heq ?_
    rwa [mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x)]

private theorem finiteCWType_compl_capU₃ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {B : Set M} [Finite B] [Nonempty B]
    {W : M → Set M} {δ : ℝ}
    (hWd : B.PairwiseDisjoint W) (hδ : 0 < δ) (h3δ_le_one : 3 * δ ≤ 1)
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (hK_sub_W : ∀ b : B, cballM E b (3 * δ) ⊆ W b) :
    FiniteCWType ↥(capU₃ E B δ)ᶜ := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have : Nonempty M := ⟨b₀.val⟩
  obtain ⟨f₀, hf₀_on_ball, hf₀_outside_C, hf₀_mvfderiv_ne, hf₀_morse_V⟩ :=
    exists_bumpCapSum hWd hδ h3δ_le_one hK_sub_tgt hK_sub_W
  have hC_closed : IsClosed (capC E B δ) :=
    isClosed_iUnion_of_finite fun b ↦ isClosed_cballM hK_sub_tgt b (by linarith)
  let ε : ℝ := ((δ / 2) ^ 2 - (δ / 3) ^ 2) / 2
  have hε : 0 < ε := by dsimp only [ε]; nlinarith
  have hCV : univ ∩ capC E B δ ⊆ capV E B δ := by
    rintro x ⟨-, hxC⟩; obtain ⟨b, hxb⟩ := mem_iUnion.1 hxC
    exact mem_iUnion.2 ⟨b, image_mono (closedBall_subset_ball (by linarith)) hxb⟩
  open scoped TauCeti.ManifoldWeakWhitney in
  obtain ⟨g, hg_dist, hg_morse_univ, hg_supp⟩ :=
    f₀.exists_isMorseOn_hasCompactSupport_sub_compl isCompact_univ hC_closed (hf₀_morse_V.mono hCV)
      (f₀.eventually_forall_dist_lt isCompact_univ continuous_const fun _ _ ↦ hε)
  have hg_morse : IsMorse 𝓘(ℝ, E) g := isMorseOn_univ.1 hg_morse_univ
  have hg_cont : Continuous (g : M → ℝ) := g.contMDiff.continuous
  have hg_eq_on_C {x : M} (hx : x ∈ capC E B δ) : g x = f₀ x := by
    by_contra hne
    have hmem : x ∈ tsupport (g - f₀) := subset_tsupport _ (by
      rw [Function.mem_support, ContMDiffMap.coe_sub, Pi.sub_apply, sub_ne_zero]; exact hne)
    exact hg_supp.2 hmem hx
  let L : ℝ := 1 - (δ / 3) ^ 2
  have hg_lt_L_outside_C {x : M} (hx : x ∉ capC E B δ) : g x < L := by
    have hd : |g x - f₀ x| < ε := by simpa [Real.dist_eq] using hg_dist x (mem_univ x)
    have h1 : g x - f₀ x < ε := (abs_lt.1 hd).2
    have h2 : g x < 1 - (δ / 2) ^ 2 + ε := by linarith [hf₀_outside_C hx]
    exact h2.trans (by dsimp only [ε, L]; nlinarith)
  have hsublevel_eq : {x : M | g x ≤ L} = (capU₃ E B δ)ᶜ := by
    ext x; change g x ≤ L ↔ x ∉ capU₃ E B δ
    by_cases hxC : x ∈ capC E B δ
    · rw [hg_eq_on_C hxC]; obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.1 hxC
      have hzt : z ∈ (chartAt E (b : M)).target :=
        hK_sub_tgt b (closedBall_subset_closedBall (by linarith) hz)
      have hxW : (chartAt E (b : M)).symm z ∈ W b :=
        hK_sub_W b ⟨z, closedBall_subset_closedBall (by linarith) hz, rfl⟩
      rw [hf₀_on_ball b ⟨z, closedBall_subset_ball (by linarith) hz, rfl⟩,
        (chartAt E (b : M)).right_inv hzt]
      unfold capModel; dsimp only [L]; constructor
      · intro hle hxU₃; obtain ⟨b', w, hw, hweq⟩ := mem_iUnion.1 hxU₃
        have hwW : (chartAt E (b' : M)).symm w ∈ W b' :=
          hK_sub_W b' ⟨w, ball_subset_closedBall (ball_subset_ball (by linarith) hw), rfl⟩
        have hbb' : b' = b := Subtype.ext (hWd.elim b'.property b.property
          (not_disjoint_iff.2 ⟨_, hwW, hweq.symm ▸ hxW⟩))
        subst hbb'
        have hwt : w ∈ (chartAt E (b' : M)).target :=
          hK_sub_tgt b' (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
        have hwz : w = z := (chartAt E (b' : M)).symm.injOn hwt hzt hweq
        subst hwz
        have hlt : ‖w - capCenter E b'‖ < δ / 3 := by simpa [mem_ball, dist_eq_norm] using hw
        linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero]
      · intro hnot
        have hzb : z ∉ ball (capCenter E b) (δ / 3) :=
          fun hz₃ ↦ hnot (mem_iUnion.2 ⟨b, z, hz₃, rfl⟩)
        have hge : δ / 3 ≤ ‖z - capCenter E b‖ := by simpa [mem_ball, dist_eq_norm] using hzb
        linarith [pow_le_pow_left₀ (by positivity) hge 2]
    · refine ⟨fun _ hxU₃ ↦ ?_, fun _ ↦ (hg_lt_L_outside_C hxC).le⟩
      obtain ⟨b, hxb⟩ := mem_iUnion.1 hxU₃
      exact hxC (mem_iUnion.2 ⟨b,
        image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hxb⟩)
  have hreg_L : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g L := by
    rw [isRegularValue_iff]; rintro x hxg; rw [isRegularPoint_iff_mvfderiv_ne_zero]; intro hxcrit
    have hxC : x ∈ capC E B δ := by by_contra hnc; exact (hg_lt_L_outside_C hnc).ne hxg
    obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.1 hxC
    have hzt : z ∈ (chartAt E (b : M)).target :=
      hK_sub_tgt b (closedBall_subset_closedBall (by linarith) hz)
    have hg_val : capModel (capCenter E b) z = L := by
      rw [← (chartAt E (b : M)).right_inv hzt, ← hf₀_on_ball b
        ⟨z, closedBall_subset_ball (by linarith) hz, rfl⟩, ← hg_eq_on_C hxC, hxg]
    have hzc : z ≠ capCenter E b := fun heq ↦ by
      rw [heq, capModel, sub_self, norm_zero] at hg_val; dsimp only [L] at hg_val; nlinarith
    have hlt_half : ‖z - capCenter E b‖ < δ / 2 := by
      have hsq : ‖z - capCenter E b‖ ^ 2 = (δ / 3) ^ 2 := by
        unfold capModel at hg_val; dsimp only [L] at hg_val; linarith
      have habs : ‖z - capCenter E b‖ = δ / 3 := by nlinarith [norm_nonneg (z - capCenter E b)]
      linarith
    have hx_open : (chartAt E (b : M)).symm z ∈ ballM E b (δ / 2) :=
      ⟨z, by simpa [mem_ball, dist_eq_norm] using hlt_half, rfl⟩
    have hev_gf : (g : M → ℝ) =ᶠ[𝓝 ((chartAt E (b : M)).symm z)] f₀ :=
      eventually_of_mem ((isOpen_ballM hK_sub_tgt b (by linarith)).mem_nhds hx_open) fun y hy ↦
        hg_eq_on_C (mem_iUnion.2 ⟨b, image_mono ball_subset_closedBall hy⟩)
    rw [mvfderiv_eq_zero_iff, hev_gf.mfderiv_eq] at hxcrit
    have hm0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ ((chartAt E (b : M)).symm z) = 0 := by
      ext v
      exact (tangentSpaceCast 𝓘(ℝ) (f₀ ((chartAt E (b : M)).symm z))
        (g ((chartAt E (b : M)).symm z))).injective (by simpa using DFunLike.congr_fun hxcrit v)
    exact hf₀_mvfderiv_ne ⟨z, closedBall_subset_ball (by linarith) hz, rfl⟩ (fun heq ↦ hzc (by
      have := congrArg (chartAt E (b : M)) heq
      rwa [(chartAt E (b : M)).right_inv hzt] at this)) (mvfderiv_eq_zero_iff.2 hm0)
  obtain ⟨x_min, -, hx_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg_cont.continuousOn
  let a : ℝ := g x_min - 1
  have ha_def : a = g x_min - 1 := rfl
  have hL_def : L = 1 - (δ / 3) ^ 2 := rfl
  have ha_empty : IsEmpty {x : M | g x ≤ a} := ⟨fun ⟨x, hx⟩ ↦ by
    have hle : g x_min ≤ g x := hx_min (mem_univ x)
    change g x ≤ a at hx; linarith [ha_def]⟩
  have hreg_a : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) g a := by
    rw [isRegularValue_iff]; exact fun x hxg ↦ (ha_empty.false ⟨x, hxg.le⟩).elim
  have haL : a ≤ L := by
    have hbC : (b₀ : M) ∈ capC E B δ := mem_iUnion.2 ⟨b₀, capCenter E b₀,
      mem_closedBall_self (by positivity), (chartAt E (b₀ : M)).left_inv (mem_chart_source E _)⟩
    have hgb₀ : g b₀ = 1 := by
      rw [hg_eq_on_C hbC, hf₀_on_ball b₀ ⟨capCenter E b₀, mem_ball_self (by positivity),
        (chartAt E (b₀ : M)).left_inv (mem_chart_source E _)⟩]; simp [capModel, capCenter]
    have hle : g x_min ≤ g b₀ := hx_min (mem_univ (b₀ : M))
    have hsq_le : (δ / 3) ^ 2 ≤ 1 := by nlinarith [h3δ_le_one]
    linarith [ha_def, hL_def]
  obtain ⟨W_cw, _, _, _, _, ⟨heq_sub⟩, -⟩ :=
    hg_morse.exists_cwComplex_homotopyEquiv_sublevel haL
      ((isClosed_Icc.preimage hg_cont).isCompact) hreg_a hreg_L PEmpty.{u + 1}
      Homeomorph.empty.toHomotopyEquiv
  have : FiniteCWType (univ : Set W_cw) := .of_cwComplex (univ : Set W_cw)
  have : FiniteCWType {x : M | g x ≤ L} :=
    (heq_sub.symm.trans (Homeomorph.Set.univ W_cw).symm.toHomotopyEquiv).finiteCWType
  exact (Homeomorph.setCongr hsublevel_eq.symm).finiteCWType

private def radScale {E : Type*} [NormedAddCommGroup E] (δ t : ℝ) (u : E) : ℝ :=
  (1 - t) + t * max 1 ((δ / 3) / ‖u‖)

private def locH (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] {B : Set M} (b : B) (δ t : ℝ) (x : M) : M :=
  (chartAt E (b : M)).symm (capCenter E b +
    radScale δ t (chartAt E (b : M) x - capCenter E b) • (chartAt E (b : M) x - capCenter E b))

private noncomputable def Hfun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] (B : Set M) (δ : ℝ)
    [∀ x : M, Decidable (∃ b : B, x ∈ capUIn E b δ)] (t : I) (x : M) : M :=
  if h : ∃ b : B, x ∈ capUIn E b δ then locH E h.choose δ (t : ℝ) x else x

private theorem locH_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] {B : Set M} {δ : ℝ} (hδ : 0 < δ)
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (b : B) {t : ℝ} (ht : t ∈ I) {x : M} (hx : x ∈ capUIn E b δ) :
    capCenter E b + radScale δ t (chartAt E (b : M) x - capCenter E b) •
        (chartAt E (b : M) x - capCenter E b) ∈ ball (capCenter E b) δ ∧
      radScale δ t (chartAt E (b : M) x - capCenter E b) •
        (chartAt E (b : M) x - capCenter E b) ≠ 0 := by
  obtain ⟨⟨z, hz, rfl⟩, hne⟩ := hx
  have hzt : z ∈ (chartAt E (b : M)).target :=
    hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
  rw [(chartAt E (b : M)).right_inv hzt]
  have hzc : z - capCenter E b ≠ 0 := sub_ne_zero.2 fun heq ↦ hne (by
    rw [heq]; exact (chartAt E (b : M)).left_inv (mem_chart_source E _))
  have hn_pos : 0 < ‖z - capCenter E b‖ := norm_pos_iff.2 hzc
  have hn_lt : ‖z - capCenter E b‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
  have hscale_pos : 0 < radScale δ t (z - capCenter E b) := by
    have hm : 1 ≤ max 1 ((δ / 3) / ‖z - capCenter E b‖) := le_max_left _ _; dsimp only [radScale]
    nlinarith [ht.1, ht.2]
  refine ⟨?_, smul_ne_zero hscale_pos.ne' hzc⟩
  rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hscale_pos.le]
  dsimp only [radScale]; rcases le_total 1 ((δ / 3) / ‖z - capCenter E b‖) with hm | hm
  · rw [max_eq_right hm]
    have hmul : ((1 - t) + t * ((δ / 3) / ‖z - capCenter E b‖)) * ‖z - capCenter E b‖ =
        (1 - t) * ‖z - capCenter E b‖ + t * (δ / 3) := by field_simp [hn_pos.ne']
    rw [hmul]; nlinarith [ht.1, ht.2]
  · rw [max_eq_left hm]; nlinarith

private theorem Hfun_eq_locH {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] {B : Set M} {W : M → Set M} {δ : ℝ}
    [∀ x : M, Decidable (∃ b : B, x ∈ capUIn E b δ)] (hWd : B.PairwiseDisjoint W) (hδ : 0 < δ)
    (hK_sub_W : ∀ b : B, cballM E b (3 * δ) ⊆ W b) (b : B) (t : I) {x : M}
    (hx : x ∈ capUIn E b δ) : Hfun E B δ t x = locH E b δ (t : ℝ) x := by
  have hex : ∃ b' : B, x ∈ capUIn E b' δ := ⟨b, hx⟩
  have hch : hex.choose = b := by
    by_contra hne
    exact ((hWd hex.choose.property b.property (Subtype.coe_ne_coe.2 hne)).mono
      (fun y hy ↦ hK_sub_W hex.choose (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) hy.1))
      (fun y hy ↦ hK_sub_W b (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) hy.1))).le_bot ⟨hex.choose_spec, hx⟩
  simp only [Hfun, hex, ↓reduceDIte, hch]

private theorem Hfun_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M] {B : Set M} {W : M → Set M} {δ : ℝ}
    [∀ x : M, Decidable (∃ b : B, x ∈ capUIn E b δ)] (hWd : B.PairwiseDisjoint W) (hδ : 0 < δ)
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (hK_sub_W : ∀ b : B, cballM E b (3 * δ) ⊆ W b) (t : I) {x : M} (hx : x ∈ (capU₃ E B δ)ᶜ) :
    Hfun E B δ t x = x := by
  by_cases hex : ∃ b : B, x ∈ capUIn E b δ
  · obtain ⟨b, hxb⟩ := hex; rw [Hfun_eq_locH hWd hδ hK_sub_W b t hxb]
    obtain ⟨⟨z, hz, rfl⟩, -⟩ := hxb
    have hzt : z ∈ (chartAt E (b : M)).target :=
      hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
    have hzb₃ : z ∉ ball (capCenter E b) (δ / 3) := fun hz₃ ↦ hx (mem_iUnion.2 ⟨b, z, hz₃, rfl⟩)
    have hge : δ / 3 ≤ ‖z - capCenter E b‖ := by simpa [mem_ball, dist_eq_norm] using hzb₃
    have hpos : 0 < ‖z - capCenter E b‖ := lt_of_lt_of_le (by positivity) hge
    have hsc : radScale δ (t : ℝ) (z - capCenter E b) = 1 := by
      simp only [radScale, max_eq_left ((div_le_one hpos).2 hge)]; ring
    simp only [locH, (chartAt E (b : M)).right_inv hzt, hsc, one_smul, add_sub_cancel]
  · simp only [Hfun, hex, ↓reduceDIte]

private theorem continuous_Hfun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {B : Set M} [Finite B] {W : M → Set M} {δ : ℝ}
    [∀ x : M, Decidable (∃ b : B, x ∈ capUIn E b δ)] (hWd : B.PairwiseDisjoint W) (hδ : 0 < δ)
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (hK_sub_W : ∀ b : B, cballM E b (3 * δ) ⊆ W b) :
    Continuous (fun p : I × ↥Bᶜ ↦ Hfun E B δ p.1 p.2.val) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀, hx₀B⟩
  by_cases hex : ∃ b : B, x₀ ∈ capUIn E b δ
  · obtain ⟨b, hxb⟩ := hex
    have hopen : IsOpen ((univ : Set I) ×ˢ (Subtype.val ⁻¹' capUIn E b δ : Set ↥Bᶜ)) :=
      isOpen_univ.prod (((isOpen_ballM hK_sub_tgt b (by linarith)).sdiff
        isClosed_singleton).preimage continuous_subtypeVal)
    have hmem : (t₀, (⟨x₀, hx₀B⟩ : ↥Bᶜ)) ∈ (univ : Set I) ×ˢ (Subtype.val ⁻¹' capUIn E b δ) :=
      ⟨mem_univ t₀, hxb⟩
    rcases hxb with ⟨⟨z₀, hz₀, hzx₀⟩, hne₀⟩
    have hxb : x₀ ∈ capUIn E b δ := ⟨⟨z₀, hz₀, hzx₀⟩, hne₀⟩
    have hzt₀ : z₀ ∈ (chartAt E (b : M)).target :=
      hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hz₀))
    have hxs₀ : x₀ ∈ (chartAt E (b : M)).source := hzx₀ ▸ (chartAt E (b : M)).map_target hzt₀
    have hzc₀ : chartAt E (b : M) x₀ - capCenter E b ≠ 0 := by
      rw [← hzx₀, (chartAt E (b : M)).right_inv hzt₀]
      exact sub_ne_zero.2 fun heq ↦ hne₀ (by
        rw [← hzx₀, heq]; exact (chartAt E (b : M)).left_inv (mem_chart_source E _))
    have hchart_at : ContinuousAt (fun p : I × ↥Bᶜ ↦ chartAt E (b : M) p.2.val) (t₀, ⟨x₀, hx₀B⟩) :=
      ((chartAt E (b : M)).continuousAt hxs₀).comp
        (continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt)
    have hnorm_at : ContinuousAt (fun p : I × ↥Bᶜ ↦ ‖chartAt E (b : M) p.2.val - capCenter E b‖)
        (t₀, ⟨x₀, hx₀B⟩) :=
      continuous_norm.continuousAt.comp (hchart_at.sub continuousAt_const)
    have hscale_at : ContinuousAt (fun p : I × ↥Bᶜ ↦
        radScale δ (p.1 : ℝ) (chartAt E (b : M) p.2.val - capCenter E b)) (t₀, ⟨x₀, hx₀B⟩) := by
      dsimp only [radScale]
      have ht_at : ContinuousAt (fun p : I × ↥Bᶜ ↦ (p.1 : ℝ)) (t₀, ⟨x₀, hx₀B⟩) :=
        continuous_subtypeVal.continuousAt.comp continuous_fst.continuousAt
      exact (continuousAt_const.sub ht_at).add (ht_at.mul (continuousAt_const.max
        (continuousAt_const.div hnorm_at (norm_ne_zero_iff.2 hzc₀))))
    have harg_at : ContinuousAt (fun p : I × ↥Bᶜ ↦
        capCenter E b + radScale δ (p.1 : ℝ) (chartAt E (b : M) p.2.val - capCenter E b) •
          (chartAt E (b : M) p.2.val - capCenter E b)) (t₀, ⟨x₀, hx₀B⟩) :=
      continuousAt_const.add (hscale_at.smul (hchart_at.sub continuousAt_const))
    have harg_mem : capCenter E b + radScale δ (t₀ : ℝ) (chartAt E (b : M) x₀ - capCenter E b) •
        (chartAt E (b : M) x₀ - capCenter E b) ∈ (chartAt E (b : M)).target :=
      hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith)
        (locH_mem_ball hδ hK_sub_tgt b t₀.property hxb).1))
    have hloc_at : ContinuousAt (fun p : I × ↥Bᶜ ↦ locH E b δ (p.1 : ℝ) p.2.val)
        (t₀, ⟨x₀, hx₀B⟩) :=
      ContinuousAt.comp (g := (chartAt E (b : M)).symm)
        ((chartAt E (b : M)).continuousOn_symm.continuousAt
          ((chartAt E (b : M)).open_target.mem_nhds harg_mem)) harg_at
    exact hloc_at.congr (eventually_of_mem (hopen.mem_nhds hmem) fun p hp ↦
      (Hfun_eq_locH hWd hδ hK_sub_W b p.1 hp.2).symm)
  · let U_out : Set M := (⋃ b : B, cballM E b (δ / 3))ᶜ
    have hU_out_open : IsOpen U_out :=
      (isClosed_iUnion_of_finite fun b ↦ isClosed_cballM hK_sub_tgt b (by linarith)).isOpen_compl
    have hx₀_out : x₀ ∈ U_out := by
      rw [mem_compl_iff, mem_iUnion]; rintro ⟨b, hxb⟩
      exact hex ⟨b, image_mono (closedBall_subset_ball (by linarith)) hxb,
        fun heq ↦ hx₀B (heq ▸ b.property)⟩
    have hopen : IsOpen ((univ : Set I) ×ˢ (Subtype.val ⁻¹' U_out : Set ↥Bᶜ)) :=
      isOpen_univ.prod (hU_out_open.preimage continuous_subtypeVal)
    have hsub_U₃ : U_out ⊆ (capU₃ E B δ)ᶜ := compl_subset_compl.2
      (iUnion_mono fun b ↦ image_mono ball_subset_closedBall)
    exact (continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt).congr
      (eventually_of_mem (hopen.mem_nhds ⟨mem_univ t₀, hx₀_out⟩) fun p hp ↦
        (Hfun_eq_self hWd hδ hK_sub_tgt hK_sub_W p.1 (hsub_U₃ hp.2)).symm)

private noncomputable def homotopyEquivCompl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    {B : Set M} [Finite B] {W : M → Set M} {δ : ℝ}
    (hW : ∀ x, x ∈ W x ∧ IsOpen (W x)) (hWd : B.PairwiseDisjoint W) (hδ : 0 < δ)
    (hK_sub_tgt : ∀ b : B, closedBall (capCenter E b) (3 * δ) ⊆ (chartAt E (b : M)).target)
    (hK_sub_W : ∀ b : B, cballM E b (3 * δ) ⊆ W b) :
    ContinuousMap.HomotopyEquiv ↥Bᶜ ↥(capU₃ E B δ)ᶜ := by
  classical
  have hBU₃ : B ⊆ capU₃ E B δ := fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, capCenter E ⟨x, hx⟩,
    mem_ball_self (by positivity), (chartAt E x).left_inv (mem_chart_source E x)⟩
  have hHfun_mem_complB (t : I) (x : ↥Bᶜ) : Hfun E B δ t x.val ∈ Bᶜ := by
    by_cases hex : ∃ b : B, x.val ∈ capUIn E b δ
    · obtain ⟨b, hxb⟩ := hex; rw [Hfun_eq_locH hWd hδ hK_sub_W b t hxb]
      obtain ⟨hball_mem, hvec_ne⟩ := locH_mem_ball hδ hK_sub_tgt b t.property hxb
      set w := capCenter E b + radScale δ (t : ℝ) (chartAt E (b : M) x.val - capCenter E b) •
        (chartAt E (b : M) x.val - capCenter E b)
      have hwt : w ∈ (chartAt E (b : M)).target :=
        hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hball_mem))
      have hwW : (chartAt E (b : M)).symm w ∈ W b :=
        hK_sub_W b ⟨w, ball_subset_closedBall (ball_subset_ball (by linarith) hball_mem), rfl⟩
      intro hmemB
      have hbb' : (⟨(chartAt E (b : M)).symm w, hmemB⟩ : B) = b :=
        Subtype.ext (hWd.elim hmemB b.property
        (not_disjoint_iff.2 ⟨_, (hW ((chartAt E (b : M)).symm w)).1, hwW⟩))
      have hwc : w = capCenter E b := by
        have := congrArg (chartAt E (b : M)) (congrArg Subtype.val hbb')
        rwa [(chartAt E (b : M)).right_inv hwt] at this
      exact hvec_ne (add_eq_left.1 hwc)
    · simp only [Hfun, hex, ↓reduceDIte]; exact x.property
  have hHfun_one_mem_U₃c (x : ↥Bᶜ) : Hfun E B δ 1 x.val ∈ (capU₃ E B δ)ᶜ := by
    by_cases hex : ∃ b : B, x.val ∈ capUIn E b δ
    · obtain ⟨b, hxb⟩ := hex; rw [Hfun_eq_locH hWd hδ hK_sub_W b 1 hxb]
      obtain ⟨hball_mem, -⟩ := locH_mem_ball hδ hK_sub_tgt b unitInterval.one_mem hxb
      set u := chartAt E (b : M) x.val - capCenter E b
      set w := capCenter E b + radScale δ 1 u • u
      have hwt : w ∈ (chartAt E (b : M)).target :=
        hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hball_mem))
      have hwW : (chartAt E (b : M)).symm w ∈ W b :=
        hK_sub_W b ⟨w, ball_subset_closedBall (ball_subset_ball (by linarith) hball_mem), rfl⟩
      obtain ⟨⟨z, hz, hzx⟩, hne⟩ := hxb
      have hzt : z ∈ (chartAt E (b : M)).target :=
        hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
      have hu_ne : u ≠ 0 := by
        dsimp only [u]; rw [← hzx, (chartAt E (b : M)).right_inv hzt]
        exact sub_ne_zero.2 fun heq ↦ hne (by
          rw [← hzx, heq]; exact (chartAt E (b : M)).left_inv (mem_chart_source E _))
      have hnorm_ge : δ / 3 ≤ ‖w - capCenter E b‖ := by
        have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
        have hsc : radScale δ 1 u = max 1 ((δ / 3) / ‖u‖) := by simp [radScale]
        have hsc_nn : 0 ≤ max 1 ((δ / 3) / ‖u‖) := le_trans zero_le_one (le_max_left _ _)
        dsimp only [w]; rw [add_sub_cancel_left, hsc, norm_smul, Real.norm_of_nonneg hsc_nn]
        calc δ / 3 = ((δ / 3) / ‖u‖) * ‖u‖ := by field_simp [hpos.ne']
          _ ≤ max 1 ((δ / 3) / ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
      rw [mem_compl_iff, mem_iUnion]; rintro ⟨b', w', hw', hweq⟩
      have hw'W : (chartAt E (b' : M)).symm w' ∈ W b' :=
        hK_sub_W b' ⟨w', ball_subset_closedBall (ball_subset_ball (by linarith) hw'), rfl⟩
      have hbb' : b' = b := Subtype.ext (hWd.elim b'.property b.property
        (not_disjoint_iff.2 ⟨_, hw'W, hweq.symm ▸ hwW⟩))
      subst hbb'
      have hw't : w' ∈ (chartAt E (b' : M)).target :=
        hK_sub_tgt b' (ball_subset_closedBall (ball_subset_ball (by linarith) hw'))
      have hw'w : w' = w := (chartAt E (b' : M)).symm.injOn hw't hwt hweq; subst hw'w
      have hlt : ‖w - capCenter E b'‖ < δ / 3 := by simpa [mem_ball, dist_eq_norm] using hw'
      linarith
    · simp only [Hfun, hex, ↓reduceDIte]; rw [mem_compl_iff, mem_iUnion]
      rintro ⟨b, hxb⟩
      exact hex ⟨b, image_mono (ball_subset_ball (by linarith)) hxb,
        fun heq ↦ x.property (heq ▸ b.property)⟩
  have hHfun_cont := continuous_Hfun hWd hδ hK_sub_tgt hK_sub_W
  let incl : C(↥(capU₃ E B δ)ᶜ, ↥Bᶜ) := ContinuousMap.inclusion (compl_subset_compl.2 hBU₃)
  let ret : C(↥Bᶜ, ↥(capU₃ E B δ)ᶜ) := ⟨fun x ↦ ⟨Hfun E B δ 1 x.val, hHfun_one_mem_U₃c x⟩,
    (hHfun_cont.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  let hhom : (ContinuousMap.id ↥Bᶜ).Homotopy (incl.comp ret) :=
    { toContinuousMap := ⟨fun p ↦ ⟨Hfun E B δ p.1 p.2.val, hHfun_mem_complB p.1 p.2⟩,
        hHfun_cont.subtype_mk _⟩
      map_zero_left x := Subtype.ext (by
        change Hfun E B δ 0 x.val = x.val
        by_cases hex : ∃ b : B, x.val ∈ capUIn E b δ
        · obtain ⟨b, hxb⟩ := hex; rw [Hfun_eq_locH hWd hδ hK_sub_W b 0 hxb]
          obtain ⟨⟨z, hz, hzx⟩, -⟩ := hxb
          have hzt : z ∈ (chartAt E (b : M)).target :=
            hK_sub_tgt b (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
          have hsc0 : radScale δ 0 (chartAt E (b : M) x.val - capCenter E b) = 1 := by
            simp [radScale]
          simp only [Set.Icc.coe_zero, locH, hsc0, one_smul, add_sub_cancel]
          rw [← hzx, (chartAt E (b : M)).right_inv hzt]
        · simp only [Hfun, hex, ↓reduceDIte])
      map_one_left _ := rfl }
  have hright : (ret.comp incl).Homotopic (ContinuousMap.id ↥(capU₃ E B δ)ᶜ) := by
    rw [show ret.comp incl = ContinuousMap.id ↥(capU₃ E B δ)ᶜ from
      ContinuousMap.ext fun y ↦ Subtype.ext (Hfun_eq_self hWd hδ hK_sub_tgt hK_sub_W 1 y.property)]
  exact { toFun := ret, invFun := incl, left_inv := ⟨hhom.symm⟩, right_inv := hright }

end IsolatingCaps

/-- **Deleting finitely many points from a compact smooth boundaryless manifold preserves finite
CW type.**

The proof places pairwise disjoint coordinate bump caps `1 - ‖chartAt E b x - c_b‖²` around each
puncture `b ∈ B`, perturbs outside closed balls of radius `δ / 2` to obtain a global Morse function
`g` on compact `M` agreeing with those caps near `B`, uses
`IsMorse.exists_cwComplex_homotopyEquiv_sublevel` to give `FiniteCWType` on the regular sublevel
`M \ ⋃ b, D_b(δ / 3)`, and radially retracts each punctured ball `D_b(δ) \ {b}` onto
`D_b(δ) \ D_b(δ / 3)`. -/
theorem finiteCWType_compl_of_isManifold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {B : Set M} (hB : B.Finite) : FiniteCWType ↥Bᶜ := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · have := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
    exact ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ M)).finiteCWType
  have := hB.to_subtype
  have : Nonempty B := hBne.to_subtype
  obtain ⟨W, δ, hW, hWd, hδ, h3δ_le_one, hK_sub_tgt, hK_sub_W⟩ :=
    exists_isolatingCaps (E := E) hB hBne
  have := finiteCWType_compl_capU₃ hWd hδ h3δ_le_one hK_sub_tgt hK_sub_W
  exact (homotopyEquivCompl hW hWd hδ hK_sub_tgt hK_sub_W).finiteCWType

end PuncturedFiniteCW

/-! ### Section 3: Unconditional Finite-CW Models and Riemann--Hurwitz on Riemann Surfaces -/

section FiniteCW

universe u

variable (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

/-- Every compact Hausdorff `1`-dimensional `C¹` complex manifold (Riemann surface) has
`TauCeti.FiniteCWType`. -/
theorem finiteCWType : FiniteCWType S := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 S).restrictScalars_of_ne_zero ∞ (by simp)
  exact FiniteCWType.of_isManifold S 𝓘(ℝ, ℂ)

variable {S}

/-- Deleting any finite set `B` from a compact Hausdorff `1`-dimensional `C¹` complex manifold
(Riemann surface) leaves a space of `TauCeti.FiniteCWType`. -/
theorem finiteCWType_compl_of_finite {B : Set S} (hB : B.Finite) : FiniteCWType ↥Bᶜ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S :=
    (inferInstance : IsManifold 𝓘(ℂ) 1 S).restrictScalars_of_ne_zero ∞ (by simp)
  exact finiteCWType_compl_of_isManifold (E := ℂ) hB

/-- **Unconditional topological Riemann--Hurwitz Euler characteristic formula** for a finite
holomorphic map `f : X → Y` from a compact Hausdorff Riemann surface onto a preconnected Hausdorff
Riemann surface: `χ(X) = deg(f) · χ(Y) - R(f)` without any auxiliary triangulation or finite-CW
hypotheses. -/
theorem eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
    {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y]
    (f : FiniteHolomorphicMap X Y) :
    @eulerChar X _ (finiteCWType X) =
      degree f * @eulerChar Y _
        (@finiteCWType Y _ _ (f.surjective.compactSpace f.holomorphic.continuous) _ _) -
        ramificationDegree f := by
  have : CompactSpace Y := f.surjective.compactSpace f.holomorphic.continuous
  have := finiteCWType X
  have := finiteCWType Y
  have := finiteCWType_compl_of_finite f.finite_branchValues
  exact f.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree

end FiniteCW

/-! ### Section 4: Canonical Homological Orientation and Holomorphic Degree Bridge -/

section HomologicalOrientation

open scoped TauCeti.ComplexManifold

/-- The canonical homological orientation `HomologicalOrientation S ℂ 2` of a Hausdorff `C¹`
Riemann surface `S`, induced by its holomorphic atlas (`TauCeti.complexManifoldOrientation ℂ S`)
and `Complex.orientation` on `ℂ`. -/
@[expose]
def homologicalOrientation (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] : HomologicalOrientation S ℂ 2 :=
  ((complexManifoldOrientation ℂ S).reindex
    (finCongr (show 2 * finrank ℂ ℂ = 2 by simp))).toHomologicalOrientation
    Complex.finrank_real_complex

/-- Unfolding characterization of
`PaperLib.Analysis.Complex.RiemannSurface.homologicalOrientation`. -/
theorem homologicalOrientation_def (S : Type) [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] :
    homologicalOrientation S =
      ((complexManifoldOrientation ℂ S).reindex
        (finCongr (show 2 * finrank ℂ ℂ = 2 by simp))).toHomologicalOrientation
        Complex.finrank_real_complex :=
  rfl

/-- At every point `x : S`, `homologicalOrientation S` selects the local homology generator induced
by the preferred holomorphic chart `chartAt ℂ x` and `Complex.orientation`. -/
@[simp, grind =]
theorem homologicalOrientation_apply {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] (x : S) :
    homologicalOrientation S x =
      (chartAt ℂ x).localOrientationOfOrientedChart (mem_chart_source ℂ x) Complex.orientation
        Complex.finrank_real_complex := by
  have hmk : (complexManifoldOrientation ℂ S).reindex
      (finCongr (show 2 * finrank ℂ ℂ = 2 by simp)) =
      Manifold.Orientation.mk
        (Manifold.OrientationLift.ofHasGroupoid (I := 𝓘(ℝ, ℂ)) Complex.orientation
          (by simp [Complex.finrank_real_complex])) := by
    refine Manifold.Orientation.ext fun y ↦ ?_
    simp only [Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation,
      Manifold.Orientation.orientationAt_mk, Manifold.OrientationLift.orientationAt_ofHasGroupoid]
    exact reindex_complexOrientation_complex
  rw [homologicalOrientation_def, hmk, Manifold.Orientation.toHomologicalOrientation_apply,
    localOrientationOfManifoldOrientation_mk]
  congr 1
  simp [Manifold.OrientationLift.chartOrientation_eq_ite]

/-- **Unconditional Euler--Poincaré formula for closed Riemann surfaces**: every compact connected
Hausdorff `C¹` Riemann surface `S` satisfies `χ(S) = 2 - dim_ℚ H₁(S; ℚ)`. -/
theorem eulerChar_eq_two_sub_finrank_singularHomology_one (S : Type) [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] :
    @eulerChar S _ (finiteCWType S) = 2 - (finrank ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of S)) : ℤ) := by
  have := finiteCWType S
  exact (homologicalOrientation S).eulerChar_eq_two_sub_finrank_singularHomology_one
    Complex.finrank_real_complex

/-- Real Jacobian determinant of a `ℂ`-differentiable planar map `g : ℂ → ℂ` at `z` equals
`Complex.normSq (deriv g z)`. -/
private theorem det_fderiv_real_of_differentiableAt_complex {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    ((fderiv ℂ g z).restrictScalars ℝ).det = Complex.normSq (deriv g z) := by
  change LinearMap.det (((fderiv ℂ g z).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _
  rw [ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq]
  congr 1
  rw [hg.hasDerivAt.hasFDerivAt.fderiv]
  simp

/-- At any point `x : X` where a holomorphic map `f : X → Y` has `localMultiplicity f x = 1`, the
local homological index of `f` with respect to the canonical Riemann surface orientations is
`+1`. -/
theorem localIndex_eq_one_of_localMultiplicity_eq_one
    {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (f : C(X, Y)) {x : X} (hf : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hmult : localMultiplicity f x = 1) :
    (homologicalOrientation X).localIndex (homologicalOrientation Y) f x = 1 := by
  obtain ⟨U₀, hU₀, hinj₀⟩ := (localMultiplicity_eq_one_iff hf).1 hmult
  set U := interior U₀
  have hUo : IsOpen U := isOpen_interior
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.2 hU₀
  have hUinj : ∀ z ∈ U, f z = f x → z = x := fun z hz hfz ↦
    hinj₀ (interior_subset hz) (interior_subset hxU) hfz
  set φ := chartAt ℂ x
  set χ := chartAt ℂ (f x)
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  have hfxχ : f x ∈ χ.source := mem_chart_source ℂ (f x)
  have hFa : AnalyticAt ℂ (fun z ↦ χ (f (φ.symm z))) (φ x) :=
    analyticAt_chartAt_comp_comp_chartAt_symm hf
  have hord : analyticOrderAt (fun z ↦ χ (f (φ.symm z)) - χ (f (φ.symm (φ x)))) (φ x) = 1 := by
    rw [φ.left_inv hxφ]
    have hm := hmult
    rw [localMultiplicity_def, analyticOrderNatAt,
      ENat.toNat_eq_iff one_ne_zero, Nat.cast_one] at hm
    exact hm
  have hderiv_ne : deriv (fun z ↦ χ (f (φ.symm z))) (φ x) ≠ 0 :=
    hFa.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.1 hord
  have hdiffC : DifferentiableAt ℂ (χ ∘ f ∘ φ.symm) (φ x) := hFa.differentiableAt
  have hfderivR :
      HasFDerivAt (χ ∘ f ∘ φ.symm) ((fderiv ℂ (χ ∘ f ∘ φ.symm) (φ x)).restrictScalars ℝ) (φ x) := by
    rw [← hdiffC.fderiv_restrictScalars ℝ]
    exact (hdiffC.restrictScalars ℝ).hasFDerivAt
  have hdet_pos : 0 < ((fderiv ℂ (χ ∘ f ∘ φ.symm) (φ x)).restrictScalars ℝ).det := by
    rw [det_fderiv_real_of_differentiableAt_complex hdiffC, Complex.normSq_pos]
    exact hderiv_ne
  refine ((homologicalOrientation X).localIndex_eq_iff (homologicalOrientation Y)
    Complex.finrank_real_complex f rfl hUo hxU hUinj).2 ?_
  rw [homologicalOrientation_apply x, homologicalOrientation_apply (f x)]
  have hmap := φ.localHomologyMap_restrict_localOrientationOfOrientedChart Complex.orientation
    Complex.finrank_real_complex χ f hxφ hfxχ hUo hxU hUinj hfderivR hdet_pos.ne'
  rw [sign_pos hdet_pos, SignType.coe_one] at hmap
  exact hmap

/-- Pulling back `homologicalOrientation Y` along any `C^n` biholomorphism
`e : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y` (`n ≠ 0`) yields `homologicalOrientation X`. -/
@[simp, grind =]
theorem homologicalOrientation_comap_diffeomorph {n : ℕ∞ω} [NeZero n]
    {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) n X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) n Y]
    (e : X ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y) :
    (@homologicalOrientation Y _ _ _
      (IsManifold.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (NeZero.ne n)))).comap
      e.toHomeomorph.isOpenEmbedding =
      @homologicalOrientation X _ _ _
        (IsManifold.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (NeZero.ne n))) := by
  have : IsManifold 𝓘(ℂ) 1 X :=
    IsManifold.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (NeZero.ne n))
  have : IsManifold 𝓘(ℂ) 1 Y :=
    IsManifold.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (NeZero.ne n))
  have hmd : ∀ z : X, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z :=
    (e.contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (NeZero.ne n))).mdifferentiable
      one_ne_zero
  exact HomologicalOrientation.comap_eq_of_forall_localIndex_eq_one (homologicalOrientation X)
    (homologicalOrientation Y) Complex.finrank_real_complex e.toHomeomorph fun x ↦
    localIndex_eq_one_of_localMultiplicity_eq_one ⟨e, e.continuous⟩ (.of_forall hmd)
      ((localMultiplicity_eq_one_iff (.of_forall hmd)).2 ⟨univ, univ_mem, e.injective.injOn⟩)

private theorem infinite_of_nonempty_chartedSpace_complex {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [Nonempty Y] : Infinite Y := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set φ := chartAt ℂ y₀
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 φ.open_target (φ y₀) (φ.map_source (mem_chart_source ℂ y₀))
  let seq (k : ℕ) : ℂ := φ y₀ + Complex.ofReal (ε / ((k : ℝ) + 2))
  have hmem (k : ℕ) : seq k ∈ φ.target := hball (by
    rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_lt_self hε (by linarith))
  refine Infinite.of_injective (fun k : ℕ ↦ φ.symm (seq k)) fun k₁ k₂ heq ↦ ?_
  have hseq := φ.symm.injOn (hmem k₁) (hmem k₂) heq
  have hre : ε / ((k₁ : ℝ) + 2) = ε / ((k₂ : ℝ) + 2) := by
    have hc := congrArg Complex.re hseq
    simpa only [seq, Complex.add_re, Complex.ofReal_re, add_right_inj] using hc
  have hden : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
    have hd1 : (k₁ : ℝ) + 2 ≠ 0 := by positivity
    have hd2 : (k₂ : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hε.ne', hd1, hd2] at hre
    linarith
  exact Nat.cast_injective (R := ℝ) (by linarith)

/-- **Homological mapping degree equals analytic degree** for every `f : FiniteHolomorphicMap X Y`
from a compact Hausdorff Riemann surface `X` onto a preconnected Hausdorff Riemann surface `Y`. -/
@[simp, grind =]
theorem homologicalOrientation_degree_finiteHolomorphicMap
    {X Y : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (f : FiniteHolomorphicMap X Y) :
    (homologicalOrientation X).degree (homologicalOrientation Y) Complex.finrank_real_complex
      ⟨f, f.holomorphic.continuous⟩ = (degree f : ℤ) := by
  classical
  obtain ⟨x₀, -, -⟩ := f.nonconstant
  have : Nonempty Y := ⟨f x₀⟩
  have : CompactSpace Y := f.surjective.compactSpace f.holomorphic.continuous
  have : Infinite Y := infinite_of_nonempty_chartedSpace_complex
  obtain ⟨y, hy⟩ : f.branchValuesᶜ.Nonempty := by
    rw [compl_eq_univ_sdiff]
    exact (Set.infinite_univ.sdiff f.finite_branchValues).nonempty
  have hproper : IsProperMap (⟨f, f.holomorphic.continuous⟩ : C(X, Y)) :=
    f.holomorphic.continuous.isProperMap
  rw [(homologicalOrientation X).degree_eq_sum_localIndex (homologicalOrientation Y)
    Complex.finrank_real_complex Complex.finrank_real_complex hproper (f.finite_fiber y)]
  have hcard := (f.card_fiber_eq_degree_iff y).2 hy
  have hones : ∀ x ∈ (f.finite_fiber y).toFinset,
      (homologicalOrientation X).localIndex (homologicalOrientation Y)
        ⟨f, f.holomorphic.continuous⟩ x = 1 := fun x hx ↦ by
    have hfx : f x = y := (f.finite_fiber y).mem_toFinset.1 hx
    have hmult : localMultiplicity f x = 1 := (f.notMem_branchValues_iff y).1 hy x hfx
    exact localIndex_eq_one_of_localMultiplicity_eq_one ⟨f, f.holomorphic.continuous⟩
      (.of_forall f.holomorphic) hmult
  rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

end HomologicalOrientation

/-! ### Section 5: Anti-Holomorphic Maps, Involutions, and Orientation Reversal (`deg = -1`) -/

section Antiholomorphic

open scoped TauCeti.ComplexManifold

private theorem tendsto_conj_nhdsNE_bridge (w₀ : ℂ) :
    Tendsto (starRingEnd ℂ) (𝓝[≠] w₀) (𝓝[≠] (starRingEnd ℂ w₀)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hz ↦ by
      simpa [RingHom.injective (starRingEnd ℂ) |>.eq_iff] using hz)

private theorem hasDerivAt_conj_comp_conj_bridge {g : ℂ → ℂ} {w₀ d : ℂ}
    (hg : HasDerivAt g d (starRingEnd ℂ w₀)) :
    HasDerivAt (fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z))) (starRingEnd ℂ d) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have hc0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    simpa only [map_zero] using tendsto_conj_nhdsNE_bridge 0
  refine (Complex.continuous_conj.continuousAt.tendsto.comp (hg.comp hc0)).congr fun z ↦ ?_
  simp [smul_eq_mul]

private theorem differentiableAt_conj_comp_conj_bridge {g : ℂ → ℂ} {w₀ : ℂ}
    (hg : DifferentiableAt ℂ g (starRingEnd ℂ w₀)) :
    DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z))) w₀ :=
  (hasDerivAt_conj_comp_conj_bridge hg.hasDerivAt).differentiableAt

/-- A map `f : X → Y` between `1`-dimensional complex charted spaces is *anti-holomorphic at `x`*
if `f` is continuous at `x` and `starRingEnd ℂ ∘ chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm` is
`ℂ`-differentiable at `chartAt ℂ x x`. -/
@[expose]
def IsAntiholomorphicAt {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) (x : X) : Prop :=
  ContinuousAt f x ∧
    DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (chartAt ℂ (f x) (f ((chartAt ℂ x).symm z))))
      (chartAt ℂ x x)

/-- Unfolding characterization of
`PaperLib.Analysis.Complex.RiemannSurface.IsAntiholomorphicAt`. -/
theorem isAntiholomorphicAt_def {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) (x : X) :
    IsAntiholomorphicAt f x ↔ ContinuousAt f x ∧
      DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (chartAt ℂ (f x) (f ((chartAt ℂ x).symm z))))
        (chartAt ℂ x x) :=
  Iff.rfl

/-- A map `f : X → Y` between Riemann surfaces is *anti-holomorphic* if it is anti-holomorphic at
every point of `X`. -/
@[expose]
def IsAntiholomorphic {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) : Prop :=
  ∀ x, IsAntiholomorphicAt f x

/-- Unfolding characterization of
`PaperLib.Analysis.Complex.RiemannSurface.IsAntiholomorphic`. -/
theorem isAntiholomorphic_def {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) :
    IsAntiholomorphic f ↔ ∀ x, IsAntiholomorphicAt f x :=
  Iff.rfl

/-- A map anti-holomorphic at `x` is continuous at `x`. -/
theorem IsAntiholomorphicAt.continuousAt {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y} {x : X}
    (hf : IsAntiholomorphicAt f x) : ContinuousAt f x :=
  hf.1

/-- An anti-holomorphic map is continuous. -/
theorem IsAntiholomorphic.continuous {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y}
    (hf : IsAntiholomorphic f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt

/-- Chart-independence of `IsAntiholomorphicAt`: anti-holomorphy at `x` may be read in any charts
`e ∈ maximalAtlas 𝓘(ℂ) 1 X` and `e' ∈ maximalAtlas 𝓘(ℂ) 1 Y` containing `x` and `f x`. -/
theorem isAntiholomorphicAt_iff_of_mem_maximalAtlas
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    {f : X → Y} {x : X} {e : OpenPartialHomeomorph X ℂ} {e' : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y)
    (hx : x ∈ e.source) (hfx : f x ∈ e'.source) :
    IsAntiholomorphicAt f x ↔ ContinuousAt f x ∧
      DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (e' (f (e.symm z)))) (e x) := by
  have htr_iff : ∀ {d₁ d₂ : OpenPartialHomeomorph X ℂ} {c₁ c₂ : OpenPartialHomeomorph Y ℂ},
      d₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X → d₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X →
      c₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y → c₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y →
      x ∈ d₁.source → x ∈ d₂.source → f x ∈ c₁.source → f x ∈ c₂.source →
      ContinuousAt f x →
      DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (c₁ (f (d₁.symm z)))) (d₁ x) →
      DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (c₂ (f (d₂.symm z)))) (d₂ x) := by
    intro d₁ d₂ c₁ c₂ hd₁ hd₂ hc₁ hc₂ hxd₁ hxd₂ hfxc₁ hfxc₂ hfc hg
    have hφ : DifferentiableAt ℂ (d₁ ∘ d₂.symm) (d₂ x) := by
      have hcomp := IsManifold.compatible_of_mem_maximalAtlas hd₂ hd₁
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
      have hdo : DifferentiableOn ℂ (d₂.symm ≫ₕ d₁) (d₂.symm ≫ₕ d₁).source := by
        simpa [contDiffPregroupoid] using hcomp.1.differentiableOn one_ne_zero
      exact hdo.differentiableAt ((d₂.symm ≫ₕ d₁).open_source.mem_nhds
        ⟨d₂.map_source hxd₂, by simp [d₂.left_inv hxd₂, hxd₁]⟩)
    have hψ : DifferentiableAt ℂ (c₂ ∘ c₁.symm) (c₁ (f x)) := by
      have hcomp := IsManifold.compatible_of_mem_maximalAtlas hc₁ hc₂
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
      have hdo : DifferentiableOn ℂ (c₁.symm ≫ₕ c₂) (c₁.symm ≫ₕ c₂).source := by
        simpa [contDiffPregroupoid] using hcomp.1.differentiableOn one_ne_zero
      exact hdo.differentiableAt ((c₁.symm ≫ₕ c₂).open_source.mem_nhds
        ⟨c₁.map_source hfxc₁, by simp [c₁.left_inv hfxc₁, hfxc₂]⟩)
    have hψc : DifferentiableAt ℂ (fun w ↦ starRingEnd ℂ ((c₂ ∘ c₁.symm) (starRingEnd ℂ w)))
        (starRingEnd ℂ (c₁ (f x))) :=
      differentiableAt_conj_comp_conj_bridge (w₀ := starRingEnd ℂ (c₁ (f x)))
        (by rw [Complex.conj_conj]; exact hψ)
    have hBC : DifferentiableAt ℂ
        ((fun z ↦ starRingEnd ℂ (c₁ (f (d₁.symm z)))) ∘ (d₁ ∘ d₂.symm)) (d₂ x) :=
      DifferentiableAt.comp (d₂ x) (by simpa [Function.comp_apply, d₂.left_inv hxd₂] using hg) hφ
    have hmid : DifferentiableAt ℂ
        ((fun w ↦ starRingEnd ℂ ((c₂ ∘ c₁.symm) (starRingEnd ℂ w))) ∘
          ((fun z ↦ starRingEnd ℂ (c₁ (f (d₁.symm z)))) ∘ (d₁ ∘ d₂.symm))) (d₂ x) :=
      DifferentiableAt.comp (d₂ x)
        (by simpa [Function.comp_apply, d₂.left_inv hxd₂, d₁.left_inv hxd₁] using hψc) hBC
    have hnhds : ((fun w ↦ starRingEnd ℂ ((c₂ ∘ c₁.symm) (starRingEnd ℂ w))) ∘
        ((fun u ↦ starRingEnd ℂ (c₁ (f (d₁.symm u)))) ∘ (d₁ ∘ d₂.symm))) =ᶠ[𝓝 (d₂ x)]
        fun z ↦ starRingEnd ℂ (c₂ (f (d₂.symm z))) := by
      have ht₁ : Tendsto d₂.symm (𝓝 (d₂ x)) (𝓝 x) := d₂.tendsto_symm hxd₂
      have ht₂ : Tendsto (f ∘ d₂.symm) (𝓝 (d₂ x)) (𝓝 (f x)) := hfc.tendsto.comp ht₁
      filter_upwards [d₂.open_target.mem_nhds (d₂.map_source hxd₂),
        ht₁.eventually (d₁.open_source.mem_nhds hxd₁),
        ht₂.eventually (c₁.open_source.mem_nhds hfxc₁)] with z _ hzd₁ hfc₁
      have h1 : d₁.symm (d₁ (d₂.symm z)) = d₂.symm z := d₁.left_inv hzd₁
      have h2 : c₁.symm (c₁ (f (d₂.symm z))) = f (d₂.symm z) := c₁.left_inv hfc₁
      simp [Function.comp_apply, h1, h2]
    exact hmid.congr_of_eventuallyEq hnhds.symm
  exact ⟨fun ⟨hfc, hg⟩ ↦ ⟨hfc, htr_iff (IsManifold.chart_mem_maximalAtlas x) he
      (IsManifold.chart_mem_maximalAtlas (f x)) he' (mem_chart_source ℂ x) hx
      (mem_chart_source ℂ (f x)) hfx hfc hg⟩,
    fun ⟨hfc, hg⟩ ↦ ⟨hfc, htr_iff he (IsManifold.chart_mem_maximalAtlas x) he'
      (IsManifold.chart_mem_maximalAtlas (f x)) hx (mem_chart_source ℂ x) hfx
      (mem_chart_source ℂ (f x)) hfc hg⟩⟩

/-- Composition of two anti-holomorphic maps is holomorphic (`MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)`). -/
theorem IsAntiholomorphicAt.mdifferentiableAt_comp
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {g : Y → Z} {f : X → Y} {x : X}
    (hg : IsAntiholomorphicAt g (f x)) (hf : IsAntiholomorphicAt f x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ f) x := by
  rw [mdifferentiableAt_iff]
  refine ⟨hg.continuousAt.comp hf.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, differentiableWithinAt_univ, Function.comp_id]
  set e₁ := chartAt ℂ x
  set e₂ := chartAt ℂ (f x)
  set e₃ := chartAt ℂ (g (f x))
  have hx₁ : x ∈ e₁.source := mem_chart_source ℂ x
  have hfx₂ : f x ∈ e₂.source := mem_chart_source ℂ (f x)
  have hg' : DifferentiableAt ℂ
      (fun w ↦ starRingEnd ℂ (starRingEnd ℂ (e₃ (g (e₂.symm (starRingEnd ℂ w))))))
      (starRingEnd ℂ (e₂ (f x))) :=
    differentiableAt_conj_comp_conj_bridge (w₀ := starRingEnd ℂ (e₂ (f x)))
      (by rw [Complex.conj_conj]; exact hg.2)
  have hcomp : DifferentiableAt ℂ
      ((fun w ↦ starRingEnd ℂ (starRingEnd ℂ (e₃ (g (e₂.symm (starRingEnd ℂ w)))))) ∘
        (fun z ↦ starRingEnd ℂ (e₂ (f (e₁.symm z))))) (e₁ x) := by
    refine DifferentiableAt.comp (e₁ x) ?_ hf.2
    simpa [e₁.left_inv hx₁] using hg'
  have hev : ((fun w ↦ starRingEnd ℂ (starRingEnd ℂ (e₃ (g (e₂.symm (starRingEnd ℂ w)))))) ∘
      (fun z ↦ starRingEnd ℂ (e₂ (f (e₁.symm z))))) =ᶠ[𝓝 (e₁ x)]
      fun z ↦ e₃ ((g ∘ f) (e₁.symm z)) := by
    have ht : Tendsto (f ∘ e₁.symm) (𝓝 (e₁ x)) (𝓝 (f x)) :=
      hf.1.tendsto.comp (e₁.tendsto_symm hx₁)
    filter_upwards [ht.eventually (e₂.open_source.mem_nhds hfx₂)] with z hz
    have h2 : e₂.symm (e₂ (f (e₁.symm z))) = f (e₁.symm z) := e₂.left_inv hz
    simp [Function.comp_apply, h2]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- At a point `x : X` where an anti-holomorphic map `f : C(X, Y)` is locally injective around `x`
with nonvanishing conjugated coordinate derivative, the local homological index of `f` with respect
to the canonical Riemann surface orientations is `-1`. -/
theorem localIndex_eq_neg_one_of_isAntiholomorphicAt
    {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (f : C(X, Y)) {x : X} (hf : IsAntiholomorphicAt f x)
    {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) (hUinj : ∀ z ∈ U, f z = f x → z = x)
    (hderiv : deriv (fun z ↦ starRingEnd ℂ (chartAt ℂ (f x) (f ((chartAt ℂ x).symm z))))
      (chartAt ℂ x x) ≠ 0) :
    (homologicalOrientation X).localIndex (homologicalOrientation Y) f x = -1 := by
  set φ := chartAt ℂ x
  set χ := chartAt ℂ (f x)
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  have hfxχ : f x ∈ χ.source := mem_chart_source ℂ (f x)
  set g : ℂ → ℂ := fun z ↦ starRingEnd ℂ (χ (f (φ.symm z)))
  have hcg : χ ∘ f ∘ φ.symm = Complex.conjCLE ∘ g := by
    funext z; simp [g]
  have hgR : HasFDerivAt g ((fderiv ℂ g (φ x)).restrictScalars ℝ) (φ x) := by
    rw [← hf.2.fderiv_restrictScalars ℝ]
    exact (hf.2.restrictScalars ℝ).hasFDerivAt
  have hfderivR : HasFDerivAt (χ ∘ f ∘ φ.symm)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ g (φ x)).restrictScalars ℝ)) (φ x) := by
    rw [hcg]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp (φ x) hgR
  have hdet_conj : ((Complex.conjCLE : ℂ →L[ℝ] ℂ)).det = -1 := by
    change LinearMap.det (Complex.conjAe.toLinearEquiv.toLinearMap) = -1
    exact Complex.det_conjAe
  have hdet_g : 0 < ((fderiv ℂ g (φ x)).restrictScalars ℝ).det := by
    rw [det_fderiv_real_of_differentiableAt_complex hf.2, Complex.normSq_pos]
    exact hderiv
  have hdet_neg :
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℂ g (φ x)).restrictScalars ℝ))).det < 0 := by
    change LinearMap.det (((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).comp
      (((fderiv ℂ g (φ x)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) < 0
    rw [LinearMap.det_comp]
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ).det * ((fderiv ℂ g (φ x)).restrictScalars ℝ).det < 0
    rw [hdet_conj]
    linarith
  refine ((homologicalOrientation X).localIndex_eq_iff (homologicalOrientation Y)
    Complex.finrank_real_complex f rfl hUo hxU hUinj).2 ?_
  rw [homologicalOrientation_apply x, homologicalOrientation_apply (f x)]
  have hmap := φ.localHomologyMap_restrict_localOrientationOfOrientedChart Complex.orientation
    Complex.finrank_real_complex χ f hxφ hfxχ hUo hxU hUinj hfderivR hdet_neg.ne
  rw [sign_neg hdet_neg, SignType.coe_neg, SignType.coe_one] at hmap
  exact hmap

/-- Pulling back `homologicalOrientation Y` along any anti-holomorphic homeomorphism `τ : X ≃ₜ Y`
whose inverse `τ.symm` is also anti-holomorphic yields `- homologicalOrientation X`. -/
@[simp, grind =]
theorem homologicalOrientation_comap_of_isAntiholomorphic
    {X Y : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (τ : X ≃ₜ Y) (hτ : IsAntiholomorphic τ) (hτ_symm : IsAntiholomorphic τ.symm) :
    (homologicalOrientation Y).comap τ.isOpenEmbedding = -homologicalOrientation X := by
  refine HomologicalOrientation.comap_eq_neg_of_forall_localIndex_eq_neg_one
    (homologicalOrientation X) (homologicalOrientation Y) Complex.finrank_real_complex τ fun x ↦ ?_
  set φ := chartAt ℂ x
  set χ := chartAt ℂ (τ x)
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  have hτxχ : τ x ∈ χ.source := mem_chart_source ℂ (τ x)
  set g₁ : ℂ → ℂ := fun z ↦ starRingEnd ℂ (χ (τ (φ.symm z)))
  set g₂ : ℂ → ℂ := fun w ↦
    starRingEnd ℂ (starRingEnd ℂ (φ (τ.symm (χ.symm (starRingEnd ℂ w)))))
  have hg₁ : DifferentiableAt ℂ g₁ (φ x) := (hτ x).2
  have hsymm_eq : τ.symm (τ x) = x := τ.symm_apply_apply x
  have hτsymm_at : DifferentiableAt ℂ
      (fun u ↦ starRingEnd ℂ (φ (τ.symm (χ.symm u)))) (χ (τ x)) := by
    simpa [hsymm_eq] using (hτ_symm (τ x)).2
  have hg₂ : DifferentiableAt ℂ g₂ (g₁ (φ x)) := by
    have hpt : g₁ (φ x) = starRingEnd ℂ (χ (τ x)) := by simp [g₁, φ.left_inv hxφ]
    rw [hpt]
    exact differentiableAt_conj_comp_conj_bridge (w₀ := starRingEnd ℂ (χ (τ x)))
      (by rw [Complex.conj_conj]; exact hτsymm_at)
  have hev_id : g₂ ∘ g₁ =ᶠ[𝓝 (φ x)] id := by
    have ht₁ : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := φ.tendsto_symm hxφ
    have ht₂ : Tendsto (τ ∘ φ.symm) (𝓝 (φ x)) (𝓝 (τ x)) :=
      τ.continuous.continuousAt.tendsto.comp ht₁
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hxφ),
      ht₂.eventually (χ.open_source.mem_nhds hτxχ)] with z hzt hzχ
    have h1 : χ.symm (χ (τ (φ.symm z))) = τ (φ.symm z) := χ.left_inv hzχ
    simp only [Function.comp_apply, g₁, g₂, Complex.conj_conj, h1,
      Homeomorph.symm_apply_apply, φ.right_inv hzt, id_eq]
  have hderiv_comp : deriv (g₂ ∘ g₁) (φ x) = 1 := by
    rw [hev_id.deriv_eq, deriv_id]
  rw [deriv_comp (φ x) hg₂ hg₁] at hderiv_comp
  exact localIndex_eq_neg_one_of_isAntiholomorphicAt ⟨τ, τ.continuous⟩ (hτ x)
    isOpen_univ (mem_univ x) (fun z _ hz ↦ τ.injective hz)
    (right_ne_zero_of_mul_eq_one hderiv_comp)

/-- Every anti-holomorphic homeomorphism `τ : X ≃ₜ Y` (with anti-holomorphic inverse) onto a
nonempty preconnected Riemann surface has homological mapping degree `-1`. -/
@[simp, grind =]
theorem homologicalOrientation_degree_of_isAntiholomorphic
    {X Y : Type} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (τ : X ≃ₜ Y) (hτ : IsAntiholomorphic τ) (hτ_symm : IsAntiholomorphic τ.symm) :
    (homologicalOrientation X).degree (homologicalOrientation Y) Complex.finrank_real_complex
      ⟨τ, τ.continuous⟩ = -1 := by
  have hcomap := homologicalOrientation_comap_of_isAntiholomorphic τ hτ hτ_symm
  have hdeg := HomologicalOrientation.degree_comap_homeomorph
    (homologicalOrientation Y) Complex.finrank_real_complex τ
  rw [hcomap, TauCeti.HomologicalOrientation.degree_neg_left (homologicalOrientation X)
    (homologicalOrientation Y) Complex.finrank_real_complex Complex.finrank_real_complex] at hdeg
  omega

/-- Homeomorphism packaged from a continuous involution `τ : S → S`. -/
@[expose]
def homeomorphOfInvolutive {S : Type*} [TopologicalSpace S] (τ : S → S)
    (hinv : Function.Involutive τ) (hcont : Continuous τ) : S ≃ₜ S where
  toEquiv := hinv.toPerm τ
  continuous_toFun := hcont
  continuous_invFun := hcont

/-- Pointwise evaluation of `homeomorphOfInvolutive`. -/
@[simp, grind =]
theorem homeomorphOfInvolutive_apply {S : Type*} [TopologicalSpace S] (τ : S → S)
    (hinv : Function.Involutive τ) (hcont : Continuous τ) (x : S) :
    homeomorphOfInvolutive τ hinv hcont x = τ x :=
  rfl

/-- `homeomorphOfInvolutive` is equal to its own inverse homeomorphism. -/
@[simp, grind =]
theorem homeomorphOfInvolutive_symm {S : Type*} [TopologicalSpace S] (τ : S → S)
    (hinv : Function.Involutive τ) (hcont : Continuous τ) :
    (homeomorphOfInvolutive τ hinv hcont).symm = homeomorphOfInvolutive τ hinv hcont := by
  ext x; rfl

/-- Every anti-holomorphic involution `τ : S → S` on a Hausdorff Riemann surface reverses the
canonical homological orientation under pullback (`comap = - homologicalOrientation S`). -/
theorem homologicalOrientation_comap_of_isAntiholomorphic_involutive
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {τ : S → S} (hinv : Function.Involutive τ) (hτ : IsAntiholomorphic τ) :
    (homologicalOrientation S).comap
      (homeomorphOfInvolutive τ hinv hτ.continuous).isOpenEmbedding =
      -homologicalOrientation S :=
  homologicalOrientation_comap_of_isAntiholomorphic
    (homeomorphOfInvolutive τ hinv hτ.continuous) hτ hτ

/-- Every anti-holomorphic involution `τ : S → S` on a nonempty preconnected Hausdorff Riemann
surface has homological mapping degree `-1`. -/
theorem homologicalOrientation_degree_of_isAntiholomorphic_involutive
    {S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S] [PreconnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    {τ : S → S} (hinv : Function.Involutive τ) (hτ : IsAntiholomorphic τ) :
    (homologicalOrientation S).degree (homologicalOrientation S) Complex.finrank_real_complex
      ⟨τ, hτ.continuous⟩ = -1 :=
  homologicalOrientation_degree_of_isAntiholomorphic
    (homeomorphOfInvolutive τ hinv hτ.continuous) hτ hτ

/-- Complex conjugation `Complex.conjCLE.toHomeomorph.onePointCongr` on the Riemann sphere
`OnePoint ℂ` is anti-holomorphic everywhere. -/
theorem isAntiholomorphic_onePointCongr_conjCLE :
    IsAntiholomorphic (Complex.conjCLE.toHomeomorph.onePointCongr : OnePoint ℂ ≃ₜ OnePoint ℂ) := by
  have hinv_mem : OnePoint.invChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
    simpa only [OnePoint.chartAt_infty] using
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (OnePoint.infty : OnePoint ℂ))
  have haff_mem : OnePoint.affineChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
    simpa only [OnePoint.chartAt_coe] using
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ((0 : ℂ) : OnePoint ℂ))
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine (isAntiholomorphicAt_iff_of_mem_maximalAtlas hinv_mem hinv_mem (by simp) (by simp)).2
      ⟨(Complex.conjCLE.toHomeomorph.onePointCongr).continuous.continuousAt, ?_⟩
    refine differentiableAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w = 0
    · simp [hw]
    · have hcw : starRingEnd ℂ w ≠ 0 := by simpa using hw
      have hsymm : Complex.conjCLE.toHomeomorph.onePointCongr (OnePoint.invChart.symm w) =
          OnePoint.invChart.symm (starRingEnd ℂ w) := by
        rw [OnePoint.invChart_symm_of_ne_zero hw, Homeomorph.onePointCongr_apply,
          OnePoint.map_some, ContinuousLinearEquiv.coe_toHomeomorph, Complex.conjCLE_apply,
          map_inv₀, OnePoint.invChart_symm_of_ne_zero hcw]
      dsimp only
      rw [hsymm, OnePoint.invChart.right_inv (by simp), Complex.conj_conj, id_eq]
  | coe z =>
    refine (isAntiholomorphicAt_iff_of_mem_maximalAtlas haff_mem haff_mem (by simp) (by simp)).2
      ⟨(Complex.conjCLE.toHomeomorph.onePointCongr).continuous.continuousAt, ?_⟩
    refine differentiableAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [OnePoint.affineChart_symm_apply]

private theorem onePointCongr_conjCLE_symm :
    (Complex.conjCLE.toHomeomorph.onePointCongr : OnePoint ℂ ≃ₜ OnePoint ℂ).symm =
      Complex.conjCLE.toHomeomorph.onePointCongr := by
  ext x; induction x using OnePoint.rec <;> rfl

/-- Pulling back `homologicalOrientation (OnePoint ℂ)` along
`Complex.conjCLE.toHomeomorph.onePointCongr` reverses orientation. -/
@[simp, grind =]
theorem homologicalOrientation_comap_onePointCongr_conjCLE :
    (homologicalOrientation (OnePoint ℂ)).comap
      (Complex.conjCLE.toHomeomorph.onePointCongr : OnePoint ℂ ≃ₜ OnePoint ℂ).isOpenEmbedding =
      -homologicalOrientation (OnePoint ℂ) :=
  homologicalOrientation_comap_of_isAntiholomorphic _ isAntiholomorphic_onePointCongr_conjCLE
    (by simpa [onePointCongr_conjCLE_symm] using isAntiholomorphic_onePointCongr_conjCLE)

/-- Complex conjugation `Complex.conjCLE.toHomeomorph.onePointCongr` on `OnePoint ℂ` has
homological mapping degree `-1`. -/
@[simp, grind =]
theorem homologicalOrientation_degree_onePointCongr_conjCLE :
    (homologicalOrientation (OnePoint ℂ)).degree (homologicalOrientation (OnePoint ℂ))
      Complex.finrank_real_complex
      ⟨Complex.conjCLE.toHomeomorph.onePointCongr,
        (Complex.conjCLE.toHomeomorph.onePointCongr).continuous⟩ = -1 :=
  homologicalOrientation_degree_of_isAntiholomorphic _ isAntiholomorphic_onePointCongr_conjCLE
    (by simpa [onePointCongr_conjCLE_symm] using isAntiholomorphic_onePointCongr_conjCLE)

end Antiholomorphic

end PaperLib.Analysis.Complex.RiemannSurface

end
