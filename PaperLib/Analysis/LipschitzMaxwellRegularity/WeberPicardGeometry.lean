module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Kernel
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lipschitz Domain Geometry, Exterior Shell Extension, and Zero-Boundary Sobolev Characterization

This module bridges the `LipschitzMaxwellRegularity` bounded Lipschitz domain predicate
`MeasureTheory.IsBoundedLipschitzDomain` on `Euclid3` with `TauCeti`'s model-space Lipschitz
domain theory on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`.

## Main declarations

* `MeasureTheory.euclid3ToProd`: linear isometry equivalence identifying `Euclid3` with
  `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` via `(verticalCoord x, tangentialCoord x)`.
* `MeasureTheory.volume_frontier_eq_zero_of_isBoundedLipschitzDomain`: the frontier of every
  bounded Lipschitz domain in `Euclid3` has Lebesgue measure zero.
* `MeasureTheory.exists_shell_extensionL_of_isBoundedLipschitzDomain`: given a bounded Lipschitz
  domain $\Omega \subset \mathbb{R}^3$, constructs an enclosing ball $B(0, R)$ with
  $\overline{\Omega} \subseteq B(0, R / 2)$ and a bounded linear Sobolev extension operator from
  the exterior shell $U_{\mathrm{ext}} = B(0, R) \setminus \overline{\Omega}$ to
  $W^{1,2}(\mathbb{R}^3)$.
* `MeasureTheory.restrictL_mem_w1p0Submodule_of_ae_zero_outside`: every global Sobolev function
  $w \in W^{1,2}(\mathbb{R}^3)$ vanishing almost everywhere outside a bounded Lipschitz domain
  $\Omega$ restricts to $W_0^{1,2}(\Omega)$.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient NNReal

/-- Orthogonal linear isometry equivalence identifying `Euclid3` with the model product space
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` via `(verticalCoord x, tangentialCoord x)`. -/
def euclid3ToProd : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 (verticalCoord x, tangentialCoord x)
  invFun z := @euclideanSplitJoin 3 z.snd z.fst
  left_inv x := euclideanSplitJoin_tangentialCoord_verticalCoord x
  right_inv z := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · exact verticalCoord_euclideanSplitJoin (n := 3) (by omega) z.snd z.fst
    · exact tangentialCoord_euclideanSplitJoin (n := 3) z.snd z.fst
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · exact verticalCoord_add x y
    · exact tangentialCoord_add x y
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp
    · ext i
      simp [tangentialCoord_apply]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    have hsq := norm_sq_euclideanSplitJoin (n := 3) (by omega)
      (tangentialCoord x) (verticalCoord x)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    simp only [Real.norm_eq_abs, sq_abs]
    change (verticalCoord x) ^ 2 + ‖tangentialCoord x‖ ^ 2 = ‖x‖ ^ 2
    linarith

@[simp]
theorem euclid3ToProd_fst (x : Euclid3) : (euclid3ToProd x).fst = verticalCoord x :=
  rfl

@[simp]
theorem euclid3ToProd_snd (x : Euclid3) : (euclid3ToProd x).snd = tangentialCoord x :=
  rfl

@[simp]
theorem euclid3ToProd_symm_apply (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    euclid3ToProd.symm z = @euclideanSplitJoin 3 z.snd z.fst :=
  rfl

/-- Reflection across the tangential hyperplane `(t, y) ↦ (-t, y)` as a linear isometry
equivalence of `WithLp 2 (ℝ × E)`. -/
private def flipNormalEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) where
  toFun z := WithLp.toLp 2 (-z.fst, z.snd)
  invFun z := WithLp.toLp 2 (-z.fst, z.snd)
  left_inv z := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext <;> simp
  right_inv z := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext <;> simp
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · change -(x + y).fst = -x.fst + -y.fst
      rw [WithLp.add_fst]
      ring
    · simp
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp
    · simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp

private theorem flipNormalEquiv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : WithLp 2 (ℝ × E)) : (flipNormalEquiv z).fst = -z.fst :=
  rfl

private theorem flipNormalEquiv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : WithLp 2 (ℝ × E)) : (flipNormalEquiv z).snd = z.snd :=
  rfl

private theorem flipNormalEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : WithLp 2 (ℝ × E)) : flipNormalEquiv.symm z = flipNormalEquiv z :=
  rfl

private theorem mem_normalCylinder_flipNormalEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {z : WithLp 2 (ℝ × E)} :
    flipNormalEquiv z ∈ normalCylinder a b ↔ z ∈ normalCylinder a b := by
  simp only [mem_normalCylinder, flipNormalEquiv_fst, flipNormalEquiv_snd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, h3⟩

/-- Norm bound for points inside a normal product cylinder: if `z ∈ normalCylinder a b` with
`0 < a` and `0 < b`, then `‖z‖ < a + b`. -/
private theorem norm_lt_add_of_mem_normalCylinder {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {z : WithLp 2 (ℝ × E)} (hz : z ∈ normalCylinder a b) :
    ‖z‖ < a + b := by
  rw [mem_normalCylinder] at hz
  have h1 : |z.fst| < a := abs_lt.2 ⟨hz.1, hz.2.1⟩
  have hsq : ‖z‖ ^ 2 = z.fst ^ 2 + ‖z.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have ha : 0 < a := lt_of_le_of_lt (abs_nonneg _) h1
  have hb : 0 < b := lt_of_le_of_lt (norm_nonneg _) hz.2.2
  have hlt : ‖z‖ ^ 2 < (a + b) ^ 2 := by
    rw [hsq]
    have hfst : z.fst ^ 2 < a ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg z.fst]) h1
    have hsnd : ‖z.snd‖ ^ 2 < b ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg z.snd]) hz.2.2
    nlinarith
  nlinarith [norm_nonneg z]

/-- A local `BoundaryGraphChart 3` matching `Ω` yields a centered `TauCeti` Lipschitz boundary
chart for `Ω` in `Euclid3`. -/
private theorem isLipschitzChartWith_of_boundaryGraphChart {Ω : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (C : BoundaryGraphChart 3)
    (h0 : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω) :
    let e : Euclid3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      ((AffineIsometryEquiv.vaddConst ℝ C.center).symm.trans
        C.rotation.toAffineIsometryEquiv).trans euclid3ToProd.toAffineIsometryEquiv
    e C.center = 0 ∧
      Ω.IsLipschitzChartWith M.toNNReal e C.profile ((2 * M + 2) * r₀) r₀ := by
  let e : Euclid3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    ((AffineIsometryEquiv.vaddConst ℝ C.center).symm.trans
      C.rotation.toAffineIsometryEquiv).trans euclid3ToProd.toAffineIsometryEquiv
  have he_symm : ∀ z, e.symm z = C.fromCoord (euclid3ToProd.symm z) := fun z => by
    rw [AffineIsometryEquiv.symm_apply_eq]
    symm
    have hsub : (AffineIsometryEquiv.vaddConst ℝ C.center).symm
        (C.fromCoord (euclid3ToProd.symm z)) = C.rotation.symm (euclid3ToProd.symm z) := by
      rw [AffineIsometryEquiv.symm_apply_eq]
      simp [BoundaryGraphChart.fromCoord_apply, add_comm]
    change euclid3ToProd (C.rotation ((AffineIsometryEquiv.vaddConst ℝ C.center).symm
      (C.fromCoord (euclid3ToProd.symm z)))) = z
    rw [hsub, LinearIsometryEquiv.apply_symm_apply, euclid3ToProd.apply_symm_apply]
  have he_center : e C.center = 0 := by
    change euclid3ToProd
      (C.rotation ((AffineIsometryEquiv.vaddConst ℝ C.center).symm C.center)) = 0
    have hzero : (AffineIsometryEquiv.vaddConst ℝ C.center).symm C.center = 0 := by
      rw [AffineIsometryEquiv.symm_apply_eq]
      simp
    rw [hzero, map_zero, map_zero]
  refine ⟨he_center, (Set.isLipschitzChartWith_iff ..).2
    ⟨by positivity, hr₀, h0, ?_, fun z hz => ?_⟩⟩
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le]
    exact hlip a b
  · rw [mem_normalCylinder] at hz
    have hycyl : euclid3ToProd.symm z ∈ boundaryCylinder 3 r₀ M := by
      rw [mem_boundaryCylinder, euclid3ToProd_symm_apply,
        tangentialCoord_euclideanSplitJoin (n := 3),
        verticalCoord_euclideanSplitJoin (n := 3) (by omega)]
      exact ⟨hz.2.2, abs_lt.2 ⟨hz.1, hz.2.1⟩⟩
    rw [he_symm, ← C.mem_image_toCoord]
    have hmem : euclid3ToProd.symm z ∈ C.toCoord '' Ω ↔
        euclid3ToProd.symm z ∈ C.toCoord '' Ω ∩ boundaryCylinder 3 r₀ M :=
      ⟨fun hx => ⟨hx, hycyl⟩, fun hx => hx.1⟩
    rw [hmem, (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
    simp only [mem_ofPred_eq, euclid3ToProd_symm_apply,
      tangentialCoord_euclideanSplitJoin (n := 3),
      verticalCoord_euclideanSplitJoin (n := 3) (by omega)]
    exact ⟨fun h => h.2, fun h => ⟨hycyl, h⟩⟩

/-- Every `HasLipschitzBoundary` domain in `Euclid3` transports via `euclid3ToProd` to a
`TauCeti` Lipschitz domain with constant `M.toNNReal`. -/
private theorem isLipschitzDomainWith_euclid3ToProd_image {Ω : Set Euclid3} {r₀ M : ℝ}
    (hL : HasLipschitzBoundary r₀ M Ω) :
    (euclid3ToProd '' Ω).IsLipschitzDomainWith M.toNNReal := by
  obtain ⟨_, hr₀, hM, hopen, hcharts⟩ := hasLipschitzBoundary_iff.mp hL
  rw [show euclid3ToProd '' Ω = euclid3ToProd.toAffineIsometryEquiv '' Ω from rfl,
    Set.isLipschitzDomainWith_image_iff]
  refine ⟨hopen, fun z hz => ?_⟩
  obtain ⟨C, hcenter, h0, hlip, hmatch⟩ := hcharts z hz
  obtain ⟨hec, hchart⟩ :=
    isLipschitzChartWith_of_boundaryGraphChart hr₀ hM C h0 hlip hmatch
  exact (Set.isLipschitzDomainAtWith_iff ..).2
    ⟨_, C.profile, (2 * M + 2) * r₀, r₀, hcenter ▸ hec, hchart⟩

/-- A hyperplane `{x : WithLp 2 (ℝ × E) | x.fst = 0}` has Lebesgue measure zero. -/
private theorem volume_fst_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure (WithLp 2 (ℝ × E))) {x | x.fst = 0} = 0 := by
  have hpre : {x : WithLp 2 (ℝ × E) | x.fst = 0} =
      WithLp.ofLp ⁻¹' (({0} : Set ℝ) ×ˢ (univ : Set E)) := by
    ext x
    simp
  rw [hpre, (WithLp.volume_preserving_ofLp ℝ E).measure_preimage
    (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet]
  change (volume.prod volume) (({0} : Set ℝ) ×ˢ (univ : Set E)) = 0
  rw [Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The frontier of a bounded Lipschitz domain in the model space has Lebesgue measure zero. -/
private theorem volume_frontier_eq_zero_of_isLipschitzDomainWith {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Omega : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Omega.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Omega) :
    (volume : Measure (WithLp 2 (ℝ × E))) (frontier Omega) = 0 := by
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  have hsub : frontier Omega ⊆
      ⋃ x ∈ t, (frontier Omega ∩ e x ⁻¹' normalCylinder (a x) (b x)) := by
    intro y hy
    obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.1 (hcover hy)
    exact mem_iUnion₂.2 ⟨x, hxt, hy, hxy⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff t.countable_toSet).2 fun x hx => ?_)
  have hc := (hchart x hx).2.2.toIsLipschitzChart
  have hcont : Continuous (φ x) := hc.lipschitzWith.continuous
  have hmp_e := (e x).measurePreserving
  have hmp_f := measurePreserving_graphFlattening (φ x) hcont
  have hpre_zero : (e x ⁻¹' ((graphFlattening (φ x) hcont) ⁻¹' {z | z.fst = 0})) =
      e x ⁻¹' {z | z.fst = φ x z.snd} := by
    ext y
    simp [sub_eq_zero]
  have hmeas_zero : MeasurableSet ({z : WithLp 2 (ℝ × E) | z.fst = 0}) :=
    isClosed_eq (WithLp.prod_continuous_ofLp 2 ℝ E).fst continuous_const |>.measurableSet
  have hvol_graph : (volume : Measure (WithLp 2 (ℝ × E)))
      (e x ⁻¹' {z | z.fst = φ x z.snd}) = 0 := by
    rw [← hpre_zero, hmp_e.measure_preimage
      (hmeas_zero.preimage (graphFlattening (φ x) hcont).continuous.measurable).nullMeasurableSet,
      hmp_f.measure_preimage hmeas_zero.nullMeasurableSet, volume_fst_eq_zero]
  refine measure_mono_null (fun y hy => ?_) hvol_graph
  exact hc.fst_apply_eq_of_mem_frontier hy.1 hy.2

/-- The frontier of every bounded Lipschitz domain in `Euclid3` has Lebesgue measure zero. -/
theorem volume_frontier_eq_zero_of_isBoundedLipschitzDomain {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    (volume : Measure Euclid3) (frontier Ω) = 0 := by
  obtain ⟨hbdd, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  have hP := isLipschitzDomainWith_euclid3ToProd_image hL
  have hbddP : Bornology.IsBounded (euclid3ToProd '' Ω) :=
    euclid3ToProd.lipschitzWith.isBounded_image hbdd
  have hvolP := volume_frontier_eq_zero_of_isLipschitzDomainWith hP hbddP
  have hfr : frontier (euclid3ToProd '' Ω) = euclid3ToProd '' frontier Ω :=
    (euclid3ToProd.toHomeomorph.image_frontier Ω).symm
  have hpre : frontier Ω = euclid3ToProd ⁻¹' frontier (euclid3ToProd '' Ω) := by
    rw [hfr, Set.preimage_image_eq _ euclid3ToProd.injective]
  rw [hpre, euclid3ToProd.measurePreserving.measure_preimage
    isClosed_frontier.measurableSet.nullMeasurableSet, hvolP]

/-- Exterior shell `ball 0 R \ closure Ω` is a bounded Lipschitz domain whenever `Ω` is a bounded
Lipschitz domain with `closure Ω ⊆ ball 0 (R / 2)` and `0 < R`. -/
private theorem isLipschitzDomainWith_euclid3ToProd_image_shell {Ω : Set Euclid3} {r₀ M R : ℝ}
    (hL : HasLipschitzBoundary r₀ M Ω) (hR : 0 < R)
    (hsub : closure Ω ⊆ ball (0 : Euclid3) (R / 2)) :
    (euclid3ToProd '' (ball (0 : Euclid3) R \ closure Ω)).IsLipschitzDomainWith M.toNNReal := by
  obtain ⟨_, hr₀, hM, hopen, hcharts⟩ := hasLipschitzBoundary_iff.mp hL
  set U : Set Euclid3 := ball (0 : Euclid3) R \ closure Ω
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closure
  rw [show euclid3ToProd '' U = euclid3ToProd.toAffineIsometryEquiv '' U from rfl,
    Set.isLipschitzDomainWith_image_iff]
  refine ⟨hU_open, fun x hx => ?_⟩
  have hxcl : x ∈ closure U := hx.1
  have hxnotU : x ∉ U := by
    have := hx.2
    rwa [hU_open.interior_eq] at this
  by_cases hxb : x ∈ ball (0 : Euclid3) R
  · -- Inner boundary: `x ∈ frontier Ω`.
    have hxclΩ : x ∈ closure Ω := by
      by_contra hnot
      exact hxnotU ⟨hxb, hnot⟩
    have hxnotΩ : x ∉ Ω := by
      intro hxΩ
      obtain ⟨y, hyΩ, hyU⟩ := mem_closure_iff_nhds.1 hxcl Ω (hopen.mem_nhds hxΩ)
      exact hyU.2 (subset_closure hyΩ)
    have hxf : x ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hxclΩ, hxnotΩ⟩
    obtain ⟨C, hcenter, h0, hlip, hmatch⟩ := hcharts x hxf
    obtain ⟨hec, hchart⟩ :=
      isLipschitzChartWith_of_boundaryGraphChart hr₀ hM C h0 hlip hmatch
    set e_C : Euclid3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      ((AffineIsometryEquiv.vaddConst ℝ C.center).symm.trans
        C.rotation.toAffineIsometryEquiv).trans euclid3ToProd.toAffineIsometryEquiv
    have hex : e_C x = 0 := hcenter ▸ hec
    set a := (2 * M + 2) * r₀
    set a' := min a (R / 4)
    set b' := min r₀ (R / 4)
    have ha' : 0 < a' := lt_min (by positivity) (by positivity)
    have hb' : 0 < b' := lt_min hr₀ (by positivity)
    set e' : Euclid3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      e_C.trans flipNormalEquiv.toAffineIsometryEquiv
    refine (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e', -C.profile, a', b', ?_,
      (Set.isLipschitzChartWith_iff ..).2
        ⟨ha', hb', by simp [h0], hchart.lipschitzWith.neg, fun z hz => ?_⟩⟩
    · change flipNormalEquiv (e_C x) = 0
      rw [hex, map_zero]
    · have hz_norm : ‖z‖ < R / 2 := by
        have hlt := norm_lt_add_of_mem_normalCylinder hz
        have ha_le : a' ≤ R / 4 := min_le_right _ _
        have hb_le : b' ≤ R / 4 := min_le_right _ _
        linarith
      have hdist : dist (e'.symm z) x < R / 2 := by
        have h1 : dist (e'.symm z) x = dist z (e' x) := by
          simpa using e'.symm.isometry.dist_eq z (e' x)
        have he'x : e' x = 0 := by
          change flipNormalEquiv (e_C x) = 0
          rw [hex, map_zero]
        rw [h1, he'x, dist_zero_right]
        exact hz_norm
      have hball_z : e'.symm z ∈ ball (0 : Euclid3) R := by
        have hx_half : dist x 0 < R / 2 := by
          simpa [mem_ball] using hsub hxclΩ
        rw [mem_ball]
        linarith [dist_triangle (e'.symm z) x 0]
      have hflip_cyl : flipNormalEquiv z ∈ normalCylinder a r₀ :=
        normalCylinder_mono (min_le_left _ _) (min_le_left _ _)
          (mem_normalCylinder_flipNormalEquiv.2 hz)
      have hsymm_eq : e'.symm z = e_C.symm (flipNormalEquiv z) := by
        change e_C.symm (flipNormalEquiv.symm z) = e_C.symm (flipNormalEquiv z)
        rw [flipNormalEquiv_symm_apply]
      have hcl_iff : e'.symm z ∈ closure Ω ↔ C.profile z.snd ≤ -z.fst := by
        rw [hsymm_eq, ← e_C.injective.mem_set_image]
        constructor
        · intro hmem
          have hm := (hchart.toIsLipschitzChart.image_closure_inter_normalCylinder.subset
            ⟨by simpa using hmem, hflip_cyl⟩).1
          simpa [flipNormalEquiv_fst, flipNormalEquiv_snd] using hm
        · intro hle
          have hm := (hchart.toIsLipschitzChart.image_closure_inter_normalCylinder.superset
            ⟨by simpa [flipNormalEquiv_fst, flipNormalEquiv_snd] using hle, hflip_cyl⟩).1
          simpa using hm
      change e'.symm z ∈ ball (0 : Euclid3) R ∧ e'.symm z ∉ closure Ω ↔
        -C.profile z.snd < z.fst
      rw [hcl_iff, not_le]
      exact ⟨fun h => by linarith [h.2], fun h => ⟨hball_z, by linarith⟩⟩
  · -- Outer boundary: `x ∈ frontier (ball 0 R)`.
    have hxclB : x ∈ closure (ball (0 : Euclid3) R) := closure_mono sdiff_subset hxcl
    have hxfB : x ∈ frontier (ball (0 : Euclid3) R) := by
      rw [frontier, isOpen_ball.interior_eq]
      exact ⟨hxclB, hxb⟩
    have hxnorm : dist x 0 = R := by
      have hsp := frontier_ball_subset_sphere hxfB
      simpa [mem_sphere] using hsp
    have hball_lip :
        (ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) R).IsLipschitzDomainWith
          M.toNNReal :=
      isLipschitzDomainWith_ball 0 hR (Real.toNNReal_pos.2 hM)
    have hball_img : euclid3ToProd '' ball (0 : Euclid3) R =
        ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) R := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        simp only [mem_ball, dist_zero_right] at hw ⊢
        rwa [euclid3ToProd.norm_map]
      · intro hy
        refine ⟨euclid3ToProd.symm y, ?_, euclid3ToProd.apply_symm_apply y⟩
        simp only [mem_ball, dist_zero_right] at hy ⊢
        rwa [euclid3ToProd.symm.norm_map]
    have hfr_ball : frontier (euclid3ToProd '' ball (0 : Euclid3) R) =
        euclid3ToProd '' frontier (ball (0 : Euclid3) R) :=
      (euclid3ToProd.toHomeomorph.image_frontier _).symm
    have hxfP : euclid3ToProd x ∈
        frontier (ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) R) := by
      rw [← hball_img, hfr_ball]
      exact ⟨x, hxfB, rfl⟩
    obtain ⟨eb, φ, a, b, heb0, hcb⟩ := (Set.isLipschitzDomainAtWith_iff ..).1
      (((Set.isLipschitzDomainWith_iff ..).1 hball_lip).2 _ hxfP)
    set a' := min a (R / 4)
    set b' := min b (R / 4)
    have ha' : 0 < a' := lt_min hcb.toIsLipschitzChart.height_pos (by positivity)
    have hb' : 0 < b' := lt_min hcb.toIsLipschitzChart.radius_pos (by positivity)
    set e' : Euclid3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      euclid3ToProd.toAffineIsometryEquiv.trans eb
    refine (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e', φ, a', b', by simpa [e'] using heb0,
      (Set.isLipschitzChartWith_iff ..).2
        ⟨ha', hb', hcb.apply_zero, hcb.lipschitzWith, fun z hz => ?_⟩⟩
    have hz_norm : ‖z‖ < R / 2 := by
      have hlt := norm_lt_add_of_mem_normalCylinder hz
      have ha_le : a' ≤ R / 4 := min_le_right _ _
      have hb_le : b' ≤ R / 4 := min_le_right _ _
      linarith
    have hdist : dist (e'.symm z) x < R / 2 := by
      have h1 : dist (e'.symm z) x = dist z (e' x) := by
        simpa using e'.symm.isometry.dist_eq z (e' x)
      have he'x : e' x = 0 := by simpa [e'] using heb0
      rw [h1, he'x, dist_zero_right]
      exact hz_norm
    have hnotclΩ : e'.symm z ∉ closure Ω := by
      intro hmem
      have hlt : dist (e'.symm z) 0 < R / 2 := by
        simpa [mem_ball] using hsub hmem
      have htri := dist_triangle x (e'.symm z) 0
      rw [dist_comm x (e'.symm z)] at htri
      linarith
    have hball_iff : e'.symm z ∈ ball (0 : Euclid3) R ↔ φ z.snd < z.fst := by
      have hcb_mem := hcb.symm_mem_iff
        (normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz)
      have hsymm_img : eb.symm z ∈ ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) R ↔
          e'.symm z ∈ ball (0 : Euclid3) R := by
        rw [← hball_img]
        change eb.symm z ∈ euclid3ToProd '' ball (0 : Euclid3) R ↔
          euclid3ToProd.symm (eb.symm z) ∈ ball (0 : Euclid3) R
        constructor
        · rintro ⟨w, hw, hweq⟩
          simpa [← hweq] using hw
        · intro hw
          exact ⟨euclid3ToProd.symm (eb.symm z), hw, euclid3ToProd.apply_symm_apply _⟩
      exact hsymm_img.symm.trans hcb_mem
    change (e'.symm z ∈ ball (0 : Euclid3) R ∧ e'.symm z ∉ closure Ω) ↔ φ z.snd < z.fst
    exact ⟨fun h => hball_iff.1 h.1, fun h => ⟨hball_iff.2 h, hnotclΩ⟩⟩

/-- Restriction to an open subset commutes with whole-space affine isometric pullback. -/
private theorem restrictL_compAffineIsometryEquivL_top {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    (g : F ≃ᵃⁱ[ℝ] F') {U : Opens F} {V : Opens F'}
    (hUV : (U : Set F) = g ⁻¹' (V : Set F'))
    (v : W1p (volume : Measure F') ⊤ 2) :
    W1p.restrictL (le_top : U ≤ ⊤)
        (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (by simp) v) =
      W1p.compAffineIsometryEquivL g hUV (W1p.restrictL (le_top : V ≤ ⊤) v) := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := W1p.value_restrictL_ae (le_top : U ≤ ⊤)
    (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (by simp) v)
  have hle : volume.restrict (U : Set F) ≤ volume.restrict ((⊤ : Opens F) : Set F) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have h2 := (W1p.value_compAffineIsometryEquivL_ae g (U := ⊤) (V := ⊤) (by simp) v).filter_mono
    (ae_mono hle)
  have h3 := W1p.value_compAffineIsometryEquivL_ae g hUV (W1p.restrictL (le_top : V ≤ ⊤) v)
  have hmp : MeasurePreserving g (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    have := g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    rwa [← hUV] at this
  have h4 := hmp.quasiMeasurePreserving.ae (W1p.value_restrictL_ae (le_top : V ≤ ⊤) v)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4]

/-- Pulling back by `g` after `g.symm` is the identity on `W^{1,2}(U)`. -/
private theorem compAffineIsometryEquivL_comp_symm {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    (g : F ≃ᵃⁱ[ℝ] F') {U : Opens F} {V : Opens F'}
    (hUV : (U : Set F) = g ⁻¹' (V : Set F')) (hVU : (V : Set F') = g.symm ⁻¹' (U : Set F))
    (u : W1p (volume : Measure F) U 2) :
    W1p.compAffineIsometryEquivL g hUV (W1p.compAffineIsometryEquivL g.symm hVU u) = u :=
  W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hVU hUV u

/-- Transport a Sobolev extension operator from a bounded Lipschitz domain in `WithLp 2 (ℝ × E)`
back to an isometric copy `U` in `F`. Keeping `F` and `E` abstract avoids expensive unification of
concrete product/PiLp instances during `W1p` extension synthesis. -/
private theorem exists_extensionL_of_image_isLipschitzDomainWith {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {U : Opens F} {L : ℝ≥0}
    (hV_lip : (g '' (U : Set F)).IsLipschitzDomainWith L)
    (hV_bdd : Bornology.IsBounded (g '' (U : Set F))) :
    ∃ E_ext : W1p (volume : Measure F) U 2 →L[ℝ] W1p (volume : Measure F) ⊤ 2,
      ∀ u, W1p.restrictL (le_top : U ≤ ⊤) (E_ext u) = u := by
  let V : Opens (WithLp 2 (ℝ × E)) := ⟨g '' (U : Set F), g.toHomeomorph.isOpenMap _ U.isOpen⟩
  have hUV : (U : Set F) = g ⁻¹' (V : Set (WithLp 2 (ℝ × E))) := by
    ext x
    exact g.injective.mem_set_image.symm
  have hVU : (V : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' (U : Set F) := by
    ext y
    change y ∈ g '' (U : Set F) ↔ g.symm y ∈ (U : Set F)
    exact ⟨fun ⟨x, hx, hxy⟩ => by simpa [← hxy] using hx,
      fun hy => ⟨g.symm y, hy, g.apply_symm_apply y⟩⟩
  obtain ⟨T, hT⟩ :=
    W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := V) (p := 2) hV_lip hV_bdd
  refine ⟨(W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (by simp)).comp
    (T.comp (W1p.compAffineIsometryEquivL g.symm hVU)), fun u => ?_⟩
  change W1p.restrictL (le_top : U ≤ ⊤)
    (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (by simp)
      (T (W1p.compAffineIsometryEquivL g.symm hVU u))) = u
  rw [restrictL_compAffineIsometryEquivL_top g hUV]
  have hT_apply : W1p.restrictL (le_top : V ≤ ⊤)
      (T (W1p.compAffineIsometryEquivL g.symm hVU u)) =
      W1p.compAffineIsometryEquivL g.symm hVU u :=
    ContinuousLinearMap.ext_iff.1 hT.1 (W1p.compAffineIsometryEquivL g.symm hVU u)
  rw [hT_apply, compAffineIsometryEquivL_comp_symm g hUV hVU u]

/-- For any bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$, there exist $R > 0$ with
$\overline{\Omega} \subseteq B(0, R/2)$ and a bounded linear Sobolev extension operator from
$W^{1,2}(B(0, R) \setminus \overline{\Omega})$ to $W^{1,2}(\mathbb{R}^3)$ whose restriction to the
exterior shell is the identity. -/
theorem exists_shell_extensionL_of_isBoundedLipschitzDomain {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ (R : ℝ) (_ : 0 < R) (_ : closure Ω ⊆ ball (0 : Euclid3) (R / 2))
      (E_ext : W1p (volume : Measure Euclid3)
        ⟨ball (0 : Euclid3) R \ closure Ω, isOpen_ball.sdiff isClosed_closure⟩ 2 →L[ℝ]
        W1p (volume : Measure Euclid3) ⊤ 2),
      ∀ u, W1p.restrictL le_top (E_ext u) = u := by
  obtain ⟨hbdd, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  have hR_ex : ∃ R : ℝ, 0 < R ∧ closure Ω ⊆ ball (0 : Euclid3) (R / 2) := by
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : Euclid3)
    refine ⟨2 * (max R₀ 0 + 1), by positivity, ?_⟩
    have hcl : closure Ω ⊆ closedBall (0 : Euclid3) (max R₀ 0) :=
      closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)))
        isClosed_closedBall
    exact hcl.trans (closedBall_subset_ball (by linarith))
  obtain ⟨R, hR, hsub⟩ := hR_ex
  let U_E : Opens Euclid3 :=
    ⟨ball (0 : Euclid3) R \ closure Ω, isOpen_ball.sdiff isClosed_closure⟩
  have hU_lip : (euclid3ToProd.toAffineIsometryEquiv '' (U_E : Set Euclid3)).IsLipschitzDomainWith
      M.toNNReal :=
    isLipschitzDomainWith_euclid3ToProd_image_shell hL hR hsub
  have hU_bdd : Bornology.IsBounded (euclid3ToProd.toAffineIsometryEquiv '' (U_E : Set Euclid3)) :=
    euclid3ToProd.lipschitzWith.isBounded_image (isBounded_ball.subset sdiff_subset)
  obtain ⟨E_ext, hE_ext⟩ :=
    exists_extensionL_of_image_isLipschitzDomainWith euclid3ToProd.toAffineIsometryEquiv
      hU_lip hU_bdd
  exact ⟨R, hR, hsub, E_ext, hE_ext⟩

/-- Zero-boundary characterization on a bounded Lipschitz domain in the model space:
if `w ∈ W^{1,2}(ℝ × E)` vanishes a.e. outside `Ω`, then `w|_Ω ∈ W_0^{1,2}(Ω)`. -/
private theorem restrictL_mem_w1p0Submodule_of_ae_zero_outside_prod {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2)
    (hw : ∀ᵐ x ∂volume, x ∉ (Ω : Set (WithLp 2 (ℝ × E))) → W1p.value w x = 0) :
    W1p.restrictL (le_top : Ω ≤ ⊤) w ∈ w1p0Submodule volume Ω 2 := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart,
      ⟨hψ₀, hψ₀c, hψ₀Ω⟩, hψ_all, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ_all
  rw [W1p.mem_w1p0Submodule_iff_forall_lipschitzChartTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top
    hchart hψ₀ hψ₀c hψ₀Ω hψ hM (fun i x _ => hψM i x) (fun i x _ => hgM i x) hs
    (fun x hx => hsum x (subset_closure hx))]
  intro i
  rw [W1p.lipschitzChartTrace_apply,
    ← W1p.mem_w1p0Submodule_iff_normalEpigraphTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top _ _,
    ← W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top
      (hchart i).lipschitzWith]
  -- Build the global Sobolev function `w₃ = (ψ_i w) ∘ e_i⁻¹ ∘ Φ_i⁻¹` on `⊤`.
  let w₁ : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.contDiffSMul (ψ i) (hψ i) (hM i) (fun x _ => hψM i x) (fun x _ => hgM i x) w
  let w₂ : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.compAffineIsometryEquivL (e i).symm (U := ⊤) (V := ⊤) (by simp) w₁
  have hφ_lip : LipschitzWith L (φ i) := (hchart i).lipschitzWith
  have hφ_cont : Continuous (φ i) := hφ_lip.continuous
  let φ_c : C(E, ℝ) := ⟨φ i, hφ_cont⟩
  have hφ_c_lip : LipschitzWith L φ_c := hφ_lip
  let Φ_inv := (graphFlattening (φ_c : E → ℝ) φ_c.continuous).symm
  have hmp_Φ := measurePreserving_graphFlattening_symm (φ_c : E → ℝ) φ_c.continuous
  have hΦ_lip := lipschitzWith_graphFlattening_symm hφ_c_lip
  let w₃ : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.compMeasurePreservingL (U := ⊤) (V := ⊤) (M := 1 + L)
      hmp_Φ (by simp) hΦ_lip.locallyLipschitz.locallyLipschitzOn
      (fun _ _ => by simpa using norm_fderiv_le_of_lipschitz ℝ hΦ_lip) w₂
  have hle_top : (volume : Measure (WithLp 2 (ℝ × E))) ≤
      volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  -- Compute `W1p.value w₃` a.e. on the whole space.
  have hw₁_ae : W1p.value w₁ =ᵐ[volume] fun x => ψ i x • W1p.value w x :=
    (W1p.value_contDiffSMul_ae (hψ i) (hM i) (fun x _ => hψM i x)
      (fun x _ => hgM i x) w).filter_mono (ae_mono hle_top)
  have hw₂_ae : W1p.value w₂ =ᵐ[volume]
      fun y => ψ i ((e i).symm y) • W1p.value w ((e i).symm y) := by
    have h2 : W1p.value w₂ =ᵐ[volume] fun y => W1p.value w₁ ((e i).symm y) :=
      (W1p.value_compAffineIsometryEquivL_ae (e i).symm (U := ⊤) (V := ⊤) (by simp) w₁
        |>.filter_mono (ae_mono hle_top))
    exact h2.trans ((e i).symm.measurePreserving.quasiMeasurePreserving.ae hw₁_ae)
  have hw₃_ae : W1p.value w₃ =ᵐ[volume] fun z =>
      ψ i ((e i).symm (Φ_inv z)) • W1p.value w ((e i).symm (Φ_inv z)) := by
    have h3 : W1p.value w₃ =ᵐ[volume] fun z => W1p.value w₂ (Φ_inv z) :=
      (W1p.value_compMeasurePreservingL_ae (U := ⊤) (V := ⊤) (M := 1 + L)
        hmp_Φ (by simp) hΦ_lip.locallyLipschitz.locallyLipschitzOn
        (fun _ _ => by simpa using norm_fderiv_le_of_lipschitz ℝ hΦ_lip) w₂).filter_mono
        (ae_mono hle_top)
    exact h3.trans (hmp_Φ.quasiMeasurePreserving.ae hw₂_ae)
  -- `w₃` vanishes a.e. outside `normalHalfSpace 0`.
  have hw₃_zero : ∀ᵐ z ∂volume,
      z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) →
      W1p.value w₃ z = 0 := by
    have hw_pull : ∀ᵐ z ∂volume,
        (e i).symm (Φ_inv z) ∉ (Ω : Set (WithLp 2 (ℝ × E))) →
        W1p.value w ((e i).symm (Φ_inv z)) = 0 :=
      hmp_Φ.quasiMeasurePreserving.ae
        ((e i).symm.measurePreserving.quasiMeasurePreserving.ae hw)
    filter_upwards [hw₃_ae, hw_pull] with z hz3 hzw hzH
    rw [hz3]
    by_cases hts : (e i).symm (Φ_inv z) ∈ tsupport (ψ i)
    · have hnotΩ : (e i).symm (Φ_inv z) ∉ (Ω : Set (WithLp 2 (ℝ × E))) := by
        intro hmemΩ
        have hmemG := inter_tsupport_subset_chartEpigraph (hchart i) (hs i) ⟨hmemΩ, hts⟩
        have hlt : φ i (Φ_inv z).snd < (Φ_inv z).fst := by
          simpa using mem_chartEpigraph.1 hmemG
        have hfst : (Φ_inv z).fst = z.fst + φ i z.snd := by simp [Φ_inv, φ_c]
        have hsnd : (Φ_inv z).snd = z.snd := by simp [Φ_inv]
        rw [hfst, hsnd] at hlt
        have hz_pos : 0 < z.fst := by linarith
        exact hzH ((mem_normalHalfSpace 0 z).2 hz_pos)
      rw [hzw hnotΩ, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hts, zero_smul]
  -- On `normalHalfSpace 0`, `w₃` coincides with the flattened localized chart function.
  have heq : W1p.normalEpigraphEquivL (φ := φ_c) hφ_c_lip
      (W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
        (fun x _ => hψM i x) (fun x _ => hgM i x) (hs i)
        (W1p.restrictL (le_top : Ω ≤ ⊤) w)) =
      W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) w₃ := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmp_H : MeasurePreserving Φ_inv
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
        (volume.restrict (normalEpigraph φ_c : Set (WithLp 2 (ℝ × E)))) := by
      have hpre : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
          Φ_inv ⁻¹' (normalEpigraph φ_c : Set (WithLp 2 (ℝ × E))) := by
        rw [← Homeomorph.image_eq_preimage_symm, coe_normalEpigraph, graphFlattening_image_lt]
        ext z
        exact mem_normalHalfSpace 0 z
      rw [hpre]
      exact hmp_Φ.restrict_preimage (normalEpigraph φ_c).isOpen.measurableSet
    have hloc_ae := hmp_H.quasiMeasurePreserving.ae
      (W1p.value_lipschitzChartLocalizeL_ae (hchart i) (hψ i) (hM i)
        (fun x _ => hψM i x) (fun x _ => hgM i x) (hs i)
        (W1p.restrictL (le_top : Ω ≤ ⊤) w))
    have hres_w : ∀ᵐ z ∂volume, (e i).symm (Φ_inv z) ∈ (Ω : Set (WithLp 2 (ℝ × E))) →
        W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) w) ((e i).symm (Φ_inv z)) =
          W1p.value w ((e i).symm (Φ_inv z)) :=
      hmp_Φ.quasiMeasurePreserving.ae
        ((e i).symm.measurePreserving.quasiMeasurePreserving.ae
          ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1p.value_restrictL_ae le_top w)))
    have hw_pull : ∀ᵐ z ∂volume,
        (e i).symm (Φ_inv z) ∉ (Ω : Set (WithLp 2 (ℝ × E))) →
        W1p.value w ((e i).symm (Φ_inv z)) = 0 :=
      hmp_Φ.quasiMeasurePreserving.ae
        ((e i).symm.measurePreserving.quasiMeasurePreserving.ae hw)
    filter_upwards [W1p.value_normalEpigraphEquivL_ae (p := 2) (φ := φ_c) hφ_c_lip _,
      hloc_ae, W1p.value_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) w₃,
      ae_restrict_of_ae hw₃_ae, ae_restrict_of_ae hres_w, ae_restrict_of_ae hw_pull]
      with z hflat hloc hres3 hz3 hresw hzw
    rw [hflat, hloc, hres3, hz3]
    by_cases hmemΩ : (e i).symm (Φ_inv z) ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    · rw [indicator_of_mem hmemΩ, hresw hmemΩ]
    · rw [indicator_of_notMem hmemΩ, hzw hmemΩ, smul_zero]
  rw [heq]
  exact W1p.restrictL_mem_w1p0Submodule_normalHalfSpace (p := 2)
    ENNReal.ofNat_ne_top 0 w₃ hw₃_zero

/-- **Zero-boundary theorem on bounded Lipschitz domains in `Euclid3`.**
If $w \in W^{1,2}(\mathbb{R}^3)$ vanishes almost everywhere outside a bounded Lipschitz domain
$\Omega \subset \mathbb{R}^3$, then its restriction to $\Omega$ belongs to $W_0^{1,2}(\Omega)$. -/
theorem restrictL_mem_w1p0Submodule_of_ae_zero_outside {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω)
    (w : W1p (volume : Measure Euclid3) ⊤ 2)
    (hw : ∀ᵐ x ∂volume, x ∉ Ω → W1p.value w x = 0) :
    W1p.restrictL (le_top : (⟨Ω, hΩ.isOpen⟩ : Opens Euclid3) ≤ ⊤) w ∈
      w1p0Submodule volume ⟨Ω, hΩ.isOpen⟩ 2 := by
  obtain ⟨hbdd, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  let Ω_E : Opens Euclid3 := ⟨Ω, hL.isOpen⟩
  let Ω_P : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
    ⟨euclid3ToProd '' Ω, euclid3ToProd.toHomeomorph.isOpenMap _ hL.isOpen⟩
  have hΩ_P : (Ω_P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith
      M.toNNReal :=
    isLipschitzDomainWith_euclid3ToProd_image hL
  have hbdd_P : Bornology.IsBounded (Ω_P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
    euclid3ToProd.lipschitzWith.isBounded_image hbdd
  let w_P : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ⊤ 2 :=
    W1p.compAffineIsometryEquivL euclid3ToProd.toAffineIsometryEquiv.symm
      (U := ⊤) (V := ⊤) (by simp) w
  have hw_P : ∀ᵐ y ∂volume,
      y ∉ (Ω_P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) →
      W1p.value w_P y = 0 := by
    have hle_top : (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ≤
        volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) : Set _) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    have hval : W1p.value w_P =ᵐ[volume] fun y =>
        W1p.value w (euclid3ToProd.toAffineIsometryEquiv.symm y) :=
      (W1p.value_compAffineIsometryEquivL_ae euclid3ToProd.toAffineIsometryEquiv.symm
        (U := ⊤) (V := ⊤) (by simp) w).filter_mono (ae_mono hle_top)
    have hmp_s := euclid3ToProd.toAffineIsometryEquiv.symm.measurePreserving
    have hpull := hmp_s.quasiMeasurePreserving.ae hw
    filter_upwards [hval, hpull] with y hy1 hy2 hyNot
    rw [hy1]
    refine hy2 fun hmem => hyNot ⟨euclid3ToProd.symm y, hmem, euclid3ToProd.apply_symm_apply y⟩
  have hmem_P : W1p.restrictL (le_top : Ω_P ≤ ⊤) w_P ∈ w1p0Submodule volume Ω_P 2 :=
    restrictL_mem_w1p0Submodule_of_ae_zero_outside_prod hΩ_P hbdd_P w_P hw_P
  have hpre : (Ω_E : Set Euclid3) =
      euclid3ToProd.toAffineIsometryEquiv ⁻¹'
        (Ω_P : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
    ext x
    exact euclid3ToProd.injective.mem_set_image.symm
  have hmem_E := W1p.compAffineIsometryEquivL_mem_w1p0Submodule
    euclid3ToProd.toAffineIsometryEquiv hpre hmem_P
  have heq : W1p.compAffineIsometryEquivL euclid3ToProd.toAffineIsometryEquiv hpre
      (W1p.restrictL (le_top : Ω_P ≤ ⊤) w_P) =
      W1p.restrictL (le_top : Ω_E ≤ ⊤) w := by
    rw [← restrictL_compAffineIsometryEquivL_top euclid3ToProd.toAffineIsometryEquiv hpre w_P,
      compAffineIsometryEquivL_comp_symm euclid3ToProd.toAffineIsometryEquiv (by simp) (by simp) w]
  rwa [heq] at hmem_E

end MeasureTheory

end
