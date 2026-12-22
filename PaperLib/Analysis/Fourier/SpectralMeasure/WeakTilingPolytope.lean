module

public import PaperLib.Analysis.Fourier.SpectralMeasure.SpectralWeakTiling
public import PaperLib.Geometry.Convex.Polytope.NormalCone

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Support

/-!
# Convex Bodies Weakly Tiling Their Complements Are Polytopes

This module proves the Lev–Matolcsi theorem that every compact convex body in
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) that weakly tiles its complement is a convex polytope
(`PaperLib.MeasureTheory.isPolytope_of_weaklyTilesComplement`), and deduces as a corollary that
every compact convex spectral set in $\mathbb{R}^d$ is a convex polytope
(`PaperLib.MeasureTheory.isPolytope_of_isSpectralSet_of_convex`). All results are proved under
standard Lean axioms.

The argument proceeds in four main stages:
1. **Boundary regularity via Minkowski gauges**: at every boundary point $z \in \partial\Omega$
   where the Minkowski gauge of a translate containing $0$ in its interior is Fréchet
   differentiable, the exterior unit normal to $\Omega$ at $z$ is unique; by Rademacher's theorem,
   such regular boundary points are dense in $\partial\Omega$
   (`PaperLib.MeasureTheory.frontier_subset_closure_unique_unit_normal`), and if they realize only
   finitely many distinct unit normals then $\Omega$ is a compact convex polyhedron and hence a
   convex polytope (`PaperLib.MeasureTheory.isPolytope_of_finite_unique_unit_normal`).
2. **Disjointness of opposite-face difference sets**: for regular boundary points with distinct
   unique exterior unit normals $u_1 \neq u_2$, the sets $x_i - F(\Omega, -u_i)$ are pairwise
   disjoint (`PaperLib.MeasureTheory.disjoint_vadd_neg_supportFaceSet_of_unique_normal`).
3. **Support localization and lower measure bound**: if $\mu$ witnesses that $\Omega$ weakly tiles
   its complement, then $\mathrm{supp}(\mu)$ is disjoint from $\mathrm{int}(\Omega) -
   \mathrm{int}(\Omega)$; approximating a regular boundary point $x$ along $x + \delta u$
   outside $\Omega$ and passing to the upper limit shows
   $1 \le \mu(x - F(\Omega, -u))$
   (`PaperLib.MeasureTheory.one_le_measure_vadd_neg_supportFaceSet_of_weaklyTilesComplementWith`).
4. **Finiteness conclusion**: since the sets $x - F(\Omega, -u)$ lie inside the compact difference
   body $\Omega - \Omega$, local finiteness of $\mu$ forces only finitely many unit normals at
   regular boundary points, yielding `PaperLib.MeasureTheory.isPolytope_of_weaklyTilesComplement`.

## Main results

* `PaperLib.MeasureTheory.frontier_subset_closure_unique_unit_normal`: regular boundary points
  (points of `frontier Ω` admitting a unique outward unit normal in `Convex.normalCone Ω {x}`) are
  dense in `frontier Ω` for any compact convex body `Ω`.
* `PaperLib.MeasureTheory.isPolytope_of_finite_unique_unit_normal`: a compact convex body whose
  regular boundary points realize only finitely many outward unit normals is a convex polytope.
* `PaperLib.MeasureTheory.disjoint_vadd_neg_supportFaceSet_of_unique_normal`: pairwise disjointness
  of `x₁ +ᵥ (-Convex.supportFaceSet Ω (-u₁))` and `x₂ +ᵥ (-Convex.supportFaceSet Ω (-u₂))` for
  distinct outward unit normals when at least one basepoint has a unique outward unit normal.
* `PaperLib.MeasureTheory.one_le_measure_vadd_neg_supportFaceSet_of_weaklyTilesComplementWith`:
  measure lower bound `1 ≤ μ (x +ᵥ (-Convex.supportFaceSet Ω (-u)))` at every regular boundary
  point for any weak-tiling measure `μ`.
* `PaperLib.MeasureTheory.isPolytope_of_weaklyTilesComplement`: every compact convex body in
  `EuclideanSpace ℝ (Fin d)` that weakly tiles its complement is a convex polytope.
* `PaperLib.MeasureTheory.isPolytope_of_isSpectralSet_of_convex`: every compact convex spectral set
  in `EuclideanSpace ℝ (Fin d)` is a convex polytope.

## References

* N. Lev and M. Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  *Acta Mathematica* **228** (2022), no. 2, 385–420, Section 4,
  doi:10.4310/acta.2022.v228.n2.a3.
* [R. Schneider, *Convex bodies: the Brunn–Minkowski theory*][schneider2014], 2nd expanded ed.,
  Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, 2014,
  Sections 1.7, 2.2, and 2.4, ISBN 978-1-107-60101-7, doi:10.1017/CBO9781139003858.
* [P. Mattila, *Geometry of sets and measures in Euclidean spaces*][mattila1995], Cambridge Studies
  in Advanced Mathematics 44, Cambridge University Press, 1995, Ch. 7, ISBN 0-521-46576-1,
  doi:10.1017/CBO9780511623813.

## Tags

weak tiling, spectral set, convex body, convex polytope, regular boundary point, fuglede conjecture
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section GaugeRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma frontier_vadd_eq (a : E) (s : Set E) : frontier (a +ᵥ s) = a +ᵥ frontier s := by
  have heq : (Homeomorph.addLeft a) '' s = a +ᵥ s := by
    ext x
    simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [show -a + x = y by rw [← hyx]; abel],
      fun hx ↦ ⟨-a + x, hx, by abel⟩⟩
  have hf : (Homeomorph.addLeft a) '' frontier s = a +ᵥ frontier s := by
    ext x
    simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [show -a + x = y by rw [← hyx]; abel],
      fun hx ↦ ⟨-a + x, hx, by abel⟩⟩
  rw [← heq, ← hf, (Homeomorph.addLeft a).image_frontier s]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma closure_vadd_eq (a : E) (s : Set E) : closure (a +ᵥ s) = a +ᵥ closure s := by
  have heq : (Homeomorph.addLeft a) '' s = a +ᵥ s := by
    ext x
    simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [show -a + x = y by rw [← hyx]; abel],
      fun hx ↦ ⟨-a + x, hx, by abel⟩⟩
  have hc : (Homeomorph.addLeft a) '' closure s = a +ᵥ closure s := by
    ext x
    simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [show -a + x = y by rw [← hyx]; abel],
      fun hx ↦ ⟨-a + x, hx, by abel⟩⟩
  rw [← heq, ← hc, (Homeomorph.addLeft a).image_closure s]

omit [FiniteDimensional ℝ E] in
private lemma convexOn_gauge_of_mem_interior {Ω : Set E} (hconv : Convex ℝ Ω)
    (h0 : (0 : E) ∈ interior Ω) : ConvexOn ℝ Set.univ (gauge Ω) := by
  have hnhds : Ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have habs : Absorbent ℝ Ω := absorbent_nhds_zero hnhds
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc gauge Ω (a • x + b • y) ≤ gauge Ω (a • x) + gauge Ω (b • y) :=
        gauge_add_le hconv habs _ _
    _ = a * gauge Ω x + b * gauge Ω y := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma gauge_differentiableAt_smul_pos {Ω : Set E} {c : ℝ} (hc : 0 < c) {y : E}
    (hy : DifferentiableAt ℝ (gauge Ω) y) : DifferentiableAt ℝ (gauge Ω) (c • y) := by
  let L : E →L[ℝ] E := c⁻¹ • ContinuousLinearMap.id ℝ E
  have hLapp (w : E) : L w = c⁻¹ • w := rfl
  have hLy : L (c • y) = y := by
    rw [hLapp, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hy' : DifferentiableAt ℝ (gauge Ω) (L (c • y)) := by rwa [hLy]
  have hcomp : DifferentiableAt ℝ (fun w : E ↦ c * gauge Ω (L w)) (c • y) :=
    (hy'.comp (c • y) L.differentiableAt).const_mul c
  have heq : (fun w : E ↦ c * gauge Ω (L w)) = gauge Ω := funext fun w ↦ by
    rw [hLapp, gauge_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]
  rwa [heq] at hcomp

private lemma unique_unit_normal_of_differentiableAt_gauge {Ω : Set E}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (h0 : (0 : E) ∈ interior Ω)
    {z : E} (hz_fr : z ∈ frontier Ω) (hdiff : DifferentiableAt ℝ (gauge Ω) z) :
    ∃! u : E, ‖u‖ = 1 ∧ u ∈ _root_.Convex.normalCone Ω {z} := by
  have hnhds : Ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have habs : Absorbent ℝ Ω := absorbent_nhds_zero hnhds
  have hbdd : Bornology.IsVonNBounded ℝ Ω :=
    NormedSpace.isVonNBounded_of_isBounded ℝ hcomp.isBounded
  have hgz : gauge Ω z = 1 := (gauge_eq_one_iff_mem_frontier hconv hnhds).mpr hz_fr
  have hz_mem : z ∈ Ω := (frontier_subset_iff_isClosed.mpr hcomp.isClosed) hz_fr
  let v : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (gauge Ω) z)
  have hfderiv_v : ∀ w : E, fderiv ℝ (gauge Ω) z w = ⟪w, v⟫ := fun w ↦ by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hsubgrad : ∀ w : E, ⟪w - z, v⟫ ≤ gauge Ω w - gauge Ω z := fun w ↦ by
    let φ : ℝ → ℝ := fun t ↦ gauge Ω (z + t • (w - z))
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • (w - z)) (w - z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - z)).const_add z
    have hderiv : HasDerivAt φ (fderiv ℝ (gauge Ω) z (w - z)) 0 := by
      have hd0 : HasFDerivAt (gauge Ω) (fderiv ℝ (gauge Ω) z) (z + (0 : ℝ) • (w - z)) := by
        simpa using hdiff.hasFDerivAt
      exact hd0.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (gauge Ω) z (w - z))) := by
      simpa [φ, slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (φ t - φ 0) / t ≤ gauge Ω w - gauge Ω z := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hconv_g := (convexOn_gauge_of_mem_interior hconv h0).2
        (mem_univ z) (mem_univ w) (by linarith) ht0.le (by ring : (1 - t) + t = 1)
      have harg : z + t • (w - z) = (1 - t) • z + t • w := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hφ0 : φ 0 = gauge Ω z := by simp [φ]
      rw [div_le_iff₀ ht0, hφ0]
      dsimp only [φ]; rw [harg]
      simp only [smul_eq_mul] at hconv_g
      linarith
    rw [← hfderiv_v (w - z)]
    exact le_of_tendsto htend hle
  have hzv_ge : 1 ≤ ⟪z, v⟫ := by
    have h0' := hsubgrad 0
    rw [zero_sub, inner_neg_left, gauge_zero, hgz] at h0'
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0; simp [hv0] at hzv_ge; linarith
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_cone : v ∈ _root_.Convex.normalCone Ω {z} := by
    rw [_root_.Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hz_mem)]
    intro _ hx w hw
    simp only [Set.mem_singleton_iff] at hx; subst hx
    have hwg : gauge Ω w ≤ 1 := by
      have hw_cl : w ∈ closure Ω := subset_closure hw
      exact (gauge_le_one_iff_mem_closure hconv hnhds).mpr hw_cl
    have hle := hsubgrad w
    rw [hgz, inner_sub_left] at hle
    linarith
  let u₀ : E := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hu₀_cone : u₀ ∈ _root_.Convex.normalCone Ω {z} :=
    _root_.Convex.smul_mem_normalCone (inv_nonneg.mpr hv_norm_pos.le) hv_cone
  refine ⟨u₀, ⟨hu₀_norm, hu₀_cone⟩, fun u ⟨hu_norm, hu_cone⟩ ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
  have hru_mem : (r / 2) • u ∈ Ω := interior_subset <| hr_ball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm,
      mul_one]
    linarith
  have hzu_pos : 0 < ⟪z, u⟫ := by
    have hle := (_root_.Convex.mem_normalCone_iff_forall
      (Set.singleton_subset_iff.mpr hz_mem)).mp hu_cone z rfl ((r / 2) • u) hru_mem
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hle
    linarith
  let v' : E := (⟪z, u⟫)⁻¹ • u
  have hzv' : ⟪z, v'⟫ = 1 := by
    simp only [v', real_inner_smul_right, inv_mul_cancel₀ hzu_pos.ne']
  have hwv'_le : ∀ w : E, ⟪w, v'⟫ ≤ gauge Ω w := fun w ↦ by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hgw_pos : 0 < gauge Ω w := (gauge_pos habs hbdd).mpr hw0
      have hw_cl : (gauge Ω w)⁻¹ • w ∈ closure Ω :=
        (gauge_le_one_iff_mem_closure hconv hnhds).mp (by
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgw_pos.le), smul_eq_mul,
            inv_mul_cancel₀ hgw_pos.ne'])
      have hw_scale : (gauge Ω w)⁻¹ • w ∈ Ω := hcomp.isClosed.closure_subset hw_cl
      have hle := (_root_.Convex.mem_normalCone_iff_forall
        (Set.singleton_subset_iff.mpr hz_mem)).mp hu_cone z rfl ((gauge Ω w)⁻¹ • w) hw_scale
      have hle' : ⟪(gauge Ω w)⁻¹ • w, v'⟫ ≤ ⟪z, v'⟫ := by
        simp only [v', real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hzu_pos.le)
      rw [hzv', real_inner_smul_left, inv_mul_le_iff₀ hgw_pos, mul_one] at hle'
      exact hle'
  let h : E → ℝ := fun w ↦ gauge Ω w - ⟪w, v'⟫
  have hh_min : IsLocalMin h z := Filter.Eventually.of_forall fun w ↦ by
    change h z ≤ h w
    simp only [h, hgz, hzv', sub_self]
    linarith [hwv'_le w]
  have hh_fderiv : HasFDerivAt h (fderiv ℝ (gauge Ω) z - innerSL ℝ v') z := by
    have hh_eq : h = fun w : E ↦ gauge Ω w - innerSL ℝ v' w := funext fun w ↦ by
      simp only [h, innerSL_apply_apply, real_inner_comm]
    rw [hh_eq]
    exact hdiff.hasFDerivAt.sub (innerSL ℝ v').hasFDerivAt
  have hzero := hh_min.hasFDerivAt_eq_zero hh_fderiv
  have hv'_eq : v' = v := by
    have hsq : ‖v' - v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hfun := ContinuousLinearMap.ext_iff.mp (sub_eq_zero.mp hzero) (v' - v)
      simp only [innerSL_apply_apply] at hfun
      have hfun' : ⟪v' - v, v⟫ = ⟪v' - v, v'⟫ := by
        rw [← hfderiv_v, hfun, real_inner_comm]
      rw [inner_sub_right]
      linarith
    exact eq_of_sub_eq_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hu_eq : u = ⟪z, u⟫ • v := by
    rw [← hv'_eq]; simp [v', smul_smul, mul_inv_cancel₀ hzu_pos.ne']
  have hnorm1 : ⟪z, u⟫ * ‖v‖ = 1 := by
    have h1 := congrArg norm hu_eq
    rwa [hu_norm, norm_smul, Real.norm_of_nonneg hzu_pos.le, eq_comm] at h1
  have hcoeff : ⟪z, u⟫ = ‖v‖⁻¹ := eq_inv_of_mul_eq_one_left hnorm1
  rw [hu_eq, hcoeff]

private lemma exists_differentiableAt_gauge_mem_frontier_near {Ω : Set E}
    (hconv : Convex ℝ Ω) (h0 : (0 : E) ∈ interior Ω)
    {U : Set E} (hU_open : IsOpen U) (hU_ne : (U ∩ {y : E | 0 < gauge Ω y}).Nonempty) :
    ∃ y ∈ U, 0 < gauge Ω y ∧ DifferentiableAt ℝ (gauge Ω) y := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let b := Module.finBasis ℝ E
  let μ : _root_.MeasureTheory.Measure E := b.addHaar
  have hnhds : Ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  obtain ⟨K, hK⟩ := hconv.lipschitz_gauge hnhds
  have hae : ∀ᵐ y ∂μ, DifferentiableAt ℝ (gauge Ω) y := hK.ae_differentiableAt
  let V : Set E := U ∩ {y : E | 0 < gauge Ω y}
  have hV_open : IsOpen V :=
    hU_open.inter (isOpen_lt continuous_const (continuous_gauge hconv hnhds))
  have hV_pos : 0 < μ V := hV_open.measure_pos μ hU_ne
  by_contra hnone; push Not at hnone
  have hsub : V ⊆ {y : E | ¬ DifferentiableAt ℝ (gauge Ω) y} := fun y hy ↦ hnone y hy.1 hy.2
  have hnull : μ {y : E | ¬ DifferentiableAt ℝ (gauge Ω) y} = 0 := ae_iff.mp hae
  exact hV_pos.ne' (measure_mono_null hsub hnull)

/-- Regular boundary points (points of `frontier Ω` admitting a unique outward unit normal in
`Convex.normalCone Ω {x}`) are dense in `frontier Ω` for any compact convex body `Ω`. -/
theorem frontier_subset_closure_unique_unit_normal {Ω : Set E}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty) :
    frontier Ω ⊆ closure {x ∈ frontier Ω |
      ∃! u : E, ‖u‖ = 1 ∧ u ∈ _root_.Convex.normalCone Ω {x}} := by
  obtain ⟨p, hp⟩ := hint
  let Ω' : Set E := (-p) +ᵥ Ω
  have hconv' : Convex ℝ Ω' := hconv.vadd (-p)
  have hcomp' : IsCompact Ω' := hcomp.vadd (-p)
  have h0' : (0 : E) ∈ interior Ω' := by
    rw [interior_vadd]; exact ⟨p, hp, by simp⟩
  have hnhds' : Ω' ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0'
  have hsub' : frontier Ω' ⊆ closure {x ∈ frontier Ω' |
      ∃! u : E, ‖u‖ = 1 ∧ u ∈ _root_.Convex.normalCone Ω' {x}} := by
    intro x₀ hx₀
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx₀_g : gauge Ω' x₀ = 1 := (gauge_eq_one_iff_mem_frontier hconv' hnhds').mpr hx₀
    let F : E → E := fun y ↦ (gauge Ω' y)⁻¹ • y
    have hF_cont : ContinuousAt F x₀ := by
      refine ContinuousAt.smul ((continuousAt_gauge hconv' hnhds').inv₀ ?_) continuousAt_id
      rw [hx₀_g]; exact one_ne_zero
    have hF_x₀ : F x₀ = x₀ := by simp [F, hx₀_g]
    have hball_nhds : Metric.ball x₀ ε ∈ 𝓝 (F x₀) := by
      rw [hF_x₀]; exact Metric.ball_mem_nhds x₀ hε
    have hU_nhds : {y : E | 0 < gauge Ω' y ∧ dist (F y) x₀ < ε} ∈ 𝓝 x₀ :=
      ((continuousAt_gauge hconv' hnhds').eventually
        (Ioi_mem_nhds (by rw [hx₀_g]; exact zero_lt_one))).and
        (hF_cont.eventually hball_nhds)
    obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := _root_.mem_nhds_iff.mp hU_nhds
    obtain ⟨y, hyU, hgy_pos, hdiff_y⟩ := exists_differentiableAt_gauge_mem_frontier_near
      hconv' h0' hU_open ⟨x₀, hx₀_U, by simp [hx₀_g]⟩
    let z : E := F y
    have hgz : gauge Ω' z = 1 := by
      simp only [z, F, gauge_smul_of_nonneg (inv_nonneg.mpr hgy_pos.le), smul_eq_mul,
        inv_mul_cancel₀ hgy_pos.ne']
    have hz_fr : z ∈ frontier Ω' := (gauge_eq_one_iff_mem_frontier hconv' hnhds').mp hgz
    have hdiff_z : DifferentiableAt ℝ (gauge Ω') z :=
      gauge_differentiableAt_smul_pos (inv_pos.mpr hgy_pos) hdiff_y
    refine ⟨z, ⟨hz_fr, unique_unit_normal_of_differentiableAt_gauge hconv' hcomp' h0'
      hz_fr hdiff_z⟩, ?_⟩
    rw [dist_comm]; exact (hU_sub hyU).2
  intro x hx
  have hx' : (-p) +ᵥ x ∈ frontier Ω' := by
    rw [frontier_vadd_eq]; exact Set.vadd_mem_vadd_set hx
  have hmem := hsub' hx'
  have hS_eq : (-p) +ᵥ {z ∈ frontier Ω |
      ∃! u : E, ‖u‖ = 1 ∧ u ∈ _root_.Convex.normalCone Ω {z}} =
      {z ∈ frontier Ω' | ∃! u : E, ‖u‖ = 1 ∧ u ∈ _root_.Convex.normalCone Ω' {z}} := by
    ext z
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, mem_ofPred_eq,
      Ω', frontier_vadd_eq]
    have hcone : _root_.Convex.normalCone ((-p) +ᵥ Ω) {z} =
        _root_.Convex.normalCone Ω {p + z} := by
      have hsingleton : (-p) +ᵥ ({p + z} : Set E) = {z} := by
        ext w; simp [vadd_eq_add]
      rw [← hsingleton, _root_.Convex.normalCone_vadd]
    rw [hcone]
  rwa [← hS_eq, closure_vadd_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
    vadd_eq_add, add_neg_cancel_left] at hmem

private lemma isPolytope_of_finite_unique_unit_normal_zero {Ω : Set E}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (h0 : (0 : E) ∈ interior Ω)
    (hfin : {u : E | ‖u‖ = 1 ∧ ∃ x ∈ frontier Ω, u ∈ _root_.Convex.normalCone Ω {x} ∧
      ∀ v : E, ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω {x} → v = u}.Finite) :
    _root_.Convex.IsPolytope Ω := by
  let Ureg : Set E := {u : E | ‖u‖ = 1 ∧ ∃ x ∈ frontier Ω, u ∈ _root_.Convex.normalCone Ω {x} ∧
    ∀ v : E, ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω {x} → v = u}
  let c : E → ℝ := fun u ↦ sSup ((fun w : E ↦ ⟪w, u⟫) '' Ω)
  have hc_ge : ∀ u ∈ Ureg, ∀ w ∈ Ω, ⟪w, u⟫ ≤ c u := fun u _ w hw ↦
    le_csSup (hcomp.image (continuous_id.inner continuous_const)).bddAbove ⟨w, hw, rfl⟩
  have hc_pos : ∀ u ∈ Ureg, 0 < c u := fun u hu ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
    have hru : (r / 2) • u ∈ Ω := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu.1,
        mul_one]
      linarith
    have hle := hc_ge u hu ((r / 2) • u) hru
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu.1, one_pow, mul_one] at hle
    linarith
  have hc_att : ∀ u ∈ Ureg, ∀ x ∈ frontier Ω, u ∈ _root_.Convex.normalCone Ω {x} → ⟪x, u⟫ = c u :=
    fun u hu x hx hu_cone ↦ by
      have hx_mem : x ∈ Ω := (frontier_subset_iff_isClosed.mpr hcomp.isClosed) hx
      refine le_antisymm (hc_ge u hu x hx_mem) ?_
      refine csSup_le (Set.Nonempty.image _ ⟨0, interior_subset h0⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (_root_.Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hx_mem)).mp
        hu_cone x rfl w hw
  let P : Set E := ⋂ u ∈ Ureg, {y : E | ⟪y, u⟫ ≤ c u}
  have hΩP : Ω = P := by
    refine Subset.antisymm (fun x hx ↦ mem_iInter₂.mpr fun u hu ↦ hc_ge u hu x hx) ?_
    intro y₀ hy₀P
    by_contra hy₀_not
    have hnhds : Ω ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
    have hgy₀ : 1 < gauge Ω y₀ := by
      by_contra hle; push Not at hle
      exact hy₀_not (hcomp.isClosed.closure_eq ▸ (gauge_le_one_iff_mem_closure hconv hnhds).mp hle)
    let t : ℝ := (1 + (gauge Ω y₀)⁻¹) / 2
    have hgy₀_pos : 0 < gauge Ω y₀ := zero_lt_one.trans hgy₀
    have ht_inv : (gauge Ω y₀)⁻¹ < t := by
      have hlt : (gauge Ω y₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgy₀
      dsimp only [t]; linarith
    have ht_lt1 : t < 1 := by
      have hlt : (gauge Ω y₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgy₀
      dsimp only [t]; linarith
    have ht_pos : 0 < t := (inv_pos.mpr hgy₀_pos).trans ht_inv
    let y₁ : E := t • y₀
    have hgy₁ : 1 < gauge Ω y₁ := by
      dsimp only [y₁]
      rw [gauge_smul_of_nonneg ht_pos.le, smul_eq_mul]
      exact (div_lt_iff₀ hgy₀_pos).mp (by rwa [one_div])
    have hy₁_strict : ∀ u ∈ Ureg, ⟪y₁, u⟫ < c u := fun u hu ↦ by
      have hy₀u : ⟪y₀, u⟫ ≤ c u := mem_iInter₂.mp hy₀P u hu
      calc ⟪y₁, u⟫ = t * ⟪y₀, u⟫ := by simp [y₁, real_inner_smul_left]
        _ ≤ t * c u := mul_le_mul_of_nonneg_left hy₀u ht_pos.le
        _ < 1 * c u := mul_lt_mul_of_pos_right ht_lt1 (hc_pos u hu)
        _ = c u := one_mul _
    let W : Set E := {y : E | 1 < gauge Ω y} ∩ ⋂ u ∈ Ureg, {y : E | ⟪y, u⟫ < c u}
    have hW_open : IsOpen W := by
      refine (isOpen_lt continuous_const (continuous_gauge hconv hnhds)).inter ?_
      exact hfin.isOpen_biInter fun u _ ↦
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hy₁_W : y₁ ∈ W := ⟨hgy₁, mem_iInter₂.mpr hy₁_strict⟩
    obtain ⟨y, hyW, hgy_pos, hdiff_y⟩ := exists_differentiableAt_gauge_mem_frontier_near
      hconv h0 hW_open ⟨y₁, hy₁_W, zero_lt_one.trans hgy₁⟩
    let z : E := (gauge Ω y)⁻¹ • y
    have hgz : gauge Ω z = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgy_pos.le), smul_eq_mul,
        inv_mul_cancel₀ hgy_pos.ne']
    have hz_fr : z ∈ frontier Ω := (gauge_eq_one_iff_mem_frontier hconv hnhds).mp hgz
    have hdiff_z : DifferentiableAt ℝ (gauge Ω) z :=
      gauge_differentiableAt_smul_pos (inv_pos.mpr hgy_pos) hdiff_y
    obtain ⟨u₀, ⟨hu₀_norm, hu₀_cone⟩, hu₀_uniq⟩ :=
      unique_unit_normal_of_differentiableAt_gauge hconv hcomp h0 hz_fr hdiff_z
    have hu₀_Ureg : u₀ ∈ Ureg :=
      ⟨hu₀_norm, z, hz_fr, hu₀_cone, fun v hv hvc ↦ hu₀_uniq v ⟨hv, hvc⟩⟩
    have hzu₀ : ⟪z, u₀⟫ = c u₀ := hc_att u₀ hu₀_Ureg z hz_fr hu₀_cone
    have hyu₀_gt : c u₀ < ⟪y, u₀⟫ := by
      have hy_eq : y = gauge Ω y • z := by
        simp [z, smul_smul, mul_inv_cancel₀ hgy_pos.ne']
      calc c u₀ = 1 * c u₀ := (one_mul _).symm
        _ < gauge Ω y * c u₀ := mul_lt_mul_of_pos_right hyW.1 (hc_pos u₀ hu₀_Ureg)
        _ = gauge Ω y * ⟪z, u₀⟫ := by rw [hzu₀]
        _ = ⟪y, u₀⟫ := by rw [← real_inner_smul_left, ← hy_eq]
    have hyu₀_lt : ⟪y, u₀⟫ < c u₀ := mem_iInter₂.mp hyW.2 u₀ hu₀_Ureg
    linarith
  have : Finite Ureg := hfin.to_subtype
  let g : Ureg → (E →ᴬ[ℝ] ℝ) := fun u ↦
    { toFun := fun x ↦ ⟪x, u.val⟫ - c u.val
      linear := (innerSL ℝ u.val).toLinearMap
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          real_inner_comm u.val]
        rw [inner_add_right]
        ring
      cont := (continuous_id.inner continuous_const).sub continuous_const }
  have hPeq : P = {x : E | ∀ u : Ureg, g u x ≤ 0} := by
    ext x
    simp only [P, mem_iInter, mem_ofPred_eq, g, ContinuousAffineMap.coe_mk]
    exact ⟨fun hx u ↦ sub_nonpos.mpr (hx u.val u.property),
      fun hx u hu ↦ sub_nonpos.mp (hx ⟨u, hu⟩)⟩
  have hpoly_P : TauCeti.IsConvexPolyhedron Ω := by
    rw [hΩP, hPeq]; exact TauCeti.isConvexPolyhedron_setOf_forall g
  exact (_root_.Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨⟨0, interior_subset h0⟩, hcomp, hpoly_P⟩).2

/-- A compact convex body in a finite-dimensional real inner product space whose regular boundary
points realize only finitely many outward unit normals is a convex polytope. -/
theorem isPolytope_of_finite_unique_unit_normal {Ω : Set E}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    (hfin : {u : E | ‖u‖ = 1 ∧ ∃ x ∈ frontier Ω, u ∈ _root_.Convex.normalCone Ω {x} ∧
      ∀ v : E, ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω {x} → v = u}.Finite) :
    _root_.Convex.IsPolytope Ω := by
  obtain ⟨p, hp⟩ := hint
  let Ω' : Set E := (-p) +ᵥ Ω
  have hconv' : Convex ℝ Ω' := hconv.vadd (-p)
  have hcomp' : IsCompact Ω' := hcomp.vadd (-p)
  have h0' : (0 : E) ∈ interior Ω' := by
    rw [interior_vadd]; exact ⟨p, hp, by simp⟩
  have hfin' : {u : E | ‖u‖ = 1 ∧ ∃ x ∈ frontier Ω', u ∈ _root_.Convex.normalCone Ω' {x} ∧
      ∀ v : E, ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω' {x} → v = u}.Finite := by
    convert hfin using 1
    ext u; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨x, hx, hcone, huniq⟩
      have hx' : p + x ∈ frontier Ω := by
        rwa [frontier_vadd_eq, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hx
      have hcone_eq : _root_.Convex.normalCone Ω' {x} = _root_.Convex.normalCone Ω {p + x} := by
        have hs : (-p) +ᵥ ({p + x} : Set E) = {x} := by
          ext w; simp [vadd_eq_add]
        rw [← hs, _root_.Convex.normalCone_vadd]
      exact ⟨p + x, hx', hcone_eq ▸ hcone, fun v hv hvc ↦ huniq v hv (hcone_eq.symm ▸ hvc)⟩
    · rintro ⟨x, hx, hcone, huniq⟩
      have hx' : (-p) + x ∈ frontier Ω' := by
        rw [frontier_vadd_eq]; exact ⟨x, hx, rfl⟩
      have hcone_eq : _root_.Convex.normalCone Ω' {(-p) + x} = _root_.Convex.normalCone Ω {x} := by
        have hs : (-p) +ᵥ ({x} : Set E) = {(-p) + x} := by
          ext w; simp [vadd_eq_add]
        rw [← hs, _root_.Convex.normalCone_vadd]
      exact ⟨(-p) + x, hx', hcone_eq.symm ▸ hcone, fun v hv hvc ↦ huniq v hv (hcone_eq ▸ hvc)⟩
  obtain ⟨S, hS⟩ := isPolytope_of_finite_unique_unit_normal_zero hconv' hcomp' h0' hfin'
  classical
  refine ⟨S.image (p +ᵥ ·), ?_⟩
  have himg : ((S.image (p +ᵥ ·) : Finset E) : Set E) = p +ᵥ (S : Set E) := by
    ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun ⟨a, ha, haz⟩ ↦ by rwa [show -p + z = a by rw [← haz]; abel],
      fun hz ↦ ⟨-p + z, hz, by abel⟩⟩
  rw [himg, convexHull_vadd, hS]
  dsimp only [Ω']
  rw [← add_vadd, add_neg_cancel, zero_vadd]

end GaugeRegularity

section Disjointness

/-- If `x₁, x₂ ∈ Ω`, `u₁` is a unit normal at `x₁`, `u₂` is the unique unit normal at `x₂`, and
`u₁ ≠ u₂`, then `x₁ +ᵥ (-supportFaceSet Ω (-u₁))` and `x₂ +ᵥ (-supportFaceSet Ω (-u₂))` are
disjoint. -/
theorem disjoint_vadd_neg_supportFaceSet_of_unique_normal {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} {x₁ x₂ u₁ u₂ : E}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    (hu₁_norm : ‖u₁‖ = 1) (hu₁_mem : u₁ ∈ _root_.Convex.normalCone Ω {x₁})
    (hu₂_uniq : ∀ v : E, ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω {x₂} → v = u₂)
    (hne : u₁ ≠ u₂) :
    Disjoint (x₁ +ᵥ (-_root_.Convex.supportFaceSet Ω (-u₁)))
      (x₂ +ᵥ (-_root_.Convex.supportFaceSet Ω (-u₂))) := by
  rw [Set.disjoint_left]
  rintro y hy₁ hy₂
  have hz₁ : x₁ - y ∈ _root_.Convex.supportFaceSet Ω (-u₁) := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add] at hy₁
    simpa [sub_eq_add_neg, add_comm] using hy₁
  have hz₂ : x₂ - y ∈ _root_.Convex.supportFaceSet Ω (-u₂) := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add] at hy₂
    simpa [sub_eq_add_neg, add_comm] using hy₂
  have hz₁_le : ⟪x₂ - y, -u₁⟫ ≤ ⟪x₁ - y, -u₁⟫ := hz₁.2 (x₂ - y) hz₂.1
  simp only [inner_neg_right, inner_sub_left, neg_le_neg_iff] at hz₁_le
  have hx₁_le : ⟪x₂, u₁⟫ ≤ ⟪x₁, u₁⟫ :=
    (_root_.Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hx₁)).mp
      hu₁_mem x₁ rfl x₂ hx₂
  have heq : ⟪x₂, u₁⟫ = ⟪x₁, u₁⟫ := le_antisymm hx₁_le (by linarith)
  have hu₁_at_x₂ : u₁ ∈ _root_.Convex.normalCone Ω {x₂} := by
    rw [_root_.Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hx₂)]
    intro _ hx w hw
    simp only [Set.mem_singleton_iff] at hx; subst hx
    rw [heq]
    exact (_root_.Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hx₁)).mp
      hu₁_mem x₁ rfl w hw
  exact hne (hu₂_uniq u₁ hu₁_norm hu₁_at_x₂)

end Disjointness

section SupportAndMeasure

private lemma disjoint_interior_vadd_of_mem_support_weaklyTilesComplementWith {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact Ω) (hwt : WeaklyTilesComplementWith Ω μ)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ μ.support) :
    Disjoint (interior (t +ᵥ Ω)) (interior Ω) := by
  obtain ⟨hmeas, hfin, hae⟩ := weaklyTilesComplementWith_iff.mp hwt
  rw [Set.disjoint_left]
  intro x₀ hx₀_t hx₀
  have hx₀_sub : x₀ - t ∈ interior Ω := by
    rw [interior_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx₀_t
    simpa [sub_eq_add_neg, add_comm] using hx₀_t
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | x₀ - y ∈ interior Ω} ∩ ball t 1
  have hU_open : IsOpen U :=
    (isOpen_interior.preimage (continuous_const.sub continuous_id)).inter isOpen_ball
  have htU : t ∈ U := ⟨hx₀_sub, mem_ball_self zero_lt_one⟩
  have hμU_pos : 0 < μ U := (Measure.mem_support_iff_forall t).mp ht U (hU_open.mem_nhds htU)
  let K : Set (EuclideanSpace ℝ (Fin d)) := closedBall t 1
  have hUK : U ⊆ K := Set.inter_subset_right.trans ball_subset_closedBall
  let ν₁ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let ν₂ : Measure (EuclideanSpace ℝ (Fin d)) := μ.restrict K
  have hν₁_fin : IsFiniteMeasure ν₁ := ⟨by
    rw [Measure.restrict_apply_univ]; exact hcomp.measure_lt_top⟩
  have hν₂_fin : IsFiniteMeasure ν₂ := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall t 1).measure_lt_top⟩
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | p.1 ∈ Ω ∧ p.1 - p.2 ∈ Ω}
  have hS_meas : MeasurableSet S :=
    (hmeas.preimage measurable_fst).inter (hmeas.preimage (measurable_fst.sub measurable_snd))
  have hton : ∫⁻ y, volume (Ω ∩ (y +ᵥ Ω)) ∂ν₂ = 0 := by
    have hswap := lintegral_lintegral_swap
      (f := fun y x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y))
      ((measurable_const.indicator hS_meas).comp measurable_swap).aemeasurable
      (μ := ν₂) (ν := ν₁)
    have hlhs : (∫⁻ y, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν₁ ∂ν₂) =
        ∫⁻ y, volume (Ω ∩ (y +ᵥ Ω)) ∂ν₂ := lintegral_congr fun y ↦ by
      have hm : MeasurableSet {x | x ∈ Ω ∧ x - y ∈ Ω} :=
        hmeas.inter (hmeas.preimage (measurable_id.sub measurable_const))
      have heq_set : {x | x ∈ Ω ∧ x - y ∈ Ω} = Ω ∩ (y +ᵥ Ω) := by
        ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
      rw [show (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          {x | x ∈ Ω ∧ x - y ∈ Ω}.indicator (fun _ ↦ 1) from rfl,
        lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm, heq_set]
      congr 1; ext x; simp
    have hrhs : (∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν₂ ∂ν₁) = 0 := by
      refine (lintegral_eq_zero_iff'
        ((measurable_const.indicator hS_meas).lintegral_prod_right'.aemeasurable)).mpr ?_
      filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hae] with x hxΩ hμx
      have hm : MeasurableSet {y | x - y ∈ Ω} := hmeas.preimage (measurable_const.sub measurable_id)
      rw [show (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          {y | x - y ∈ Ω}.indicator (fun _ ↦ 1) from funext fun y ↦ by
            by_cases hy : x - y ∈ Ω <;> simp [S, hxΩ, hy],
        lintegral_indicator hm, setLIntegral_one]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
        (hμx.trans (Set.indicator_of_notMem (not_not.mpr hxΩ) _)))
    rw [← hlhs, hswap, hrhs]
  have hmeas_y : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ volume (Ω ∩ (y +ᵥ Ω)) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ volume (Ω ∩ (y +ᵥ Ω))) =
        fun y ↦ ν₁ {x | (y, x) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.2 ∈ Ω ∧ p.2 - p.1 ∈ Ω}} := funext fun y ↦ by
      have hm : MeasurableSet {x | x ∈ Ω ∧ x - y ∈ Ω} :=
        hmeas.inter (hmeas.preimage (measurable_id.sub measurable_const))
      have heq_set : {x | x ∈ Ω ∧ x - y ∈ Ω} = Ω ∩ (y +ᵥ Ω) := by
        ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
      rw [show {x | (y, x) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            p.2 ∈ Ω ∧ p.2 - p.1 ∈ Ω}} = {x | x ∈ Ω ∧ x - y ∈ Ω} from rfl,
        Measure.restrict_apply hm, heq_set]
      congr 1; ext x; simp
    rw [heq]; exact measurable_measure_prodMk_left (hS_meas.preimage measurable_swap)
  have hzero_set : ν₂ {y | volume (Ω ∩ (y +ᵥ Ω)) ≠ 0} = 0 :=
    ae_iff.mp ((lintegral_eq_zero_iff' hmeas_y.aemeasurable).mp hton)
  have hU_sub : U ⊆ {y | volume (Ω ∩ (y +ᵥ Ω)) ≠ 0} := fun y hy ↦ by
    have hx₀_int : x₀ ∈ interior Ω ∩ (y +ᵥ interior Ω) := by
      refine ⟨hx₀, ?_⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      simpa [sub_eq_add_neg, add_comm] using hy.1
    have hopen_int : IsOpen (interior Ω ∩ (y +ᵥ interior Ω)) :=
      isOpen_interior.inter (isOpen_interior.vadd y)
    have hsub_int : interior Ω ∩ (y +ᵥ interior Ω) ⊆ Ω ∩ (y +ᵥ Ω) := by
      rintro w ⟨hw₁, hw₂⟩
      exact ⟨interior_subset hw₁, Set.vadd_set_mono interior_subset hw₂⟩
    exact ((hopen_int.measure_pos volume ⟨x₀, hx₀_int⟩).trans_le (measure_mono hsub_int)).ne'
  have hν₂U : ν₂ U = 0 := measure_mono_null hU_sub hzero_set
  rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_left.mpr hUK] at hν₂U
  exact hμU_pos.ne' hν₂U

/-- For a compact convex body `Ω` weakly tiling its complement via `μ`, at every regular boundary
point `x ∈ frontier Ω` with unique outward unit normal `u`, the measure `μ` assigns mass at least
`1` to the closed set `x +ᵥ (-supportFaceSet Ω (-u))`. -/
theorem one_le_measure_vadd_neg_supportFaceSet_of_weaklyTilesComplementWith {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    (hwt : WeaklyTilesComplementWith Ω μ)
    {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier Ω)
    (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ _root_.Convex.normalCone Ω {x})
    (hu_uniq : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω {x} → v = u) :
    1 ≤ μ (x +ᵥ (-_root_.Convex.supportFaceSet Ω (-u))) := by
  obtain ⟨hmeas, hfin, hae⟩ := weaklyTilesComplementWith_iff.mp hwt
  have hx_mem : x ∈ Ω := (frontier_subset_iff_isClosed.mpr hcomp.isClosed) hx
  have hball_compl : ∀ δ : ℝ, 0 < δ → ball (x + δ • u) δ ⊆ Ωᶜ := by
    intro δ hδ w hw hwΩ
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hcs := abs_real_inner_le_norm (w - (x + δ • u)) u
    rw [hu_norm, mul_one] at hcs
    have hlt : ⟪x, u⟫ < ⟪w, u⟫ := by
      have h1 : ⟪w - (x + δ • u), u⟫ = ⟪w, u⟫ - ⟪x, u⟫ - δ := by
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hu_norm, one_pow, mul_one]
        ring
      linarith [(abs_lt.mp (hcs.trans_lt hw)).1]
    have hle := (_root_.Convex.mem_normalCone_iff_forall
      (Set.singleton_subset_iff.mpr hx_mem)).mp hu_mem x rfl w hwΩ
    linarith
  have hz_ex : ∀ n : ℕ, ∃ z : EuclideanSpace ℝ (Fin d),
      z ∈ ball (x + ((n + 1 : ℝ)⁻¹) • u) ((n + 1 : ℝ)⁻¹) ∧ μ {y | z - y ∈ Ω} = 1 := by
    intro n
    let δ : ℝ := (n + 1 : ℝ)⁻¹
    have hδ : 0 < δ := by positivity
    have hpos : 0 < volume (ball (x + δ • u) δ) := measure_ball_pos volume _ hδ
    by_contra hnone; push Not at hnone
    have hsub : ball (x + δ • u) δ ⊆
        {z | μ {y | z - y ∈ Ω} ≠ Ωᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z} := by
      intro z hz heq
      have hzc : z ∈ Ωᶜ := hball_compl δ hδ hz
      simp only [Set.indicator_of_mem hzc] at heq
      exact hnone z hz heq
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  choose z hz_ball hz_meas using hz_ex
  have hz_tend : Tendsto z atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast Nat.succ_le_succ hn
    have h1 : ‖z n - (x + (n + 1 : ℝ)⁻¹ • u)‖ < (n + 1 : ℝ)⁻¹ := by
      simpa [dist_eq_norm] using hz_ball n
    have h2 : ‖(n + 1 : ℝ)⁻¹ • u‖ = (n + 1 : ℝ)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
    have h3 : z n - x = (z n - (x + (n + 1 : ℝ)⁻¹ • u)) + (n + 1 : ℝ)⁻¹ • u := by abel
    rw [dist_eq_norm, h3]
    calc ‖(z n - (x + (n + 1 : ℝ)⁻¹ • u)) + (n + 1 : ℝ)⁻¹ • u‖
        ≤ ‖z n - (x + (n + 1 : ℝ)⁻¹ • u)‖ + ‖(n + 1 : ℝ)⁻¹ • u‖ := norm_add_le _ _
      _ < (n + 1 : ℝ)⁻¹ + (n + 1 : ℝ)⁻¹ := by linarith
      _ ≤ (N + 1 : ℝ)⁻¹ + (N + 1 : ℝ)⁻¹ := by linarith
      _ < ε := by rw [one_div] at hN; linarith
  let E_set : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ (z n +ᵥ (-Ω)) ∩ μ.support
  have hE_meas : ∀ n : ℕ, μ (E_set n) = 1 := fun n ↦ by
    have heq : z n +ᵥ (-Ω) = {y | z n - y ∈ Ω} := by
      ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
    have hzn := hz_meas n
    rw [← heq] at hzn
    have hnull : μ ((z n +ᵥ (-Ω)) ∩ μ.supportᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right Measure.measure_compl_support
    have hsplit : μ (z n +ᵥ (-Ω)) = μ (E_set n) + μ ((z n +ᵥ (-Ω)) ∩ μ.supportᶜ) := by
      have hm_supp : MeasurableSet μ.support := Measure.isClosed_support.measurableSet
      have hsplit0 := (measure_inter_add_sdiff (μ := μ) (z n +ᵥ (-Ω)) hm_supp).symm
      rw [Set.sdiff_eq] at hsplit0
      exact hsplit0
    rw [hnull, add_zero, hzn] at hsplit
    exact hsplit.symm
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let K : Set (EuclideanSpace ℝ (Fin d)) := closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 + ‖x‖ + R)
  have hz_bound : ∀ n : ℕ, ‖z n - x‖ ≤ 2 := fun n ↦ by
    have h1 : ‖z n - (x + (n + 1 : ℝ)⁻¹ • u)‖ ≤ (n + 1 : ℝ)⁻¹ :=
      le_of_lt (by simpa [dist_eq_norm] using hz_ball n)
    have h2 : ‖(n + 1 : ℝ)⁻¹ • u‖ = (n + 1 : ℝ)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
    have h3 : (n + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc ‖z n - x‖ = ‖(z n - (x + (n + 1 : ℝ)⁻¹ • u)) + (n + 1 : ℝ)⁻¹ • u‖ := by
          congr 1; abel
      _ ≤ ‖z n - (x + (n + 1 : ℝ)⁻¹ • u)‖ + ‖(n + 1 : ℝ)⁻¹ • u‖ := norm_add_le _ _
      _ ≤ (n + 1 : ℝ)⁻¹ + (n + 1 : ℝ)⁻¹ := add_le_add h1 h2.le
      _ ≤ 2 := by linarith
  have hE_sub_K : ∀ n : ℕ, E_set n ⊆ K := fun n y hy ↦ by
    have hy' : z n - y ∈ Ω := by
      have := hy.1
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add] at this
      simpa [sub_eq_add_neg, add_comm] using this
    have hR' : ‖z n - y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hy'
    have htri : ‖y‖ ≤ ‖z n - x‖ + ‖x‖ + ‖z n - y‖ := by
      have h4 : y = x + (z n - x) - (z n - y) := by abel
      calc ‖y‖ = ‖(x + (z n - x)) - (z n - y)‖ := by conv_lhs => rw [h4]
        _ ≤ ‖x + (z n - x)‖ + ‖z n - y‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖z n - x‖ + ‖z n - y‖ := by gcongr; exact norm_add_le _ _
        _ = ‖z n - x‖ + ‖x‖ + ‖z n - y‖ := by ring
    rw [mem_closedBall, dist_zero_right]
    exact htri.trans (by linarith [hz_bound n, hR'])
  let F : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun N ↦ closure (⋃ n ≥ N, E_set n)
  have hF_closed : ∀ N, IsClosed (F N) := fun _ ↦ isClosed_closure
  have hF_sub_K : ∀ N, F N ⊆ K := fun N ↦
    closure_minimal (Set.iUnion₂_subset fun n _ ↦ hE_sub_K n) isClosed_closedBall
  have hF_anti : Antitone F := fun N₁ N₂ hN ↦
    closure_mono (Set.iUnion₂_subset fun n hn ↦
      Set.subset_iUnion₂_of_subset n (hN.trans hn) Subset.rfl)
  have hF_ge : ∀ N, 1 ≤ μ (F N) := fun N ↦ by
    have hsub : E_set N ⊆ F N :=
      fun y hy ↦ subset_closure (Set.mem_iUnion₂.mpr ⟨N, le_rfl, hy⟩)
    exact (hE_meas N).ge.trans (measure_mono hsub)
  have hF_inter_ge : 1 ≤ μ (⋂ N : ℕ, F N) := by
    have htend := tendsto_measure_iInter_atTop (μ := μ) (s := F)
      (fun N ↦ (hF_closed N).measurableSet.nullMeasurableSet) hF_anti
      ⟨0, ((measure_mono (hF_sub_K 0)).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne⟩
    exact ge_of_tendsto htend (Eventually.of_forall hF_ge)
  have hF_inter_sub : (⋂ N : ℕ, F N) ⊆ x +ᵥ (-_root_.Convex.supportFaceSet Ω (-u)) := by
    intro y hy
    have hseq : ∀ k : ℕ, ∃ n ≥ k, ∃ yk ∈ E_set n, dist yk y < (k + 1 : ℝ)⁻¹ := fun k ↦ by
      have hyFk := Set.mem_iInter.mp hy k
      obtain ⟨yk, hyk_union, hyk_dist⟩ := Metric.mem_closure_iff.mp hyFk ((k + 1 : ℝ)⁻¹)
        (by positivity)
      obtain ⟨n, hn, hyk_E⟩ := Set.mem_iUnion₂.mp hyk_union
      exact ⟨n, hn, yk, hyk_E, by simpa [dist_comm] using hyk_dist⟩
    choose n hn yk hyk_E hyk_dist using hseq
    have hyk_tend : Tendsto yk atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ (hyk_dist k).trans ?_⟩
      have h1 : (k + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact_mod_cast Nat.succ_le_succ hk
      rw [one_div] at hN
      linarith
    have hzn_tend : Tendsto (fun k ↦ z (n k)) atTop (𝓝 x) :=
      hz_tend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (hn k)⟩)
    have hy_supp : y ∈ μ.support :=
      Measure.isClosed_support.mem_of_tendsto hyk_tend (Eventually.of_forall fun k ↦ (hyk_E k).2)
    have hw_mem : x - y ∈ Ω := by
      refine hcomp.isClosed.mem_of_tendsto (hzn_tend.sub hyk_tend) (Eventually.of_forall fun k ↦ ?_)
      have := (hyk_E k).1
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add] at this
      simpa [sub_eq_add_neg, add_comm] using this
    have hdisj : Disjoint (interior Ω) (interior (y +ᵥ Ω)) :=
      (disjoint_interior_vadd_of_mem_support_weaklyTilesComplementWith hcomp hwt hy_supp).symm
    obtain ⟨f, c₀, hf_a, hf_b⟩ := geometric_hahn_banach_open_open
      hconv.interior isOpen_interior (hconv.vadd y).interior isOpen_interior hdisj
    let v₀ : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hv₀_ne : v₀ ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := hint
      have hb₀ : y + a₀ ∈ interior (y +ᵥ Ω) := by
        rw [interior_vadd]; exact ⟨a₀, ha₀, rfl⟩
      intro hv0
      have hf0 : f = 0 := by
        have h1 : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v₀ = f :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply f
        rw [← h1, hv0, map_zero]
      have h1 := hf_a a₀ ha₀
      have h2 := hf_b (y + a₀) hb₀
      simp only [hf0, zero_apply] at h1 h2
      linarith
    have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    let v : EuclideanSpace ℝ (Fin d) := ‖v₀‖⁻¹ • v₀
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm_pos.le),
        inv_mul_cancel₀ hv₀_norm_pos.ne']
    have hv_inner : ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, v⟫ = ‖v₀‖⁻¹ * f w := fun w ↦ by
      rw [real_inner_smul_right, real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
      simp [v₀]
    let c₁ : ℝ := ‖v₀‖⁻¹ * c₀
    have ha_le : ∀ a ∈ Ω, ⟪a, v⟫ ≤ c₁ := fun a ha ↦ by
      have ha_cl : a ∈ closure (interior Ω) := by
        rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint, hcomp.isClosed.closure_eq]
        exact ha
      have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, v⟫) :=
        continuous_id.inner continuous_const
      refine le_on_closure (fun a' ha' ↦ ?_) hcont.continuousOn continuousOn_const ha_cl
      rw [hv_inner a']
      exact mul_le_mul_of_nonneg_left (hf_a a' ha').le (inv_nonneg.mpr hv₀_norm_pos.le)
    have hb_ge : ∀ b ∈ y +ᵥ Ω, c₁ ≤ ⟪b, v⟫ := fun b hb ↦ by
      have hyΩ_int : (interior (y +ᵥ Ω)).Nonempty := by
        obtain ⟨a₀, ha₀⟩ := hint
        rw [interior_vadd]; exact ⟨y + a₀, a₀, ha₀, rfl⟩
      have hb_cl : b ∈ closure (interior (y +ᵥ Ω)) := by
        rw [(hconv.vadd y).closure_interior_eq_closure_of_nonempty_interior hyΩ_int,
          (hcomp.isClosed.vadd y).closure_eq]
        exact hb
      have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, v⟫) :=
        continuous_id.inner continuous_const
      refine le_on_closure (fun b' hb' ↦ ?_) continuousOn_const hcont.continuousOn hb_cl
      rw [hv_inner b']
      exact mul_le_mul_of_nonneg_left (hf_b b' hb').le (inv_nonneg.mpr hv₀_norm_pos.le)
    have hx_yv : x ∈ y +ᵥ Ω := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      simpa [sub_eq_add_neg, add_comm] using hw_mem
    have hv_cone : v ∈ _root_.Convex.normalCone Ω {x} := by
      rw [_root_.Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hx_mem)]
      intro _ hxw a ha
      rw [Set.mem_singleton_iff.mp hxw]
      exact (ha_le a ha).trans (hb_ge x hx_yv)
    have hvu : v = u := hu_uniq v hv_norm hv_cone
    have hface : x - y ∈ _root_.Convex.supportFaceSet Ω (-u) := by
      refine ⟨hw_mem, fun s hs ↦ ?_⟩
      have h1 : ⟪x, u⟫ ≤ ⟪y + s, u⟫ := by
        rw [← hvu]
        exact (ha_le x hx_mem).trans (hb_ge (y + s) ⟨s, hs, rfl⟩)
      have h2 : x = y + (x - y) := by abel
      rw [h2, inner_add_left, inner_add_left] at h1
      simp only [inner_neg_right, neg_le_neg_iff]
      linarith
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add]
    simpa [sub_eq_add_neg, add_comm] using hface
  exact hF_inter_ge.trans (measure_mono hF_inter_sub)

end SupportAndMeasure

section MainTheorems

/-- **Lev–Matolcsi Weak-Tiling Polytope Theorem**: every compact convex body in
`EuclideanSpace ℝ (Fin d)` that weakly tiles its complement is a convex polytope. -/
theorem isPolytope_of_weaklyTilesComplement {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty)
    (hwt : _root_.MeasureTheory.WeaklyTilesComplement Ω) :
    _root_.Convex.IsPolytope Ω := by
  by_contra hnot_poly
  rw [_root_.MeasureTheory.weaklyTilesComplement_iff] at hwt
  obtain ⟨μ, hμ⟩ := hwt
  let Ureg : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | ‖u‖ = 1 ∧ ∃ x ∈ frontier Ω, u ∈ _root_.Convex.normalCone Ω {x} ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω {x} → v = u}
  have hU_inf : Ureg.Infinite := fun hfin ↦
    hnot_poly (isPolytope_of_finite_unique_unit_normal hconv hcomp hint hfin)
  have hdiff_cpt : IsCompact (Ω - Ω) := by
    have heq : Ω - Ω =
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2) ''
          (Ω ×ˢ Ω) := by
      ext z
      simp only [Set.mem_sub, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩,
        fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩⟩
    rw [heq]
    exact (hcomp.prod hcomp).image (continuous_fst.sub continuous_snd)
  have hdiff_lt : μ (Ω - Ω) < ⊤ := by
    have := hμ.isFiniteMeasureOnCompacts
    exact hdiff_cpt.measure_lt_top
  let M : ℕ := Nat.floor (μ (Ω - Ω)).toReal + 1
  have hM_gt : μ (Ω - Ω) < (M : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hdiff_lt.ne]
    have hlt : (μ (Ω - Ω)).toReal < (M : ℝ) := by
      simpa [M] using Nat.lt_floor_add_one (μ (Ω - Ω)).toReal
    exact (ENNReal.ofReal_lt_natCast (hn := Nat.succ_ne_zero _)).mpr hlt
  obtain ⟨F, hF_sub, hF_card⟩ := hU_inf.exists_subset_card_eq M
  have hchoose : ∀ u : F, ∃ x ∈ frontier Ω, u.val ∈ _root_.Convex.normalCone Ω {x} ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        ‖v‖ = 1 → v ∈ _root_.Convex.normalCone Ω {x} → v = u.val :=
    fun u ↦ (hF_sub u.property).2
  choose x hx_fr hu_cone hu_uniq using hchoose
  let A : F → Set (EuclideanSpace ℝ (Fin d)) := fun u ↦
    x u +ᵥ (-_root_.Convex.supportFaceSet Ω (-u.val))
  have hA_meas : ∀ u : F, MeasurableSet (A u) := fun u ↦
    (((_root_.Convex.isCompact_supportFaceSet hcomp (-u.val)).isClosed.neg).vadd
      (x u)).measurableSet
  have hA_sub : ∀ u : F, A u ⊆ Ω - Ω := fun u y hy ↦ by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add] at hy
    have h1 : x u ∈ Ω := (frontier_subset_iff_isClosed.mpr hcomp.isClosed) (hx_fr u)
    have h2 : -(-x u + y) ∈ Ω := _root_.Convex.supportFaceSet_subset Ω (-u.val) hy
    refine ⟨x u, h1, -(-x u + y), h2, ?_⟩
    abel_nf
  have hA_disj : Pairwise fun u₁ u₂ : F ↦ Disjoint (A u₁) (A u₂) := fun u₁ u₂ hne ↦ by
    have hne' : u₁.val ≠ u₂.val := fun heq ↦ hne (Subtype.ext heq)
    exact disjoint_vadd_neg_supportFaceSet_of_unique_normal
      ((frontier_subset_iff_isClosed.mpr hcomp.isClosed) (hx_fr u₁))
      ((frontier_subset_iff_isClosed.mpr hcomp.isClosed) (hx_fr u₂))
      (hF_sub u₁.property).1 (hu_cone u₁) (hu_uniq u₂) hne'
  have hA_ge : ∀ u : F, 1 ≤ μ (A u) := fun u ↦
    one_le_measure_vadd_neg_supportFaceSet_of_weaklyTilesComplementWith hconv hcomp hint hμ
      (hx_fr u) (hF_sub u.property).1 (hu_cone u) (hu_uniq u)
  have hsum : (M : ℝ≥0∞) ≤ μ (Ω - Ω) := by
    have hdisj' : Set.PairwiseDisjoint (Finset.univ : Finset F) A :=
      fun u₁ _ u₂ _ hne ↦ hA_disj hne
    have hbi := (measure_biUnion_finset (μ := μ) hdisj' fun u _ ↦ hA_meas u).symm
    calc (M : ℝ≥0∞) = (Fintype.card F : ℝ≥0∞) := by simp [hF_card]
      _ = ∑ _u : F, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ u : F, μ (A u) := Finset.sum_le_sum fun u _ ↦ hA_ge u
      _ = μ (⋃ u ∈ (Finset.univ : Finset F), A u) := hbi
      _ ≤ μ (Ω - Ω) := measure_mono (Set.iUnion₂_subset fun u _ ↦ hA_sub u)
  exact hM_gt.not_ge hsum

/-- Every compact convex spectral set in `EuclideanSpace ℝ (Fin d)` is a convex polytope. -/
theorem isPolytope_of_isSpectralSet_of_convex {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hcomp : IsCompact Ω)
    (hspec : _root_.MeasureTheory.IsSpectralSet Ω) :
    _root_.Convex.IsPolytope Ω := by
  have hint : (interior Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Ω ⊆ frontier Ω := by
      intro x hx
      refine ⟨subset_closure hx, ?_⟩
      rw [hemp]; exact Set.notMem_empty x
    exact hspec.volume_pos.ne' (measure_mono_null hsub (hconv.addHaar_frontier volume))
  exact isPolytope_of_weaklyTilesComplement hconv hcomp hint
    (hspec.weaklyTilesComplement hcomp.isBounded)

end MainTheorems

section Witnesses

-- Positive non-vacuity witness: `[0, 1]^d` is compact, convex, and spectral, hence a polytope.
example (d : ℕ) : _root_.Convex.IsPolytope (_root_.MeasureTheory.unitCubeIcc d) := by
  have hconv : Convex ℝ (_root_.MeasureTheory.unitCubeIcc d) := by
    intro x hx y hy a b ha hb hab i
    simp only [_root_.MeasureTheory.mem_unitCubeIcc_iff] at hx hy ⊢
    exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  have hcomp : IsCompact (_root_.MeasureTheory.unitCubeIcc d) := by
    have heq : _root_.MeasureTheory.unitCubeIcc d =
        (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [_root_.MeasureTheory.mem_unitCubeIcc_iff, Set.mem_preimage, Set.mem_univ_pi,
        Set.mem_Icc]
      rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact isPolytope_of_isSpectralSet_of_convex hconv hcomp
    (_root_.MeasureTheory.isSpectralSet_unitCube d)

-- Negative / sharpness witness: the closed unit disk in `ℝ²` has infinitely many extreme points
-- and therefore is not a polytope, so it neither weakly tiles its complement nor is spectral.
example :
    ¬ _root_.MeasureTheory.WeaklyTilesComplement
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ¬ _root_.MeasureTheory.IsSpectralSet
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hnot : ¬ _root_.Convex.IsPolytope B := by
    intro hpoly
    have hfin := hpoly.extremePoints_finite
    have hsphere_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ B.extremePoints ℝ :=
      StrictConvexSpace.sphere_subset_extremePoints_closedBall
        (0 : EuclideanSpace ℝ (Fin 2)) 1
    have hinf : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Infinite := by
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
        WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
      have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun θ ↦ by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [γ, Real.cos_sq_add_sin_sq]
      have hγ_inj : Set.InjOn γ (Set.Ioo 0 1) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
        have hcos := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
        simp only [γ, Matrix.cons_val_zero] at hcos
        exact Real.strictAntiOn_cos.injOn
          ⟨h₁.1.le, h₁.2.le.trans (by linarith [Real.two_le_pi])⟩
          ⟨h₂.1.le, h₂.2.le.trans (by linarith [Real.two_le_pi])⟩ hcos
      exact ((Set.Ioo_infinite (zero_lt_one (α := ℝ))).image hγ_inj).mono
        (Set.image_subset_iff.mpr fun θ _ ↦ hγ_mem θ)
    exact hinf (hfin.subset hsphere_sub)
  have hint : (interior B).Nonempty := ⟨0, Metric.ball_subset_interior_closedBall
    (Metric.mem_ball_self zero_lt_one)⟩
  refine ⟨fun hwt ↦ hnot (isPolytope_of_weaklyTilesComplement (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) hint hwt),
    fun hspec ↦ hnot (isPolytope_of_isSpectralSet_of_convex (convex_closedBall 0 1)
      (isCompact_closedBall 0 1) hspec)⟩

end Witnesses

end PaperLib.MeasureTheory
