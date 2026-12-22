module

public import PaperLib.Geometry.DiscreteConformal.GeodesicEmbedding

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Local Star Geometry, Interior Flatness, and Global Geodesic Homeomorphisms

This module continues `PaperLib.Geometry.DiscreteConformal.GeodesicEmbedding`, establishing
counterclockwise link orientation, vanishing discrete Gaussian curvature at interior vertices,
local star openness, uniform degree bounds, interior link characterization, global finiteness and
connectivity consequences for planar geodesic homeomorphisms, and concrete `[Nontrivial]`
witnesses.

## Main declarations

- `DiscreteConformal.IsGeodesicEmbedding.exists_ccw_cyclic_enum`,
  `DiscreteConformal.IsGeodesicEmbedding.discreteCurvature_eq_zero`,
  `DiscreteConformal.IsGeodesicEmbedding.card_neighbors_le_two_pi_div`.
- `DiscreteConformal.IsGeodesicEmbedding.image_openStar_subset_interior_image_closedStar`,
  `DiscreteConformal.IsGeodesicEmbedding.vertex_mem_interior_image_closedStar`.
- `DiscreteConformal.IsGeodesicEmbedding.card_neighbors_le_two_pi_div_add_one`,
  `DiscreteConformal.IsGeodesicEmbedding.isLinkCycle_of_mem_interior_range`.
- `DiscreteConformal.IsGeodesicHomeomorphism.isLinkCycle_of_isLocallyFiniteSurface`,
  `DiscreteConformal.IsGeodesicHomeomorphism.card_neighbors_le_two_pi_div`,
  `DiscreteConformal.IsGeodesicHomeomorphism.finite_vertices_mem_closedBall`,
  `DiscreteConformal.IsGeodesicHomeomorphism.finite_vertices_mem_ball`,
  `DiscreteConformal.IsGeodesicHomeomorphism.nonempty_vertices`,
  `DiscreteConformal.IsGeodesicHomeomorphism.infinite_vertices`,
  `DiscreteConformal.IsGeodesicHomeomorphism.countable_vertices`,
  `DiscreteConformal.IsGeodesicHomeomorphism.connected_oneSkeleton`.
- `DiscreteConformal.diskSingleTriangle_geodesicEmbedding_witnesses`.

## References

* Song Dai, Tianqi Wu, *Rigidity of the Delaunay triangulations of the plane*, arXiv:2305.02609
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DiscreteConformal

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.Green
open scoped Real

/-! ### 1. Planar Spoke Geometry, Counterclockwise Orientation, and Interior Flatness -/

section LocalStarGeometry

variable {V : Type*}

private noncomputable def linearIsometryEquivComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2) :
    E ≃ₗᵢ[ℝ] ℂ :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).equiv
    Complex.orthonormalBasisOneI (Equiv.refl _)

private lemma triangleDet_zero_exp (α β : ℝ) :
    triangleDet (0 : ℂ) (Complex.exp (↑α * Complex.I)) (Complex.exp (↑β * Complex.I)) =
      Real.sin (β - α) := by
  rw [triangleDet_def]; simp only [sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.sin_sub]; ring

private lemma triangleDet_cramer {u v z : ℂ} :
    (triangleDet 0 z v) • u + (triangleDet 0 u z) • v = (triangleDet 0 u v) • z := by
  apply Complex.ext <;> simp [triangleDet_def] <;> ring

private lemma triangleDet_mul_left (u w₁ w₂ : ℂ) :
    triangleDet 0 (u * w₁) (u * w₂) = ‖u‖ ^ 2 * triangleDet 0 w₁ w₂ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [triangleDet_def]; ring

private lemma abs_triangleDet_le (u v : ℂ) : |triangleDet 0 u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [triangleDet_def]; simp only [sub_zero]
  have h1 := Complex.abs_re_le_norm u; have h2 := Complex.abs_im_le_norm v
  have h3 := Complex.abs_im_le_norm u; have h4 := Complex.abs_re_le_norm v
  calc |u.re * v.im - u.im * v.re| ≤ |u.re| * |v.im| + |u.im| * |v.re| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr
    _ = 2 * ‖u‖ * ‖v‖ := by ring

private lemma complex_polar_Ico (z : ℂ) :
    ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ < 2 * Real.pi ∧ z = ‖z‖ • Complex.exp (↑ψ * Complex.I) := by
  refine ⟨if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi,
    by split_ifs <;> linarith [Complex.neg_pi_lt_arg z],
    by split_ifs <;> linarith [Complex.arg_le_pi z, Real.pi_pos], ?_⟩
  split_ifs
  · rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  · rw [Complex.real_smul, Complex.ofReal_add, add_mul, Complex.exp_add,
      show Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 by
        push_cast; exact Complex.exp_two_pi_mul_I,
      mul_one, Complex.norm_mul_exp_arg_mul_I]

private lemma sin_sector_bounds {θ₀ a ψ : ℝ} (hθ_pos : 0 < θ₀)
    (ha0 : 0 ≤ a) (ha1 : a + θ₀ ≤ 2 * Real.pi) (hψ0 : 0 < ψ) (hψ2pi : ψ < 2 * Real.pi)
    (h1 : 0 ≤ Real.sin (ψ - a)) (h2 : 0 ≤ Real.sin (a + θ₀ - ψ)) :
    a ≤ ψ ∧ ψ ≤ a + θ₀ := by
  have hneg1 {x : ℝ} (hx0 : -Real.pi < x) (hx1 : x < 0) : Real.sin x < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := -x) (by linarith) (by linarith)
    rw [Real.sin_neg] at this; linarith
  have hneg2 {x : ℝ} (hx0 : Real.pi < x) (hx1 : x < 2 * Real.pi) : Real.sin x < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := x - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this; linarith
  refine ⟨by by_contra hlt; push Not at hlt
             have : ψ - a ≤ -Real.pi := by
               by_contra hgt; push Not at hgt; linarith [hneg1 hgt (by linarith)]
             linarith [hneg2 (x := a + θ₀ - ψ) (by linarith) (by linarith)],
          by by_contra hgt; push Not at hgt
             have : a + θ₀ - ψ ≤ -Real.pi := by
               by_contra hgt'; push Not at hgt'; linarith [hneg1 hgt' (by linarith)]
             linarith [hneg2 (x := ψ - a) (by linarith) (by linarith)]⟩

private lemma triangleCoordinates_apply_complex {a b c : ℂ} (hdet : triangleDet a b c ≠ 0)
    (z : ℂ) : triangleCoordinates a b c hdet z = z.re • (b - a) + z.im • (c - a) := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, triangleCoordinates_one, triangleCoordinates_I]

private lemma mem_convexHull_triangle_of_coords {a b c y : ℂ} (hdet : triangleDet a b c ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1)
    (hy : y - a = s • (b - a) + t • (c - a)) : y ∈ convexHull ℝ ({a, b, c} : Set ℂ) := by
  rw [← affineMap_image_standardTriangle a b c hdet]
  refine ⟨⟨s, t⟩, mem_standardTriangle.mpr ⟨hs, ht, hst⟩, ?_⟩
  rw [affineMap_apply]
  change triangleCoordinates a b c hdet ⟨s, t⟩ + a = y
  rw [triangleCoordinates_apply_complex, ← hy]; abel

private lemma mem_convexHull_of_cramer {o p q y : ℂ} (hd : 0 < triangleDet 0 p q)
    (ha : 0 ≤ triangleDet 0 (y - o) q) (hb : 0 ≤ triangleDet 0 p (y - o))
    (hab : triangleDet 0 (y - o) q + triangleDet 0 p (y - o) ≤ triangleDet 0 p q) :
    y ∈ convexHull ℝ ({o, o + p, o + q} : Set ℂ) := by
  have hdet : triangleDet o (o + p) (o + q) ≠ 0 := by
    rw [show triangleDet o (o + p) (o + q) = triangleDet 0 p q by simp [triangleDet_def]]
    exact hd.ne'
  have hcomb : y - o = (triangleDet 0 (y - o) q / triangleDet 0 p q) • (o + p - o) +
      (triangleDet 0 p (y - o) / triangleDet 0 p q) • (o + q - o) := by
    have hc := congrArg (fun z : ℂ ↦ (triangleDet 0 p q)⁻¹ • z)
      (triangleDet_cramer (u := p) (v := q) (z := y - o))
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at hc
    simpa only [add_sub_cancel_left, div_eq_inv_mul] using hc.symm
  exact mem_convexHull_triangle_of_coords hdet (div_nonneg ha hd.le) (div_nonneg hb hd.le)
    (by rw [← add_div]; exact (div_le_one hd).mpr hab) hcomb

private noncomputable def spokeUnit (T : AbstractSimplicialComplex V) (φ : T.Realization → ℂ)
    (i j : V) : ℂ :=
  (‖φ (T.vertex j) - φ (T.vertex i)‖⁻¹ : ℝ) • (φ (T.vertex j) - φ (T.vertex i))

private lemma norm_spokeUnit {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {i j : V} (hij : i ≠ j) :
    ‖spokeUnit T φ i j‖ = 1 := by
  have hpos : 0 < ‖φ (T.vertex j) - φ (T.vertex i)‖ :=
    hφ.inducedMetric_pos_of_ne (Ne.symm hij)
  rw [spokeUnit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma spokeUnit_ne_of_adj {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {i j k : V} (hij : T.oneSkeleton.Adj i j)
    (hik : T.oneSkeleton.Adj i k) (hjk : j ≠ k) :
    spokeUnit T φ i j ≠ spokeUnit T φ i k := by
  classical
  intro heq
  have hmem (a b : V) (hab : T.oneSkeleton.Adj i a) (hba : T.oneSkeleton.Adj i b)
      (hne : a ≠ b) (hsu : spokeUnit T φ i a = spokeUnit T φ i b)
      (hle : ‖φ (T.vertex a) - φ (T.vertex i)‖ ≤ ‖φ (T.vertex b) - φ (T.vertex i)‖) : False := by
    have ha : 0 < ‖φ (T.vertex a) - φ (T.vertex i)‖ := hφ.inducedMetric_pos_of_adj hab.symm
    have hb : 0 < ‖φ (T.vertex b) - φ (T.vertex i)‖ := hφ.inducedMetric_pos_of_adj hba.symm
    set t := ‖φ (T.vertex a) - φ (T.vertex i)‖ / ‖φ (T.vertex b) - φ (T.vertex i)‖
    have hseg : φ (T.vertex a) ∈ segment ℝ (φ (T.vertex i)) (φ (T.vertex b)) := by
      refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one hb).mpr hle), div_nonneg ha.le hb.le,
        sub_add_cancel 1 t, ?_⟩
      have hscale := congrArg (fun w : ℂ ↦ ‖φ (T.vertex a) - φ (T.vertex i)‖ • w) hsu
      simp only [spokeUnit, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at hscale
      rw [show (1 - t) • φ (T.vertex i) + t • φ (T.vertex b) =
        φ (T.vertex i) + t • (φ (T.vertex b) - φ (T.vertex i)) by module]
      rw [show t = ‖φ (T.vertex a) - φ (T.vertex i)‖ * ‖φ (T.vertex b) - φ (T.vertex i)‖⁻¹ from
        div_eq_mul_inv _ _, ← hscale, add_sub_cancel]
    rw [← hφ.image_closedSimplex_of_adj hba] at hseg
    obtain ⟨x, hx, hfx⟩ := hseg
    have hxv := hφ.injective hfx; subst hxv
    have hmem_a : a ∈ ({i, b} : Finset V) := hx (by simp [AbstractSimplicialComplex.support_vertex])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_a
    exact hmem_a.elim hab.ne.symm hne
  rcases le_total ‖φ (T.vertex j) - φ (T.vertex i)‖ ‖φ (T.vertex k) - φ (T.vertex i)‖ with h | h
  · exact hmem j k hij hik hjk heq h
  · exact hmem k j hik hij hjk.symm heq.symm h

private lemma not_mem_openCone_of_isTriangle {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k s : V}
    (htri : IsTriangle T i j k) (his : T.oneSkeleton.Adj i s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    φ (T.vertex s) - φ (T.vertex i) ≠
      a • (φ (T.vertex j) - φ (T.vertex i)) + b • (φ (T.vertex k) - φ (T.vertex i)) := by
  classical
  intro heq
  set t := min (1 / 2 : ℝ) (1 / (2 * (a + b)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have htab : t * (a + b) ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * (a + b)) := min_le_right _ _
    have h2 : 0 < 2 * (a + b) := by linarith
    have := (le_div_iff₀ h2).mp h1; linarith
  set w : ℂ := φ (T.vertex i) + t • (φ (T.vertex s) - φ (T.vertex i))
  have hw_edge : w ∈ φ '' closedSimplex T {i, s} := by
    rw [hφ.image_closedSimplex_of_adj his]
    refine ⟨1 - t, t, by linarith, ht_pos.le, sub_add_cancel 1 t, ?_⟩
    simp only [w]; module
  obtain ⟨σ, hσ, hσ_eq⟩ := htri.2.2.2
  have hσ_fin : σ = {i, j, k} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  have hw_open : w ∈ φ '' openSimplex T {i, j, k} := by
    rw [hφ.image_openSimplex_eq_interior_convexHull Complex.finrank_real_complex htri hσ hσ_eq]
    have hdet := hφ.triangleDet_ne_zero htri
    rw [← affineMap_image_interior_standardTriangle _ _ _ hdet]
    let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
    have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
    have hU_sub : U ⊆ standardTriangle := fun z hz ↦
      mem_standardTriangle.mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    have hmem_int : (⟨t * a, t * b⟩ : ℂ) ∈ interior standardTriangle :=
      interior_maximal hU_sub hU_open ⟨mul_pos ht_pos ha, mul_pos ht_pos hb, by linarith⟩
    refine ⟨⟨t * a, t * b⟩, hmem_int, ?_⟩
    rw [affineMap_apply]
    change triangleCoordinates _ _ _ hdet ⟨t * a, t * b⟩ + φ (T.vertex i) = w
    rw [triangleCoordinates_apply_complex]; simp only [w, heq]; module
  obtain ⟨x, hx, hfx⟩ := hw_edge; obtain ⟨y, hy, hfy⟩ := hw_open
  have hxy := hφ.injective (hfx.trans hfy.symm); subst hxy
  rw [mem_openSimplex_iff] at hy; rw [mem_closedSimplex_iff, hy] at hx
  have h3 : ({i, j, k} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]),
      Finset.card_pair htri.2.1]
  have h2 : ({i, s} : Finset V).card ≤ 2 := Finset.card_le_two
  have := Finset.card_le_card hx; omega

private lemma det_same_sign_of_two_triangles {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i a b c : V}
    (h1 : IsTriangle T i a b) (h2 : IsTriangle T i b c) (hac : a ≠ c) :
    0 < triangleDet 0 (φ (T.vertex a) - φ (T.vertex i)) (φ (T.vertex b) - φ (T.vertex i)) *
      triangleDet 0 (φ (T.vertex b) - φ (T.vertex i)) (φ (T.vertex c) - φ (T.vertex i)) := by
  set p := φ (T.vertex a) - φ (T.vertex i); set q := φ (T.vertex b) - φ (T.vertex i)
  set w := φ (T.vertex c) - φ (T.vertex i)
  set d₁ := triangleDet 0 p q; set d₂ := triangleDet 0 q w; set d₃ := triangleDet 0 p w
  have hd₁ : d₁ ≠ 0 := by
    simpa only [show triangleDet (φ (T.vertex i)) (φ (T.vertex a)) (φ (T.vertex b)) = d₁ by
      simp [d₁, p, q, triangleDet_def]] using hφ.triangleDet_ne_zero h1
  have hd₂ : d₂ ≠ 0 := by
    simpa only [show triangleDet (φ (T.vertex i)) (φ (T.vertex b)) (φ (T.vertex c)) = d₂ by
      simp [d₂, q, w, triangleDet_def]] using hφ.triangleDet_ne_zero h2
  have hrel : d₂ • p + d₁ • w = d₃ • q := by
    apply Complex.ext <;> simp [d₁, d₂, d₃, triangleDet_def] <;> ring
  have hdiv_pos (x y : ℝ) (hxy : 0 < x * y) : 0 < x / y := by
    rw [div_pos_iff]; rcases lt_or_gt_of_ne (left_ne_zero_of_mul hxy.ne') with h | h
    · exact Or.inr ⟨h, by nlinarith⟩
    · exact Or.inl ⟨h, by nlinarith⟩
  by_contra hle; push Not at hle
  have hneg : d₁ * d₂ < 0 := lt_of_le_of_ne hle (mul_ne_zero hd₁ hd₂)
  rcases lt_trichotomy (d₁ * d₃) 0 with hlt | heq0 | hgt
  · refine not_mem_openCone_of_isTriangle hφ h2 h1.adj_12
      (hdiv_pos d₃ d₂ (by nlinarith [mul_self_pos.mpr hd₁])) (hdiv_pos (-d₁) d₂ (by linarith)) ?_
    have h' := congrArg (fun z : ℂ ↦ d₂⁻¹ • z) (show d₂ • p = d₃ • q + (-d₁) • w by
      rw [← hrel]; module)
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hd₂, one_smul] at h'
    simpa only [div_eq_inv_mul, p, q, w] using h'
  · have hd₃ : d₃ = 0 := (mul_eq_zero.mp heq0).resolve_left hd₁
    rw [hd₃, zero_smul] at hrel
    have hc1 : 0 < -d₂ / d₁ := hdiv_pos (-d₂) d₁ (by linarith)
    have hw_eq : w = (-d₂ / d₁) • p := by
      have h' := congrArg (fun z : ℂ ↦ d₁⁻¹ • z) (show d₁ • w = (-d₂) • p by
        rw [show (-d₂) • p = -(d₂ • p) by module, ← sub_eq_zero]; linear_combination hrel)
      simp only [smul_smul, inv_mul_cancel₀ hd₁, one_smul] at h'
      simpa only [div_eq_inv_mul] using h'
    refine spokeUnit_ne_of_adj hφ h2.adj_13 h1.adj_12 hac.symm ?_
    simp only [spokeUnit]; change ‖w‖⁻¹ • w = ‖p‖⁻¹ • p
    rw [hw_eq, norm_smul, Real.norm_of_nonneg hc1.le, mul_inv, smul_smul]
    congr 1; rw [mul_right_comm, inv_mul_cancel₀ hc1.ne', one_mul]
  · refine not_mem_openCone_of_isTriangle hφ h1 h2.adj_13
      (hdiv_pos (-d₂) d₁ (by linarith)) (hdiv_pos d₃ d₁ (by linarith)) ?_
    have h' := congrArg (fun z : ℂ ↦ d₁⁻¹ • z) (show d₁ • w = (-d₂) • p + d₃ • q by
      rw [← hrel]; module)
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hd₁, one_smul] at h'
    simpa only [div_eq_inv_mul, p, q, w] using h'

private lemma spokeUnit_eq_mul_exp {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {i j k : V} (htri : IsTriangle T i j k)
    (hdet : 0 < triangleDet 0 (φ (T.vertex j) - φ (T.vertex i))
      (φ (T.vertex k) - φ (T.vertex i))) :
    spokeUnit T φ i k = spokeUnit T φ i j *
      Complex.exp (↑(triAngle (inducedMetric T φ) i j k) * Complex.I) := by
  set u := φ (T.vertex j) - φ (T.vertex i) with hu_def
  set v := φ (T.vertex k) - φ (T.vertex i) with hv_def
  set θ := triAngle (inducedMetric T φ) i j k
  have hu : 0 < ‖u‖ := hφ.inducedMetric_pos_of_adj htri.adj_12.symm
  have hv : 0 < ‖v‖ := hφ.inducedMetric_pos_of_adj htri.adj_13.symm
  have hnormSq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcos : Real.cos θ = (u.re * v.re + u.im * v.im) / (‖u‖ * ‖v‖) := by
    have hij : inducedMetric T φ i j = ‖u‖ := by rw [inducedMetric_symm, inducedMetric_apply]
    have hik : inducedMetric T φ i k = ‖v‖ := by rw [inducedMetric_symm, inducedMetric_apply]
    have hjk : inducedMetric T φ j k = ‖u - v‖ := by
      simp only [inducedMetric_apply, u, v]; congr 1; abel
    rw [cos_triAngle hφ.isPLMetric_inducedMetric htri, triCosAngle_def, hij, hik, hjk,
      hnormSq (u - v), Complex.sub_re, Complex.sub_im, hnormSq u, hnormSq v]
    have hne : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hu hv).ne'; field_simp; ring
  have hsin : Real.sin θ = triangleDet 0 u v / (‖u‖ * ‖v‖) := by
    have harea := hφ.half_abs_triangleDet_eq_triArea htri
    rw [triArea_def, inducedMetric_symm (i := i) (j := j), inducedMetric_symm (i := i) (j := k),
      inducedMetric_apply, inducedMetric_apply,
      show triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) = triangleDet 0 u v by
        simp [triangleDet_def, u, v], abs_of_pos hdet] at harea
    have hne : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hu hv).ne'
    change (1 / 2 : ℝ) * triangleDet 0 u v = 1 / 2 * ‖u‖ * ‖v‖ * Real.sin θ at harea
    rw [eq_div_iff hne]; linarith
  symm; apply Complex.ext <;>
    simp only [spokeUnit, ← hu_def, ← hv_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin, triangleDet_def] <;>
    (have h1 := hnormSq u; have hu' : ‖u‖ ≠ 0 := hu.ne'; have hv' : ‖v‖ ≠ 0 := hv.ne';
      field_simp; rw [h1]; ring)

private lemma no_wrap_of_pos_fan {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {i : V} {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → V)
    (hc_inj : Function.Injective c)
    (htri : ∀ r : Fin n, IsTriangle T i (c r.castSucc) (c r.succ))
    (hdet : ∀ r : Fin n, 0 < triangleDet 0 (φ (T.vertex (c r.castSucc)) - φ (T.vertex i))
      (φ (T.vertex (c r.succ)) - φ (T.vertex i))) :
    let θ (r : Fin n) := triAngle (inducedMetric T φ) i (c r.castSucc) (c r.succ)
    let α (k : ℕ) := ∑ r : Fin n with r.val < k, θ r
    (∀ k (hk : k ≤ n), spokeUnit T φ i (c ⟨k, by omega⟩) =
      spokeUnit T φ i (c 0) * Complex.exp (↑(α k) * Complex.I)) ∧
    α n < 2 * Real.pi := by
  classical
  intro θ α
  have hα_step (k : ℕ) (hk : k < n) : α (k + 1) = α k + θ ⟨k, hk⟩ := by
    have hfilt : (Finset.univ.filter (fun r : Fin n ↦ r.val < k + 1)) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin n ↦ r.val < k)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp only [α, hfilt]; rw [Finset.sum_insert (by simp)]; ring
  have hsp : ∀ k (hk : k ≤ n), spokeUnit T φ i (c ⟨k, by omega⟩) =
      spokeUnit T φ i (c 0) * Complex.exp (↑(α k) * Complex.I) := by
    intro k hk; induction k with
    | zero => simp [show α 0 = 0 by simp [α]]
    | succ k ih =>
      have hk_lt : k < n := by omega
      have h1 := spokeUnit_eq_mul_exp hφ (htri ⟨k, hk_lt⟩) (hdet ⟨k, hk_lt⟩)
      change spokeUnit T φ i (c ⟨k + 1, by omega⟩) =
        spokeUnit T φ i (c ⟨k, by omega⟩) * Complex.exp (↑(θ ⟨k, hk_lt⟩) * Complex.I) at h1
      rw [h1, ih (by omega), mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        ← hα_step k hk_lt]
  refine ⟨hsp, ?_⟩
  by_contra hge; push Not at hge
  have hex : ∃ k, k ≤ n ∧ 2 * Real.pi ≤ α k := ⟨n, le_rfl, hge⟩
  set k := Nat.find hex
  have hk_spec : k ≤ n ∧ 2 * Real.pi ≤ α k := Nat.find_spec hex
  have hk_le : k ≤ n := hk_spec.1
  have hk0 : 0 < k := by
    by_contra hk0; have hα0 : α k = 0 := by simp [α, show k = 0 by omega]
    linarith [hk_spec.2, Real.pi_pos]
  have hprev : α (k - 1) < 2 * Real.pi := by
    by_contra h; push Not at h; exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, h⟩
  set r : Fin n := ⟨k - 1, by omega⟩
  have hstep : α k = α (k - 1) + θ r := by
    have := hα_step (k - 1) (by omega); rwa [Nat.sub_add_cancel hk0] at this
  rcases eq_or_lt_of_le hk_spec.2 with heq2pi | hgt2pi
  · have hsu := hsp k hk_le
    rw [← heq2pi, show ↑(2 * Real.pi) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one] at hsu
    have hne : c ⟨k, by omega⟩ ≠ c 0 := hc_inj.ne (by simp [Fin.ext_iff]; omega)
    have hadj_k : T.oneSkeleton.Adj i (c ⟨k, by omega⟩) := by
      have := (htri r).adj_13; convert this using 2; ext; simp [r]; omega
    exact spokeUnit_ne_of_adj hφ hadj_k (htri ⟨0, by omega⟩).adj_12 hne hsu
  · set δ₁ := 2 * Real.pi - α (k - 1); set δ₂ := α k - 2 * Real.pi
    have hθ_lt : θ r < Real.pi := triAngle_lt_pi hφ.isPLMetric_inducedMetric (htri r)
    have hθ_pos : 0 < θ r := triAngle_pos hφ.isPLMetric_inducedMetric (htri r)
    have hsin1 : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin2 : 0 < Real.sin δ₂ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsinθ : 0 < Real.sin (θ r) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have htrig : (Real.sin δ₂ : ℂ) + (Real.sin δ₁ : ℂ) * Complex.exp (↑(θ r) * Complex.I) =
        (Real.sin (θ r) : ℂ) * Complex.exp (↑δ₁ * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        rw [show δ₂ = θ r - δ₁ by linarith, Real.sin_sub]; ring
      · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
    have hunit0 : spokeUnit T φ i (c 0) =
        spokeUnit T φ i (c r.castSucc) * Complex.exp (↑δ₁ * Complex.I) := by
      have h1 : spokeUnit T φ i (c r.castSucc) = _ := hsp (k - 1) (by omega)
      rw [h1, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show α (k - 1) + δ₁ = 2 * Real.pi by ring,
        show (↑(2 * Real.pi) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    have hunit_comb : (Real.sin δ₂ / Real.sin (θ r)) • spokeUnit T φ i (c r.castSucc) +
        (Real.sin δ₁ / Real.sin (θ r)) • spokeUnit T φ i (c r.succ) = spokeUnit T φ i (c 0) := by
      rw [spokeUnit_eq_mul_exp hφ (htri r) (hdet r), hunit0]
      simp only [Complex.real_smul, Complex.ofReal_div]
      have hne : (Real.sin (θ r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinθ.ne'
      calc _ = spokeUnit T φ i (c r.castSucc) *
              (((Real.sin δ₂ : ℂ) + (Real.sin δ₁ : ℂ) * Complex.exp (↑(θ r) * Complex.I)) /
                Real.sin (θ r)) := by ring
        _ = _ := by rw [htrig, mul_div_cancel_left₀ _ hne]
    set v₀ := φ (T.vertex (c 0)) - φ (T.vertex i) with hv₀_def
    set v₁ := φ (T.vertex (c r.castSucc)) - φ (T.vertex i) with hv₁_def
    set v₂ := φ (T.vertex (c r.succ)) - φ (T.vertex i) with hv₂_def
    have hn0 : 0 < ‖v₀‖ := hφ.inducedMetric_pos_of_adj (htri ⟨0, by omega⟩).adj_12.symm
    have hn1 : 0 < ‖v₁‖ := hφ.inducedMetric_pos_of_adj (htri r).adj_12.symm
    have hn2 : 0 < ‖v₂‖ := hφ.inducedMetric_pos_of_adj (htri r).adj_13.symm
    refine not_mem_openCone_of_isTriangle hφ (htri r) (htri ⟨0, by omega⟩).adj_12
      (show 0 < ‖v₀‖ * (Real.sin δ₂ / Real.sin (θ r)) * ‖v₁‖⁻¹ by positivity)
      (show 0 < ‖v₀‖ * (Real.sin δ₁ / Real.sin (θ r)) * ‖v₂‖⁻¹ by positivity) ?_
    have h := congrArg (fun z : ℂ ↦ ‖v₀‖ • z) hunit_comb
    simp only [spokeUnit, ← hv₀_def, ← hv₁_def, ← hv₂_def, smul_add, smul_smul,
      mul_inv_cancel₀ hn0.ne', one_smul] at h
    rw [show (⟨0, by omega⟩ : Fin n).castSucc = 0 from Fin.ext rfl]
    simpa only [← hv₀_def, ← hv₁_def, ← hv₂_def, mul_assoc] using h.symm

private lemma det_same_sign_fan {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {i : V} {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → V)
    (hc_inj : Function.Injective c)
    (htri : ∀ r : Fin n, IsTriangle T i (c r.castSucc) (c r.succ)) :
    ∀ r : Fin n, 0 <
      triangleDet 0 (φ (T.vertex (c (⟨0, by omega⟩ : Fin n).castSucc)) - φ (T.vertex i))
        (φ (T.vertex (c (⟨0, by omega⟩ : Fin n).succ)) - φ (T.vertex i)) *
      triangleDet 0 (φ (T.vertex (c r.castSucc)) - φ (T.vertex i))
        (φ (T.vertex (c r.succ)) - φ (T.vertex i)) := by
  let d (r : Fin n) : ℝ :=
    triangleDet 0 (φ (T.vertex (c r.castSucc)) - φ (T.vertex i))
      (φ (T.vertex (c r.succ)) - φ (T.vertex i))
  intro ⟨k, hk⟩; induction k with
  | zero =>
    have hne : d ⟨0, by omega⟩ ≠ 0 := by
      have := hφ.triangleDet_ne_zero (htri ⟨0, by omega⟩)
      rwa [show triangleDet (φ (T.vertex i)) _ _ = d ⟨0, by omega⟩ by
        simp [d, triangleDet_def]] at this
    exact mul_self_pos.mpr hne
  | succ k ih =>
    have hsucc : (⟨k, by omega⟩ : Fin n).succ = (⟨k + 1, hk⟩ : Fin n).castSucc := Fin.ext rfl
    have hstep : 0 < d ⟨k, by omega⟩ * d ⟨k + 1, hk⟩ := by
      simpa only [d, hsucc] using det_same_sign_of_two_triangles hφ (htri ⟨k, by omega⟩)
        (hsucc ▸ htri ⟨k + 1, hk⟩) (hc_inj.ne (Fin.ne_of_val_ne (by dsimp; omega)))
    have hprev := ih (by omega)
    nlinarith [mul_self_pos.mpr (by intro h0; dsimp only [d] at h0; rw [h0, mul_zero] at hprev
                                    linarith : d ⟨k, by omega⟩ ≠ 0)]

/-- Under a planar geodesic embedding `φ : T.Realization → ℂ`, every interior vertex (`IsLinkCycle`)
admits a positively oriented (counterclockwise) cyclic enumeration of its link whose interior
angles sum to `2π`. -/
theorem IsGeodesicEmbedding.exists_ccw_cyclic_enum {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) :
    ∃ (m : ℕ) (hm : 3 ≤ m) (c : Fin m → V), Function.Injective c ∧
      (T.vertexLink i).vertices = Set.range c ∧
      (∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) ∧
      (∀ r : Fin m, 0 < ((φ (T.vertex (c (cycNext (by omega) r))) - φ (T.vertex i)) *
        starRingEnd ℂ (φ (T.vertex (c r)) - φ (T.vertex i))).im) ∧
      ∑ r : Fin m, triAngle (inducedMetric T φ) i (c r) (c (cycNext (by omega) r)) =
        2 * Real.pi := by
  obtain ⟨m, hm, c₀, hc₀_inj, hverts₀, hadj₀, _, htri₀⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  let d (c : Fin m → V) (r : Fin m) : ℝ :=
    triangleDet 0 (φ (T.vertex (c r)) - φ (T.vertex i))
      (φ (T.vertex (c (cycNext hm0 r))) - φ (T.vertex i))
  have hnxt_lt (k : ℕ) (hk : k + 1 < m) : cycNext hm0 ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
    Fin.ext (by rw [cycNext_val, Nat.mod_eq_of_lt hk])
  have hsame (c : Fin m → V) (hc_inj : Function.Injective c)
      (htri : ∀ r : Fin m, IsTriangle T i (c r) (c (cycNext hm0 r))) :
      ∀ r : Fin m, 0 < d c ⟨0, hm0⟩ * d c r := by
    let c' : Fin ((m - 1) + 1) → V := fun k ↦ c ⟨k.val, by omega⟩
    have hc'_inj : Function.Injective c' := fun a b h ↦
      Fin.ext (by have := congrArg Fin.val (hc_inj h); simpa using this)
    have htri' (r : Fin (m - 1)) : IsTriangle T i (c' r.castSucc) (c' r.succ) := by
      simpa only [c', Fin.val_castSucc, Fin.val_succ, hnxt_lt r.val (by omega)] using
        htri ⟨r.val, by omega⟩
    have hfan := det_same_sign_fan hφ (by omega : 1 ≤ m - 1) c' hc'_inj htri'
    intro r
    have h0_eq : cycNext hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := hnxt_lt 0 (by omega)
    by_cases hr : r.val < m - 1
    · have hr_eq : cycNext hm0 r = ⟨r.val + 1, by omega⟩ := hnxt_lt r.val (by omega)
      simpa only [d, c', Fin.val_castSucc, Fin.val_succ, h0_eq, hr_eq] using hfan ⟨r.val, hr⟩
    · have hr_val : r = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hr_val]
      have hlast : cycNext hm0 ⟨m - 1, by omega⟩ = ⟨0, hm0⟩ :=
        Fin.ext (by simp [cycNext_val, Nat.sub_add_cancel hm0])
      have htri_last2 : IsTriangle T i (c (cycNext hm0 ⟨m - 1, by omega⟩))
          (c (cycNext hm0 ⟨0, hm0⟩)) := by rw [hlast]; exact htri ⟨0, hm0⟩
      have hne_last : c ⟨m - 1, by omega⟩ ≠ c (cycNext hm0 ⟨0, hm0⟩) :=
        hc_inj.ne (Fin.ne_of_val_ne (by rw [h0_eq]; simp; omega))
      have hstep : 0 < d c ⟨m - 1, by omega⟩ * d c ⟨0, hm0⟩ := by
        simpa only [d, hlast] using det_same_sign_of_two_triangles hφ (htri ⟨m - 1, by omega⟩)
          htri_last2 hne_last
      linarith
  have hex_pos : ∃ c : Fin m → V, Function.Injective c ∧ (T.vertexLink i).vertices = Set.range c ∧
      (∀ r s : Fin m, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s) ∧
      (∀ r : Fin m, IsTriangle T i (c r) (c (cycNext hm0 r))) ∧ ∀ r : Fin m, 0 < d c r := by
    by_cases hd0 : 0 < d c₀ ⟨0, hm0⟩
    · exact ⟨c₀, hc₀_inj, hverts₀, hadj₀, htri₀, fun r ↦ by
        have := hsame c₀ hc₀_inj htri₀ r; nlinarith⟩
    · have hrev_inv (r : Fin m) : (m - (m - r.val) % m) % m = r.val := by
        by_cases h : r.val = 0
        · simp [h]
        · rw [Nat.mod_eq_of_lt (by omega : m - r.val < m),
            show m - (m - r.val) = r.val by omega, Nat.mod_eq_of_lt r.isLt]
      let rev : Fin m ≃ Fin m :=
        ⟨fun r ↦ ⟨(m - r.val) % m, Nat.mod_lt _ hm0⟩,
         fun r ↦ ⟨(m - r.val) % m, Nat.mod_lt _ hm0⟩,
         fun r ↦ Fin.ext (hrev_inv r), fun r ↦ Fin.ext (hrev_inv r)⟩
      have hrev_nxt (r : Fin m) : rev (cycNext hm0 r) = cycPrev hm0 (rev r) := Fin.ext <| by
        simp only [rev, Equiv.coe_fn_mk, cycNext_val, cycPrev_val]
        by_cases h0 : r.val = 0
        · simp [h0, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        · by_cases h1 : r.val + 1 = m
          · rw [h1, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : m - r.val < m),
              show m - r.val + m - 1 = m by omega, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < m),
              Nat.mod_eq_of_lt (by omega : m - (r.val + 1) < m),
              Nat.mod_eq_of_lt (by omega : m - r.val < m),
              show m - r.val + m - 1 = (m - (r.val + 1)) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m - (r.val + 1) < m)]
      have hrev_adj (r s : Fin m) : cycAdj m (rev r) (rev s) ↔ cycAdj m r s := by
        rw [cycAdj_iff_eq_next_or_prev hm0, cycAdj_iff_eq_next_or_prev hm0]
        constructor
        · rintro (h | h)
          · exact Or.inr (rev.injective (by
              rw [h, ← cycNext_cycPrev hm0 (rev (cycPrev hm0 r)), ← hrev_nxt, cycNext_cycPrev]))
          · exact Or.inl (rev.injective (by rw [hrev_nxt, h]))
        · rintro (rfl | rfl)
          · exact Or.inr (hrev_nxt r)
          · exact Or.inl (by rw [← cycNext_cycPrev hm0 (rev (cycPrev hm0 r)), ← hrev_nxt,
              cycNext_cycPrev])
      let c := c₀ ∘ rev
      have hc_inj : Function.Injective c := hc₀_inj.comp rev.injective
      have hverts : (T.vertexLink i).vertices = Set.range c :=
        hverts₀.trans (Set.ext fun v ↦ ⟨fun ⟨r, hr⟩ ↦ ⟨rev.symm r, by simp [c, hr]⟩,
          fun ⟨r, hr⟩ ↦ ⟨rev r, hr⟩⟩)
      have hadj : ∀ r s, (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔ cycAdj m r s :=
        fun r s ↦ (hadj₀ (rev r) (rev s)).trans (hrev_adj r s)
      have htri : ∀ r, IsTriangle T i (c r) (c (cycNext hm0 r)) := fun r ↦
        vertexLink_oneSkeleton_adj_iff_isTriangle.mp
          ((hadj r (cycNext hm0 r)).mpr (cycAdj_iff.mpr (Or.inl (cycNext_val hm0 r))))
      have hneg0 : d c₀ ⟨0, hm0⟩ < 0 := lt_of_le_of_ne (not_lt.mp hd0) fun h0 ↦ by
        have := hsame c₀ hc₀_inj htri₀ ⟨0, hm0⟩; rw [h0, mul_zero] at this; linarith
      have hd_pos : 0 < d c ⟨0, hm0⟩ := by
        have h1 : d c ⟨0, hm0⟩ = - d c₀ (cycPrev hm0 ⟨0, hm0⟩) := by
          have hr0 : rev ⟨0, hm0⟩ = ⟨0, hm0⟩ := Fin.ext (by simp [rev])
          have hr1 : rev (cycNext hm0 ⟨0, hm0⟩) = cycPrev hm0 ⟨0, hm0⟩ := by rw [hrev_nxt, hr0]
          simp only [d, c, Function.comp_apply, hr0, hr1, cycNext_cycPrev, triangleDet_def]; ring
        have := hsame c₀ hc₀_inj htri₀ (cycPrev hm0 ⟨0, hm0⟩); nlinarith
      exact ⟨c, hc_inj, hverts, hadj, htri, fun r ↦ by have := hsame c hc_inj htri r; nlinarith⟩
  obtain ⟨c, hc_inj, hverts, hadj, htri, hdet_pos⟩ := hex_pos
  refine ⟨m, hm, c, hc_inj, hverts, hadj, fun r ↦ by
    simpa only [show ((φ (T.vertex (c (cycNext hm0 r))) - φ (T.vertex i)) *
      starRingEnd ℂ (φ (T.vertex (c r)) - φ (T.vertex i))).im = d c r by
        simp [d, triangleDet_def]; ring] using hdet_pos r, ?_⟩
  let c' : Fin ((m - 1) + 1) → V := fun k ↦ c ⟨k.val, by omega⟩
  have hc'_inj : Function.Injective c' := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val (hc_inj h); simpa using this)
  have htri' (r : Fin (m - 1)) : IsTriangle T i (c' r.castSucc) (c' r.succ) := by
    simpa only [c', Fin.val_castSucc, Fin.val_succ, hnxt_lt r.val (by omega)] using
      htri ⟨r.val, by omega⟩
  have hdet' (r : Fin (m - 1)) : 0 < triangleDet 0 (φ (T.vertex (c' r.castSucc)) - φ (T.vertex i))
      (φ (T.vertex (c' r.succ)) - φ (T.vertex i)) := by
    simpa only [d, c', Fin.val_castSucc, Fin.val_succ, hnxt_lt r.val (by omega)] using
      hdet_pos ⟨r.val, by omega⟩
  obtain ⟨hsp, hα_lt⟩ := no_wrap_of_pos_fan hφ (by omega : 1 ≤ m - 1) c' hc'_inj htri' hdet'
  dsimp only at hsp hα_lt
  set S_tot := ∑ r : Fin m, triAngle (inducedMetric T φ) i (c r) (c (cycNext hm0 r))
  set r_last : Fin m := ⟨m - 1, by omega⟩
  have hlast_nxt : cycNext hm0 r_last = ⟨0, hm0⟩ :=
    Fin.ext (by simp [r_last, cycNext_val, Nat.sub_add_cancel hm0])
  have hS_split : S_tot = (∑ r : Fin (m - 1) with r.val < m - 1,
      triAngle (inducedMetric T φ) i (c' r.castSucc) (c' r.succ)) +
      triAngle (inducedMetric T φ) i (c r_last) (c (cycNext hm0 r_last)) := by
    rw [show (∑ r : Fin (m - 1) with r.val < m - 1,
        triAngle (inducedMetric T φ) i (c' r.castSucc) (c' r.succ)) =
        ∑ r : Fin (m - 1), triAngle (inducedMetric T φ) i (c' r.castSucc) (c' r.succ) by
      congr 1; ext r; simp]
    let he : Fin m ≃ Fin ((m - 1) + 1) := finCongr (by omega)
    rw [show S_tot = ∑ r : Fin ((m - 1) + 1),
        triAngle (inducedMetric T φ) i (c (he.symm r)) (c (cycNext hm0 (he.symm r))) from
      (Equiv.sum_comp he.symm _).symm, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_
    · rw [show he.symm r.castSucc = ⟨r.val, by omega⟩ from Fin.ext (by simp [he]),
        hnxt_lt r.val (by omega)]; rfl
    · rw [show he.symm (Fin.last (m - 1)) = r_last from Fin.ext (by simp [he, r_last])]
  have hexp1 : Complex.exp (↑S_tot * Complex.I) = 1 := by
    have h1 := hsp (m - 1) le_rfl
    have h2 := spokeUnit_eq_mul_exp hφ (htri r_last) (hdet_pos r_last)
    rw [hlast_nxt] at h2
    have hsp_eq : spokeUnit T φ i (c ⟨0, hm0⟩) =
        spokeUnit T φ i (c ⟨0, hm0⟩) * Complex.exp (↑S_tot * Complex.I) := by
      conv_lhs => rw [h2, show c r_last = c' ⟨m - 1, by omega⟩ from rfl, h1, mul_assoc,
        ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        show _ + _ = S_tot by rw [hS_split, hlast_nxt]]
      rfl
    have hne0 : spokeUnit T φ i (c ⟨0, hm0⟩) ≠ 0 := fun h0 ↦ by
      have := norm_spokeUnit hφ (htri ⟨0, hm0⟩).1; rw [h0, norm_zero] at this; norm_num at this
    exact mul_left_cancel₀ hne0 (by simpa only [mul_one] using hsp_eq.symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hS_eq : S_tot = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk; simp at this; linarith
  have hS_pos : 0 < S_tot := by
    have h1 : 0 ≤ ∑ r : Fin (m - 1) with r.val < m - 1,
        triAngle (inducedMetric T φ) i (c' r.castSucc) (c' r.succ) :=
      Finset.sum_nonneg fun r _ ↦ (triAngle_pos hφ.isPLMetric_inducedMetric (htri' r)).le
    linarith [triAngle_pos hφ.isPLMetric_inducedMetric (htri r_last)]
  have hS_lt : S_tot < 3 * Real.pi := by
    linarith [triAngle_lt_pi hφ.isPLMetric_inducedMetric (htri r_last)]
  have hk1 : k = 1 := by
    have hgt0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [Real.pi_pos])
    have hlt2 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by nlinarith [Real.pi_pos])
    omega
  rw [hS_eq, hk1, Int.cast_one, one_mul]

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`), the discrete Gaussian curvature vanishes at
every interior vertex (`IsLinkCycle`). -/
theorem IsGeodesicEmbedding.discreteCurvature_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i : V} (hlink : (T.vertexLink i).IsLinkCycle) :
    discreteCurvature T (inducedMetric T φ) i = 0 := by
  let e : E ≃ₗᵢ[ℝ] ℂ := linearIsometryEquivComplex hdim
  have hφ' := hφ.comp_linearIsometryEquiv e
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, _, hsum⟩ := hφ'.exists_ccw_cyclic_enum hlink
  rw [show inducedMetric T φ = inducedMetric T (e ∘ φ) from
    (inducedMetric_comp_linearIsometryEquiv T φ e).symm,
    discreteCurvature_eq_two_pi_sub_sum_cyclic (inducedMetric_symm T (e ∘ φ)) hm c hc_inj
      hverts hadj, hsum, sub_self]

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`) whose induced metric is `ε`-uniformly
nondegenerate, every interior vertex (`IsLinkCycle`) has at most `2π / ε` link neighbors. -/
theorem IsGeodesicEmbedding.card_neighbors_le_two_pi_div {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i : V} (hlink : (T.vertexLink i).IsLinkCycle) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) :
    ((T.vertexLink i).vertices.ncard : ℝ) ≤ 2 * Real.pi / ε := by
  let e : E ≃ₗᵢ[ℝ] ℂ := linearIsometryEquivComplex hdim
  have hφ' := hφ.comp_linearIsometryEquiv e
  have hmet : inducedMetric T (e ∘ φ) = inducedMetric T φ :=
    inducedMetric_comp_linearIsometryEquiv T φ e
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, _, hsum⟩ := hφ'.exists_ccw_cyclic_enum hlink
  have hm_eq : (T.vertexLink i).vertices.ncard = m := by
    rw [hverts, Set.ncard_range_of_injective hc_inj, Nat.card_fin]
  have hle : (m : ℝ) * ε ≤ 2 * Real.pi := by
    rw [← hsum, hmet]
    calc (m : ℝ) * ε = ∑ _r : Fin m, ε := by simp
      _ ≤ ∑ r : Fin m, triAngle (inducedMetric T φ) i (c r) (c (cycNext (by omega) r)) :=
        Finset.sum_le_sum fun r _ ↦ hnd.2 _ _ _
          (vertexLink_oneSkeleton_adj_iff_isTriangle.mp ((hadj r (cycNext (by omega) r)).mpr
            (cycAdj_iff.mpr (Or.inl (cycNext_val (by omega) r)))))
  rw [hm_eq, le_div_iff₀ hnd.1]; exact hle

private lemma image_openStar_subset_interior_image_closedStar_complex
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) :
    φ '' T.openStarRealization i ⊆ interior (φ '' closedStar T i) := by
  classical
  obtain ⟨m, hm, c, hc_inj, hverts, hadj, hccw, hsum⟩ := hφ.exists_ccw_cyclic_enum hlink
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  let v (r : Fin m) : ℂ := φ (T.vertex (c r)) - φ (T.vertex i)
  have htri (r : Fin m) : IsTriangle T i (c r) (c (nxt r)) :=
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp
      ((hadj r (nxt r)).mpr (cycAdj_iff.mpr (Or.inl (cycNext_val hm0 r))))
  have hdet_pos (r : Fin m) : 0 < triangleDet 0 (v r) (v (nxt r)) := by
    have h := hccw r
    rwa [show ((φ (T.vertex (c (cycNext (by omega) r))) - φ (T.vertex i)) *
      starRingEnd ℂ (φ (T.vertex (c r)) - φ (T.vertex i))).im =
      triangleDet 0 (v r) (v (nxt r)) by simp [v, nxt, triangleDet_def]; ring] at h
  have hconv_sub (r : Fin m) :
      convexHull ℝ ({φ (T.vertex i), φ (T.vertex i) + v r, φ (T.vertex i) + v (nxt r)} : Set ℂ) ⊆
        φ '' closedStar T i := by
    obtain ⟨σ, hσ, hσ_eq⟩ := (htri r).2.2.2
    have hσ_fin : σ = {i, c r, c (nxt r)} := Finset.coe_inj.mp (by simpa using hσ_eq)
    subst hσ_fin; simp only [v, add_sub_cancel]
    rw [← hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex (htri r) hσ hσ_eq]
    exact Set.image_mono fun x hx ↦ ⟨{i, c r, c (nxt r)}, hσ, by simp, hx⟩
  let θ (r : Fin m) : ℝ := triAngle (inducedMetric T φ) i (c r) (c (nxt r))
  let α (k : ℕ) : ℝ := ∑ s : Fin m with s.val < k, θ s
  have hα_step (r : Fin m) : α (r.val + 1) = α r.val + θ r := by
    have hfilt : (Finset.univ.filter (fun s : Fin m ↦ s.val < r.val + 1)) =
        insert r (Finset.univ.filter (fun s : Fin m ↦ s.val < r.val)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp only [α, hfilt]; rw [Finset.sum_insert (by simp)]; ring
  have hα_m : α m = 2 * Real.pi := by
    rw [← hsum]; simp only [α]; congr 1; ext s; simp
  set u₀ : ℂ := spokeUnit T φ i (c ⟨0, hm0⟩)
  have hu₀_norm : ‖u₀‖ = 1 := norm_spokeUnit hφ (htri ⟨0, hm0⟩).1
  have hsp : ∀ k (hk : k < m), spokeUnit T φ i (c ⟨k, hk⟩) =
      u₀ * Complex.exp (↑(α k) * Complex.I) := by
    intro k hk; induction k with
    | zero => simp [u₀, show α 0 = 0 by simp [α]]
    | succ k ih =>
      have h1 := spokeUnit_eq_mul_exp hφ (htri ⟨k, by omega⟩) (hdet_pos ⟨k, by omega⟩)
      have hnxt : nxt ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
        Fin.ext (by simp [nxt, cycNext_val, Nat.mod_eq_of_lt hk])
      change spokeUnit T φ i (c (nxt ⟨k, by omega⟩)) =
        spokeUnit T φ i (c ⟨k, by omega⟩) * Complex.exp (↑(θ ⟨k, by omega⟩) * Complex.I) at h1
      rw [← hnxt, h1, ih (by omega), mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        ← hα_step ⟨k, by omega⟩]
  have hsp_nxt (r : Fin m) : spokeUnit T φ i (c (nxt r)) =
      u₀ * Complex.exp (↑(α (r.val + 1)) * Complex.I) := by
    by_cases hlast : r.val + 1 = m
    · rw [show nxt r = ⟨0, hm0⟩ from Fin.ext (by simp [nxt, cycNext_val, hlast]), hlast, hα_m,
        show (↑(2 * Real.pi) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    · have hlt : r.val + 1 < m := by omega
      rw [show nxt r = ⟨r.val + 1, hlt⟩ from
        Fin.ext (by simp [nxt, cycNext_val, Nat.mod_eq_of_lt hlt])]
      exact hsp (r.val + 1) hlt
  rintro _ ⟨x, hx_star, rfl⟩
  have hx_star : 0 < x.val i := T.mem_openStarRealization.mp hx_star
  have hi_supp : i ∈ x.val.support := Finsupp.mem_support_iff.mpr hx_star.ne'
  by_cases hτ : (x.val.support.erase i).Nonempty
  · have hmem_lk : x.val.support.erase i ∈ T.vertexLink i :=
      T.mem_vertexLink_iff.mpr ⟨hτ, Finset.notMem_erase i _,
        by rw [Finset.insert_erase hi_supp]; exact support_mem T x⟩
    obtain ⟨ρ, hρ_mem, hτ_sub, hρ_card⟩ := (isLinkCycle_iff.mp hlink).2.1.exists_coface hmem_lk
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hρ_card
    have hadj_uw : (T.vertexLink i).oneSkeleton.Adj u w :=
      PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huw, hρ_mem⟩
    obtain ⟨p, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uw.symm
    obtain ⟨q, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uw
    have hsub_ins : x.val.support ⊆ {i, c p, c q} := by
      rw [← Finset.insert_erase hi_supp]; exact Finset.insert_subset_insert i hτ_sub
    have hex_r : ∃ r : Fin m, x.val.support ⊆ {i, c r, c (nxt r)} := by
      rcases (cycAdj_iff_eq_next_or_prev hm0 p q).mp ((hadj p q).mp hadj_uw) with rfl | rfl
      · exact ⟨p, hsub_ins⟩
      · refine ⟨cycPrev hm0 p, hsub_ins.trans fun z hz ↦ ?_⟩
        simp only [nxt, cycNext_cycPrev, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    obtain ⟨r, hr_supp⟩ := hex_r
    by_cases hfull : x.val.support = {i, c r, c (nxt r)}
    · obtain ⟨σ, hσ, hσ_eq⟩ := (htri r).2.2.2
      have hσ_fin : σ = {i, c r, c (nxt r)} := Finset.coe_inj.mp (by simpa using hσ_eq)
      subst hσ_fin
      have hint_tri : φ x ∈ interior (convexHull ℝ
          ({φ (T.vertex i), φ (T.vertex (c r)), φ (T.vertex (c (nxt r)))} : Set ℂ)) := by
        rw [← hφ.image_openSimplex_eq_interior_convexHull Complex.finrank_real_complex
          (htri r) hσ hσ_eq]
        exact ⟨x, hfull, rfl⟩
      have hsub' := hconv_sub r; simp only [v, add_sub_cancel] at hsub'
      exact interior_mono hsub' hint_tri
    · have hex_edge : ∃ s : Fin m, x.val.support ⊆ {i, c s} := by
        obtain ⟨z, hz_mem, hz_not⟩ :=
          Finset.not_subset.mp fun h ↦ hfull (Finset.Subset.antisymm hr_supp h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
        rcases hz_mem with rfl | rfl | rfl
        · exact absurd hi_supp hz_not
        · exact ⟨nxt r, fun w hw ↦ by
            have := hr_supp hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl <;> [exact Or.inl rfl; exact absurd hw hz_not;
              exact Or.inr rfl]⟩
        · exact ⟨r, fun w hw ↦ by
            have := hr_supp hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl;
              exact absurd hw hz_not]⟩
      obtain ⟨s, hs_supp⟩ := hex_edge
      have hx_seg : φ x ∈ segment ℝ (φ (T.vertex i)) (φ (T.vertex (c s))) := by
        rw [← hφ.image_closedSimplex_of_adj (htri s).adj_12]; exact ⟨x, hs_supp, rfl⟩
      rw [segment_eq_image] at hx_seg
      obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hx_seg; dsimp only at ht_eq
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ by
        rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at ht_eq
        obtain ⟨z, hz⟩ := hτ
        rw [hφ.injective ht_eq.symm, AbstractSimplicialComplex.support_vertex] at hz; simp at hz
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦ by
        rw [h1, sub_self, zero_smul, one_smul, zero_add] at ht_eq
        rw [hφ.injective ht_eq.symm, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply,
          ite_eq_right (htri s).1] at hx_star
        exact lt_irrefl 0 hx_star
      have hy_sub : φ x - φ (T.vertex i) = t • v s := by rw [← ht_eq]; simp only [v]; module
      set s₁ := cycPrev hm0 s; set d₁ := triangleDet 0 (v s₁) (v s)
      set d₂ := triangleDet 0 (v s) (v (nxt s))
      have hd₁ : 0 < d₁ := by
        have h := hdet_pos s₁; rwa [show nxt s₁ = s from cycNext_cycPrev hm0 s] at h
      have hd₂ : 0 < d₂ := hdet_pos s
      set η : ℝ := min t (1 - t); have hη_pos : 0 < η := lt_min ht_pos (by linarith)
      set D₁ : ℝ := 2 * (‖v s‖ + ‖v s₁‖) + 1; set D₂ : ℝ := 2 * (‖v (nxt s)‖ + ‖v s‖) + 1
      set δ : ℝ := min (η * d₁ / D₁) (η * d₂ / D₂)
      have hδ_pos : 0 < δ := lt_min (div_pos (mul_pos hη_pos hd₁) (by positivity))
        (div_pos (mul_pos hη_pos hd₂) (by positivity))
      refine mem_interior.mpr ⟨Metric.ball (φ x) δ, fun y hy ↦ ?_, Metric.isOpen_ball,
        Metric.mem_ball_self hδ_pos⟩
      set u : ℂ := y - φ x
      have hu_lt : ‖u‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, u] using hy
      have hy_eq : y - φ (T.vertex i) = t • v s + u := by rw [← hy_sub]; simp only [u]; abel
      by_cases hside : 0 ≤ triangleDet 0 (v s) u
      · have hbd : |triangleDet 0 u (v (nxt s))| + |triangleDet 0 (v s) u| ≤ η * d₂ := by
          have h1 := abs_triangleDet_le u (v (nxt s)); have h2 := abs_triangleDet_le (v s) u
          have h3 : ‖u‖ * D₂ < η * d₂ :=
            (lt_div_iff₀ (by positivity : 0 < D₂)).mp (lt_of_lt_of_le hu_lt (min_le_right _ _))
          nlinarith [norm_nonneg u]
        have ha_eq : triangleDet 0 (y - φ (T.vertex i)) (v (nxt s)) =
            t * d₂ + triangleDet 0 u (v (nxt s)) := by
          rw [hy_eq]; simp [d₂, triangleDet_def]; ring
        have hb_eq : triangleDet 0 (v s) (y - φ (T.vertex i)) = triangleDet 0 (v s) u := by
          rw [hy_eq]; simp [triangleDet_def]; ring
        have habs_u := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hbd)
        exact hconv_sub s (mem_convexHull_of_cramer hd₂
          (by rw [ha_eq]; nlinarith [min_le_left t (1 - t)])
          (by rwa [hb_eq])
          (by rw [ha_eq, hb_eq]
              nlinarith [le_abs_self (triangleDet 0 u (v (nxt s))),
                le_abs_self (triangleDet 0 (v s) u), min_le_right t (1 - t)]))
      · push Not at hside
        have hbd : |triangleDet 0 (v s) u| + |triangleDet 0 (v s₁) u| ≤ η * d₁ := by
          have h1 := abs_triangleDet_le (v s) u; have h2 := abs_triangleDet_le (v s₁) u
          have h3 : ‖u‖ * D₁ < η * d₁ :=
            (lt_div_iff₀ (by positivity : 0 < D₁)).mp (lt_of_lt_of_le hu_lt (min_le_left _ _))
          nlinarith [norm_nonneg u]
        have ha_eq : triangleDet 0 (y - φ (T.vertex i)) (v s) = - triangleDet 0 (v s) u := by
          rw [hy_eq]; simp [triangleDet_def]; ring
        have hb_eq : triangleDet 0 (v s₁) (y - φ (T.vertex i)) =
            t * d₁ + triangleDet 0 (v s₁) u := by
          rw [hy_eq]; simp [d₁, triangleDet_def]; ring
        have habs_u := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hbd)
        have hsub₁ := hconv_sub s₁; simp only [s₁, nxt, cycNext_cycPrev] at hsub₁
        exact hsub₁ (mem_convexHull_of_cramer hd₁
          (by rw [ha_eq]; linarith)
          (by rw [hb_eq]; nlinarith [min_le_left t (1 - t)])
          (by rw [ha_eq, hb_eq, ← abs_of_neg hside]
              nlinarith [le_abs_self (triangleDet 0 (v s₁) u), min_le_right t (1 - t)]))
  · have hxi : x = T.vertex i := (Realization.eq_vertex_iff T x i).mpr <| by
      have hsub : x.val.support ⊆ {i} := fun w hw ↦ by
        by_contra hwi; simp only [Finset.mem_singleton] at hwi
        exact hτ ⟨w, Finset.mem_erase.mpr ⟨hwi, hw⟩⟩
      have hs := Realization.sum_eq_one T x
      rwa [Finsupp.sum, Finset.sum_subset hsub (fun w _ hw ↦ Finsupp.notMem_support_iff.mp hw),
        Finset.sum_singleton] at hs
    subst hxi
    let M : ℝ := (∑ r : Fin m, (2 * (‖v (nxt r)‖ + ‖v r‖)) / triangleDet 0 (v r) (v (nxt r))) + 1
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ r : Fin m, (2 * (‖v (nxt r)‖ + ‖v r‖)) / triangleDet 0 (v r) (v (nxt r)) :=
        Finset.sum_nonneg fun r _ ↦ div_nonneg (by positivity) (hdet_pos r).le
      linarith
    refine mem_interior.mpr ⟨Metric.ball (φ (T.vertex i)) (1 / M), fun y hy ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
    set z : ℂ := y - φ (T.vertex i)
    have hz_lt : ‖z‖ < 1 / M := by simpa [Metric.mem_ball, dist_eq_norm, z] using hy
    by_cases hz0 : z = 0
    · rw [sub_eq_zero.mp hz0]; exact ⟨T.vertex i, vertex_mem_closedStar T i, rfl⟩
    obtain ⟨ψ, hψ0, hψ2pi, hpolar⟩ := complex_polar_Ico (z / u₀)
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    have hz_eq : z = ‖z‖ • (u₀ * Complex.exp (↑ψ * Complex.I)) := by
      have h1 := congrArg (fun w : ℂ ↦ u₀ * w) hpolar
      rw [mul_div_cancel₀ _ hu₀_ne, norm_div, hu₀_norm, div_one] at h1
      conv_lhs => rw [h1]
      simp only [Complex.real_smul]; ring
    have hex_k : ∃ k, ψ < α (k + 1) :=
      ⟨m - 1, by rw [Nat.sub_add_cancel hm0, hα_m]; exact hψ2pi⟩
    set k := Nat.find hex_k; have hk_lt_α : ψ < α (k + 1) := Nat.find_spec hex_k
    have hk_lt_m : k < m := by
      by_contra hge; push Not at hge
      exact Nat.find_min hex_k (by omega : m - 1 < k)
        (by rw [Nat.sub_add_cancel hm0, hα_m]; exact hψ2pi)
    set r : Fin m := ⟨k, hk_lt_m⟩
    have hα_le_ψ : α r.val ≤ ψ := by
      by_cases hk0 : k = 0
      · simp [r, hk0, α, hψ0]
      · have hmin := Nat.find_min hex_k (by omega : k - 1 < k)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hmin; linarith
    have hv_eq (s : Fin m) : v s = ‖v s‖ • spokeUnit T φ i (c s) := by
      have hpos : 0 < ‖v s‖ := hφ.inducedMetric_pos_of_adj (htri s).adj_12.symm
      simp only [spokeUnit, v, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hsl (c₁ c₂ : ℝ) (w₁ w₂ : ℂ) :
        triangleDet 0 (c₁ • w₁) (c₂ • w₂) = c₁ * c₂ * triangleDet 0 w₁ w₂ := by
      simp [triangleDet_def]; ring
    have hθ_lt : θ r < Real.pi := triAngle_lt_pi hφ.isPLMetric_inducedMetric (htri r)
    refine hconv_sub r (mem_convexHull_of_cramer (hdet_pos r) ?_ ?_ ?_)
    · change 0 ≤ triangleDet 0 z (v (nxt r))
      rw [hz_eq, hv_eq (nxt r), hsp_nxt r, hsl, triangleDet_mul_left, hu₀_norm, one_pow, one_mul,
        triangleDet_zero_exp]
      exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hk_lt_α]) (by linarith [hα_step r, hθ_lt]))
    · change 0 ≤ triangleDet 0 (v r) z
      rw [hz_eq, hv_eq r, hsp r.val r.isLt, hsl, triangleDet_mul_left, hu₀_norm, one_pow, one_mul,
        triangleDet_zero_exp]
      exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith) (by linarith [hα_step r, hθ_lt]))
    · change triangleDet 0 z (v (nxt r)) + triangleDet 0 (v r) z ≤ triangleDet 0 (v r) (v (nxt r))
      have hM_ge : (2 * (‖v (nxt r)‖ + ‖v r‖)) / triangleDet 0 (v r) (v (nxt r)) ≤ M := by
        have h1 := Finset.single_le_sum (f := fun s : Fin m ↦
          (2 * (‖v (nxt s)‖ + ‖v s‖)) / triangleDet 0 (v s) (v (nxt s)))
          (fun s _ ↦ div_nonneg (by positivity) (hdet_pos s).le) (Finset.mem_univ r)
        linarith
      have h1 := abs_triangleDet_le z (v (nxt r)); have h2 := abs_triangleDet_le (v r) z
      have hmul : ‖z‖ * M < 1 := (lt_div_iff₀ hM_pos).mp (by simpa [one_div] using hz_lt)
      have hprod := (div_le_iff₀ (hdet_pos r)).mp hM_ge
      calc triangleDet 0 z (v (nxt r)) + triangleDet 0 (v r) z
          ≤ |triangleDet 0 z (v (nxt r))| + |triangleDet 0 (v r) z| :=
            add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ 2 * ‖z‖ * ‖v (nxt r)‖ + 2 * ‖v r‖ * ‖z‖ := add_le_add h1 h2
        _ = ‖z‖ * (2 * (‖v (nxt r)‖ + ‖v r‖)) := by ring
        _ ≤ ‖z‖ * (M * triangleDet 0 (v r) (v (nxt r))) :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg z)
        _ = (‖z‖ * M) * triangleDet 0 (v r) (v (nxt r)) := by ring
        _ ≤ 1 * triangleDet 0 (v r) (v (nxt r)) :=
            mul_le_mul_of_nonneg_right hmul.le (hdet_pos r).le
        _ = triangleDet 0 (v r) (v (nxt r)) := one_mul _

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`), the image of the open star of any interior
vertex (`IsLinkCycle`) is contained in the topological interior of the image of its closed star. -/
theorem IsGeodesicEmbedding.image_openStar_subset_interior_image_closedStar {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i : V} (hlink : (T.vertexLink i).IsLinkCycle) :
    φ '' T.openStarRealization i ⊆ interior (φ '' closedStar T i) := by
  let e : E ≃ₗᵢ[ℝ] ℂ := linearIsometryEquivComplex hdim
  have hsub := image_openStar_subset_interior_image_closedStar_complex
    (hφ.comp_linearIsometryEquiv e) hlink
  intro y hy
  have hy' : e.toHomeomorph y ∈ interior (e.toHomeomorph '' (φ '' closedStar T i)) := by
    have : e.toHomeomorph '' (φ '' closedStar T i) = (e ∘ φ) '' closedStar T i := by
      rw [← Set.image_comp]; rfl
    rw [this]
    exact hsub (by rw [Set.image_comp]; exact ⟨y, hy, rfl⟩)
  rw [← e.toHomeomorph.image_interior] at hy'
  obtain ⟨z, hz, hzy⟩ := hy'
  rwa [← e.toHomeomorph.injective hzy]

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`), every interior vertex (`IsLinkCycle`) maps
into the topological interior of the image of its closed star. -/
theorem IsGeodesicEmbedding.vertex_mem_interior_image_closedStar {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicEmbedding T φ) {i : V} (hlink : (T.vertexLink i).IsLinkCycle) :
    φ (T.vertex i) ∈ interior (φ '' closedStar T i) :=
  hφ.image_openStar_subset_interior_image_closedStar hdim hlink
    ⟨T.vertex i, vertex_mem_openStarRealization T i, rfl⟩

private lemma exists_path_enum {L : PreAbstractSimplicialComplex V} (hL : L.IsLinkPath) :
    ∃ (c : Fin L.vertices.ncard → V), Function.Injective c ∧ L.vertices = Set.range c ∧
      ∀ r s : Fin L.vertices.ncard, L.oneSkeleton.Adj (c r) (c s) ↔
        r.val + 1 = s.val ∨ s.val + 1 = r.val := by
  classical
  obtain ⟨hfin, -, -, hconn, hdeg, hends⟩ := isLinkPath_iff.mp hL
  obtain ⟨a, b, hab, hend_set⟩ := Set.ncard_eq_two.mp hends
  have ha_mem : a ∈ L.vertices ∧ ({w : V | L.oneSkeleton.Adj a w}).ncard = 1 :=
    (Set.ext_iff.mp hend_set a).mpr (by simp)
  have hb_mem : b ∈ L.vertices ∧ ({w : V | L.oneSkeleton.Adj b w}).ncard = 1 :=
    (Set.ext_iff.mp hend_set b).mpr (by simp)
  obtain ⟨w₀⟩ := hconn a ha_mem.1 b hb_mem.1
  let p := w₀.toPath
  have hp_pos : 0 < p.val.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hab (by rw [← p.val.getVert_zero, ← h0, p.val.getVert_length])
  let g : Fin (p.val.length + 1) → V := fun r ↦ p.val.getVert r.val
  have hg_inj : Function.Injective g := fun r s hrs ↦
    Fin.ext (p.property.getVert_injOn (Nat.lt_succ_iff.mp r.isLt) (Nat.lt_succ_iff.mp s.isLt) hrs)
  have hg_adj (r : Fin p.val.length) : L.oneSkeleton.Adj (g r.castSucc) (g r.succ) :=
    p.val.adj_getVert_succ r.isLt
  have hg_mem (r : Fin (p.val.length + 1)) : g r ∈ L.vertices := by
    by_cases hr : r.val < p.val.length
    · exact mem_vertices_of_oneSkeleton_adj (p.val.adj_getVert_succ hr).symm
    · rw [show g r = b by simp only [g, show r.val = p.val.length by omega, p.val.getVert_length]]
      exact hb_mem.1
  have hnbrs (r : Fin (p.val.length + 1)) (w : V) (hw : L.oneSkeleton.Adj (g r) w) :
      ∃ s : Fin (p.val.length + 1), g s = w ∧ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
    by_cases hr0 : r.val = 0
    · have hga : g r = a := by simp only [g, hr0, p.val.getVert_zero]
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp ha_mem.2
      have h1 : L.oneSkeleton.Adj a (g ⟨1, by omega⟩) := by
        simpa only [g, p.val.getVert_zero] using p.val.adj_getVert_succ hp_pos
      exact ⟨⟨1, by omega⟩,
        ((Set.ext_iff.mp hx _).mp h1).trans ((Set.ext_iff.mp hx _).mp (hga ▸ hw)).symm,
        Or.inl (by dsimp; omega)⟩
    · by_cases hrl : r.val = p.val.length
      · have hgb : g r = b := by simp only [g, hrl, p.val.getVert_length]
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hb_mem.2
        have h1 : L.oneSkeleton.Adj b (g ⟨p.val.length - 1, by omega⟩) := by
          have := (p.val.adj_getVert_succ (by omega : p.val.length - 1 < p.val.length)).symm
          rwa [Nat.sub_add_cancel hp_pos, p.val.getVert_length] at this
        exact ⟨⟨p.val.length - 1, by omega⟩,
          ((Set.ext_iff.mp hx _).mp h1).trans ((Set.ext_iff.mp hx _).mp (hgb ▸ hw)).symm,
          Or.inr (by dsimp; omega)⟩
      · have ha_prev : L.oneSkeleton.Adj (g r) (g ⟨r.val - 1, by omega⟩) := by
          have := (p.val.adj_getVert_succ (by omega : r.val - 1 < p.val.length)).symm
          simpa only [g, Nat.sub_add_cancel (by omega : 1 ≤ r.val)] using this
        have ha_next : L.oneSkeleton.Adj (g r) (g ⟨r.val + 1, by omega⟩) :=
          p.val.adj_getVert_succ (by omega)
        have hne_pn : g ⟨r.val - 1, by omega⟩ ≠ g ⟨r.val + 1, by omega⟩ :=
          hg_inj.ne (Fin.ne_of_val_ne (by dsimp; omega))
        have hsub : ({g ⟨r.val - 1, by omega⟩, g ⟨r.val + 1, by omega⟩} : Set V) ⊆
            {x | L.oneSkeleton.Adj (g r) x} := by rintro x (rfl | rfl) <;> assumption
        have hle2 : ({x | L.oneSkeleton.Adj (g r) x}).ncard ≤ 2 := by
          rcases hdeg (g r) (hg_mem r) with h | h <;> omega
        have heq_set := Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_pair hne_pn]; exact hle2) (finite_oneSkeleton_neighborSet hfin _)
        rcases (Set.ext_iff.mp heq_set w).mpr hw with rfl | rfl
        · exact ⟨⟨r.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
        · exact ⟨⟨r.val + 1, by omega⟩, rfl, Or.inl rfl⟩
  have hrange : L.vertices = Set.range g := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (by rintro _ ⟨r, rfl⟩; exact hg_mem r)
    obtain ⟨w⟩ := hconn (g ⟨0, by omega⟩) (hg_mem _) v hv
    have hwalk_range : ∀ {x y : V}, L.oneSkeleton.Walk x y → x ∈ Set.range g → y ∈ Set.range g := by
      intro x y pw; induction pw with
      | nil => exact id
      | @cons u v' z huv _ ih =>
        intro ⟨r, hr⟩; obtain ⟨s, hs, _⟩ := hnbrs r v' (hr ▸ huv); exact ih ⟨s, hs⟩
    exact hwalk_range w ⟨⟨0, by omega⟩, rfl⟩
  have hcard_eq : L.vertices.ncard = p.val.length + 1 := by
    rw [hrange, Set.ncard_range_of_injective hg_inj, Nat.card_fin]
  let e : Fin L.vertices.ncard ≃ Fin (p.val.length + 1) := finCongr hcard_eq
  refine ⟨g ∘ e, hg_inj.comp e.injective, ?_, fun r s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact hrange.trans (Set.ext fun v ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simp [hk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩)
  · obtain ⟨t, ht_eq, ht_adj⟩ := hnbrs (e r) (g (e s)) h
    have hts : t = e s := hg_inj ht_eq; subst hts; simpa [e] using ht_adj
  · rcases h with h | h
    · have h1 : (⟨(e r).val, by simp [e]; omega⟩ : Fin p.val.length).castSucc = e r := Fin.ext rfl
      have h2 : (⟨(e r).val, by simp [e]; omega⟩ : Fin p.val.length).succ = e s :=
        Fin.ext (by simp [e, h])
      simpa only [Function.comp_apply, h1, h2] using hg_adj ⟨(e r).val, by simp [e]; omega⟩
    · have h1 : (⟨(e s).val, by simp [e]; omega⟩ : Fin p.val.length).castSucc = e s := Fin.ext rfl
      have h2 : (⟨(e s).val, by simp [e]; omega⟩ : Fin p.val.length).succ = e r :=
        Fin.ext (by simp [e, h])
      simpa only [Function.comp_apply, h1, h2] using (hg_adj ⟨(e s).val, by simp [e]; omega⟩).symm

private lemma exists_ccw_path_fan {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {i : V} (hpath : (T.vertexLink i).IsLinkPath) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (c : Fin (n + 1) → V),
      (T.vertexLink i).vertices.ncard = n + 1 ∧ Function.Injective c ∧
      (T.vertexLink i).vertices = Set.range c ∧
      (∀ r s : Fin (n + 1), (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔
        r.val + 1 = s.val ∨ s.val + 1 = r.val) ∧
      (∀ r : Fin n, IsTriangle T i (c r.castSucc) (c r.succ)) ∧
      (∀ r : Fin n, 0 < triangleDet 0 (φ (T.vertex (c r.castSucc)) - φ (T.vertex i))
        (φ (T.vertex (c r.succ)) - φ (T.vertex i))) := by
  obtain ⟨c₀, hc₀_inj, hverts₀, hadj₀⟩ := exists_path_enum hpath
  have hm2 : 2 ≤ (T.vertexLink i).vertices.ncard := hpath.two_le_ncard_vertices
  let n := (T.vertexLink i).vertices.ncard - 1
  have hmn : (T.vertexLink i).vertices.ncard = n + 1 := by omega
  let ec : Fin (n + 1) ≃ Fin (T.vertexLink i).vertices.ncard := finCongr hmn.symm
  let c₁ : Fin (n + 1) → V := c₀ ∘ ec
  have hc₁_inj : Function.Injective c₁ := hc₀_inj.comp ec.injective
  have hc₁_verts : (T.vertexLink i).vertices = Set.range c₁ :=
    hverts₀.trans (Set.ext fun v ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨ec.symm k, by simp [c₁, hk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨ec k, hk⟩⟩)
  have hc₁_adj (r s : Fin (n + 1)) : (T.vertexLink i).oneSkeleton.Adj (c₁ r) (c₁ s) ↔
      r.val + 1 = s.val ∨ s.val + 1 = r.val := by simpa [c₁, ec] using hadj₀ (ec r) (ec s)
  have htri_path (c : Fin (n + 1) → V)
      (ha : ∀ r s : Fin (n + 1), (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔
        r.val + 1 = s.val ∨ s.val + 1 = r.val) (r : Fin n) :
      IsTriangle T i (c r.castSucc) (c r.succ) :=
    vertexLink_oneSkeleton_adj_iff_isTriangle.mp ((ha r.castSucc r.succ).mpr (Or.inl rfl))
  let d (c : Fin (n + 1) → V) (r : Fin n) : ℝ :=
    triangleDet 0 (φ (T.vertex (c r.castSucc)) - φ (T.vertex i))
      (φ (T.vertex (c r.succ)) - φ (T.vertex i))
  have hsame₁ := det_same_sign_fan hφ (by omega : 1 ≤ n) c₁ hc₁_inj (htri_path c₁ hc₁_adj)
  by_cases hd0 : 0 < d c₁ ⟨0, by omega⟩
  · exact ⟨n, by omega, c₁, hmn, hc₁_inj, hc₁_verts, hc₁_adj, htri_path c₁ hc₁_adj, fun r ↦ by
      have := hsame₁ r; dsimp only [d] at hd0 ⊢; nlinarith⟩
  · let rev : Fin (n + 1) ≃ Fin (n + 1) :=
      ⟨fun r ↦ ⟨n - r.val, by omega⟩, fun r ↦ ⟨n - r.val, by omega⟩,
       fun r ↦ Fin.ext (by simp; omega), fun r ↦ Fin.ext (by simp; omega)⟩
    let c := c₁ ∘ rev
    have hc_inj : Function.Injective c := hc₁_inj.comp rev.injective
    have hc_verts : (T.vertexLink i).vertices = Set.range c :=
      hc₁_verts.trans (Set.ext fun v ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨rev.symm k, by simp [c, hk]⟩,
        fun ⟨k, hk⟩ ↦ ⟨rev k, hk⟩⟩)
    have hc_adj (r s : Fin (n + 1)) : (T.vertexLink i).oneSkeleton.Adj (c r) (c s) ↔
        r.val + 1 = s.val ∨ s.val + 1 = r.val := by
      dsimp only [c, Function.comp_apply]; rw [hc₁_adj]; simp only [rev, Equiv.coe_fn_mk]; omega
    have htri := htri_path c hc_adj
    have hneg0 : d c₁ ⟨0, by omega⟩ < 0 := lt_of_le_of_ne (not_lt.mp hd0) fun h0 ↦ by
      have := hsame₁ ⟨0, by omega⟩; dsimp only [d] at h0; rw [h0, mul_zero] at this; linarith
    have hd_pos : 0 < d c ⟨0, by omega⟩ := by
      have h1 : d c ⟨0, by omega⟩ = - d c₁ ⟨n - 1, by omega⟩ := by
        have hcast : rev (⟨0, by omega⟩ : Fin n).castSucc = (⟨n - 1, by omega⟩ : Fin n).succ :=
          Fin.ext (by dsimp [rev]; omega)
        have hsucc : rev (⟨0, by omega⟩ : Fin n).succ = (⟨n - 1, by omega⟩ : Fin n).castSucc :=
          Fin.ext (by dsimp [rev])
        simp only [d, c, Function.comp_apply, hcast, hsucc, triangleDet_def]; ring
      have := hsame₁ ⟨n - 1, by omega⟩; dsimp only [d] at h1 hneg0; nlinarith
    have hsame := det_same_sign_fan hφ (by omega : 1 ≤ n) c hc_inj htri
    exact ⟨n, by omega, c, hmn, hc_inj, hc_verts, hc_adj, htri, fun r ↦ by
      have := hsame r; dsimp only [d] at hd_pos ⊢; nlinarith⟩

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`) of a locally finite triangulated surface
(allowing both interior and boundary vertices) whose induced metric is `ε`-uniformly nondegenerate,
every vertex has at most `2π / ε + 1` link neighbors (sharp for boundary `IsLinkPath` vertices). -/
theorem IsGeodesicEmbedding.card_neighbors_le_two_pi_div_add_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → E} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) (i : V) :
    ((T.vertexLink i).vertices.ncard : ℝ) ≤ 2 * Real.pi / ε + 1 := by
  rcases hsurf.2 i with hcyc | hpath
  · linarith [hφ.card_neighbors_le_two_pi_div hdim hcyc hnd]
  let e : E ≃ₗᵢ[ℝ] ℂ := linearIsometryEquivComplex hdim
  have hφ' := hφ.comp_linearIsometryEquiv e
  have hmet : inducedMetric T (e ∘ φ) = inducedMetric T φ :=
    inducedMetric_comp_linearIsometryEquiv T φ e
  obtain ⟨n, hn, c, hmn, hc_inj, -, -, htri, hdet_pos⟩ := exists_ccw_path_fan hφ' hpath
  obtain ⟨_, hα_lt⟩ := no_wrap_of_pos_fan hφ' hn c hc_inj htri hdet_pos
  dsimp only at hα_lt
  have hsum_eq : (∑ r : Fin n with r.val < n,
      triAngle (inducedMetric T (e ∘ φ)) i (c r.castSucc) (c r.succ)) =
      ∑ r : Fin n, triAngle (inducedMetric T φ) i (c r.castSucc) (c r.succ) := by
    rw [hmet]; congr 1; ext r; simp
  rw [hsum_eq] at hα_lt
  have hle : (n : ℝ) * ε < 2 * Real.pi := by
    calc (n : ℝ) * ε = ∑ _r : Fin n, ε := by simp
      _ ≤ ∑ r : Fin n, triAngle (inducedMetric T φ) i (c r.castSucc) (c r.succ) :=
        Finset.sum_le_sum fun r _ ↦ hnd.2 _ _ _ (htri r)
      _ < 2 * Real.pi := hα_lt
  have hdiv : (n : ℝ) ≤ 2 * Real.pi / ε := (le_div_iff₀ hnd.1).mpr hle.le
  have hm_cast : ((T.vertexLink i).vertices.ncard : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hmn
  linarith

/-- Under a planar geodesic embedding (`dim_ℝ E = 2`) of a locally finite triangulated surface, any
vertex whose image lies in the topological interior of `Set.range φ` is an interior vertex
(`IsLinkCycle`). -/
theorem IsGeodesicEmbedding.isLinkCycle_of_mem_interior_range {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → E} (hφ : IsGeodesicEmbedding T φ)
    {i : V} (hint : φ (T.vertex i) ∈ interior (Set.range φ)) :
    (T.vertexLink i).IsLinkCycle := by
  classical
  rcases hsurf.2 i with hcyc | hpath
  · exact hcyc
  exfalso
  let e : E ≃ₗᵢ[ℝ] ℂ := linearIsometryEquivComplex hdim
  set φ' : T.Realization → ℂ := e ∘ φ
  have hφ' : IsGeodesicEmbedding T φ' := hφ.comp_linearIsometryEquiv e
  have hint' : φ' (T.vertex i) ∈ interior (Set.range φ') := by
    rw [show Set.range φ' = e.toHomeomorph '' Set.range φ from Set.range_comp e φ,
      ← e.toHomeomorph.image_interior]
    exact ⟨φ (T.vertex i), hint, rfl⟩
  obtain ⟨U, hU_open, hU_pre⟩ := hφ'.isEmbedding.isOpen_iff.mp (T.isOpen_openStarRealization i)
  have hmem_W : φ' (T.vertex i) ∈ U ∩ interior (Set.range φ') := by
    have hU : T.vertex i ∈ φ' ⁻¹' U := hU_pre.symm ▸ vertex_mem_openStarRealization T i
    exact ⟨hU, hint'⟩
  have hW_sub : U ∩ interior (Set.range φ') ⊆ φ' '' T.openStarRealization i := by
    rintro y ⟨hyU, hyint⟩; obtain ⟨x, rfl⟩ := interior_subset hyint; exact ⟨x, hU_pre ▸ hyU, rfl⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open.inter isOpen_interior) _ hmem_W
  obtain ⟨n, hn, c, -, hc_inj, hverts, hadj, htri, hdet_pos⟩ := exists_ccw_path_fan hφ' hpath
  obtain ⟨hsp, hα_lt⟩ := no_wrap_of_pos_fan hφ' hn c hc_inj htri hdet_pos
  dsimp only at hsp hα_lt
  let θ (r : Fin n) : ℝ := triAngle (inducedMetric T φ') i (c r.castSucc) (c r.succ)
  let α (k : ℕ) : ℝ := ∑ s : Fin n with s.val < k, θ s
  have hθ_pos (r : Fin n) : 0 < θ r := triAngle_pos hφ'.isPLMetric_inducedMetric (htri r)
  have hα_nonneg (k : ℕ) : 0 ≤ α k := Finset.sum_nonneg fun s _ ↦ (hθ_pos s).le
  have hα_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : α k₁ ≤ α k₂ :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
      (fun s _ _ ↦ (hθ_pos s).le)
  have hα_step (r : Fin n) : α (r.val + 1) = α r.val + θ r := by
    have hfilt : (Finset.univ.filter (fun s : Fin n ↦ s.val < r.val + 1)) =
        insert r (Finset.univ.filter (fun s : Fin n ↦ s.val < r.val)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp only [α, hfilt]; rw [Finset.sum_insert (by simp)]; ring
  have hαn_pos : 0 < α n := by
    have h0 : α 0 = 0 := by simp [α]
    linarith [hα_step ⟨0, by omega⟩, hα_mono hn, hθ_pos ⟨0, by omega⟩]
  let γ : ℝ := (α n + 2 * Real.pi) / 2
  have hγ_gt : α n < γ := by dsimp only [γ]; linarith [show α n < 2 * Real.pi from hα_lt]
  have hγ_pos : 0 < γ := by linarith
  have hγ_lt : γ < 2 * Real.pi := by dsimp only [γ]; linarith [show α n < 2 * Real.pi from hα_lt]
  set u₀ : ℂ := spokeUnit T φ' i (c 0)
  have hu₀_norm : ‖u₀‖ = 1 := norm_spokeUnit hφ' (htri ⟨0, by omega⟩).1
  set p : ℂ := φ' (T.vertex i) + (δ / 2 : ℝ) • (u₀ * Complex.exp (↑γ * Complex.I))
  have hp_mem : p ∈ φ' '' T.openStarRealization i := hW_sub (hball (by
    rw [Metric.mem_ball, dist_eq_norm, show p - φ' (T.vertex i) =
      (δ / 2 : ℝ) • (u₀ * Complex.exp (↑γ * Complex.I)) by simp [p], norm_smul, norm_mul,
      Real.norm_of_nonneg (by positivity), hu₀_norm, Complex.norm_exp_ofReal_mul_I, mul_one,
      mul_one]
    linarith))
  obtain ⟨x, hx_star, hx_eq⟩ := hp_mem
  have hx_supp : ∃ r : Fin n, x.val.support ⊆ {i, c r.castSucc, c r.succ} := by
    have hi_supp : i ∈ x.val.support := T.mem_openStarRealization_iff_mem_support.mp hx_star
    by_cases hτ : (x.val.support.erase i).Nonempty
    · have hmem_lk : x.val.support.erase i ∈ T.vertexLink i :=
        T.mem_vertexLink_iff.mpr ⟨hτ, Finset.notMem_erase i _,
          by rw [Finset.insert_erase hi_supp]; exact support_mem T x⟩
      obtain ⟨ρ, hρ_mem, hτ_sub, hρ_card⟩ := (isLinkPath_iff.mp hpath).2.1.exists_coface hmem_lk
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hρ_card
      have hadj_uv : (T.vertexLink i).oneSkeleton.Adj u v :=
        PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hρ_mem⟩
      obtain ⟨a, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uv.symm
      obtain ⟨b, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hadj_uv
      have hsub_ins : x.val.support ⊆ {i, c a, c b} := by
        rw [← Finset.insert_erase hi_supp]; exact Finset.insert_subset_insert i hτ_sub
      rcases (hadj a b).mp hadj_uv with hab | hba
      · refine ⟨⟨a.val, by omega⟩, hsub_ins.trans fun w hw ↦ ?_⟩
        rw [show (⟨a.val, by omega⟩ : Fin n).succ = b from Fin.ext hab]; exact hw
      · refine ⟨⟨b.val, by omega⟩, hsub_ins.trans fun w hw ↦ ?_⟩
        rw [show (⟨b.val, by omega⟩ : Fin n).succ = a from Fin.ext hba]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    · refine ⟨⟨0, by omega⟩, fun w hw ↦ ?_⟩
      by_cases hwi : w = i
      · simp [hwi]
      · exact absurd ⟨w, Finset.mem_erase.mpr ⟨hwi, hw⟩⟩ hτ
  obtain ⟨r, hr_supp⟩ := hx_supp
  obtain ⟨σ, hσ, hσ_eq⟩ := (htri r).2.2.2
  have hσ_fin : σ = {i, c r.castSucc, c r.succ} := Finset.coe_inj.mp (by simpa using hσ_eq)
  subst hσ_fin
  have hp_conv : p ∈ convexHull ℝ ({φ' (T.vertex i), φ' (T.vertex (c r.castSucc)),
      φ' (T.vertex (c r.succ))} : Set ℂ) := by
    rw [← hφ'.image_closedSimplex_eq_convexHull Complex.finrank_real_complex (htri r) hσ hσ_eq]
    exact ⟨x, hr_supp, hx_eq⟩
  have hdet_r := hφ'.triangleDet_ne_zero (htri r)
  obtain ⟨w, hw_std, hw_eq⟩ := (affineMap_image_standardTriangle _ _ _ hdet_r).symm ▸ hp_conv
  obtain ⟨hs_nn, ht_nn, -⟩ := mem_standardTriangle.mp hw_std
  set v₁ : ℂ := φ' (T.vertex (c r.castSucc)) - φ' (T.vertex i)
  set v₂ : ℂ := φ' (T.vertex (c r.succ)) - φ' (T.vertex i)
  have hp_sub : p - φ' (T.vertex i) = w.re • v₁ + w.im • v₂ := by
    rw [affineMap_apply] at hw_eq
    change triangleCoordinates _ _ _ hdet_r w + φ' (T.vertex i) = p at hw_eq
    rw [← hw_eq, triangleCoordinates_apply_complex]; simp only [v₁, v₂]; abel
  have hnorm1 : 0 < ‖v₁‖ := hφ'.inducedMetric_pos_of_adj (htri r).adj_12.symm
  have hnorm2 : 0 < ‖v₂‖ := hφ'.inducedMetric_pos_of_adj (htri r).adj_13.symm
  have hsl (c₁ c₂ : ℝ) (w₁ w₂ : ℂ) :
      triangleDet 0 (c₁ • w₁) (c₂ • w₂) = c₁ * c₂ * triangleDet 0 w₁ w₂ := by
    simp [triangleDet_def]; ring
  have hv₁_eq : v₁ = ‖v₁‖ • (u₀ * Complex.exp (↑(α r.val) * Complex.I)) := by
    have h1 := hsp r.val (by omega)
    change spokeUnit T φ' i (c r.castSucc) = u₀ * Complex.exp (↑(α r.val) * Complex.I) at h1
    rw [← h1]; simp only [spokeUnit, v₁, smul_smul, mul_inv_cancel₀ hnorm1.ne', one_smul]
  have hv₂_eq : v₂ = ‖v₂‖ • (u₀ * Complex.exp (↑(α (r.val + 1)) * Complex.I)) := by
    have h2 := hsp (r.val + 1) (by omega)
    change spokeUnit T φ' i (c r.succ) = u₀ * Complex.exp (↑(α (r.val + 1)) * Complex.I) at h2
    rw [← h2]; simp only [spokeUnit, v₂, smul_smul, mul_inv_cancel₀ hnorm2.ne', one_smul]
  have hp_dir : p - φ' (T.vertex i) = (δ / 2 : ℝ) • (u₀ * Complex.exp (↑γ * Complex.I)) := by
    simp [p]
  have hsin1 : 0 ≤ Real.sin (γ - α r.val) := by
    have hnn : 0 ≤ triangleDet 0 v₁ (p - φ' (T.vertex i)) := by
      rw [hp_sub, show triangleDet 0 v₁ (w.re • v₁ + w.im • v₂) = w.im * triangleDet 0 v₁ v₂ by
        simp [triangleDet_def]; ring]
      exact mul_nonneg ht_nn (hdet_pos r).le
    rw [hv₁_eq, hp_dir, hsl, triangleDet_mul_left, hu₀_norm, one_pow, one_mul,
      triangleDet_zero_exp] at hnn
    have hpos : 0 < ‖v₁‖ * (δ / 2) := by positivity
    nlinarith
  have hsin2 : 0 ≤ Real.sin (α r.val + θ r - γ) := by
    have hnn : 0 ≤ triangleDet 0 (p - φ' (T.vertex i)) v₂ := by
      rw [hp_sub, show triangleDet 0 (w.re • v₁ + w.im • v₂) v₂ = w.re * triangleDet 0 v₁ v₂ by
        simp [triangleDet_def]; ring]
      exact mul_nonneg hs_nn (hdet_pos r).le
    rw [hv₂_eq, hp_dir, hsl, triangleDet_mul_left, hu₀_norm, one_pow, one_mul,
      triangleDet_zero_exp, hα_step r] at hnn
    have hpos : 0 < (δ / 2) * ‖v₂‖ := by positivity
    nlinarith
  have hbd := sin_sector_bounds (hθ_pos r) (hα_nonneg r.val)
    (by linarith [hα_step r, hα_mono (show r.val + 1 ≤ n by omega)])
    hγ_pos hγ_lt hsin1 hsin2
  linarith [hα_step r, hα_mono (show r.val + 1 ≤ n by omega)]

end LocalStarGeometry

/-! ### 2. Global Consequences for Geodesic Homeomorphisms -/

section GlobalGeodesicHomeomorphism

variable {V : Type*}

/-- Under a planar geodesic homeomorphism (`dim_ℝ E = 2`) of a locally finite triangulated surface,
every vertex is an interior vertex (`IsLinkCycle`). -/
theorem IsGeodesicHomeomorphism.isLinkCycle_of_isLocallyFiniteSurface {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) (i : V) : (T.vertexLink i).IsLinkCycle :=
  hφ.isGeodesicEmbedding.isLinkCycle_of_mem_interior_range hdim hsurf
    (by rw [hφ.surjective.range_eq, interior_univ]; trivial)

/-- Under a planar geodesic homeomorphism (`dim_ℝ E = 2`) of a locally finite triangulated surface
with `ε`-uniformly nondegenerate induced metric, every vertex has at most `2π / ε` link
neighbors. -/
theorem IsGeodesicHomeomorphism.card_neighbors_le_two_pi_div {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) (i : V) :
    ((T.vertexLink i).vertices.ncard : ℝ) ≤ 2 * Real.pi / ε :=
  hφ.isGeodesicEmbedding.card_neighbors_le_two_pi_div hdim
    (hφ.isLinkCycle_of_isLocallyFiniteSurface hdim hsurf i) hnd

/-- Under a geodesic homeomorphism into a proper real normed space, only finitely many vertices
map into any closed ball. -/
theorem IsGeodesicHomeomorphism.finite_vertices_mem_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) (x : E) (r : ℝ) :
    {i : V | φ (T.vertex i) ∈ Metric.closedBall x r}.Finite := by
  have hcpct : IsCompact (hφ.toHomeomorph.symm '' Metric.closedBall x r) :=
    (isCompact_closedBall x r).image hφ.toHomeomorph.symm.continuous
  obtain ⟨S, hS⟩ := exists_finset_support_subset_of_isCompact hcpct
  refine S.finite_toSet.subset fun i hi ↦ ?_
  have hmem : T.vertex i ∈ hφ.toHomeomorph.symm '' Metric.closedBall x r :=
    ⟨φ (T.vertex i), hi, hφ.toHomeomorph_symm_apply_apply _⟩
  have hsub := hS (T.vertex i) hmem
  exact Finset.mem_coe.mpr (by
    simpa only [AbstractSimplicialComplex.support_vertex, Finset.singleton_subset_iff] using hsub)

/-- Under a geodesic homeomorphism into a proper real normed space, only finitely many vertices
map into any open ball. -/
theorem IsGeodesicHomeomorphism.finite_vertices_mem_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) (x : E) (r : ℝ) :
    {i : V | φ (T.vertex i) ∈ Metric.ball x r}.Finite :=
  (hφ.finite_vertices_mem_closedBall x r).subset fun _ hi ↦ Metric.ball_subset_closedBall hi

/-- Any simplicial complex admitting a geodesic homeomorphism onto a real topological vector space
has a nonempty vertex set. -/
theorem IsGeodesicHomeomorphism.nonempty_vertices {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) : Nonempty V := by
  obtain ⟨x, -⟩ := hφ.surjective 0
  obtain ⟨v, -⟩ := T.exists_mem_openStarRealization x
  exact ⟨v⟩

/-- Any simplicial complex admitting a geodesic homeomorphism onto a nontrivial real normed space
has infinitely many vertices. -/
theorem IsGeodesicHomeomorphism.infinite_vertices {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) : Infinite V := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have _ : CompactSpace T.Realization := (compactSpace_realization_iff_finite T).mpr hfin
  have hcpct : IsCompact (Set.univ : Set E) := by
    rw [← hφ.surjective.range_eq, ← Set.image_univ]
    exact isCompact_univ.image hφ.isGeodesicEmbedding.continuous
  obtain ⟨R, hR⟩ := hcpct.isBounded.subset_closedBall 0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set c : ℝ := (max R 0 + 1) / ‖v‖
  have hmem := hR (Set.mem_univ (c • v))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    show c * ‖v‖ = max R 0 + 1 by dsimp only [c]; field_simp] at hmem
  linarith [le_max_left R 0]

/-- Any simplicial complex admitting a geodesic homeomorphism onto a proper real normed space has
a countable vertex set. -/
theorem IsGeodesicHomeomorphism.countable_vertices {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) : Countable V := by
  rw [← Set.countable_univ_iff]
  have huniv : (Set.univ : Set V) =
      ⋃ n : ℕ, {i : V | φ (T.vertex i) ∈ Metric.closedBall (0 : E) (n : ℝ)} := by
    ext i; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right, true_iff]
    exact ⟨Nat.ceil ‖φ (T.vertex i)‖, Nat.le_ceil _⟩
  rw [huniv]
  exact Set.countable_iUnion fun n ↦ (hφ.finite_vertices_mem_closedBall 0 n).countable

/-- Under a geodesic homeomorphism onto a connected real topological vector space (in particular,
any real normed space), the $1$-skeleton `T.oneSkeleton` is connected. -/
theorem IsGeodesicHomeomorphism.connected_oneSkeleton {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ConnectedSpace E]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) : T.oneSkeleton.Connected := by
  have _ : ConnectedSpace T.Realization :=
    hφ.toHomeomorph.symm.surjective.connectedSpace hφ.toHomeomorph.symm.continuous
  exact connected_oneSkeleton_of_connectedSpace

end GlobalGeodesicHomeomorphism

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witnesses on `diskSingleTriangle` (`Fin 3`): the canonical affine
embedding sending vertices `0, 1, 2` to `0, 1, I ∈ ℂ` satisfies `IsGeodesicEmbedding` and refutes
`IsGeodesicHomeomorphism`, while the constant map to `0 : ℂ` refutes `IsGeodesicEmbedding`. -/
theorem diskSingleTriangle_geodesicEmbedding_witnesses :
    (∃ φ : diskSingleTriangle.Realization → ℂ,
        IsGeodesicEmbedding diskSingleTriangle φ ∧
          ¬ IsGeodesicHomeomorphism diskSingleTriangle φ) ∧
      ¬ IsGeodesicEmbedding diskSingleTriangle
          (fun _ : diskSingleTriangle.Realization ↦ (0 : ℂ)) := by
  let φ : diskSingleTriangle.Realization → ℂ := fun x ↦
    (x.val 1 : ℂ) + (x.val 2 : ℂ) * Complex.I
  have hcont : Continuous φ :=
    (Complex.continuous_ofReal.comp
      ((continuous_apply (1 : Fin 3)).comp (continuous_realization_coe diskSingleTriangle))).add
      ((Complex.continuous_ofReal.comp
        ((continuous_apply (2 : Fin 3)).comp (continuous_realization_coe diskSingleTriangle))).mul
        continuous_const)
  have hsum1 (x : diskSingleTriangle.Realization) : x.val 0 + x.val 1 + x.val 2 = 1 := by
    have hs := Realization.sum_eq_one diskSingleTriangle x
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _)
      (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv), Fin.sum_univ_three] at hs; linarith
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have hre : x.val 1 = y.val 1 := by simpa [φ] using congrArg Complex.re hxy
    have him : x.val 2 = y.val 2 := by simpa [φ] using congrArg Complex.im hxy
    have h0 : x.val 0 = y.val 0 := by linarith [hsum1 x, hsum1 y]
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_); fin_cases v <;> assumption
  have _ : CompactSpace diskSingleTriangle.Realization :=
    (compactSpace_realization_iff_finite diskSingleTriangle).mpr inferInstance
  have hemb : Topology.IsEmbedding φ := (hcont.isClosedEmbedding hinj).isEmbedding
  have haff (x : diskSingleTriangle.Realization) :
      φ x = ∑ v : Fin 3, x.val v • φ (diskSingleTriangle.vertex v) := by
    rw [Fin.sum_univ_three]
    simp [φ, AbstractSimplicialComplex.vertex_val, Complex.real_smul]
  have hgeo : IsGeodesicEmbedding diskSingleTriangle φ := by
    refine ⟨hemb, fun i j σ hij hσ hσ_eq ↦ ?_⟩
    have hσ_fin : σ = {i, j} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have hsum_ij : x.val i + x.val j = 1 := by
        have hs := Realization.sum_eq_one diskSingleTriangle x
        rwa [Finsupp.sum, Finset.sum_subset hx (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv),
          Finset.sum_pair hij] at hs
      refine ⟨x.val i, x.val j, Realization.nonneg _ x i, Realization.nonneg _ x j, hsum_ij, ?_⟩
      rw [haff x, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 3)))
        (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hx h)]),
        Finset.sum_pair hij]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      let f : Fin 3 →₀ ℝ := a • Finsupp.single i 1 + b • Finsupp.single j 1
      have hf_apply (v : Fin 3) : f v = (if v = i then a else 0) + (if v = j then b else 0) := by
        simp only [f, add_apply, smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
      have hf_supp : f.support ⊆ {i, j} := fun v hv ↦ by
        by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact Finsupp.mem_support_iff.mp hv (by simp [hf_apply, hn.1, hn.2])
      let x : diskSingleTriangle.Realization :=
        diskSingleTriangle.faceInclusion ⟨{i, j}, hσ⟩ ⟨f, by
          simp only [Finset.coe_image, mem_standardSimplex_iff]
          refine ⟨fun v ↦ by rw [hf_apply]; split_ifs <;> linarith, ?_, hf_supp⟩
          rw [Finsupp.sum, Finset.sum_subset hf_supp
            (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv), Finset.sum_pair hij]
          simp [hf_apply, hij, hij.symm, hab]⟩
      have hx_val : x.val = f := faceInclusion_val _ _ _
      refine ⟨x, by rw [mem_closedSimplex_iff, hx_val]; exact hf_supp, ?_⟩
      rw [haff x, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 3)))
        (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hf_supp (hx_val ▸ h))]),
        Finset.sum_pair hij]
      simp [hx_val, hf_apply, hij, hij.symm]
  have hnot_homeo : ¬ IsGeodesicHomeomorphism diskSingleTriangle φ := fun h ↦ by
    obtain ⟨x, hx⟩ := h.surjective (2 : ℂ)
    linarith [show x.val 1 = 2 by simpa [φ] using congrArg Complex.re hx,
      Realization.le_one diskSingleTriangle x 1]
  have hnot_const : ¬ IsGeodesicEmbedding diskSingleTriangle
      (fun _ : diskSingleTriangle.Realization ↦ (0 : ℂ)) := fun h ↦
    (by decide : (0 : Fin 3) ≠ 1) (diskSingleTriangle.vertex_injective (h.injective rfl))
  exact ⟨⟨φ, hgeo, hnot_homeo⟩, hnot_const⟩

end NontrivialWitnesses

end DiscreteConformal
