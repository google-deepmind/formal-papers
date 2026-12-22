module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Polar
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convex.AffineNormalization

/-!
# Minimum-Volume Circumscribing Simplices, Diameter Simplices, and Inscribed Simplices

This module formalizes simplex circumscription, diameter bounds, inscription, and polarity-volume
products in Euclidean space `EuclideanSpace ℝ (Fin d)`:

- **Simplex facet-hyperplane representation** (`Convex.exists_halfspaces_eq_convexHull_simplex`):
  every `d`-simplex `S` is the intersection of `d + 1` closed affine halfspaces `{x | f i x ≤ c i}`
  derived from the barycentric coordinates of its affine basis.
- **Elementary `d^d` circumscribing simplex** (`Convex.exists_simplex_containing_volume_le_pow`):
  every bounded convex set `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with nonempty interior lies in
  a `d`-simplex of volume at most `d ^ d * volume K`.
- **Gale's diameter simplex theorems** (`Convex.exists_fin_simplex_containing_diam_le`,
  `Convex.exists_affineSimplex_containing_diam_le`,
  `Convex.exists_affineSimplex_containing_diam_le_of_le`):
  every bounded set `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) lies in a simplex of diameter at most
  `3 * d * Metric.ediam K` (and for `Metric.ediam K ≤ ENNReal.ofReal ε`, `0 < ε`, in an affine
  `d`-simplex of diameter at most `ENNReal.ofReal (3 * d * ε)`).
- **Giannopoulos–Hartzoulaki inscribed simplex theorem**
  (`Convex.exists_inscribed_simplex_volume_ge`):
  every convex body `L ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) contains a `d`-simplex `S` with
  `volume.real (convexHull ℝ (Set.range S.points)) ≥ ((4 * √(π * e))⁻¹ / √d) ^ d * volume.real L`.
- **Simplex polarity volume product** (`Convex.exists_polar_simplex_volume_product`):
  for any centroid-centered `d`-simplex `S` (`1 ≤ d`), the one-sided polar is a `d`-simplex `S'`
  with Mahler volume product `(d + 1) ^ (d + 1) / (d!) ^ 2`.
- **Galicer–Merzbacher–Pinasco bridge** (`Convex.exists_simplex_containing_of_mahler_lower`):
  a Mahler lower bound on `K - K` yields a circumscribing `d`-simplex of volume ratio `(C * √d)^d`.
- **Concrete witnesses**: verified on `Convex.symmUnitCube 2` in `ℝ²`.

## Main declarations

- `Convex.exists_halfspaces_eq_convexHull_simplex`
- `Convex.exists_simplex_containing_volume_le_pow`
- `Convex.exists_fin_simplex_containing_diam_le`,
  `Convex.exists_affineSimplex_containing_diam_le`,
  `Convex.exists_affineSimplex_containing_diam_le_of_le`
- `Convex.exists_inscribed_simplex_volume_ge`
- `Convex.exists_polar_simplex_volume_product`
- `Convex.exists_simplex_containing_of_mahler_lower`
- `Convex.exists_circumSimplex_symmUnitCube_two`,
  `Convex.exists_diamSimplex_symmUnitCube_two`,
  `Convex.exists_inscribedSimplex_symmUnitCube_two`,
  `Convex.exists_mahlerCircumSimplex_symmUnitCube_two`

## References

* Nóra Frankl, Attila Jung, István Tomon, *The Quantitative Fractional Helly theorem*,
  arXiv:2402.12268 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Simplex Facet-Hyperplane Representation and Volume Helpers -/

section SimplexHelpers

private noncomputable def simplexToAffineBasis {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨S.points, S.independent, S.affineSpan_eq_top (by simp)⟩

private lemma volumeReal_convexHull_simplex {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume.real (convexHull ℝ (Set.range S.points)) =
      |LinearMap.det S.coordLinear| / (d.factorial : ℝ) := by
  have himg : S.coordMap '' TauCeti.fullSimplex d = convexHull ℝ (Set.range S.points) := by
    simp [Affine.Simplex.closedSimplex_def]
  have htr : S.coordMap '' TauCeti.fullSimplex d =
      S.points 0 +ᵥ (S.coordLinear '' TauCeti.fullSimplex d) := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨S.coordLinear u, ⟨u, hu, rfl⟩, h⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩⟩
  rw [← himg, htr, measureReal_def, measure_vadd,
    Measure.addHaar_image_linearMap volume S.coordLinear (TauCeti.fullSimplex d),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def,
    TauCeti.volume_real_fullSimplex d, div_eq_mul_inv]

private lemma volume_real_image_linearEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    volume.real (T '' K) = |LinearMap.det T.toLinearMap| * volume.real K := by
  rw [measureReal_def, measureReal_def,
    show (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' K =
      T.toLinearMap '' K from rfl,
    Measure.addHaar_image_linearMap volume T.toLinearMap K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma volume_real_image_affineEquiv {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    volume.real (e '' K) = |LinearMap.det e.linear.toLinearMap| * volume.real K := by
  have hmap (x : EuclideanSpace ℝ (Fin d)) : e x = e 0 + e.linear x := by
    simpa [vadd_eq_add, add_comm] using e.map_vadd 0 x
  have heq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' K =
      e 0 +ᵥ (e.linear '' K) := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩, (hmap x).symm.trans h⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, (hmap x).trans h⟩⟩
  rw [heq, measureReal_def, measure_vadd, ← measureReal_def, volume_real_image_linearEquiv]

private lemma simplex_image_affineEquiv {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    convexHull ℝ (Set.range (S.map e.toAffineMap e.injective).points) =
      e '' convexHull ℝ (Set.range S.points) := by
  change convexHull ℝ (Set.range (e.toAffineMap ∘ S.points)) =
    e.toAffineMap '' convexHull ℝ (Set.range S.points)
  rw [Set.range_comp, e.toAffineMap.image_convexHull]

private lemma euclideanSpace_single_apply {d : ℕ} (k j : Fin d) (r : ℝ) :
    (EuclideanSpace.single k r : EuclideanSpace ℝ (Fin d)) j = if j = k then r else 0 := by
  simp [EuclideanSpace.single]

/-- Every `d`-simplex `S` in `EuclideanSpace ℝ (Fin d)` is the intersection of `d + 1` closed
affine halfspaces `{x | f i x ≤ c i}`, obtained from the barycentric coordinates of the affine
basis spanned by `S.points`. -/
theorem exists_halfspaces_eq_convexHull_simplex {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ (f : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)) (c : Fin (d + 1) → ℝ),
      convexHull ℝ (Set.range S.points) = ⋂ i : Fin (d + 1), {x | f i x ≤ c i} := by
  let b := simplexToAffineBasis S
  refine ⟨fun i ↦ -(b.coord i).linear, fun i ↦ b.coord i 0, ?_⟩
  have hrange : Set.range b = Set.range S.points := rfl
  rw [← hrange, b.convexHull_eq_nonneg_coord]
  ext x; simp only [mem_ofPred_eq, mem_iInter, LinearMap.neg_apply]
  refine forall_congr' fun i ↦ ?_
  have hmap : b.coord i x = (b.coord i).linear x + b.coord i 0 := by
    simpa [vadd_eq_add] using (b.coord i).map_vadd 0 x
  rw [hmap]
  constructor <;> intro h <;> linarith

end SimplexHelpers

/-! ### 2. Elementary `d^d` Circumscribing Simplex -/

section ElementaryCircumSimplex

/-- **Elementary `d ^ d` circumscribing simplex**: for `1 ≤ d` and every bounded convex set
`K ⊆ EuclideanSpace ℝ (Fin d)` with nonempty interior, there exists a `d`-simplex `S` containing
`K` whose Lebesgue measure is at most `d ^ d * volume K`. -/
theorem exists_simplex_containing_volume_le_pow {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_conv : Convex ℝ K) (hK_bdd : Bornology.IsBounded K)
    (hK_int : (interior K).Nonempty) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K ⊆ convexHull ℝ (Set.range S.points) ∧
        volume (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal ((d : ℝ) ^ d) * volume K := by
  have hspan : affineSpan ℝ (closure K) = ⊤ :=
    top_unique <| (isOpen_interior.affineSpan_eq_top hK_int).symm.le.trans
      (affineSpan_mono ℝ (interior_subset.trans subset_closure))
  have hcard : Fintype.card (Fin (d + 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by
    simp
  obtain ⟨b, hbK, hsub⟩ :=
    hK_bdd.isCompact_closure.exists_affineBasis_subset_image_homothety_convexHull hspan hcard
  set c : EuclideanSpace ℝ (Fin d) := Finset.univ.centroid ℝ b
  have hd_ne : (-(d : ℝ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  let h : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.homothetyUnitsMulHom c (Units.mk0 (-(d : ℝ)) hd_ne)
  have hh_coe : (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      AffineMap.homothety c (-(d : ℝ)) := by
    ext x; simp [h, AffineEquiv.coe_homothetyUnitsMulHom_apply]
  let S₀ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d := ⟨b, b.ind⟩
  let S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d := S₀.map h.toAffineMap h.injective
  have hS_hull : convexHull ℝ (Set.range S.points) =
      AffineMap.homothety c (-(d : ℝ)) '' convexHull ℝ (Set.range b) := by
    rw [simplex_image_affineEquiv S₀ h, hh_coe]
  have hK_sub_S : K ⊆ convexHull ℝ (Set.range S.points) := by
    rw [hS_hull]
    simpa [finrank_euclideanSpace_fin] using subset_closure.trans hsub
  have hΔ_sub_cl : convexHull ℝ (Set.range b) ⊆ closure K :=
    convexHull_min (range_subset_iff.mpr hbK) hK_conv.closure
  have hvol_cl : volume (closure K) = volume K :=
    measure_congr (closure_ae_eq_of_null_frontier (hK_conv.addHaar_frontier volume))
  have hvol_S : volume (convexHull ℝ (Set.range S.points)) =
      ENNReal.ofReal ((d : ℝ) ^ d) * volume (convexHull ℝ (Set.range b)) := by
    rw [hS_hull, Measure.addHaar_image_homothety, finrank_euclideanSpace_fin, abs_pow, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg d)]
  exact ⟨S, hK_sub_S, hvol_S ▸ hvol_cl ▸ mul_le_mul_right (measure_mono hΔ_sub_cl) _⟩

end ElementaryCircumSimplex

/-! ### 3. Gale's Diameter Simplex Theorems -/

section DiameterSimplex

private lemma dist_le_of_mem_convexHull_range {d m : ℕ}
    {v : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ C) :
    ∀ x ∈ convexHull ℝ (Set.range v), ∀ y ∈ convexHull ℝ (Set.range v), dist x y ≤ C := by
  have hball_conv (z : EuclideanSpace ℝ (Fin d)) :
      Convex ℝ {w : EuclideanSpace ℝ (Fin d) | dist w z ≤ C} := by
    simpa [Metric.closedBall] using convex_closedBall z C
  have h1 (i : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin d))
      (hy : y ∈ convexHull ℝ (Set.range v)) : dist (v i) y ≤ C := by
    rw [dist_comm]
    exact (convexHull_min (by rintro _ ⟨j, rfl⟩; exact hv j i) (hball_conv (v i))) hy
  intro x hx y hy
  exact (convexHull_min (by rintro _ ⟨i, rfl⟩; exact h1 i y hy) (hball_conv y)) hx

private noncomputable def galeSimplexVerts {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases
    (x₀ + r • WithLp.toLp 2 (fun _ : Fin d ↦ (-1 : ℝ)))
    (fun k : Fin d ↦
      x₀ + r • WithLp.toLp 2 (fun j : Fin d ↦ if j = k then 2 * (d : ℝ) - 1 else -1))

private lemma galeSimplexVerts_succ_sub_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (k : Fin d) :
    galeSimplexVerts x₀ r k.succ - galeSimplexVerts x₀ r 0 =
      (2 * (d : ℝ) * r) • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp only [galeSimplexVerts, Fin.cases_succ, Fin.cases_zero, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_apply]
  by_cases hjk : j = k
  · subst hjk; simp; ring
  · simp [hjk]

private lemma affineIndependent_galeSimplexVerts {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    AffineIndependent ℝ (galeSimplexVerts x₀ r) := by
  rw [affineIndependent_iff_linearIndependent_sub_zero]
  have hc : (2 * (d : ℝ) * r) ≠ 0 := by positivity
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hg
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at hcoord
  simp_rw [galeSimplexVerts_succ_sub_zero, PiLp.smul_apply, smul_eq_mul,
    euclideanSpace_single_apply] at hcoord
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (by simp)] at hcoord
  simp only [↓reduceIte, mul_one] at hcoord
  exact (mul_eq_zero.mp hcoord).resolve_right hc

private lemma closedBall_subset_convexHull_galeSimplex {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall x₀ r ⊆ convexHull ℝ (Set.range (galeSimplexVerts x₀ r)) := by
  intro x hx
  have hcoord (j : Fin d) : |x j - x₀ j| ≤ r := by
    have hnorm : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (Real.norm_eq_abs ((x - x₀) j) ▸ PiLp.norm_apply_le (x - x₀) j).trans hnorm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let c : Fin d → ℝ := fun j ↦ (x j - x₀ j + r) / (2 * (d : ℝ) * r)
  have hc_nonneg (j : Fin d) : 0 ≤ c j :=
    div_nonneg (by linarith [(abs_le.mp (hcoord j)).1]) (by positivity)
  have hc_sum_le : ∑ j : Fin d, c j ≤ 1 := by
    calc ∑ j : Fin d, c j
        ≤ ∑ _j : Fin d, (1 / (d : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
          rw [div_le_div_iff₀ (by positivity) hd_pos]; nlinarith [(abs_le.mp (hcoord j)).2]
      _ = (d : ℝ) * (1 / (d : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hd_pos.ne'
  let w : Fin (d + 1) → ℝ := Fin.cases (1 - ∑ j : Fin d, c j) c
  have hw_nonneg (i : Fin (d + 1)) : 0 ≤ w i := by
    cases i using Fin.cases with
    | zero => exact sub_nonneg.mpr hc_sum_le
    | succ j => exact hc_nonneg j
  have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by rw [Fin.sum_univ_succ]; simp [w]
  have hx_eq : ∑ i : Fin (d + 1), w i • galeSimplexVerts x₀ r i = x := by
    ext j
    rw [Fin.sum_univ_succ, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [w, Fin.cases_zero, Fin.cases_succ, PiLp.smul_apply, smul_eq_mul]
    have hdiff : ∑ k : Fin d, c k * (galeSimplexVerts x₀ r k.succ j) +
        (1 - ∑ k : Fin d, c k) * galeSimplexVerts x₀ r 0 j =
        galeSimplexVerts x₀ r 0 j +
          ∑ k : Fin d, c k * (galeSimplexVerts x₀ r k.succ - galeSimplexVerts x₀ r 0) j := by
      simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [add_comm, hdiff]
    simp_rw [galeSimplexVerts_succ_sub_zero, PiLp.smul_apply, smul_eq_mul,
      euclideanSpace_single_apply]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]
    simp only [↓reduceIte, mul_one, galeSimplexVerts, Fin.cases_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, c]
    have hden : (2 * (d : ℝ) * r) ≠ 0 := by positivity
    change x₀ j + r * (-1) + (x j - x₀ j + r) / (2 * (d : ℝ) * r) * (2 * (d : ℝ) * r) = x j
    field_simp [hden]; ring
  rw [← hx_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum
    (fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i))

private lemma dist_galeSimplexVerts_le {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) (i j : Fin (d + 1)) :
    dist (galeSimplexVerts x₀ r i) (galeSimplexVerts x₀ r j) ≤ 3 * (d : ℝ) * r := by
  have _ := hd
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : dist (galeSimplexVerts x₀ r i) (galeSimplexVerts x₀ r j) ^ 2 ≤
      (3 * (d : ℝ) * r) ^ 2 := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [sq_nonneg]
      | succ k =>
        rw [dist_comm, dist_eq_norm, galeSimplexVerts_succ_sub_zero, norm_smul,
          Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
        nlinarith [sq_nonneg ((d : ℝ) * r)]
    | succ k =>
      cases j using Fin.cases with
      | zero =>
        rw [dist_eq_norm, galeSimplexVerts_succ_sub_zero, norm_smul,
          Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
        nlinarith [sq_nonneg ((d : ℝ) * r)]
      | succ l =>
        by_cases hkl : k = l
        · subst hkl; simp [sq_nonneg]
        · have hsub : galeSimplexVerts x₀ r k.succ - galeSimplexVerts x₀ r l.succ =
              (2 * (d : ℝ) * r) • (EuclideanSpace.single k (1 : ℝ) -
                EuclideanSpace.single l (1 : ℝ)) := by
            rw [← sub_sub_sub_cancel_right _ _ (galeSimplexVerts x₀ r 0),
              galeSimplexVerts_succ_sub_zero, galeSimplexVerts_succ_sub_zero, smul_sub]
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
            norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_left,
            euclideanSpace_single_apply]
          simp only [hkl, ↓reduceIte, norm_one, one_pow, mul_zero, sub_zero]
          nlinarith [sq_nonneg ((d : ℝ) * r)]
  nlinarith [dist_nonneg (x := galeSimplexVerts x₀ r i) (y := galeSimplexVerts x₀ r j),
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hd_nn) hr]

/-- **Gale's diameter simplex theorem (vertex-family form)**: for `1 ≤ d` and every bounded set
`K ⊆ EuclideanSpace ℝ (Fin d)` (`Metric.ediam K ≠ ⊤`), there exists a `(d + 1)`-tuple of points
`v` whose convex hull contains `K` and has extended diameter at most `3 * d * Metric.ediam K`. -/
theorem exists_fin_simplex_containing_diam_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Metric.ediam K ≠ ⊤) :
    ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      K ⊆ convexHull ℝ (Set.range v) ∧
        Metric.ediam (convexHull ℝ (Set.range v)) ≤
          ENNReal.ofReal (3 * (d : ℝ)) * Metric.ediam K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨fun _ ↦ 0, empty_subset _, ?_⟩
    have hsub : convexHull ℝ (Set.range (fun _ : Fin (d + 1) ↦ (0 : EuclideanSpace ℝ (Fin d)))) ⊆
        {0} := convexHull_min (by rintro _ ⟨_, rfl⟩; rfl) (convex_singleton 0)
    rw [Metric.ediam_subsingleton (subsingleton_singleton.anti hsub)]
    exact bot_le
  set r : ℝ := (Metric.ediam K).toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · have hdiam0 : Metric.ediam K = 0 :=
      (ENNReal.toReal_eq_zero_iff (Metric.ediam K)).mp hr0.symm |>.resolve_right hK_bdd
    have hsub : K ⊆ {x₀} := fun y hy ↦
      edist_eq_zero.mp (le_antisymm (hdiam0 ▸ Metric.edist_le_ediam_of_mem hy hx₀) bot_le)
    refine ⟨fun _ ↦ x₀, hsub.trans (by simp), ?_⟩
    have hcv : convexHull ℝ (Set.range (fun _ : Fin (d + 1) ↦ x₀)) ⊆ {x₀} :=
      convexHull_min (by rintro _ ⟨_, rfl⟩; rfl) (convex_singleton x₀)
    rw [Metric.ediam_subsingleton (subsingleton_singleton.anti hcv)]
    exact bot_le
  · refine ⟨galeSimplexVerts x₀ r, ?_, ?_⟩
    · refine Subset.trans (fun y hy ↦ ?_) (closedBall_subset_convexHull_galeSimplex hd x₀ hr_pos)
      rw [Metric.mem_closedBall, dist_edist]
      exact ENNReal.toReal_mono hK_bdd (Metric.edist_le_ediam_of_mem hy hx₀)
    · have hdiam : Metric.ediam (convexHull ℝ (Set.range (galeSimplexVerts x₀ r))) ≤
          ENNReal.ofReal (3 * (d : ℝ) * r) :=
        Metric.ediam_le_of_forall_dist_le (dist_le_of_mem_convexHull_range
          (dist_galeSimplexVerts_le hd x₀ hr_nonneg))
      rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK_bdd] at hdiam

/-- **Gale's diameter simplex theorem (nondegenerate `d`-simplex form)**: for `1 ≤ d` and any
bounded set `K ⊆ EuclideanSpace ℝ (Fin d)` with `0 < Metric.ediam K` and `Metric.ediam K ≠ ⊤`,
there exists a nondegenerate `d`-simplex `S` containing `K` with
`Metric.ediam (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal (3 * d) * Metric.ediam K`. -/
theorem exists_affineSimplex_containing_diam_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_pos : 0 < Metric.ediam K)
    (hK_bdd : Metric.ediam K ≠ ⊤) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K ⊆ convexHull ℝ (Set.range S.points) ∧
        Metric.ediam (convexHull ℝ (Set.range S.points)) ≤
          ENNReal.ofReal (3 * (d : ℝ)) * Metric.ediam K := by
  have hKne : K.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h; simp at hK_pos
  obtain ⟨x₀, hx₀⟩ := hKne
  set r : ℝ := (Metric.ediam K).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hK_pos.ne' hK_bdd
  let S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨galeSimplexVerts x₀ r, affineIndependent_galeSimplexVerts hd x₀ hr_pos⟩
  refine ⟨S, ?_, ?_⟩
  · refine Subset.trans (fun y hy ↦ ?_) (closedBall_subset_convexHull_galeSimplex hd x₀ hr_pos)
    rw [Metric.mem_closedBall, dist_edist]
    exact ENNReal.toReal_mono hK_bdd (Metric.edist_le_ediam_of_mem hy hx₀)
  · have hdiam : Metric.ediam (convexHull ℝ (Set.range S.points)) ≤
        ENNReal.ofReal (3 * (d : ℝ) * r) :=
      Metric.ediam_le_of_forall_dist_le (dist_le_of_mem_convexHull_range
        (dist_galeSimplexVerts_le hd x₀ hr_pos.le))
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK_bdd] at hdiam

/-- **Gale's diameter simplex theorem (prescribed-radius form)**: for `1 ≤ d`, `0 < ε`, and any
set `K ⊆ EuclideanSpace ℝ (Fin d)` with `Metric.ediam K ≤ ENNReal.ofReal ε` (including empty or
singleton sets), there exists a nondegenerate `d`-simplex `S` containing `K` with
`Metric.ediam (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal (3 * d * ε)`. -/
theorem exists_affineSimplex_containing_diam_le_of_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hε : 0 < ε)
    (hK_diam : Metric.ediam K ≤ ENNReal.ofReal ε) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K ⊆ convexHull ℝ (Set.range S.points) ∧
        Metric.ediam (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal (3 * (d : ℝ) * ε) := by
  let x₀ : EuclideanSpace ℝ (Fin d) := by
    classical exact if h : K.Nonempty then h.some else 0
  let S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨galeSimplexVerts x₀ ε, affineIndependent_galeSimplexVerts hd x₀ hε⟩
  refine ⟨S, ?_, ?_⟩
  · refine Subset.trans (fun y hy ↦ ?_) (closedBall_subset_convexHull_galeSimplex hd x₀ hε)
    have hKne : K.Nonempty := ⟨y, hy⟩
    have hx₀ : x₀ ∈ K := by classical simpa [x₀, hKne] using hKne.some_mem
    rw [Metric.mem_closedBall, dist_edist]
    exact ENNReal.toReal_le_of_le_ofReal hε.le
      ((Metric.edist_le_ediam_of_mem hy hx₀).trans hK_diam)
  · exact Metric.ediam_le_of_forall_dist_le (dist_le_of_mem_convexHull_range
      (dist_galeSimplexVerts_le hd x₀ hε.le))

end DiameterSimplex

/-! ### 4. Giannopoulos–Hartzoulaki Inscribed Simplex Theorem -/

section InscribedSimplex

private def augCoord {d : ℕ} (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Fin.cases (motive := fun _ ↦ ℝ) 1 (fun k : Fin d ↦ x k) j

private def augMatrix {d : ℕ} (X : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ augCoord j (X i)

private def edgeMatrix {d : ℕ} (X : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k j ↦ X j.succ k - X 0 k

private lemma det_augMatrix_eq_det_edgeMatrix {d : ℕ}
    (X : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    (augMatrix X).det = (edgeMatrix X).det := by
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then augMatrix X 0 j else augMatrix X i j - augMatrix X 0 j
  have hB_eq : (augMatrix X).det = B.det := by
    let step (m : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun i j ↦
        if 0 < i.val ∧ i.val ≤ m then augMatrix X i j - augMatrix X 0 j else augMatrix X i j
    have hstep : ∀ m : ℕ, m ≤ d → (step m).det = (augMatrix X).det := by
      intro m
      induction m with
      | zero =>
        intro _
        congr 1; ext i j
        have hf : ¬ (0 < i.val ∧ i.val ≤ 0) := by omega
        simp only [step, Matrix.of_apply, hf, ↓reduceIte]
      | succ m ih =>
        intro hm
        let idx : Fin (d + 1) := ⟨m + 1, by omega⟩
        have hidx0 : idx ≠ 0 := by simp [idx, Fin.ext_iff]
        have hrow : step (m + 1) =
            (step m).updateRow idx ((step m) idx + (-1 : ℝ) • (step m) 0) := by
          ext i j
          by_cases hi : i = idx
          · subst hi
            rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply]
            have h1 : 0 < idx.val ∧ idx.val ≤ m + 1 := ⟨Nat.succ_pos _, le_rfl⟩
            have h2 : ¬ (0 < idx.val ∧ idx.val ≤ m) := by simp [idx]
            have h3 : ¬ (0 < (0 : Fin (d + 1)).val ∧ (0 : Fin (d + 1)).val ≤ m) := by simp
            simp only [step, Matrix.of_apply, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
              smul_eq_mul, neg_one_mul, sub_eq_add_neg]
          · rw [Matrix.updateRow_ne hi]
            have hne : i.val ≠ m + 1 := fun h ↦ hi (Fin.ext h)
            have hiff : (0 < i.val ∧ i.val ≤ m + 1) ↔ (0 < i.val ∧ i.val ≤ m) := by omega
            simp only [step, Matrix.of_apply, hiff]
        rw [hrow, Matrix.det_updateRow_add_smul_self _ hidx0 (-1), ih (by omega)]
    rw [← hstep d le_rfl]
    congr 1; ext i j
    cases i using Fin.cases with
    | zero => simp [step, B]
    | succ l =>
      have hl : 0 < l.succ.val ∧ l.succ.val ≤ d := ⟨Nat.succ_pos _, Nat.le_of_lt_succ l.succ.isLt⟩
      simp only [step, B, Matrix.of_apply, hl, and_self, ↓reduceIte, Fin.succ_ne_zero]
  rw [hB_eq, Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, B, Matrix.of_apply, ↓reduceIte,
      augMatrix, augCoord, Fin.cases_zero]
    rw [← Matrix.det_transpose]
    congr 1
  · intro i _ hi; simp [B, hi, augMatrix, augCoord]
  · simp

private lemma det_coordLinear_eq_det_edgeMatrix {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    LinearMap.det S.coordLinear = (edgeMatrix S.points).det := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1; ext k j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Affine.Simplex.coordLinear_single, one_smul]
  rfl

private lemma det_augMatrix_eq_det_coordLinear {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (augMatrix S.points).det = LinearMap.det S.coordLinear := by
  rw [det_augMatrix_eq_det_edgeMatrix, det_coordLinear_eq_det_edgeMatrix]

private lemma affineIndependent_of_det_augMatrix_ne_zero {d : ℕ}
    {X : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hdet : (augMatrix X).det ≠ 0) :
    AffineIndependent ℝ X := by
  rw [affineIndependent_iff_linearIndependent_sub_zero]
  have hedge : (edgeMatrix X).det ≠ 0 := by rwa [← det_augMatrix_eq_det_edgeMatrix]
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hmul : (edgeMatrix X).mulVec g = 0 := by
    ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hg
    rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at hk
    simpa [Matrix.mulVec, dotProduct, edgeMatrix, mul_comm] using hk
  have hg0 : g = 0 := Matrix.eq_zero_of_mulVec_eq_zero hedge hmul
  exact fun i ↦ congrFun hg0 i

private lemma integral_augCoord_mul_of_isIsotropic {d : ℕ} (hd : 1 ≤ d)
    {L : Set (EuclideanSpace ℝ (Fin d))} (hLc : IsCompact L) (hLiso : IsIsotropic L)
    (a b : Fin (d + 1)) :
    ∫ x in L, augCoord a x * augCoord b x =
      if a = b then Fin.cases (motive := fun _ ↦ ℝ) 1
        (fun _ : Fin d ↦ (isotropicConstant L) ^ 2) a else 0 := by
  have hfin : volume L ≠ ⊤ := hLc.measure_lt_top.ne
  have hsq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) L :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hLc
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hvol1 : volume.real L = 1 := hLiso.1
  have hbar0 : barycenter L = 0 := hLiso.2.1
  have hcoord_zero (k : Fin d) : ∫ x in L, x k = 0 := by
    have hid : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ x) L :=
      continuous_id.continuousOn.integrableOn_compact hLc
    have h1 := congrArg (EuclideanSpace.proj k) hbar0
    rw [barycenter_def, hvol1, inv_one, one_smul, map_zero,
      ← (EuclideanSpace.proj k).integral_comp_comm hid] at h1
    exact h1
  have hcov : covarianceOp L = ((isotropicConstant L) ^ 2) • LinearMap.id := by
    refine (covarianceOp_eq_smul_id_iff hfin hsq ((isotropicConstant L) ^ 2)).mpr fun θ hθ ↦ ?_
    rw [hvol1, inv_one, one_mul, hbar0]
    simpa using hLiso.setIntegral_inner_sq_eq_isotropicConstant_sq hdim hfin hsq hθ
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero =>
      simp only [augCoord, Fin.cases_zero, mul_one, setIntegral_const, smul_eq_mul, hvol1,
        ↓reduceIte]
    | succ l =>
      simp only [augCoord, Fin.cases_zero, Fin.cases_succ, one_mul, hcoord_zero l,
        (Fin.succ_ne_zero l).symm, ↓reduceIte]
  | succ k =>
    cases b using Fin.cases with
    | zero =>
      simp only [augCoord, Fin.cases_succ, Fin.cases_zero, mul_one, hcoord_zero k,
        Fin.succ_ne_zero k, ↓reduceIte]
    | succ l =>
      have hkl := inner_covarianceOp_apply hfin hsq
        (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))
      rw [hcov, hvol1, inv_one, one_mul, hbar0] at hkl
      simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, conj_trivial,
        sub_zero, EuclideanSpace.inner_single_right, one_mul, euclideanSpace_single_apply] at hkl
      by_cases h : k = l
      · subst h
        simp only [↓reduceIte, mul_one] at hkl
        simpa only [augCoord, Fin.cases_succ, ↓reduceIte] using hkl.symm
      · simp only [augCoord, Fin.cases_succ, Fin.succ_inj, h, ↓reduceIte]
        have hlk : l ≠ k := Ne.symm h
        simp only [hlk, ↓reduceIte, mul_zero] at hkl
        exact hkl.symm

private lemma integral_det_augMatrix_sq_of_isIsotropic {d : ℕ} (hd : 1 ≤ d)
    {L : Set (EuclideanSpace ℝ (Fin d))} (hLc : IsCompact L) (hLiso : IsIsotropic L) :
    ∫ X : Fin (d + 1) → EuclideanSpace ℝ (Fin d), ((augMatrix X).det) ^ 2
        ∂(Measure.pi fun _ : Fin (d + 1) ↦ volume.restrict L) =
      ((d + 1).factorial : ℝ) * (isotropicConstant L) ^ (2 * d) := by
  classical
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict L
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, hLc.measure_lt_top]⟩
  have hf_cont (j : Fin (d + 1)) : Continuous (augCoord (d := d) j) := by
    cases j using Fin.cases with
    | zero => exact continuous_const
    | succ k => exact (EuclideanSpace.proj k).continuous
  have hterm_int (σ τ : Equiv.Perm (Fin (d + 1))) :
      Integrable (fun X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin (d + 1), (augCoord (σ i) (X i) * augCoord (τ i) (X i)))
        (Measure.pi fun _ : Fin (d + 1) ↦ μ) := by
    have hcont : Continuous (fun X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ i : Fin (d + 1), (augCoord (σ i) (X i) * augCoord (τ i) (X i))) := by
      refine continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ ?_)
      exact ((hf_cont (σ i)).comp (continuous_apply i)).mul
        ((hf_cont (τ i)).comp (continuous_apply i))
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin (d + 1) ↦ L) :=
      isCompact_univ_pi fun _ ↦ hLc
    have hmeas : Measure.pi (fun _ : Fin (d + 1) ↦ μ) =
        (Measure.pi fun _ : Fin (d + 1) ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
          (Set.univ.pi fun _ : Fin (d + 1) ↦ L) := by rw [Measure.restrict_pi_pi]
    rw [hmeas]
    exact hcont.continuousOn.integrableOn_compact hcomp
  have hexpand (X : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
      ((augMatrix X).det) ^ 2 =
        ∑ σ : Equiv.Perm (Fin (d + 1)), ∑ τ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ i : Fin (d + 1), (augCoord (σ i) (X i) * augCoord (τ i) (X i)) := by
    have hdet : (augMatrix X).det =
        ∑ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (d + 1), augCoord (σ i) (X i) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [hdet, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hterm_int σ τ]
  have hinner (σ : Equiv.Perm (Fin (d + 1))) :
      ∫ X, (∑ τ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ i : Fin (d + 1), (augCoord (σ i) (X i) * augCoord (τ i) (X i)))
          ∂(Measure.pi fun _ : Fin (d + 1) ↦ μ) =
        (isotropicConstant L) ^ (2 * d) := by
    rw [integral_finsetSum _ fun τ _ ↦ hterm_int σ τ, Finset.sum_eq_single σ]
    · rw [integral_const_mul,
        MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun i x ↦ augCoord (σ i) x * augCoord (σ i) x)]
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, Fintype.prod_equiv σ _ (fun j ↦ ∫ x, augCoord j x * augCoord j x ∂μ)
        (fun _ ↦ rfl), Fin.prod_univ_succ]
      have h0 : ∫ x, augCoord 0 x * augCoord 0 x ∂μ = 1 := by
        simpa [μ] using integral_augCoord_mul_of_isIsotropic hd hLc hLiso 0 0
      have hsucc (k : Fin d) :
          ∫ x, augCoord k.succ x * augCoord k.succ x ∂μ = (isotropicConstant L) ^ 2 := by
        simpa [μ] using integral_augCoord_mul_of_isIsotropic hd hLc hLiso k.succ k.succ
      rw [h0, one_mul]; simp_rw [hsucc]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    · intro τ _ hτσ
      rw [integral_const_mul,
        MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun i x ↦ augCoord (σ i) x * augCoord (τ i) x)]
      have hex : ∃ i : Fin (d + 1), σ i ≠ τ i := by
        by_contra hall; push Not at hall; exact hτσ (Equiv.ext fun i ↦ (hall i).symm)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : ∫ x, augCoord (σ i₀) x * augCoord (τ i₀) x ∂μ = 0 := by
        simpa [μ, hi₀] using integral_augCoord_mul_of_isIsotropic hd hLc hLiso (σ i₀) (τ i₀)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma exists_det_augMatrix_sq_ge_of_isIsotropic {d : ℕ} (hd : 1 ≤ d)
    {L : Set (EuclideanSpace ℝ (Fin d))} (hLc : IsCompact L) (hLiso : IsIsotropic L) :
    ∃ X : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, X i ∈ L) ∧
        ((d + 1).factorial : ℝ) * (isotropicConstant L) ^ (2 * d) ≤ ((augMatrix X).det) ^ 2 := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict L
  let πμ : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin (d + 1) ↦ μ
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hLc.measure_lt_top.ne,
      ← measureReal_def, hLiso.1, ENNReal.ofReal_one]
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin (d + 1) ↦ L) := isCompact_univ_pi fun _ ↦ hLc
  have hcont : Continuous
      (fun X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ ((augMatrix X).det) ^ 2) := by
    refine Continuous.pow (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)) 2
    cases j using Fin.cases with
    | zero => exact continuous_const
    | succ k => exact (EuclideanSpace.proj k).continuous.comp (continuous_apply i)
  have hmeas : πμ = (Measure.pi fun _ : Fin (d + 1) ↦
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
        (Set.univ.pi fun _ : Fin (d + 1) ↦ L) := by rw [Measure.restrict_pi_pi]
  have hint : Integrable (fun X ↦ ((augMatrix X).det) ^ 2) πμ := by
    rw [hmeas]; exact hcont.continuousOn.integrableOn_compact hcomp
  have hsupp : ∀ᵐ X ∂πμ, X ∈ Set.univ.pi fun _ : Fin (d + 1) ↦ L := by
    rw [ae_iff, hmeas, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦
      hLc.isClosed.measurableSet)]
    have hempty : {X | X ∉ Set.univ.pi fun _ : Fin (d + 1) ↦ L} ∩
        (Set.univ.pi fun _ : Fin (d + 1) ↦ L) = ∅ := by ext X; simp
    rw [hempty, measure_empty]
  have hne : (Set.univ.pi fun _ : Fin (d + 1) ↦ L).Nonempty := by
    have hLne : L.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      have h1 := hLiso.1; rw [h] at h1; simp at h1
    obtain ⟨x₀, hx₀⟩ := hLne
    exact ⟨fun _ ↦ x₀, fun _ _ ↦ hx₀⟩
  obtain ⟨X₀, hX₀_mem, hX₀_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨X₀, fun i ↦ hX₀_mem i trivial, ?_⟩
  rw [← integral_det_augMatrix_sq_of_isIsotropic hd hLc hLiso]
  calc ∫ X, ((augMatrix X).det) ^ 2 ∂πμ
      ≤ ∫ _X, ((augMatrix X₀).det) ^ 2 ∂πμ := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hsupp] with X hX
        exact hX₀_max hX
    _ = ((augMatrix X₀).det) ^ 2 := by simp

/-- **Giannopoulos–Hartzoulaki inscribed simplex theorem**: for `1 ≤ d` and every convex body
`L ⊆ EuclideanSpace ℝ (Fin d)`, there exists a `d`-simplex `S` inscribed in `L` with
`((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / Real.sqrt d) ^ d * volume.real L ≤`
`volume.real (convexHull ℝ (Set.range S.points))`. -/
theorem exists_inscribed_simplex_volume_ge {d : ℕ} (hd : 1 ≤ d)
    {L : Set (EuclideanSpace ℝ (Fin d))} (hL : IsConvexBody L) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      convexHull ℝ (Set.range S.points) ⊆ L ∧
        ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / Real.sqrt d) ^ d * volume.real L ≤
          volume.real (convexHull ℝ (Set.range S.points)) := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨T, hTiso⟩ := exists_affineEquiv_isIsotropic hdim hL.isBounded hL.nonempty_interior
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-barycenter L)).trans T.toAffineEquiv
  have he_img : e '' L = T '' ((-barycenter L) +ᵥ L) := by
    ext y; simp [e, mem_image, mem_vadd_set, vadd_eq_add]
  set L' : Set (EuclideanSpace ℝ (Fin d)) := e '' L
  have hL'iso : IsIsotropic L' := he_img ▸ hTiso
  have hL'body : IsConvexBody L' := hL.image_affineEquiv e
  obtain ⟨X, hXL', hdet_ge⟩ := exists_det_augMatrix_sq_ge_of_isIsotropic hd hL'body.isCompact hL'iso
  have hc_pos : 0 < (4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ := by positivity
  have hLK_ge : (4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ ≤ isotropicConstant L' :=
    inv_four_sqrt_pi_exp_le_isotropicConstant hdim hL'body.isCompact hL'body.nonempty_interior
  have hLK_pos : 0 < isotropicConstant L' := lt_of_lt_of_le hc_pos hLK_ge
  have hdet_pos : 0 < ((augMatrix X).det) ^ 2 :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))) (pow_pos hLK_pos _))
      hdet_ge
  have hdet_ne : (augMatrix X).det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_pos
  let S' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨X, affineIndependent_of_det_augMatrix_ne_zero hdet_ne⟩
  let S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    S'.map e.symm.toAffineMap e.symm.injective
  have hS'_sub : convexHull ℝ (Set.range S'.points) ⊆ L' :=
    convexHull_min (range_subset_iff.mpr hXL') hL'body.convex
  have hS_sub : convexHull ℝ (Set.range S.points) ⊆ L := by
    rw [simplex_image_affineEquiv S' e.symm]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hS'_sub hy
    simpa using hx
  have hvol_ratio :
      volume.real (convexHull ℝ (Set.range S.points)) =
        volume.real (convexHull ℝ (Set.range S'.points)) * volume.real L := by
    have hvol_eL : |LinearMap.det e.linear.toLinearMap| * volume.real L = 1 := by
      rw [← volume_real_image_affineEquiv e L]; exact hL'iso.1
    have hdet_inv : |LinearMap.det e.symm.linear.toLinearMap| =
        |LinearMap.det e.linear.toLinearMap|⁻¹ := by
      have h1 : LinearMap.det e.symm.linear.toLinearMap *
          LinearMap.det e.linear.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have : e.symm.linear.toLinearMap.comp e.linear.toLinearMap = LinearMap.id := by ext x; simp
        rw [this, LinearMap.det_id]
      have h2 := congrArg abs h1; rw [abs_mul, abs_one] at h2
      exact eq_inv_of_mul_eq_one_left h2
    rw [simplex_image_affineEquiv S' e.symm, volume_real_image_affineEquiv, hdet_inv,
      eq_inv_of_mul_eq_one_right hvol_eL, mul_comm]
  have hS'_vol :
      ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / Real.sqrt d) ^ d ≤
        volume.real (convexHull ℝ (Set.range S'.points)) := by
    rw [volumeReal_convexHull_simplex, ← det_augMatrix_eq_det_coordLinear S']
    have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hfac1 : ((d + 1).factorial : ℝ) = (d + 1 : ℝ) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
    have hsq_lhs :
        (((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / Real.sqrt d) ^ d) ^ 2 ≤
          (|(augMatrix X).det| / (d.factorial : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, div_pow, sq_abs, ← pow_mul, mul_comm d 2,
        show (Real.sqrt d ^ d) ^ 2 = (d : ℝ) ^ d by
          rw [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]]
      have hnum : ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹) ^ (2 * d) ≤
          (isotropicConstant L') ^ (2 * d) := pow_le_pow_left₀ hc_pos.le hLK_ge (2 * d)
      have hdenom_le : (d.factorial : ℝ) ^ 2 ≤ ((d + 1).factorial : ℝ) * (d : ℝ) ^ d := by
        rw [hfac1, sq]
        have h1 : (d.factorial : ℝ) ≤ (d + 1 : ℝ) * (d.factorial : ℝ) := by nlinarith
        nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) d]
      rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) d) (sq_pos_of_pos hfac_pos)]
      calc ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹) ^ (2 * d) * (d.factorial : ℝ) ^ 2
          ≤ (isotropicConstant L') ^ (2 * d) * (((d + 1).factorial : ℝ) * (d : ℝ) ^ d) :=
            mul_le_mul hnum hdenom_le (sq_nonneg _) (pow_nonneg hLK_pos.le _)
        _ = (((d + 1).factorial : ℝ) * (isotropicConstant L') ^ (2 * d)) * (d : ℝ) ^ d := by ring
        _ ≤ ((augMatrix X).det) ^ 2 * (d : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hdet_ge (pow_nonneg (Nat.cast_nonneg d) d)
    nlinarith [show 0 ≤ ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / Real.sqrt d) ^ d by positivity,
      show 0 ≤ |(augMatrix X).det| / (d.factorial : ℝ) by positivity]
  refine ⟨S, hS_sub, ?_⟩
  rw [hvol_ratio]
  exact mul_le_mul_of_nonneg_right hS'_vol measureReal_nonneg

end InscribedSimplex

/-! ### 5. Simplex Polarity Volume Product -/

section PolarSimplexVolumeProduct

private noncomputable def canonCenteredVerts (d : ℕ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases
    (WithLp.toLp 2 (fun _ : Fin d ↦ (-1 : ℝ)))
    (fun k : Fin d ↦ WithLp.toLp 2 (fun j : Fin d ↦ if j = k then (d : ℝ) else -1))

private lemma canonCenteredVerts_succ_sub_zero (d : ℕ) (k : Fin d) :
    canonCenteredVerts d k.succ - canonCenteredVerts d 0 =
      ((d : ℝ) + 1) • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp only [canonCenteredVerts, Fin.cases_succ, Fin.cases_zero, PiLp.sub_apply, PiLp.smul_apply,
    euclideanSpace_single_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma affineIndependent_canonCenteredVerts (d : ℕ) :
    AffineIndependent ℝ (canonCenteredVerts d) := by
  rw [affineIndependent_iff_linearIndependent_sub_zero]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hg
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at hk
  simp_rw [canonCenteredVerts_succ_sub_zero, PiLp.smul_apply, smul_eq_mul,
    euclideanSpace_single_apply] at hk
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (by simp)] at hk
  simp only [↓reduceIte, mul_one] at hk
  exact (mul_eq_zero.mp hk).resolve_right hd1

private noncomputable def canonCenteredSimplex (d : ℕ) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  ⟨canonCenteredVerts d, affineIndependent_canonCenteredVerts d⟩

private lemma centroid_canonCenteredSimplex (d : ℕ) :
    Finset.univ.centroid ℝ (canonCenteredSimplex d).points = 0 := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.centroidWeights_apply,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  suffices h : ∑ i : Fin (d + 1), (canonCenteredSimplex d).points i j = 0 by rw [h, mul_zero]
  rw [Fin.sum_univ_succ]
  simp only [canonCenteredSimplex, canonCenteredVerts, Fin.cases_zero, Fin.cases_succ]
  change (-1 : ℝ) + ∑ k : Fin d, (if j = k then (d : ℝ) else -1) = 0
  have hsplit : ∑ k : Fin d, (if j = k then (d : ℝ) else -1) =
      (d : ℝ) + ∑ _k ∈ Finset.univ.erase j, (-1 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, add_right_inj]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.ne_of_mem_erase hk).symm]
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    cases d with
    | zero => exact j.elim0
    | succ m => simp
  rw [hsub]; ring

private lemma volumeReal_canonCenteredSimplex (d : ℕ) :
    volume.real (convexHull ℝ (Set.range (canonCenteredSimplex d).points)) =
      ((d : ℝ) + 1) ^ d / (d.factorial : ℝ) := by
  rw [volumeReal_convexHull_simplex, det_coordLinear_eq_det_edgeMatrix]
  have hdiag : edgeMatrix (canonCenteredSimplex d).points =
      Matrix.diagonal (fun _ : Fin d ↦ (d : ℝ) + 1) := by
    ext k j
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
      (canonCenteredVerts_succ_sub_zero d j)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_apply] at hk
    simp only [edgeMatrix, Matrix.of_apply, Matrix.diagonal_apply, canonCenteredSimplex]
    rw [hk]; by_cases hkj : k = j <;> simp [hkj]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    abs_of_nonneg (by positivity)]

private noncomputable def canonPolarVerts (d : ℕ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases
    (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)))
    (fun k : Fin d ↦ -EuclideanSpace.single k (1 : ℝ))

private lemma det_edgeMatrix_canonPolarVerts (d : ℕ) :
    (edgeMatrix (canonPolarVerts d)).det = (-1 : ℝ) ^ d * ((d : ℝ) + 1) := by
  have hmat : edgeMatrix (canonPolarVerts d) =
      (-1 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
        Matrix.replicateCol Unit (fun _ : Fin d ↦ (1 : ℝ)) *
          Matrix.replicateRow Unit (fun _ : Fin d ↦ (1 : ℝ))) := by
    ext k j
    simp only [edgeMatrix, Matrix.of_apply, canonPolarVerts, Fin.cases_succ, Fin.cases_zero,
      PiLp.neg_apply, euclideanSpace_single_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Fintype.sum_unique, mul_one, smul_eq_mul]
    change -(if k = j then (1 : ℝ) else 0) - 1 = (-1 : ℝ) * ((if k = j then 1 else 0) + 1)
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · simp [hkj]
  rw [hmat, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

private lemma affineIndependent_canonPolarVerts (d : ℕ) :
    AffineIndependent ℝ (canonPolarVerts d) := by
  refine affineIndependent_of_det_augMatrix_ne_zero ?_
  rw [det_augMatrix_eq_det_edgeMatrix, det_edgeMatrix_canonPolarVerts]
  exact mul_ne_zero (pow_ne_zero d (by norm_num)) (by positivity)

private noncomputable def canonPolarSimplex (d : ℕ) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  ⟨canonPolarVerts d, affineIndependent_canonPolarVerts d⟩

private lemma volumeReal_canonPolarSimplex (d : ℕ) :
    volume.real (convexHull ℝ (Set.range (canonPolarSimplex d).points)) =
      ((d : ℝ) + 1) / (d.factorial : ℝ) := by
  rw [volumeReal_convexHull_simplex, det_coordLinear_eq_det_edgeMatrix]
  change |(edgeMatrix (canonPolarVerts d)).det| / (d.factorial : ℝ) = _
  rw [det_edgeMatrix_canonPolarVerts, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity)]

private lemma oneSidedPolar_canonCenteredSimplex (d : ℕ) :
    InnerProductSpace.oneSidedPolar
        (convexHull ℝ (Set.range (canonCenteredSimplex d).points)) =
      convexHull ℝ (Set.range (canonPolarSimplex d).points) := by
  rw [InnerProductSpace.oneSidedPolar_convexHull]
  ext y; rw [InnerProductSpace.mem_oneSidedPolar]
  have hiff : (∀ x ∈ Set.range (canonCenteredSimplex d).points, ⟪x, y⟫ ≤ 1) ↔
      (∑ k : Fin d, y k ≥ -1) ∧ ∀ k : Fin d, ((d : ℝ) + 1) * y k - ∑ j : Fin d, y j ≤ 1 := by
    simp only [Set.forall_mem_range, Fin.forall_fin_succ]
    constructor
    · rintro ⟨h0, hs⟩
      refine ⟨?_, fun k ↦ ?_⟩
      · have h0' : ∑ k : Fin d, (-1 : ℝ) * y k ≤ 1 := by
          simpa [canonCenteredSimplex, canonCenteredVerts, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, mul_comm] using h0
        simp only [neg_one_mul, Finset.sum_neg_distrib] at h0'; linarith
      · have hk' : ∑ j : Fin d, (if j = k then (d : ℝ) else -1) * y j ≤ 1 := by
          simpa [canonCenteredSimplex, canonCenteredVerts, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, mul_comm] using hs k
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hk'
        simp only [↓reduceIte] at hk'
        have herase : ∑ j ∈ Finset.univ.erase k, (if j = k then (d : ℝ) else -1) * y j =
            -(∑ j ∈ Finset.univ.erase k, y j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        have hsplit : ∑ j : Fin d, y j = y k + ∑ j ∈ Finset.univ.erase k, y j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
        linarith
    · rintro ⟨h0, hs⟩
      refine ⟨?_, fun k ↦ ?_⟩
      · simp only [canonCenteredSimplex, canonCenteredVerts, Fin.cases_zero,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
        have : ∑ j : Fin d, y j * (-1 : ℝ) = -(∑ j : Fin d, y j) := by
          simp [Finset.sum_neg_distrib]
        change ∑ j : Fin d, y j * (-1 : ℝ) ≤ 1; linarith
      · simp only [canonCenteredSimplex, canonCenteredVerts, Fin.cases_succ,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
        change ∑ j : Fin d, y j * (if j = k then (d : ℝ) else -1) ≤ 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [↓reduceIte]
        have herase : ∑ j ∈ Finset.univ.erase k, y j * (if j = k then (d : ℝ) else -1) =
            -(∑ j ∈ Finset.univ.erase k, y j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        have hsplit : ∑ j : Fin d, y j = y k + ∑ j ∈ Finset.univ.erase k, y j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
        linarith [hs k]
  rw [hiff]
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsum_succ (v : Fin (d + 1) → ℝ) (k : Fin d) :
      ∑ j : Fin d, (v j.succ • (canonPolarSimplex d).points j.succ) k = -v k.succ := by
    simp_rw [canonPolarSimplex, canonPolarVerts, Fin.cases_succ, PiLp.smul_apply,
      PiLp.neg_apply, euclideanSpace_single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (by simp)]; simp
  have h0_pt (v : Fin (d + 1) → ℝ) (k : Fin d) :
      (v 0 • (canonPolarSimplex d).points 0) k = v 0 := by
    simp [canonPolarSimplex, canonPolarVerts, PiLp.smul_apply]
  constructor
  · rintro ⟨hsum, hk⟩
    let w : Fin (d + 1) → ℝ :=
      Fin.cases ((1 + ∑ j : Fin d, y j) / ((d : ℝ) + 1))
        (fun k : Fin d ↦ (1 + ∑ j : Fin d, y j - ((d : ℝ) + 1) * y k) / ((d : ℝ) + 1))
    have hw_nn (i : Fin (d + 1)) : 0 ≤ w i := by
      cases i using Fin.cases with
      | zero => exact div_nonneg (by linarith) hd1_pos.le
      | succ k => exact div_nonneg (by linarith [hk k]) hd1_pos.le
    have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hd1_pos.ne']; ring
    have hy_eq : ∑ i : Fin (d + 1), w i • (canonPolarSimplex d).points i = y := by
      ext k
      rw [Fin.sum_univ_succ, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        h0_pt w k, hsum_succ w k]
      simp only [w, Fin.cases_zero, Fin.cases_succ]; field_simp [hd1_pos.ne']; ring
    rw [← hy_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum
      (fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i))
  · intro hy
    obtain ⟨w, hw_nn, hw_sum, hy_eq⟩ := (canonPolarSimplex d).mem_closedSimplex_iff.mp hy
    have hyk (k : Fin d) : y k = w 0 - w k.succ := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hy_eq
      rw [Fin.sum_univ_succ, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        h0_pt w k, hsum_succ w k] at h; linarith
    have hsum_y : ∑ j : Fin d, y j = ((d : ℝ) + 1) * w 0 - 1 := by
      simp_rw [hyk]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Fin.sum_univ_succ] at hw_sum; linarith
    refine ⟨by nlinarith [hw_nn 0], fun k ↦ ?_⟩
    rw [hyk k, hsum_y]; nlinarith [hw_nn k.succ]

private noncomputable def adjointInvEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint T.symm.toLinearMap) (LinearMap.adjoint T.toLinearMap)
    (by
      rw [← LinearMap.adjoint_comp]
      have : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, LinearMap.adjoint_id])
    (by
      rw [← LinearMap.adjoint_comp]
      have : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, LinearMap.adjoint_id])

private lemma oneSidedPolar_image_linearEquiv {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace.oneSidedPolar (T '' K) =
      (adjointInvEquiv T) '' InnerProductSpace.oneSidedPolar K := by
  ext z; simp only [InnerProductSpace.mem_oneSidedPolar, mem_image]
  constructor
  · intro hz
    refine ⟨LinearMap.adjoint T.toLinearMap z, fun x hx ↦ ?_,
      (adjointInvEquiv T).apply_symm_apply z⟩
    rw [LinearMap.adjoint_inner_right]; exact hz (T x) ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    change ⟪T.toLinearMap x, LinearMap.adjoint T.symm.toLinearMap y⟫ ≤ 1
    rw [LinearMap.adjoint_inner_right]; simpa using hy x hx

private lemma affineMap_centroid {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    e (Finset.univ.centroid ℝ p) = Finset.univ.centroid ℝ (e ∘ p) := by
  rw [Finset.centroid_def, Finset.centroid_def, Finset.map_affineCombination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]

/-- **Simplex polarity volume product**: for `1 ≤ d` and any `d`-simplex `S` in
`EuclideanSpace ℝ (Fin d)` whose centroid is `0`, the one-sided polar of
`convexHull ℝ (Set.range S.points)` is the convex hull of a `d`-simplex `S'`, and their Mahler
volume product equals `((d + 1 : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) ^ 2)`. -/
theorem exists_polar_simplex_volume_product {d : ℕ} (hd : 1 ≤ d)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (hcent : Finset.univ.centroid ℝ S.points = 0) :
    ∃ S' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range S.points)) =
          convexHull ℝ (Set.range S'.points) ∧
        volume.real (convexHull ℝ (Set.range S.points)) *
            volume.real (convexHull ℝ (Set.range S'.points)) =
          ((d + 1 : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) ^ 2) := by
  have hd_pos : 0 < d := hd
  let b₀ := simplexToAffineBasis (canonCenteredSimplex d)
  let b₁ := simplexToAffineBasis S
  obtain ⟨e, he⟩ := b₀.exists_affineEquiv_apply_eq b₁
  have he0 : e 0 = 0 := by
    have h0 : Finset.univ.centroid ℝ b₀ = 0 := centroid_canonCenteredSimplex d
    have h1 : Finset.univ.centroid ℝ b₁ = 0 := hcent
    have hcomp : (e.toAffineMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘ b₀ = b₁ :=
      funext he
    calc e 0 = e.toAffineMap (Finset.univ.centroid ℝ b₀) := by rw [h0]; rfl
      _ = Finset.univ.centroid ℝ (e.toAffineMap ∘ b₀) := affineMap_centroid e.toAffineMap b₀
      _ = 0 := by rw [hcomp, h1]
  let T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := e.linear
  have heT (x : EuclideanSpace ℝ (Fin d)) : e x = T x := by
    simpa [he0, T, vadd_eq_add] using e.map_vadd 0 x
  have hS_img : convexHull ℝ (Set.range S.points) =
      T '' convexHull ℝ (Set.range (canonCenteredSimplex d).points) := by
    have hrange : Set.range S.points =
        e.toAffineMap '' Set.range (canonCenteredSimplex d).points := by
      ext y; simp only [mem_range, mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(canonCenteredSimplex d).points i, ⟨i, rfl⟩, hi ▸ he i⟩,
        fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi ▸ (he i).symm⟩⟩
    rw [hrange, ← e.toAffineMap.image_convexHull]
    ext y; simp [heT]
  let A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := adjointInvEquiv T
  let S' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    (canonPolarSimplex d).map A.toAffineEquiv.toAffineMap A.injective
  have hS'_eq : InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range S.points)) =
      convexHull ℝ (Set.range S'.points) := by
    rw [hS_img, oneSidedPolar_image_linearEquiv, oneSidedPolar_canonCenteredSimplex,
      simplex_image_affineEquiv (canonPolarSimplex d) A.toAffineEquiv]
    rfl
  have hdetA : LinearMap.det A.toLinearMap = (LinearMap.det T.toLinearMap)⁻¹ := by
    let std := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    have hadj : LinearMap.det (LinearMap.adjoint T.symm.toLinearMap) =
        LinearMap.det T.symm.toLinearMap := by
      rw [← LinearMap.det_toMatrix std, ← LinearMap.det_toMatrix std, LinearMap.toMatrix_adjoint,
        Matrix.det_conjTranspose]; simp
    have hinv : LinearMap.det T.symm.toLinearMap * LinearMap.det T.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, LinearMap.det_id]
    change LinearMap.det (LinearMap.adjoint T.symm.toLinearMap) = _
    rw [hadj]; exact eq_inv_of_mul_eq_one_left hinv
  have hdetT_ne : |LinearMap.det T.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr ((LinearEquiv.isUnit_det' T).ne_zero)
  have _ : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  refine ⟨S', hS'_eq, ?_⟩
  rw [hS_img, ← hS'_eq, hS_img, oneSidedPolar_image_linearEquiv,
    oneSidedPolar_canonCenteredSimplex, volume_real_image_linearEquiv T,
    volume_real_image_linearEquiv A, hdetA, abs_inv,
    volumeReal_canonCenteredSimplex, volumeReal_canonPolarSimplex]
  calc |LinearMap.det T.toLinearMap| * (((d : ℝ) + 1) ^ d / (d.factorial : ℝ)) *
        (|LinearMap.det T.toLinearMap|⁻¹ * (((d : ℝ) + 1) / (d.factorial : ℝ)))
      = (|LinearMap.det T.toLinearMap| * |LinearMap.det T.toLinearMap|⁻¹) *
          ((((d : ℝ) + 1) ^ d * ((d : ℝ) + 1)) / ((d.factorial : ℝ) * (d.factorial : ℝ))) := by
        ring
    _ = ((d + 1 : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) ^ 2) := by
        rw [mul_inv_cancel₀ hdetT_ne, one_mul, pow_succ, sq]

end PolarSimplexVolumeProduct

/-! ### 6. Galicer–Merzbacher–Pinasco Circumscribing-Simplex Bridge -/

section MahlerCircumSimplexBridge

private lemma pow_div_factorial_le_exp (d : ℕ) :
    ((d + 1 : ℝ) ^ d) / (d.factorial : ℝ) ≤ Real.exp (d + 1 : ℝ) :=
  (Finset.single_le_sum (fun i _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans
    (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ)) (d + 1))

private lemma isConvexBody_oneSidedPolar_sub_self {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    IsConvexBody (InnerProductSpace.oneSidedPolar (K - K)) := by
  have hDK : IsConvexBody (K - K) := hK.differenceBody
  have h0int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (K - K) := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
    have hsub : (-x₀) +ᵥ K ⊆ K - K := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy, x₀, interior_subset hx₀, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
    have h0mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior ((-x₀) +ᵥ K) := by
      have h : (-x₀) +ᵥ x₀ ∈ (-x₀) +ᵥ interior K := vadd_mem_vadd_set hx₀
      rw [vadd_eq_add, neg_add_cancel] at h; rwa [interior_vadd]
    exact interior_mono hsub h0mem
  let DK : ConvexBody (EuclideanSpace ℝ (Fin d)) := hDK.toConvexBody
  have h0DK : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (DK : Set (EuclideanSpace ℝ (Fin d))) :=
    h0int
  have h0pol := DK.zero_mem_interior_polarBody h0DK
  rw [ConvexBody.coe_polarBody] at h0pol
  exact ⟨InnerProductSpace.convex_oneSidedPolar _, DK.isCompact_oneSidedPolar h0DK, ⟨0, h0pol⟩⟩

private lemma nat_add_one_le_two_pow {d : ℕ} (hd : 1 ≤ d) :
    (d + 1 : ℝ) ≤ (2 : ℝ) ^ d := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num
    · have ihm := ih (Nat.pos_of_ne_zero hm)
      rw [pow_succ']; push_cast at ihm ⊢; linarith

private lemma pow_succ_div_factorial_le {d : ℕ} (hd : 1 ≤ d) :
    ((d + 1 : ℝ) ^ (d + 1)) / (d.factorial : ℝ) ≤ (2 * Real.exp 2) ^ d := by
  have h1 := pow_div_factorial_le_exp d
  have h2 : Real.exp (d + 1 : ℝ) ≤ (Real.exp 2) ^ d := by
    rw [← Real.exp_natCast_mul]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact Real.exp_le_exp.mpr (by linarith)
  calc ((d + 1 : ℝ) ^ (d + 1)) / (d.factorial : ℝ)
      = (d + 1 : ℝ) * (((d + 1 : ℝ) ^ d) / (d.factorial : ℝ)) := by rw [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ d * (Real.exp 2) ^ d :=
        mul_le_mul (nat_add_one_le_two_pow hd) (h1.trans h2) (by positivity) (by positivity)
    _ = (2 * Real.exp 2) ^ d := (mul_pow _ _ _).symm

/-- **Galicer–Merzbacher–Pinasco circumscribing-simplex bridge**: for `1 ≤ d`, `0 < c_BM`, and
any full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin d)` whose difference body `K - K`
satisfies the Mahler volume-product lower bound
`c_BM ^ d / d! ≤ volume.real (K - K) * volume.real (InnerProductSpace.oneSidedPolar (K - K))`,
there exists a `d`-simplex `S` containing `K` whose real volume is at most
`((64 * e ^ 2 * √(π * e) / c_BM) ^ 2 * d) ^ (d / 2) * volume.real K`. -/
theorem exists_simplex_containing_of_mahler_lower {d : ℕ} (hd : 1 ≤ d) {c_BM : ℝ}
    (hc_BM : 0 < c_BM) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K)
    (hmahler : c_BM ^ d / (d.factorial : ℝ) ≤
      volume.real (K - K) * volume.real (InnerProductSpace.oneSidedPolar (K - K))) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K ⊆ convexHull ℝ (Set.range S.points) ∧
        volume.real (convexHull ℝ (Set.range S.points)) ≤
          ((64 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1) / c_BM) ^ 2 * (d : ℝ)) ^
              ((d : ℝ) / 2) *
            volume.real K := by
  set D : Set (EuclideanSpace ℝ (Fin d)) := K - K
  have hD_body : IsConvexBody D := hK.differenceBody
  have hD_symm : -D = D := by
    ext x; simp only [D, mem_neg, mem_sub]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← neg_sub, h, neg_neg]⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [← neg_sub, h]⟩⟩
  have hD_polar_symm : -InnerProductSpace.oneSidedPolar D = InnerProductSpace.oneSidedPolar D := by
    ext y; simp only [mem_neg, InnerProductSpace.mem_oneSidedPolar]
    refine ⟨fun hy x hx ↦ ?_, fun hy x hx ↦ ?_⟩
    · have h := hy (-x) (by rwa [← hD_symm, mem_neg, neg_neg])
      rwa [inner_neg_left, inner_neg_right, neg_neg] at h
    · have h := hy (-x) (by rwa [← hD_symm, mem_neg, neg_neg])
      rw [inner_neg_right]; rwa [inner_neg_left] at h
  have hD_polar_body : IsConvexBody (InnerProductSpace.oneSidedPolar D) :=
    isConvexBody_oneSidedPolar_sub_self hK
  obtain ⟨T₀, hT₀_sub, hT₀_vol⟩ := exists_inscribed_simplex_volume_ge hd hD_polar_body
  set g : EuclideanSpace ℝ (Fin d) := Finset.univ.centroid ℝ T₀.points
  let halfShift : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-g)).trans
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d))
        (1 / 2 : ℝ) (by norm_num)).toAffineEquiv
  have hhalf_apply (x : EuclideanSpace ℝ (Fin d)) : halfShift x = (1 / 2 : ℝ) • (x - g) := by
    simp [halfShift, vadd_eq_add, sub_eq_add_neg, add_comm]
  let T₁ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    T₀.map halfShift.toAffineMap halfShift.injective
  have hT₁_cent : Finset.univ.centroid ℝ T₁.points = 0 := by
    change Finset.univ.centroid ℝ (halfShift.toAffineMap ∘ T₀.points) = 0
    rw [← affineMap_centroid]
    change halfShift g = 0
    rw [hhalf_apply, sub_self, smul_zero]
  have hT₁_sub : convexHull ℝ (Set.range T₁.points) ⊆ InnerProductSpace.oneSidedPolar D := by
    rw [simplex_image_affineEquiv T₀ halfShift]
    rintro _ ⟨x, hx, rfl⟩
    rw [hhalf_apply]
    have hx_mem : x ∈ InnerProductSpace.oneSidedPolar D := hT₀_sub hx
    have hg_mem : g ∈ InnerProductSpace.oneSidedPolar D :=
      hT₀_sub (by simpa [Affine.Simplex.closedSimplex_def, g] using T₀.centroid_mem_closedSimplex)
    have hng_mem : -g ∈ InnerProductSpace.oneSidedPolar D := by
      rwa [← hD_polar_symm, mem_neg, neg_neg]
    rw [show (1 / 2 : ℝ) • (x - g) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-g) by module]
    exact hD_polar_body.convex hx_mem hng_mem (by norm_num) (by norm_num) (by norm_num)
  have hT₁_vol :
      volume.real (convexHull ℝ (Set.range T₁.points)) =
        (2 : ℝ)⁻¹ ^ d * volume.real (convexHull ℝ (Set.range T₀.points)) := by
    rw [simplex_image_affineEquiv T₀ halfShift, volume_real_image_affineEquiv]
    have hlin : halfShift.linear.toLinearMap = ((1 / 2 : ℝ) • LinearMap.id) := by
      ext x i
      have h1 : halfShift.linear x = halfShift x - halfShift 0 := by
        have := halfShift.map_vadd 0 x
        rw [vadd_eq_add, add_zero, vadd_eq_add] at this
        exact eq_sub_of_add_eq this.symm
      rw [LinearEquiv.coe_toLinearMap, h1, hhalf_apply, hhalf_apply, zero_sub, ← smul_sub,
        sub_neg_eq_add, sub_add_cancel]
      rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      one_div, abs_of_nonneg (by positivity)]
  obtain ⟨S₁, hS₁_eq, hS₁_prod⟩ := exists_polar_simplex_volume_product hd T₁ hT₁_cent
  have h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty; exact ⟨x₀, hx₀, x₀, hx₀, sub_self x₀⟩
  have hD_sub_S₁ : D ⊆ convexHull ℝ (Set.range S₁.points) := by
    rw [← hS₁_eq]
    have hbipolar := InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      hD_body.isClosed hD_body.convex h0D
    rw [← hbipolar]; exact InnerProductSpace.oneSidedPolar_antitone hT₁_sub
  obtain ⟨x₀, hx₀⟩ := hK.nonempty
  let shift : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) x₀
  let S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    S₁.map shift.toAffineMap shift.injective
  have hK_sub_S : K ⊆ convexHull ℝ (Set.range S.points) := by
    rw [simplex_image_affineEquiv S₁ shift]
    exact fun x hx ↦ ⟨x - x₀, hD_sub_S₁ ⟨x, hx, x₀, hx₀, rfl⟩, by simp [shift, vadd_eq_add]⟩
  have hS_vol_eq : volume.real (convexHull ℝ (Set.range S.points)) =
      volume.real (convexHull ℝ (Set.range S₁.points)) := by
    rw [simplex_image_affineEquiv S₁ shift, volume_real_image_affineEquiv]
    have hlin : shift.linear.toLinearMap = LinearMap.id := by ext x; simp [shift]
    rw [hlin, LinearMap.det_id, abs_one, one_mul]
  have hDp_pos : 0 < volume.real (InnerProductSpace.oneSidedPolar D) := hD_polar_body.volumeReal_pos
  have hc0_pos : 0 < (4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hT₁_ge :
      ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / (2 * Real.sqrt d)) ^ d *
          volume.real (InnerProductSpace.oneSidedPolar D) ≤
        volume.real (convexHull ℝ (Set.range T₁.points)) := by
    rw [hT₁_vol]
    calc ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / (2 * Real.sqrt d)) ^ d *
            volume.real (InnerProductSpace.oneSidedPolar D)
        = (2 : ℝ)⁻¹ ^ d * (((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / Real.sqrt d) ^ d *
            volume.real (InnerProductSpace.oneSidedPolar D)) := by
          rw [← mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ (2 : ℝ)⁻¹ ^ d * volume.real (convexHull ℝ (Set.range T₀.points)) :=
          mul_le_mul_of_nonneg_left hT₀_vol (by positivity)
  have hT₁_pos : 0 < volume.real (convexHull ℝ (Set.range T₁.points)) :=
    lt_of_lt_of_le (by positivity) hT₁_ge
  have hRS : volume.real D ≤ (4 : ℝ) ^ d * volume.real K := by
    have h1 := volumeReal_sub_self_le_choose_mul hK.convex hK.isCompact
    rw [finrank_euclideanSpace_fin] at h1
    have hch : (Nat.choose (2 * d) d : ℝ) ≤ (4 : ℝ) ^ d := by
      have hreal : (Nat.choose (2 * d) d : ℝ) ≤ (2 : ℝ) ^ (2 * d) := by
        exact_mod_cast Nat.choose_le_two_pow (2 * d) d
      rw [pow_mul] at hreal; norm_num at hreal; exact hreal
    exact h1.trans (mul_le_mul_of_nonneg_right hch measureReal_nonneg)
  have hS₁_le :
      volume.real (convexHull ℝ (Set.range S₁.points)) ≤
        (64 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1) / c_BM * Real.sqrt d) ^ d *
          volume.real K := by
    have hinv_Dp : (volume.real (InnerProductSpace.oneSidedPolar D))⁻¹ ≤
        ((d.factorial : ℝ) / c_BM ^ d) * volume.real D := by
      rw [inv_le_iff_one_le_mul₀ hDp_pos]
      have h1 := mul_le_mul_of_nonneg_left hmahler
        (div_nonneg hfac_pos.le (pow_nonneg hc_BM.le d))
      have hc : (d.factorial : ℝ) / c_BM ^ d * (c_BM ^ d / (d.factorial : ℝ)) = 1 := by
        field_simp [hfac_pos.ne', (pow_pos hc_BM d).ne']
      linarith
    have hinv : (((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / (2 * Real.sqrt d)) ^ d)⁻¹ =
        (8 * Real.sqrt (Real.pi * Real.exp 1) * Real.sqrt d) ^ d := by
      rw [← inv_pow]; congr 1
      field_simp [hc0_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']; ring
    calc volume.real (convexHull ℝ (Set.range S₁.points))
        = (((d + 1 : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) ^ 2)) /
            volume.real (convexHull ℝ (Set.range T₁.points)) :=
          eq_div_of_mul_eq hT₁_pos.ne' (by linarith [hS₁_prod])
      _ ≤ (((d + 1 : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) ^ 2)) /
            (((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / (2 * Real.sqrt d)) ^ d *
              volume.real (InnerProductSpace.oneSidedPolar D)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hT₁_ge
      _ = (((d + 1 : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) ^ 2)) *
            (8 * Real.sqrt (Real.pi * Real.exp 1) * Real.sqrt d) ^ d *
            (volume.real (InnerProductSpace.oneSidedPolar D))⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, hinv, ← mul_assoc]
      _ ≤ (((d + 1 : ℝ) ^ (d + 1)) / ((d.factorial : ℝ) ^ 2)) *
            (8 * Real.sqrt (Real.pi * Real.exp 1) * Real.sqrt d) ^ d *
            (((d.factorial : ℝ) / c_BM ^ d) * volume.real D) :=
          mul_le_mul_of_nonneg_left hinv_Dp (by positivity)
      _ = (((d + 1 : ℝ) ^ (d + 1)) / (d.factorial : ℝ)) *
            ((8 * Real.sqrt (Real.pi * Real.exp 1) * Real.sqrt d) / c_BM) ^ d *
            volume.real D := by
          rw [div_pow]; field_simp [hfac_pos.ne', (pow_pos hc_BM d).ne']
      _ ≤ (2 * Real.exp 2) ^ d *
            ((8 * Real.sqrt (Real.pi * Real.exp 1) * Real.sqrt d) / c_BM) ^ d *
            ((4 : ℝ) ^ d * volume.real K) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_succ_div_factorial_le hd) (by positivity))
            hRS measureReal_nonneg (by positivity)
      _ = (64 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1) / c_BM * Real.sqrt d) ^ d *
            volume.real K := by
          rw [← mul_assoc, ← mul_pow, ← mul_pow]; congr 2; ring
  have hrpow :
      ((64 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1) / c_BM) ^ 2 * (d : ℝ)) ^
          ((d : ℝ) / 2) =
        (64 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1) / c_BM * Real.sqrt d) ^ d := by
    set A : ℝ := 64 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1) / c_BM
    have hbase : A ^ 2 * (d : ℝ) = (A * Real.sqrt d) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd_pos.le]
    rw [hbase, ← Real.rpow_natCast (A * Real.sqrt d) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine ⟨S, hK_sub_S, ?_⟩
  rw [hS_vol_eq, hrpow]; exact hS₁_le

end MahlerCircumSimplexBridge

/-! ### 7. Concrete Witnesses on the Unit Square in `ℝ²` -/

section ConcreteWitnesses

/-- Concrete witness on the unit square `symmUnitCube 2` in `ℝ²`: there exists a circumscribing
`2`-simplex containing `symmUnitCube 2` with Lebesgue measure at most `16`. -/
theorem exists_circumSimplex_symmUnitCube_two :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      symmUnitCube 2 ⊆ convexHull ℝ (Set.range S.points) ∧
        volume (convexHull ℝ (Set.range S.points)) ≤ ENNReal.ofReal 16 := by
  have hbody := isConvexBody_symmUnitCube 2
  obtain ⟨S, hsub, hvol⟩ := exists_simplex_containing_volume_le_pow (d := 2) (by omega)
    hbody.convex hbody.isBounded hbody.nonempty_interior
  refine ⟨S, hsub, hvol.trans ?_⟩
  rw [volume_symmUnitCube 2]
  have h16 : ENNReal.ofReal ((2 : ℝ) ^ 2) * (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 16 := by
    rw [show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact h16.le

/-- Concrete witness on the unit square `symmUnitCube 2` in `ℝ²`: there exists a nondegenerate
`2`-simplex containing `symmUnitCube 2` whose extended diameter is at most `6` times that of
`symmUnitCube 2`. -/
theorem exists_diamSimplex_symmUnitCube_two :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      symmUnitCube 2 ⊆ convexHull ℝ (Set.range S.points) ∧
        Metric.ediam (convexHull ℝ (Set.range S.points)) ≤
          ENNReal.ofReal 6 * Metric.ediam (symmUnitCube 2) := by
  have hpos : 0 < Metric.ediam (symmUnitCube 2) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ symmUnitCube 2 := zero_mem_symmUnitCube 2
    have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ symmUnitCube 2 := by
      intro i; fin_cases i <;> simp
    have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this
    exact lt_of_lt_of_le (edist_pos.mpr hne) (Metric.edist_le_ediam_of_mem h0 h1)
  have hbdd : Metric.ediam (symmUnitCube 2) ≠ ⊤ :=
    (isConvexBody_symmUnitCube 2).isBounded.ediam_ne_top
  obtain ⟨S, hsub, hdiam⟩ := exists_affineSimplex_containing_diam_le (d := 2) (by omega) hpos hbdd
  refine ⟨S, hsub, ?_⟩
  have h6 : (3 : ℝ) * ((2 : ℕ) : ℝ) = 6 := by norm_num
  rwa [h6] at hdiam

/-- Concrete witness on the unit square `symmUnitCube 2` in `ℝ²`: there exists an inscribed
`2`-simplex inside `symmUnitCube 2` whose real volume satisfies the Giannopoulos–Hartzoulaki lower
bound. -/
theorem exists_inscribedSimplex_symmUnitCube_two :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      convexHull ℝ (Set.range S.points) ⊆ symmUnitCube 2 ∧
        ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ / Real.sqrt 2) ^ 2 * 4 ≤
          volume.real (convexHull ℝ (Set.range S.points)) := by
  obtain ⟨S, hsub, hvol⟩ :=
    exists_inscribed_simplex_volume_ge (d := 2) (by omega) (isConvexBody_symmUnitCube 2)
  rw [volumeReal_symmUnitCube 2] at hvol
  refine ⟨S, hsub, ?_⟩
  norm_num at hvol ⊢
  exact hvol

/-- Concrete witness for the Galicer–Merzbacher–Pinasco bridge on the unit square `symmUnitCube 2`:
the difference body satisfies the Mahler bound with `c_BM = 2`, yielding a circumscribing
`2`-simplex with explicit volume bound. -/
theorem exists_mahlerCircumSimplex_symmUnitCube_two :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      symmUnitCube 2 ⊆ convexHull ℝ (Set.range S.points) ∧
        volume.real (convexHull ℝ (Set.range S.points)) ≤
          ((32 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1)) ^ 2 * 2) * 4 := by
  have hbody := isConvexBody_symmUnitCube 2
  have hvol_D : volume.real (symmUnitCube 2 - symmUnitCube 2) = 16 := by
    rw [volumeReal_sub_self_eq_two_pow_mul_of_neg_eq hbody.convex (neg_symmUnitCube 2),
      finrank_euclideanSpace_fin, volumeReal_symmUnitCube 2]
    norm_num
  have hsub_polar : (1 / 4 : ℝ) • symmUnitCube 2 ⊆
      InnerProductSpace.oneSidedPolar (symmUnitCube 2 - symmUnitCube 2) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [InnerProductSpace.mem_oneSidedPolar]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have ha0 := abs_le.mp (ha 0); have ha1 := abs_le.mp (ha 1)
    have hb0 := abs_le.mp (hb 0); have hb1 := abs_le.mp (hb 1)
    have hy0 := abs_le.mp (hy 0); have hy1 := abs_le.mp (hy 1)
    nlinarith
  have hvol_Dp : (1 / 4 : ℝ) ≤
      volume.real (InnerProductSpace.oneSidedPolar (symmUnitCube 2 - symmUnitCube 2)) := by
    have hD_polar_body := isConvexBody_oneSidedPolar_sub_self hbody
    have hmono : volume.real ((1 / 4 : ℝ) • symmUnitCube 2) ≤
        volume.real (InnerProductSpace.oneSidedPolar (symmUnitCube 2 - symmUnitCube 2)) :=
      measureReal_mono hsub_polar hD_polar_body.volume_ne_top
    rw [volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), finrank_euclideanSpace_fin,
      volumeReal_symmUnitCube 2] at hmono
    linarith
  have hmahler : (2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
      volume.real (symmUnitCube 2 - symmUnitCube 2) *
        volume.real (InnerProductSpace.oneSidedPolar (symmUnitCube 2 - symmUnitCube 2)) := by
    rw [hvol_D]; norm_num [Nat.factorial_two]; linarith
  obtain ⟨S, hsub, hvol⟩ :=
    exists_simplex_containing_of_mahler_lower (d := 2) (by omega) (c_BM := 2) (by norm_num)
      hbody hmahler
  refine ⟨S, hsub, ?_⟩
  rw [volumeReal_symmUnitCube 2] at hvol
  have hsimp :
      ((64 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1) / 2) ^ 2 * ((2 : ℕ) : ℝ)) ^
          (((2 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ 2 =
        ((32 * Real.exp 2 * Real.sqrt (Real.pi * Real.exp 1)) ^ 2 * 2) * 4 := by
    push_cast
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    ring
  rwa [hsimp] at hvol

end ConcreteWitnesses

end Convex
