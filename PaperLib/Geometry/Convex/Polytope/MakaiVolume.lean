module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference
public import TauCeti.Geometry.Convex.FullSimplex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Simplex Vertex-Difference Determinants, Makai Volume, and Mahler–Makai Conjectures

Volume and polar-difference geometry of simplices and full-dimensional convex bodies in real inner
product spaces, built on `TauCeti.fullSimplex`, `Convex.IsConvexBody`,
`InnerProductSpace.oneSidedPolar`, `Convex.IsPolytope`, `Convex.symmUnitCube`, and
`ConvexBody.mahlerVolume`:

- **Simplex volume & vertex-difference determinants**: exact Lebesgue volume `(d!)⁻¹` of
  `TauCeti.fullSimplex d`, the consecutive vertex-difference operator `Convex.vertexDiffLinearMap`,
  and `volume.real (convexHull ℝ (Set.range p)) = (d!)⁻¹ * |det (vertexDiffLinearMap p)|`.
- **Makai volume (`Convex.makaiVolume`) & `(K - K)°` width geometry**: width characterization,
  convex-body and polytope permanence, positivity, full affine-equivalence invariance, the
  origin-symmetric Mahler bridge, and exact benchmarks on `[-1, 1]^d` and `Δ_d`.
- **Canonical open conjectures**: `Convex.SymmetricMahlerConjecture` (Mahler 1939) and
  `Convex.MakaiConjecture` (Makai 1978), with unconditional proofs in dimensions `0` and `1`.

## Main declarations

- `Convex.isConvexBody_fullSimplex`, `Convex.volume_fullSimplex`, `Convex.volumeReal_fullSimplex`,
  `Convex.vertexDiffLinearMap`, `Convex.vertexDiffLinearMap_def`,
  `Convex.vertexDiffLinearMap_apply`,
  `Convex.volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap`,
  `Convex.volumeReal_convexHull_mul_eq_image_vertexDiffLinearMap`.
- `Convex.makaiVolume`, `Convex.makaiVolume_def`, `Convex.makaiVolume_empty`,
  `Convex.mem_oneSidedPolar_sub_self_iff`, `Convex.zero_mem_interior_sub_self`,
  `Convex.IsConvexBody.oneSidedPolar_sub_self`, `Convex.IsPolytope.oneSidedPolar_sub_self`,
  `Convex.IsConvexBody.makaiVolume_pos`, `Convex.makaiVolume_vadd`, `Convex.makaiVolume_neg`,
  `Convex.makaiVolume_smul`, `Convex.makaiVolume_image_linearIsometryEquiv`,
  `Convex.makaiVolume_image_affineEquiv`.
- `Convex.oneSidedPolar_sub_self_of_neg_eq`, `Convex.volumeReal_oneSidedPolar_sub_self_of_neg_eq`,
  `Convex.volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume`,
  `Convex.mahlerVolume_eq_two_pow_mul_makaiVolume`, `Convex.volumeReal_oneSidedPolar_symmUnitCube`,
  `Convex.makaiVolume_symmUnitCube`, `Convex.volumeReal_oneSidedPolar_sub_self_fullSimplex`,
  `Convex.makaiVolume_fullSimplex`.
- `Convex.SymmetricMahlerConjecture`, `Convex.symmetricMahlerConjecture_def`,
  `Convex.symmetricMahlerConjecture_iff`, `Convex.symmetricMahlerConjecture_iff_makaiVolume`,
  `Convex.symmetricMahlerConjecture_zero`, `Convex.symmetricMahlerConjecture_one`,
  `Convex.MakaiConjecture`, `Convex.makaiConjecture_def`, `Convex.makaiConjecture_iff`,
  `Convex.makaiConjecture_zero`, `Convex.makaiConjecture_one`.

## References

* Martin Winter, *A relation between Mahler volume and flag number for convex polytopes*,
  arXiv:2610.09990 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Module Set WithLp
open scoped ENNReal InnerProductSpace Matrix Nat Pointwise Topology

namespace Convex

/-! ### 1. Standard simplex volume and vertex-difference determinant formulas -/

section SimplexVolumeAndDet

/-- The full-dimensional standard simplex `TauCeti.fullSimplex d` in `EuclideanSpace ℝ (Fin d)` is a
full-dimensional convex body for every `d : ℕ`. -/
theorem isConvexBody_fullSimplex (d : ℕ) : IsConvexBody (TauCeti.fullSimplex d) :=
  ⟨TauCeti.convex_fullSimplex d, TauCeti.isCompact_fullSimplex d,
    TauCeti.nonempty_interior_fullSimplex d⟩

private lemma lintegral_one_sub_pow_Icc (d : ℕ) :
    ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ d) =
      ENNReal.ofReal ((d + 1 : ℝ)⁻¹) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) ^ d) := (continuous_const.sub continuous_id).pow d
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - t) ^ d := fun t ht ↦
    pow_nonneg (sub_nonneg.mpr ht.2) d
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnn)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ d) 1, sub_self, sub_zero,
    integral_pow]
  simp [one_div]

/-- The Lebesgue measure of the standard simplex `TauCeti.fullSimplex d` is `(d!)⁻¹`. -/
theorem volume_fullSimplex (d : ℕ) :
    volume (TauCeti.fullSimplex d) = ENNReal.ofReal (((d ! : ℝ))⁻¹) := by
  induction d with
  | zero =>
    rw [show TauCeti.fullSimplex 0 = Set.univ by ext x; simp, volume_euclideanSpace_eq_dirac]; simp
  | succ d ih =>
    let e₁ : ℝ × EuclideanSpace ℝ (Fin d) ≃ᵐ ℝ × (Fin d → ℝ) :=
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    let ψ := e₁.trans (e₂.trans (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)))
    have hmp : MeasurePreserving ψ (volume.prod volume) volume :=
      (PiLp.volume_preserving_toLp (Fin (d + 1))).comp <|
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm.comp <|
          (MeasurePreserving.id volume).prod
            (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
    let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := ψ ⁻¹' TauCeti.fullSimplex (d + 1)
    have hSm : MeasurableSet S :=
      (TauCeti.isClosed_fullSimplex (d + 1)).measurableSet.preimage ψ.measurable
    have hψ_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
        ψ (t, y) = toLp 2 (Fin.insertNth 0 t y.ofLp) := by
      have he₁ : e₁ (t, y) = (t, y.ofLp) := rfl
      simp [ψ, he₁, e₂, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmem (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
        (t, y) ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ (1 - t) • TauCeti.fullSimplex d := by
      rw [mem_preimage, hψ_apply, TauCeti.toLp_insertNth_mem_fullSimplex_iff 0 t y.ofLp]
      simp only [TauCeti.mem_coordinateSimplex, Set.mem_Icc]; constructor
      · rintro ⟨⟨hy0, _⟩, ht0, hts⟩
        have h1t : 0 ≤ 1 - t := by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hy0 k]
        rcases eq_or_lt_of_le h1t with h1t0 | h1t_pos
        · have hy_zero : y = 0 := by
            ext k; change y.ofLp k = 0; exact le_antisymm
              (by linarith [Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_univ k)]) (hy0 k)
          exact ⟨⟨ht0, by linarith⟩, 0, TauCeti.zero_mem_fullSimplex d, by simp [hy_zero]⟩
        · refine ⟨⟨ht0, by linarith⟩, (1 - t)⁻¹ • y, TauCeti.mem_fullSimplex_iff.mpr
            ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr h1t_pos.le) (hy0 i), ?_⟩,
            smul_inv_smul₀ h1t_pos.ne' y⟩
          have hsum : ∑ i : Fin d, ((1 - t)⁻¹ • y) i = (1 - t)⁻¹ * ∑ i : Fin d, y.ofLp i := by
            simp [Finset.mul_sum]
          rw [hsum, inv_mul_le_iff₀ h1t_pos, mul_one]; linarith
      · rintro ⟨⟨ht0, ht1⟩, z, hz, rfl⟩
        rw [TauCeti.mem_fullSimplex_iff] at hz; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hsum : ∑ k : Fin d, ((1 - t) • z).ofLp k = (1 - t) * ∑ k : Fin d, z k := by
          simp [Finset.mul_sum]
        have hle := mul_le_mul_of_nonneg_left hz.2 h1t
        exact ⟨⟨fun i ↦ mul_nonneg h1t (hz.1 i), by rw [hsum]; linarith⟩,
          ht0, by rw [hsum]; linarith⟩
    have hfib (t : ℝ) : volume (Prod.mk t ⁻¹' S) = (Set.Icc (0 : ℝ) 1).indicator
          (fun s ↦ ENNReal.ofReal ((1 - s) ^ d) * volume (TauCeti.fullSimplex d)) t := by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · rw [indicator_of_mem ht, show Prod.mk t ⁻¹' S = (1 - t) • TauCeti.fullSimplex d by
          ext y; simp [hmem t y, ht], Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr ht.2),
          finrank_euclideanSpace_fin]
      · rw [indicator_of_notMem ht, show Prod.mk t ⁻¹' S = ∅ by ext y; simp [hmem t y, ht]]; simp
    have hmeas : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((1 - s) ^ d)) := by fun_prop
    rw [← hmp.measure_preimage
      (TauCeti.isClosed_fullSimplex (d + 1)).measurableSet.nullMeasurableSet,
      Measure.prod_apply hSm, lintegral_congr hfib, lintegral_indicator measurableSet_Icc,
      lintegral_mul_const _ hmeas, lintegral_one_sub_pow_Icc, ih,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), Nat.factorial_succ]
    congr 1; push_cast; rw [mul_inv_rev, mul_comm]

/-- The real Lebesgue volume of the standard simplex `TauCeti.fullSimplex d` is `(d!)⁻¹`. -/
theorem volumeReal_fullSimplex (d : ℕ) :
    volume.real (TauCeti.fullSimplex d) = ((d ! : ℝ))⁻¹ := by
  rw [measureReal_def, volume_fullSimplex,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- The consecutive vertex-difference linear operator associated to `(d + 1)` points
`p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)`, mapping `t` to the vector with coordinates
`(vertexDiffLinearMap p t) k = ⟪t, p k.castSucc - p k.succ⟫_ℝ`. -/
noncomputable def vertexDiffLinearMap {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun k : Fin d ↦
      (innerₗ (EuclideanSpace ℝ (Fin d))).flip (p k.castSucc - p k.succ))

/-- Definitional unfolding of `Convex.vertexDiffLinearMap`. -/
theorem vertexDiffLinearMap_def {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    vertexDiffLinearMap p = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun k : Fin d ↦
        (innerₗ (EuclideanSpace ℝ (Fin d))).flip (p k.castSucc - p k.succ)) := rfl

/-- Coordinate evaluation of `Convex.vertexDiffLinearMap`: the `k`-th coordinate is
`⟪t, p k.castSucc - p k.succ⟫_ℝ`. -/
@[simp, grind =]
theorem vertexDiffLinearMap_apply {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    vertexDiffLinearMap p t k = ⟪t, p k.castSucc - p k.succ⟫_ℝ := rfl

private noncomputable def edgeLinearMap {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ m : Fin d, (EuclideanSpace.proj m :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap.smulRight (p m.castSucc - p (Fin.last d))

private lemma edgeLinearMap_apply {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    edgeLinearMap p y = ∑ m : Fin d, y m • (p m.castSucc - p (Fin.last d)) := by
  simp [edgeLinearMap, LinearMap.sum_apply]

private lemma convexHull_range_eq_vadd_image_fullSimplex {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    convexHull ℝ (Set.range p) = p (Fin.last d) +ᵥ (edgeLinearMap p '' TauCeti.fullSimplex d) := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | ∃ w : Fin (d + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = z}
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨w₁, hw₁0, hw₁1, rfl⟩ _ ⟨w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
    exact ⟨fun i ↦ a * w₁ i + b * w₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i)),
      by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab],
      by simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
  have hrange_sub : Set.range p ⊆ C := by
    rintro _ ⟨i₀, rfl⟩
    exact ⟨Pi.single i₀ 1, fun i ↦ by simp [Pi.single_apply]; split_ifs <;> norm_num,
      by simp, by simp [Pi.single_apply]⟩
  have hconv_eq_C : convexHull ℝ (Set.range p) = C := Subset.antisymm
    (convexHull_min hrange_sub hC_conv) fun _ ⟨w, hw0, hw1, h⟩ ↦ h ▸ by
      simpa [Finset.centerMass, hw1] using Finset.centerMass_mem_convexHull Finset.univ
        (fun i _ ↦ hw0 i) (by rw [hw1]; exact zero_lt_one)
        (fun i _ ↦ subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩)
  rw [hconv_eq_C]; ext z; constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    let y : EuclideanSpace ℝ (Fin d) := toLp 2 (fun m : Fin d ↦ w m.castSucc)
    refine ⟨edgeLinearMap p y, ⟨y, ?_, rfl⟩, ?_⟩
    · rw [TauCeti.mem_fullSimplex_iff]
      have hsum : (∑ m : Fin d, w m.castSucc) + w (Fin.last d) = 1 := by
        rwa [← Fin.sum_univ_castSucc]
      exact ⟨fun m ↦ hw0 m.castSucc, by linarith [hw0 (Fin.last d)]⟩
    · change p (Fin.last d) + edgeLinearMap p y = ∑ i : Fin (d + 1), w i • p i
      rw [edgeLinearMap_apply, Fin.sum_univ_castSucc]
      have hw_last : w (Fin.last d) = 1 - ∑ m : Fin d, w m.castSucc := by
        linarith [Fin.sum_univ_castSucc w]
      rw [hw_last, sub_smul, one_smul, Finset.sum_smul]
      simp only [y, smul_sub, Finset.sum_sub_distrib]; abel
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [TauCeti.mem_fullSimplex_iff] at hy
    let w : Fin (d + 1) → ℝ := Fin.snoc (fun m : Fin d ↦ y m) (1 - ∑ m : Fin d, y m)
    refine ⟨w, fun i ↦ Fin.lastCases (by simp [w, sub_nonneg.mpr hy.2])
      (fun m ↦ by simp [w, hy.1 m]) i, by rw [Fin.sum_univ_castSucc]; simp [w], ?_⟩
    change ∑ i : Fin (d + 1), w i • p i = p (Fin.last d) + edgeLinearMap p y
    rw [Fin.sum_univ_castSucc, edgeLinearMap_apply]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, sub_smul, one_smul, Finset.sum_smul,
      smul_sub, Finset.sum_sub_distrib]; abel

private lemma sum_ite_le_sub_eq {d : ℕ} (f : Fin (d + 1) → ℝ) (m : Fin d) :
    ∑ k : Fin d, (if m ≤ k then (1 : ℝ) else 0) * (f k.castSucc - f k.succ) =
      f m.castSucc - f (Fin.last d) := by
  induction d with
  | zero => exact m.elim0
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.le_last m, ↓reduceIte, one_mul, Fin.succ_last]
    refine Fin.lastCases ?_ (fun m' ↦ ?_) m
    · rw [Finset.sum_eq_zero fun k _ ↦ by simp [not_le.mpr (Fin.castSucc_lt_last k)], zero_add]
    · have hcongr : ∑ k : Fin d, (if m'.castSucc ≤ k.castSucc then (1 : ℝ) else 0) *
            (f k.castSucc.castSucc - f k.castSucc.succ) =
          ∑ k : Fin d, (if m' ≤ k then (1 : ℝ) else 0) *
            (f k.castSucc.castSucc - f k.succ.castSucc) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Fin.castSucc_le_castSucc_iff, Fin.succ_castSucc]
      rw [hcongr, ih (fun i ↦ f i.castSucc) m']; ring

private lemma det_edgeLinearMap_eq_det_vertexDiffLinearMap {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (edgeLinearMap p) = LinearMap.det (vertexDiffLinearMap p) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M_A := LinearMap.toMatrix b b (edgeLinearMap p)
  let M_V := LinearMap.toMatrix b b (vertexDiffLinearMap p)
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun m k ↦ if m ≤ k then (1 : ℝ) else 0
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun m k (hkm : k < m) ↦ by simp [U, not_le.mpr hkm])]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  have hMA (j m : Fin d) : M_A j m = p m.castSucc j - p (Fin.last d) j := by
    rw [show M_A j m = b.repr (edgeLinearMap p (b m)) j from
      LinearMap.toMatrix_apply b b (edgeLinearMap p) j m,
      show b m = EuclideanSpace.single m 1 by simp [b], edgeLinearMap_apply]
    simp [b, EuclideanSpace.basisFun_repr, PiLp.single_apply]
  have hMV (k j : Fin d) : M_V k j = p k.castSucc j - p k.succ j := by
    rw [show M_V k j = b.repr (vertexDiffLinearMap p (b j)) k from
      LinearMap.toMatrix_apply b b (vertexDiffLinearMap p) k j,
      show b j = EuclideanSpace.single j 1 by simp [b]]
    simp [b, EuclideanSpace.basisFun_repr, vertexDiffLinearMap_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  have hmul : U * M_V = M_Aᵀ := Matrix.ext fun m j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, hMV, hMA]
    exact sum_ite_le_sub_eq (fun i ↦ p i j) m
  calc LinearMap.det (edgeLinearMap p)
      = M_A.det := (LinearMap.det_toMatrix b (edgeLinearMap p)).symm
    _ = (M_Aᵀ).det := (Matrix.det_transpose M_A).symm
    _ = (U * M_V).det := by rw [hmul]
    _ = M_V.det := by rw [Matrix.det_mul, hU_det, one_mul]
    _ = LinearMap.det (vertexDiffLinearMap p) := LinearMap.det_toMatrix b (vertexDiffLinearMap p)

/-- **Simplex convex-hull volume via the vertex-difference determinant**: for any `(d + 1)`-tuple
of points `p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` (degenerate or non-degenerate),
`volume.real (convexHull ℝ (Set.range p)) = (d!)⁻¹ * |det (vertexDiffLinearMap p)|`. -/
theorem volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    volume.real (convexHull ℝ (Set.range p)) =
      ((d ! : ℝ))⁻¹ * |LinearMap.det (vertexDiffLinearMap p)| := by
  rw [convexHull_range_eq_vadd_image_fullSimplex p, measureReal_def, measure_vadd,
    Measure.addHaar_image_linearMap, det_edgeLinearMap_eq_det_vertexDiffLinearMap p,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def,
    volumeReal_fullSimplex, mul_comm]

/-- **Simplex-product image volume identity**: for any `(d + 1)`-tuple `p` in
`EuclideanSpace ℝ (Fin d)` and any set `S` of finite measure (`volume S ≠ ⊤`), multiplying
`volume.real (convexHull ℝ (Set.range p))` by `volume.real S` equals `(d!)⁻¹` times the volume of
`vertexDiffLinearMap p '' S`. -/
theorem volumeReal_convexHull_mul_eq_image_vertexDiffLinearMap {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : volume S ≠ ⊤) :
    volume.real (convexHull ℝ (Set.range p)) * volume.real S =
      ((d ! : ℝ))⁻¹ * volume.real (vertexDiffLinearMap p '' S) := by
  have himg_ne_top : volume (vertexDiffLinearMap p '' S) ≠ ⊤ := by
    rw [Measure.addHaar_image_linearMap]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
  have h_enn : ENNReal.ofReal (volume.real (vertexDiffLinearMap p '' S)) =
      ENNReal.ofReal (|LinearMap.det (vertexDiffLinearMap p)| * volume.real S) := by
    rw [measureReal_def, ENNReal.ofReal_toReal himg_ne_top, Measure.addHaar_image_linearMap,
      ENNReal.ofReal_mul (abs_nonneg _), measureReal_def, ENNReal.ofReal_toReal hS]
  have himg_eq : volume.real (vertexDiffLinearMap p '' S) =
      |LinearMap.det (vertexDiffLinearMap p)| * volume.real S :=
    (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg
      (mul_nonneg (abs_nonneg _) measureReal_nonneg)).mp h_enn
  rw [volumeReal_convexHull_range_eq_abs_det_vertexDiffLinearMap, himg_eq, mul_assoc]

end SimplexVolumeAndDet

/-! ### 2. Makai volume and `(K - K)°` width geometry -/

section MakaiVolumeDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- The **Makai volume** (or **polar-difference volume product**)
`makaiVolume K = vol(K) · vol((K - K)°)` of a subset `K` of a real inner product space `E`. -/
noncomputable def makaiVolume (K : Set E) : ℝ :=
  volume.real K * volume.real (InnerProductSpace.oneSidedPolar (K - K))

/-- Definitional unfolding of `Convex.makaiVolume`. -/
theorem makaiVolume_def (K : Set E) :
    makaiVolume K = volume.real K * volume.real (InnerProductSpace.oneSidedPolar (K - K)) := rfl

/-- The Makai volume of the empty set is `0`. -/
@[simp, grind =]
theorem makaiVolume_empty : makaiVolume (∅ : Set E) = 0 := by simp [makaiVolume]

end MakaiVolumeDef

section PolarSubSelfGeometry

/-- Width characterization of the polar difference body `(K - K)°`: a vector `t` belongs to
`InnerProductSpace.oneSidedPolar (K - K)` if and only if `⟪x, t⟫_ℝ - ⟪y, t⟫_ℝ ≤ 1` for all
`x, y ∈ K`. -/
theorem mem_oneSidedPolar_sub_self_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {t : E} :
    t ∈ InnerProductSpace.oneSidedPolar (K - K) ↔ ∀ x ∈ K, ∀ y ∈ K, ⟪x, t⟫_ℝ - ⟪y, t⟫_ℝ ≤ 1 := by
  rw [InnerProductSpace.mem_oneSidedPolar]; constructor
  · exact fun ht x hx y hy ↦ by simpa [inner_sub_left] using ht (x - y) (sub_mem_sub hx hy)
  · rintro ht _ ⟨x, hx, y, hy, rfl⟩; rw [inner_sub_left]; exact ht x hx y hy

/-- Whenever `K` has nonempty interior in a topological additive group, `0` lies in the interior
of the difference set `K - K`. -/
theorem zero_mem_interior_sub_self {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {K : Set E} (hK : (interior K).Nonempty) :
    (0 : E) ∈ interior (K - K) := by
  obtain ⟨p, hp⟩ := hK
  refine mem_interior.mpr ⟨(-p) +ᵥ interior K, fun _ ⟨x, hx, h⟩ ↦
    h ▸ ⟨x, interior_subset hx, p, interior_subset hp,
      by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩, ?_, ⟨p, hp, by simp⟩⟩
  rw [← image_vadd]; exact (Homeomorph.addLeft (-p)).isOpenMap _ isOpen_interior

/-- For any full-dimensional convex body `K` in a real inner product space, the polar difference
body `(K - K)°` is again a full-dimensional convex body. -/
theorem IsConvexBody.oneSidedPolar_sub_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsConvexBody K) :
    IsConvexBody (InnerProductSpace.oneSidedPolar (K - K)) := by
  let B : ConvexBody E := hK.differenceBody.toConvexBody
  have h0 : (0 : E) ∈ interior (B : Set E) := by
    rw [IsConvexBody.coe_toConvexBody]; exact zero_mem_interior_sub_self hK.nonempty_interior
  rw [← IsConvexBody.coe_toConvexBody hK.differenceBody, ← ConvexBody.coe_polarBody B h0]
  exact ⟨(B.polarBody h0).convex, (B.polarBody h0).isCompact, ⟨0, B.zero_mem_interior_polarBody h0⟩⟩

/-- If `K` is a convex polytope with nonempty interior in a real inner product space, then
`(K - K)°` is also a convex polytope. -/
theorem IsPolytope.oneSidedPolar_sub_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsPolytope K) (hint : (interior K).Nonempty) :
    IsPolytope (InnerProductSpace.oneSidedPolar (K - K)) := by
  have hDK : IsPolytope (K - K) := by
    rw [show K - K = K + ((-LinearMap.id : E →ₗ[ℝ] E) '' K) by ext z; simp [sub_eq_add_neg]]
    exact hK.add (hK.image_linearMap (-LinearMap.id))
  have h0 : (0 : E) ∈ interior (K - K) := zero_mem_interior_sub_self hint
  let B : ConvexBody E := ⟨K - K, hDK.convex, hDK.isCompact, ⟨0, interior_subset h0⟩⟩
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_zero_mem_interior h0
  exact (isPolytope_oneSidedPolar_of_zero_mem_interior hDK h0).1

/-- Origin-symmetric polar-difference identity: if `K` is convex and `-K = K`, then
`(K - K)° = 2⁻¹ • K°`. -/
theorem oneSidedPolar_sub_self_of_neg_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (hsym : -K = K) :
    InnerProductSpace.oneSidedPolar (K - K) = (2 : ℝ)⁻¹ • InnerProductSpace.oneSidedPolar K := by
  have hadd : K - K = (2 : ℝ) • K := by
    rw [sub_eq_add_neg, hsym]; ext z; simp only [mem_add, mem_smul_set]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
        hK hx hy (by norm_num) (by norm_num) (by norm_num),
        by rw [smul_add, smul_smul, smul_smul]; norm_num; exact h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, x, hx, by rw [← h]; module⟩⟩
  rw [hadd, InnerProductSpace.oneSidedPolar_smul (by norm_num : (0 : ℝ) < 2)]

end PolarSubSelfGeometry

section MakaiVolumeInvariance

private lemma volumeReal_image_linearIsometryEquiv {G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (U : G ≃ₗᵢ[ℝ] H) (S : Set G) :
    volume.real (U '' S) = volume.real S := by
  have hmp : Measure.map U.toMeasurableEquiv volume = volume := U.measurePreserving.map_eq
  have hm : volume (U '' S) = volume S := by
    calc volume (U '' S) = (Measure.map U.toMeasurableEquiv volume) (U.toMeasurableEquiv '' S) := by
          rw [hmp]; rfl
      _ = volume (U.toMeasurableEquiv ⁻¹' (U.toMeasurableEquiv '' S)) :=
          U.toMeasurableEquiv.map_apply _
      _ = volume S := by rw [Set.preimage_image_eq S U.toMeasurableEquiv.injective]
  simp [measureReal_def, hm]

private lemma det_adjoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.adjoint L) = LinearMap.det L := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  rw [← LinearMap.det_toMatrix b, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
  simp [LinearMap.det_toMatrix]

private lemma oneSidedPolar_image_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E ≃ₗ[ℝ] E) (S : Set E) :
    InnerProductSpace.oneSidedPolar ((L : E →ₗ[ℝ] E) '' S) =
      LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) '' InnerProductSpace.oneSidedPolar S := by
  let T : E →ₗ[ℝ] E := LinearMap.adjoint (L.symm : E →ₗ[ℝ] E)
  let T' : E →ₗ[ℝ] E := LinearMap.adjoint (L : E →ₗ[ℝ] E)
  have hTT' : T ∘ₗ T' = LinearMap.id := by
    dsimp [T, T']; rw [← LinearMap.adjoint_comp, L.comp_symm, LinearMap.adjoint_id]
  have hT'T : T' ∘ₗ T = LinearMap.id := by
    dsimp [T, T']; rw [← LinearMap.adjoint_comp, L.symm_comp, LinearMap.adjoint_id]
  ext y; constructor
  · intro hy
    refine ⟨T' y, InnerProductSpace.mem_oneSidedPolar.mpr fun x hx ↦ ?_, LinearMap.congr_fun hTT' y⟩
    dsimp [T']; rw [LinearMap.adjoint_inner_right]
    exact InnerProductSpace.mem_oneSidedPolar.mp hy (L x) ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩; rw [InnerProductSpace.mem_oneSidedPolar]; rintro _ ⟨x, hx, rfl⟩
    rw [← LinearMap.adjoint_inner_right]; change ⟪x, (T' ∘ₗ T) z⟫_ℝ ≤ 1
    rw [hT'T, LinearMap.id_apply]; exact InnerProductSpace.mem_oneSidedPolar.mp hz x hx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every full-dimensional convex body has strictly positive Makai volume. -/
theorem IsConvexBody.makaiVolume_pos {K : Set E} (hK : IsConvexBody K) : 0 < makaiVolume K :=
  mul_pos hK.volumeReal_pos hK.oneSidedPolar_sub_self.volumeReal_pos

private lemma volumeReal_image_linearMap (L : E →ₗ[ℝ] E) (S : Set E) :
    volume.real (L '' S) = |LinearMap.det L| * volume.real S := by
  rw [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]

private lemma makaiVolume_image_affineEquiv_self (e : E ≃ᵃ[ℝ] E) (K : Set E) :
    makaiVolume (e '' K) = makaiVolume K := by
  let L : E ≃ₗ[ℝ] E := e.linear
  have hv (x : E) : e x = e 0 + L x := by
    simpa [L, vadd_eq_add, add_comm] using e.toAffineMap.map_vadd 0 x
  have himg : e '' K = (e 0) +ᵥ ((L : E →ₗ[ℝ] E) '' K) := by
    ext z; simp only [mem_image, mem_vadd_set, vadd_eq_add]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨L x, ⟨x, hx, rfl⟩, (hv x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hv x⟩
  have hdiff : (e '' K) - (e '' K) = (L : E →ₗ[ℝ] E) '' (K - K) := by
    ext z; simp only [mem_sub, mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, e.toAffineMap.linear_apply_vsub x y⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (e.toAffineMap.linear_apply_vsub x y).symm⟩
  have hvolK : volume.real (e '' K) = |LinearMap.det (L : E →ₗ[ℝ] E)| * volume.real K := by
    rw [himg, measureReal_def, measure_vadd, ← measureReal_def, volumeReal_image_linearMap]
  have hvolP : volume.real (InnerProductSpace.oneSidedPolar ((e '' K) - (e '' K))) =
      |LinearMap.det (L : E →ₗ[ℝ] E)|⁻¹ *
        volume.real (InnerProductSpace.oneSidedPolar (K - K)) := by
    rw [hdiff, oneSidedPolar_image_linearEquiv L (K - K), volumeReal_image_linearMap,
      det_adjoint_eq, LinearEquiv.det_coe_symm, abs_inv]
  have habs_ne : |LinearMap.det (L : E →ₗ[ℝ] E)| ≠ 0 := abs_ne_zero.mpr L.isUnit_det'.ne_zero
  rw [makaiVolume_def, makaiVolume_def, hvolK, hvolP]
  calc (|LinearMap.det (L : E →ₗ[ℝ] E)| * volume.real K) *
        (|LinearMap.det (L : E →ₗ[ℝ] E)|⁻¹ *
          volume.real (InnerProductSpace.oneSidedPolar (K - K)))
      = (|LinearMap.det (L : E →ₗ[ℝ] E)| * |LinearMap.det (L : E →ₗ[ℝ] E)|⁻¹) *
          (volume.real K * volume.real (InnerProductSpace.oneSidedPolar (K - K))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ habs_ne, one_mul]

/-- Linear isometric equivalences between finite-dimensional real inner product spaces preserve
Makai volume. -/
@[simp, grind =]
theorem makaiVolume_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (K : Set E) : makaiVolume (e '' K) = makaiVolume K := by
  have hdiff : (e '' K) - (e '' K) = e '' (K - K) := by
    ext z; simp only [mem_sub, mem_image]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub e x y⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (map_sub e x y).symm⟩
  rw [makaiVolume_def, makaiVolume_def, volumeReal_image_linearIsometryEquiv e K, hdiff,
    InnerProductSpace.oneSidedPolar_image_linearIsometryEquiv e (K - K),
    volumeReal_image_linearIsometryEquiv e]

/-- **Affine-equivalence invariance of Makai volume**: for any affine equivalence `e : E ≃ᵃ[ℝ] F`
between finite-dimensional real inner product spaces and any subset `K ⊆ E`,
`makaiVolume (e '' K) = makaiVolume K`. -/
@[simp, grind =]
theorem makaiVolume_image_affineEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵃ[ℝ] F) (K : Set E) : makaiVolume (e '' K) = makaiVolume K := by
  let U : E ≃ₗᵢ[ℝ] F :=
    (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr e.linear.finrank_eq)
  let e₀ : E ≃ᵃ[ℝ] E := e.trans U.symm.toAffineEquiv
  have himg : e '' K = U '' (e₀ '' K) := by
    ext y; simp only [mem_image, e₀, AffineEquiv.trans_apply]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨U.symm (e x), ⟨x, hx, rfl⟩, U.apply_symm_apply (e x)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (U.apply_symm_apply (e x)).symm⟩
  rw [himg, makaiVolume_image_linearIsometryEquiv U, makaiVolume_image_affineEquiv_self e₀]

/-- Translation invariance of Makai volume: `makaiVolume (x +ᵥ K) = makaiVolume K`. -/
@[simp, grind =]
theorem makaiVolume_vadd (x : E) (K : Set E) : makaiVolume (x +ᵥ K) = makaiVolume K := by
  have himg : (AffineEquiv.vaddConst ℝ x : E → E) '' K = x +ᵥ K := by
    ext y; simp only [mem_image, AffineEquiv.vaddConst_apply, vadd_eq_add, mem_vadd_set]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, (add_comm x z).trans h⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨z, hz, (add_comm z x).trans h⟩⟩
  rw [← himg, makaiVolume_image_affineEquiv]

/-- Reflection invariance of Makai volume: `makaiVolume (-K) = makaiVolume K`. -/
@[simp, grind =]
theorem makaiVolume_neg (K : Set E) : makaiVolume (-K) = makaiVolume K := by
  rw [← show ((LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv : E → E) '' K = -K by ext y; simp,
    makaiVolume_image_affineEquiv]

/-- Nonzero dilation invariance of Makai volume: `makaiVolume (r • K) = makaiVolume K` (`r ≠ 0`). -/
theorem makaiVolume_smul {r : ℝ} (hr : r ≠ 0) (K : Set E) :
    makaiVolume (r • K) = makaiVolume K := by
  let L : E ≃ₗ[ℝ] E :=
    { toFun := (r • ·)
      map_add' := smul_add r
      map_smul' := fun c x ↦ smul_comm r c x
      invFun := (r⁻¹ • ·)
      left_inv := inv_smul_smul₀ hr
      right_inv := smul_inv_smul₀ hr }
  rw [← show (L.toAffineEquiv : E → E) '' K = r • K by ext y; simp [L, mem_smul_set],
    makaiVolume_image_affineEquiv]

/-- For an origin-symmetric convex set `K` (`-K = K`), the volume of `(K - K)°` equals
`2 ^ (-finrank ℝ E) * vol(K°)`. -/
theorem volumeReal_oneSidedPolar_sub_self_of_neg_eq {K : Set E}
    (hK : Convex ℝ K) (hsym : -K = K) :
    volume.real (InnerProductSpace.oneSidedPolar (K - K)) =
      ((2 : ℝ) ^ Module.finrank ℝ E)⁻¹ * volume.real (InnerProductSpace.oneSidedPolar K) := by
  rw [oneSidedPolar_sub_self_of_neg_eq hK hsym,
    volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), inv_pow]

/-- **Origin-symmetric Mahler–Makai bridge**: for any origin-symmetric convex set `K` (`-K = K`),
the polar volume product `vol(K) · vol(K°)` equals `2 ^ finrank ℝ E * makaiVolume K`. -/
theorem volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume {K : Set E}
    (hK : Convex ℝ K) (hsym : -K = K) :
    volume.real K * volume.real (InnerProductSpace.oneSidedPolar K) =
      (2 : ℝ) ^ Module.finrank ℝ E * makaiVolume K := by
  rw [makaiVolume_def, volumeReal_oneSidedPolar_sub_self_of_neg_eq hK hsym]
  have h2ne : (2 : ℝ) ^ Module.finrank ℝ E ≠ 0 := by positivity
  calc volume.real K * volume.real (InnerProductSpace.oneSidedPolar K)
      = ((2 : ℝ) ^ Module.finrank ℝ E * ((2 : ℝ) ^ Module.finrank ℝ E)⁻¹) *
          (volume.real K * volume.real (InnerProductSpace.oneSidedPolar K)) := by
            rw [mul_inv_cancel₀ h2ne, one_mul]
    _ = _ := by ring

/-- Bridge between bundled `ConvexBody.mahlerVolume` and `Convex.makaiVolume` for origin-symmetric
convex bodies containing `0` in their interior. -/
theorem mahlerVolume_eq_two_pow_mul_makaiVolume (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (hsym : -(K : Set E) = (K : Set E)) :
    K.mahlerVolume h0 = (2 : ℝ) ^ Module.finrank ℝ E * makaiVolume (K : Set E) := by
  rw [ConvexBody.mahlerVolume_def, ConvexBody.coe_polarBody,
    volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume K.convex hsym]

end MakaiVolumeInvariance

/-! ### 3. Benchmark evaluations on symmetric unit cubes and standard simplices -/

section Benchmarks

/-- The polar body of the symmetric unit cube `symmUnitCube d = [-1, 1]^d` is the `ℓ¹`
cross-polytope of real Lebesgue volume `2^d / d!`. -/
theorem volumeReal_oneSidedPolar_symmUnitCube (d : ℕ) :
    volume.real (InnerProductSpace.oneSidedPolar (symmUnitCube d)) =
      (2 : ℝ) ^ d / (d ! : ℝ) := by
  rw [symmUnitCube_def, ← ConvexBody.coe_euclideanUnitCube,
    ← ConvexBody.coe_polarBody _ (ConvexBody.zero_mem_interior_euclideanUnitCube d),
    ConvexBody.polarBody_euclideanUnitCube, ConvexBody.volume_real_euclideanUnitCrosspolytope]

/-- Exact Makai volume of the symmetric unit cube `[-1, 1]^d`:
`makaiVolume ([-1, 1]^d) = 2^d / d!`. -/
theorem makaiVolume_symmUnitCube (d : ℕ) :
    makaiVolume (symmUnitCube d) = (2 : ℝ) ^ d / (d ! : ℝ) := by
  have hbridge := volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume
    (isConvexBody_symmUnitCube d).convex (neg_symmUnitCube d)
  rw [finrank_euclideanSpace_fin, volumeReal_symmUnitCube,
    volumeReal_oneSidedPolar_symmUnitCube] at hbridge
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ d ≠ 0) hbridge.symm

private lemma mem_oneSidedPolar_sub_self_fullSimplex_iff {d : ℕ}
    {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ InnerProductSpace.oneSidedPolar (TauCeti.fullSimplex d - TauCeti.fullSimplex d) ↔
      ∀ a b : Fin (d + 1),
        Fin.cons (α := fun _ ↦ ℝ) 0 t.ofLp a - Fin.cons (α := fun _ ↦ ℝ) 0 t.ofLp b ≤ 1 := by
  rw [mem_oneSidedPolar_sub_self_iff]
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases 0 fun i ↦ EuclideanSpace.single i 1
  have hv_mem (a : Fin (d + 1)) : v a ∈ TauCeti.fullSimplex d :=
    Fin.cases (TauCeti.zero_mem_fullSimplex d) (fun i ↦ TauCeti.mem_fullSimplex_iff.mpr
      ⟨fun j ↦ by simp [v, PiLp.single_apply]; split_ifs <;> norm_num,
       by simp [v, PiLp.single_apply]⟩) a
  have hv_inner (a : Fin (d + 1)) : ⟪v a, t⟫_ℝ = Fin.cons (α := fun _ ↦ ℝ) 0 t.ofLp a :=
    Fin.cases (by simp [v])
      (fun i ↦ by simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]) a
  refine ⟨fun ht a b ↦ by rw [← hv_inner a, ← hv_inner b]; exact ht _ (hv_mem a) _ (hv_mem b),
    fun h x hx y hy ↦ ?_⟩
  rw [TauCeti.mem_fullSimplex_iff] at hx hy
  let wx : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i : Fin d, x i) x.ofLp
  let wy : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i : Fin d, y i) y.ofLp
  let extT : Fin (d + 1) → ℝ := Fin.cons 0 t.ofLp
  have hwx0 (a : Fin (d + 1)) : 0 ≤ wx a := Fin.cases (sub_nonneg.mpr hx.2) hx.1 a
  have hwy0 (b : Fin (d + 1)) : 0 ≤ wy b := Fin.cases (sub_nonneg.mpr hy.2) hy.1 b
  have hwx1 : ∑ a : Fin (d + 1), wx a = 1 := by simp [wx, Fin.sum_univ_succ]
  have hwy1 : ∑ b : Fin (d + 1), wy b = 1 := by simp [wy, Fin.sum_univ_succ]
  have hxt : ⟪x, t⟫_ℝ = ∑ a : Fin (d + 1), wx a * extT a := by
    rw [Fin.sum_univ_succ, EuclideanSpace.inner_eq_star_dotProduct]
    simp [wx, extT, dotProduct, mul_comm]
  have hyt : ⟪y, t⟫_ℝ = ∑ b : Fin (d + 1), wy b * extT b := by
    rw [Fin.sum_univ_succ, EuclideanSpace.inner_eq_star_dotProduct]
    simp [wy, extT, dotProduct, mul_comm]
  have h1 : ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), wx a * wy b * extT a = ⟪x, t⟫_ℝ := by
    rw [hxt, ← mul_one (∑ a, wx a * extT a), ← hwy1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), wx a * wy b * extT b = ⟪y, t⟫_ℝ := by
    rw [hyt, ← one_mul (∑ b, wy b * extT b), ← hwx1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  calc ⟪x, t⟫_ℝ - ⟪y, t⟫_ℝ
      = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), wx a * wy b * (extT a - extT b) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
    _ ≤ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), wx a * wy b * 1 :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (hwx0 a) (hwy0 b))
    _ = 1 := by simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hwx1, hwy1, mul_one]

private def extZeroLinearMap (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun t := Fin.cons 0 t
  map_add' x y := by ext a; cases a using Fin.cases <;> simp
  map_smul' r x := by ext a; cases a using Fin.cases <;> simp

private def chamberDiffLinearMap {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun k : Fin d ↦
    ((LinearMap.proj (σ k.succ)).comp (extZeroLinearMap d)) -
      ((LinearMap.proj (σ k.castSucc)).comp (extZeroLinearMap d))

private lemma chamberDiffLinearMap_apply {d : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (t : Fin d → ℝ) (k : Fin d) :
    chamberDiffLinearMap σ t k =
      Fin.cons (α := fun _ ↦ ℝ) 0 t (σ k.succ) - Fin.cons (α := fun _ ↦ ℝ) 0 t (σ k.castSucc) := rfl

private lemma sum_succ_sub_castSucc {d : ℕ} (f : Fin (d + 1) → ℝ) :
    ∑ k : Fin d, (f k.succ - f k.castSucc) = f (Fin.last d) - f 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ f i.castSucc)]; simp [Fin.succ_last]

private lemma prefix_sum_succ_sub_castSucc {d : ℕ} (w : Fin (d + 1) → ℝ) (i₀ : Fin (d + 1)) :
    w i₀ - ∑ k : Fin d, (if k.succ ≤ i₀ then (1 : ℝ) else 0) * (w k.succ - w k.castSucc) = w 0 := by
  induction d with
  | zero => rw [Fin.eq_zero i₀]; simp
  | succ d ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i₀
    · simp only [show ∀ k : Fin (d + 1), k.succ ≤ Fin.last (d + 1) from fun _ ↦ Fin.le_last _,
        ↓reduceIte, one_mul, sum_succ_sub_castSucc]; ring
    · rw [Fin.sum_univ_castSucc]
      have hnot : ¬ (Fin.last d).succ ≤ j.castSucc :=
        Fin.succ_last d ▸ not_le.mpr (Fin.castSucc_lt_last j)
      simp only [hnot, ↓reduceIte, zero_mul, add_zero]
      have hcongr : ∑ k : Fin d, (if k.castSucc.succ ≤ j.castSucc then (1 : ℝ) else 0) *
            (w k.castSucc.succ - w k.castSucc.castSucc) =
          ∑ k : Fin d, (if k.succ ≤ j then (1 : ℝ) else 0) *
            (w k.succ.castSucc - w k.castSucc.castSucc) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [Fin.succ_castSucc, Fin.castSucc_le_castSucc_iff]
      rw [hcongr]; exact ih (fun i ↦ w i.castSucc) j

private lemma abs_det_chamberDiffLinearMap {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    |LinearMap.det (chamberDiffLinearMap σ)| = 1 := by
  let pr (a : Fin (d + 1)) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj a
  let F : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    LinearMap.pi fun a ↦ Fin.cases (motive := fun _ ↦ (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
      (pr 0) (fun k : Fin d ↦ pr (σ k.succ) - pr (σ k.castSucc)) a
  let i₀ : Fin (d + 1) := σ.symm 0
  let G : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    LinearMap.pi fun a ↦ Fin.cases (motive := fun _ ↦ (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
      (pr i₀) (fun k : Fin d ↦ pr k.succ - pr k.castSucc) a
  let G₀ : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    LinearMap.pi fun a ↦ Fin.cases (motive := fun _ ↦ (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ)
      (pr 0) (fun k : Fin d ↦ pr k.succ - pr k.castSucc) a
  let MF := LinearMap.toMatrix' F
  let MD := LinearMap.toMatrix' (chamberDiffLinearMap σ)
  let MG := LinearMap.toMatrix' G
  let MG₀ := LinearMap.toMatrix' G₀
  have hMF_row0 (j : Fin (d + 1)) : MF 0 j = if j = 0 then 1 else 0 := by
    change F (Pi.single j 1) 0 = _; simp [F, pr, Pi.single_apply, eq_comm]
  have hMF_sub : MF.submatrix Fin.succ Fin.succ = MD := Matrix.ext fun k j ↦ by
    change F (Pi.single j.succ 1) k.succ = chamberDiffLinearMap σ (Pi.single j 1) k
    have hcons : Fin.cons (α := fun _ ↦ ℝ) 0 (Pi.single j 1) = Pi.single j.succ (1 : ℝ) := by
      ext a; cases a using Fin.cases <;> simp [Pi.single_apply]
    simp [F, pr, chamberDiffLinearMap_apply, hcons]
  have hdet_F_eq_D : MF.det = MD.det := by
    rw [Matrix.det_succ_row_zero MF, Fin.sum_univ_succ]
    have h0 (j : Fin d) : MF 0 j.succ = 0 := by simp [hMF_row0 j.succ]
    have h00 : MF 0 0 = 1 := by simp [hMF_row0 0]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [h0 j]; ring, add_zero, h00]
    simp [Fin.succAbove_zero, hMF_sub]
  have hMF_perm : MF = MG.submatrix id σ.symm := Matrix.ext fun a b ↦ by
    change F (Pi.single b 1) a = G (Pi.single (σ.symm b) 1) a
    cases a using Fin.cases with
    | zero => simp [F, G, pr, i₀, Pi.single_apply, σ.symm.injective.eq_iff]
    | succ k => simp [F, G, pr, Pi.single_apply, σ.eq_symm_apply]
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of <| Fin.cases (Fin.cases 1 fun k : Fin d ↦ if k.succ ≤ i₀ then (-1 : ℝ) else 0)
      (fun m : Fin d ↦ Pi.single m.succ 1)
  have hL_tri : L.IsUpperTriangular := fun a b (hab : b < a) ↦ by
    cases a using Fin.cases with
    | zero => exact (Fin.not_lt_zero b hab).elim
    | succ m => simp [L, ne_of_lt hab]
  have hL_det : L.det = 1 := (Matrix.det_of_isUpperTriangular hL_tri).trans
    (Finset.prod_eq_one fun a _ ↦ by cases a using Fin.cases <;> simp [L])
  have hMG₀_tri : MG₀.IsLowerTriangular := fun a b (hab : a < b) ↦ by
    change G₀ (Pi.single b 1) a = 0
    cases a using Fin.cases with
    | zero => simp [G₀, pr, (ne_of_lt hab).symm]
    | succ k => simp [G₀, pr, ne_of_lt hab, ne_of_lt ((Fin.castSucc_lt_succ (i := k)).trans hab)]
  have hMG₀_det : MG₀.det = 1 := (Matrix.det_of_isLowerTriangular MG₀ hMG₀_tri).trans <|
    Finset.prod_eq_one fun a _ ↦ by
      change G₀ (Pi.single a 1) a = 1
      exact Fin.cases (by simp [G₀, pr])
        (fun k ↦ by simp [G₀, pr, (Fin.castSucc_lt_succ (i := k)).ne]) a
  have hL_mul_MG : L * MG = MG₀ := Matrix.ext fun a b ↦ by
    let sb : Fin (d + 1) → ℝ := Pi.single b 1
    cases a using Fin.cases with
    | zero =>
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      change 1 * G sb 0 + ∑ k : Fin d, (if k.succ ≤ i₀ then (-1 : ℝ) else 0) * G sb k.succ = G₀ sb 0
      simp only [G, G₀, pr, LinearMap.pi_apply, Fin.cases_zero, Fin.cases_succ, LinearMap.sub_apply,
        LinearMap.proj_apply, one_mul]
      have h := prefix_sum_succ_sub_castSucc sb i₀
      have hneg : (∑ k : Fin d,
            (if k.succ ≤ i₀ then (-1 : ℝ) else 0) * (sb k.succ - sb k.castSucc)) =
          -(∑ k : Fin d, (if k.succ ≤ i₀ then (1 : ℝ) else 0) * (sb k.succ - sb k.castSucc)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hneg]; linarith
    | succ m => rw [Matrix.mul_apply]; simp [L, MG, MG₀, G, G₀, pr, Pi.single_apply]
  have hMG_det : MG.det = 1 := by
    have h := congrArg Matrix.det hL_mul_MG; rwa [Matrix.det_mul, hL_det, one_mul, hMG₀_det] at h
  rw [← LinearMap.det_toMatrix', ← hdet_F_eq_D, hMF_perm, Matrix.det_permute', hMG_det, mul_one,
    abs_unit_intCast]

/-- **Exact polar-difference volume of the standard simplex**:
`volume.real ((TauCeti.fullSimplex d - TauCeti.fullSimplex d)°) = d + 1`. -/
theorem volumeReal_oneSidedPolar_sub_self_fullSimplex (d : ℕ) :
    volume.real
      (InnerProductSpace.oneSidedPolar (TauCeti.fullSimplex d - TauCeti.fullSimplex d)) =
      (d + 1 : ℝ) := by
  let W : Set (Fin d → ℝ) :=
    {t : Fin d → ℝ | ∀ a b : Fin (d + 1),
      Fin.cons (α := fun _ ↦ ℝ) 0 t a - Fin.cons (α := fun _ ↦ ℝ) 0 t b ≤ 1}
  have hW_closed : IsClosed W := by
    rw [show W = ⋂ a : Fin (d + 1), ⋂ b : Fin (d + 1),
        {t : Fin d → ℝ |
          Fin.cons (α := fun _ ↦ ℝ) 0 t a - Fin.cons (α := fun _ ↦ ℝ) 0 t b ≤ 1} by ext t; simp [W]]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
    have hcont (c : Fin (d + 1)) : Continuous (fun t : Fin d → ℝ ↦
        Fin.cons (α := fun _ ↦ ℝ) 0 t c) := Fin.cases continuous_const continuous_apply c
    exact isClosed_le ((hcont a).sub (hcont b)) continuous_const
  have hpre : ofLp ⁻¹' W =
      InnerProductSpace.oneSidedPolar (TauCeti.fullSimplex d - TauCeti.fullSimplex d) :=
    Set.ext fun _ ↦ mem_oneSidedPolar_sub_self_fullSimplex_iff.symm
  let C (σ : Equiv.Perm (Fin (d + 1))) : Set (Fin d → ℝ) :=
    chamberDiffLinearMap σ ⁻¹' TauCeti.coordinateSimplex (Fin d)
  have hC_meas (σ : Equiv.Perm (Fin (d + 1))) : MeasurableSet (C σ) :=
    (TauCeti.isClosed_coordinateSimplex (Fin d)).measurableSet.preimage
      (LinearMap.continuous_on_pi (chamberDiffLinearMap σ)).measurable
  have hC_eq (σ : Equiv.Perm (Fin (d + 1))) :
      C σ = {t : Fin d → ℝ | t ∈ W ∧ Monotone (Fin.cons (α := fun _ ↦ ℝ) 0 t ∘ σ)} := by
    ext t
    simp only [C, mem_preimage, TauCeti.mem_coordinateSimplex, chamberDiffLinearMap_apply,
      mem_ofPred_eq, W]
    refine ⟨fun ⟨h0, hsum⟩ ↦ ?_, fun ⟨hW, hmono⟩ ↦ ?_⟩
    · have hmono : Monotone (Fin.cons (α := fun _ ↦ ℝ) 0 t ∘ σ) :=
        Fin.monotone_iff_le_succ.mpr fun k ↦ sub_nonneg.mp (h0 k)
      refine ⟨fun a b ↦ ?_, hmono⟩
      have ha : Fin.cons (α := fun _ ↦ ℝ) 0 t a ≤
          Fin.cons (α := fun _ ↦ ℝ) 0 t (σ (Fin.last d)) := by
        simpa using hmono (Fin.le_last (σ.symm a))
      have hb : Fin.cons (α := fun _ ↦ ℝ) 0 t (σ 0) ≤ Fin.cons (α := fun _ ↦ ℝ) 0 t b := by
        simpa using hmono (Fin.zero_le (σ.symm b))
      linarith [sum_succ_sub_castSucc (fun m ↦ Fin.cons (α := fun _ ↦ ℝ) 0 t (σ m))]
    · exact ⟨fun k ↦ sub_nonneg.mpr (hmono (Fin.castSucc_le_succ k)),
        (sum_succ_sub_castSucc (fun m ↦ Fin.cons (α := fun _ ↦ ℝ) 0 t (σ m))).trans_le
          (hW (σ (Fin.last d)) (σ 0))⟩
  have hW_union : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (d + 1)))), C σ) = W := by
    ext t; simp only [mem_iUnion, Finset.mem_univ, hC_eq, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, htW, _⟩ ↦ htW,
      fun htW ↦ ⟨Tuple.sort (Fin.cons 0 t), trivial, htW, Tuple.monotone_sort _⟩⟩
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Equiv.Perm (Fin (d + 1)))))
      (AEDisjoint volume on C) := fun σ _ τ _ hne ↦ by
    change volume (C σ ∩ C τ) = 0
    let H (p : Fin (d + 1) × Fin (d + 1)) : Set (Fin d → ℝ) :=
      if p.1 = p.2 then ∅ else LinearMap.ker
        (((LinearMap.proj p.1).comp (extZeroLinearMap d)) -
          ((LinearMap.proj p.2).comp (extZeroLinearMap d)))
    have hsub : C σ ∩ C τ ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))), H p := by
      rintro t ⟨htσ, htτ⟩; rw [hC_eq] at htσ htτ; by_contra hnot
      simp only [mem_iUnion, Finset.mem_univ, not_exists] at hnot
      have hinj : Function.Injective (Fin.cons (α := fun _ ↦ ℝ) 0 t) := fun a b hab ↦ by
        by_contra hab_ne
        exact hnot (a, b) trivial (by simp [H, hab_ne, extZeroLinearMap, sub_eq_zero.mpr hab])
      exact hne (Equiv.ext fun m ↦ hinj (congrFun (Tuple.unique_monotone htσ.2 htτ.2) m))
    have hH_null (p : Fin (d + 1) × Fin (d + 1)) : volume (H p) = 0 := by
      dsimp only [H]; split_ifs with hp
      · simp
      · refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
        have hker (t : Fin d → ℝ) :
            Fin.cons (α := fun _ ↦ ℝ) 0 t p.1 - Fin.cons (α := fun _ ↦ ℝ) 0 t p.2 = 0 := by
          have ht : t ∈ (⊤ : Submodule ℝ (Fin d → ℝ)) := trivial
          rw [← htop] at ht; simpa [extZeroLinearMap] using ht
        rcases p with ⟨a, b⟩; dsimp only at hp hker
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact hp rfl
          | succ j => simpa using hker (Pi.single j 1)
        | succ i =>
          have h1 := hker (Pi.single i 1)
          cases b using Fin.cases with
          | zero => simp at h1
          | succ j => simp [show j ≠ i from fun h ↦ hp (congrArg Fin.succ h.symm)] at h1
    exact measure_mono_null hsub
      ((measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr fun p _ ↦ hH_null p)
  have hvol_coord :
      volume (TauCeti.coordinateSimplex (Fin d)) = ENNReal.ofReal (((d ! : ℝ))⁻¹) := by
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (TauCeti.isClosed_coordinateSimplex (Fin d)).measurableSet.nullMeasurableSet,
      show ofLp ⁻¹' TauCeti.coordinateSimplex (Fin d) = TauCeti.fullSimplex d by ext x; simp,
      volume_fullSimplex]
  have hvol_C (σ : Equiv.Perm (Fin (d + 1))) : volume (C σ) = ENNReal.ofReal (((d ! : ℝ))⁻¹) := by
    have hdet_abs := abs_det_chamberDiffLinearMap σ
    have hdet_ne : LinearMap.det (chamberDiffLinearMap σ) ≠ 0 := fun h0 ↦ by simp [h0] at hdet_abs
    rw [Measure.addHaar_preimage_linearMap volume hdet_ne, abs_inv, hdet_abs, inv_one,
      ENNReal.ofReal_one, one_mul, hvol_coord]
  have hvol_W : volume W = ENNReal.ofReal (d + 1 : ℝ) := by
    rw [← hW_union, measure_biUnion_finset₀ hdisj (fun σ _ ↦ (hC_meas σ).nullMeasurableSet)]
    simp only [hvol_C, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.factorial_succ]
    congr 1; push_cast
    exact mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) (d + 1 : ℝ)
  rw [← hpre, measureReal_def,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      hW_closed.measurableSet.nullMeasurableSet,
    hvol_W, ENNReal.toReal_ofReal (by positivity)]

/-- **Exact Makai volume of the standard simplex**:
`makaiVolume (TauCeti.fullSimplex d) = (d + 1) / d!`. -/
theorem makaiVolume_fullSimplex (d : ℕ) :
    makaiVolume (TauCeti.fullSimplex d) = (d + 1 : ℝ) / (d ! : ℝ) := by
  rw [makaiVolume_def, volumeReal_fullSimplex, volumeReal_oneSidedPolar_sub_self_fullSimplex,
    inv_mul_eq_div]

end Benchmarks

/-! ### 4. Canonical open conjectures (Mahler 1939 and Makai 1978) -/

section OpenConjectures

/-- **Symmetric Mahler Conjecture** (Mahler 1939, *Ein Übertragungsprinzip für konvexe Körper*,
Časopis Pěst. Mat. Fys. **68**, 93–102): for every origin-symmetric full-dimensional convex body
`K ⊆ ℝ^d`, `4^d / d! ≤ vol(K) · vol(K°)` (attained by symmetric cubes and cross-polytopes). -/
def SymmetricMahlerConjecture (d : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K → -K = K →
    (4 : ℝ) ^ d / (d ! : ℝ) ≤ volume.real K * volume.real (InnerProductSpace.oneSidedPolar K)

/-- Definitional unfolding of `Convex.SymmetricMahlerConjecture`. -/
theorem symmetricMahlerConjecture_def (d : ℕ) :
    SymmetricMahlerConjecture d = (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K → -K = K →
      (4 : ℝ) ^ d / (d ! : ℝ) ≤ volume.real K * volume.real (InnerProductSpace.oneSidedPolar K)) :=
  rfl

/-- Characterization of `Convex.SymmetricMahlerConjecture`. -/
@[simp, grind =]
theorem symmetricMahlerConjecture_iff {d : ℕ} :
    SymmetricMahlerConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K → -K = K →
      (4 : ℝ) ^ d / (d ! : ℝ) ≤ volume.real K * volume.real (InnerProductSpace.oneSidedPolar K) :=
  Iff.rfl

/-- Reformulation of `SymmetricMahlerConjecture d` via `makaiVolume`: on origin-symmetric convex
bodies, `4^d / d! ≤ vol(K) · vol(K°)` is equivalent to `2^d / d! ≤ makaiVolume K`. -/
theorem symmetricMahlerConjecture_iff_makaiVolume {d : ℕ} :
    SymmetricMahlerConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K → -K = K →
      (2 : ℝ) ^ d / (d ! : ℝ) ≤ makaiVolume K := by
  rw [symmetricMahlerConjecture_iff]
  refine forall_congr' fun K ↦ imp_congr_right fun hK ↦ imp_congr_right fun hsym ↦ ?_
  rw [volumeReal_mul_oneSidedPolar_eq_two_pow_mul_makaiVolume hK.convex hsym,
    finrank_euclideanSpace_fin,
    show (4 : ℝ) ^ d / (d ! : ℝ) = (2 : ℝ) ^ d * ((2 : ℝ) ^ d / (d ! : ℝ)) by
      rw [← mul_div_assoc, ← mul_pow]; norm_num]
  exact mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)

/-- **Makai Conjecture** (E. Makai Jr. 1978, *On the thinnest non-separable lattice of convex
bodies*, Studia Sci. Math. Hungar. **13**, 19–23): for every full-dimensional convex body `K ⊆ ℝ^d`,
`(d + 1) / d! ≤ makaiVolume K` (attained by `d`-simplices). -/
def MakaiConjecture (d : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K → (d + 1 : ℝ) / (d ! : ℝ) ≤ makaiVolume K

/-- Definitional unfolding of `Convex.MakaiConjecture`. -/
theorem makaiConjecture_def (d : ℕ) :
    MakaiConjecture d = (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      (d + 1 : ℝ) / (d ! : ℝ) ≤ makaiVolume K) := rfl

/-- Characterization of `Convex.MakaiConjecture`. -/
@[simp, grind =]
theorem makaiConjecture_iff {d : ℕ} :
    MakaiConjecture d ↔ ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsConvexBody K →
      (d + 1 : ℝ) / (d ! : ℝ) ≤ makaiVolume K := Iff.rfl

private lemma volumeReal_univ_euclideanSpace_zero :
    volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  simpa [show TauCeti.fullSimplex 0 = Set.univ by ext x; simp] using volumeReal_fullSimplex 0

/-- Unconditional proof of `MakaiConjecture 0` in dimension `d = 0`. -/
theorem makaiConjecture_zero : MakaiConjecture 0 := fun K hK ↦ by
  rw [makaiVolume_def, Subsingleton.eq_univ_of_nonempty hK.nonempty,
    Subsingleton.eq_univ_of_nonempty ⟨0, InnerProductSpace.zero_mem_oneSidedPolar _⟩,
    volumeReal_univ_euclideanSpace_zero]; norm_num

/-- Unconditional proof of `SymmetricMahlerConjecture 0` in dimension `d = 0`. -/
theorem symmetricMahlerConjecture_zero : SymmetricMahlerConjecture 0 := by
  rw [symmetricMahlerConjecture_iff_makaiVolume]
  exact fun K hK _ ↦ by simpa using makaiConjecture_zero K hK

private lemma makaiVolume_eq_two_of_isConvexBody_one {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hK : IsConvexBody K) : makaiVolume K = 2 := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let S : Set ℝ := p0 '' K
  have hS_comp : IsCompact S := hK.isCompact.image p0.continuous
  have hS_ne : S.Nonempty := hK.nonempty.image p0
  have hS_conv : Convex ℝ S := hK.convex.linear_image p0.toLinearMap
  let a : ℝ := sInf S; let b : ℝ := sSup S
  have ha_mem : a ∈ S := hS_comp.sInf_mem hS_ne
  have hb_mem : b ∈ S := hS_comp.sSup_mem hS_ne
  have hS_eq : S = Set.Icc a b :=
    Subset.antisymm (fun t ht ↦ ⟨csInf_le hS_comp.bddBelow ht, le_csSup hS_comp.bddAbove ht⟩)
      fun t ht ↦ hS_conv.segment_subset ha_mem hb_mem
        ((segment_eq_Icc (csInf_le hS_comp.bddBelow hb_mem)).symm ▸ ht)
  have hab : a < b := lt_of_le_of_ne (csInf_le hS_comp.bddBelow hb_mem) fun heq ↦ by
    have hK_sing : K = {toLp 2 (fun _ : Fin 1 ↦ a)} := Subset.antisymm
      (fun x hx ↦ by
        have hxS : x 0 ∈ S := ⟨x, hx, rfl⟩
        rw [hS_eq, ← heq, Set.Icc_self, mem_singleton_iff] at hxS
        ext i; rw [Fin.eq_zero i]; exact hxS)
      (by
        obtain ⟨x₀, hx₀, hx₀a⟩ := ha_mem; rw [singleton_subset_iff]
        convert hx₀ using 1; ext i; rw [Fin.eq_zero i]; exact hx₀a.symm)
    exact not_isConvexBody_singleton (toLp 2 (fun _ : Fin 1 ↦ a)) (hK_sing ▸ hK)
  let r : ℝ := (b - a) / 2; let m : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (a + b) / 2)
  have hr : 0 < r := by dsimp [r]; linarith
  have hK_eq : K = m +ᵥ (r • symmUnitCube 1) := Set.ext fun x ↦ ⟨fun hx ↦ by
      have hxS : x 0 ∈ Set.Icc a b := hS_eq ▸ ⟨x, hx, rfl⟩
      refine ⟨x - m, ⟨r⁻¹ • (x - m), mem_symmUnitCube_iff.mpr fun i ↦ ?_,
        smul_inv_smul₀ hr.ne' (x - m)⟩, add_sub_cancel m x⟩
      rw [Fin.eq_zero i]; change |r⁻¹ * (x 0 - (a + b) / 2)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one, abs_le]
      dsimp [r]; exact ⟨by linarith [hxS.1], by linarith [hxS.2]⟩,
    by
      rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu0 := abs_le.mp ((mem_symmUnitCube_iff.mp hu) 0)
      have hmemIcc : (m + r • u) 0 ∈ S := hS_eq.symm ▸
        (show (a + b) / 2 + r * u 0 ∈ Set.Icc a b from ⟨by dsimp [r]; nlinarith,
          by dsimp [r]; nlinarith⟩)
      obtain ⟨y, hy, hy0⟩ := hmemIcc
      convert hy using 1; ext i; rw [Fin.eq_zero i]; exact hy0.symm⟩
  rw [hK_eq, makaiVolume_vadd, makaiVolume_smul hr.ne', makaiVolume_symmUnitCube]; norm_num

/-- Unconditional proof of `MakaiConjecture 1`: every `1`-dimensional convex body has Makai volume
equal to `2 = (1 + 1) / 1!`. -/
theorem makaiConjecture_one : MakaiConjecture 1 := fun K hK ↦ by
  rw [makaiVolume_eq_two_of_isConvexBody_one hK]; norm_num

/-- Unconditional proof of `SymmetricMahlerConjecture 1`: every origin-symmetric `1`-dimensional
convex body has Mahler polar volume product `4 = 4^1 / 1!`. -/
theorem symmetricMahlerConjecture_one : SymmetricMahlerConjecture 1 := by
  rw [symmetricMahlerConjecture_iff_makaiVolume]
  intro K hK _; rw [makaiVolume_eq_two_of_isConvexBody_one hK]; norm_num

end OpenConjectures
end Convex
