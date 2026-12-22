module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Convex.FullSimplex

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import PaperLib.Geometry.Convex.TsintsifasAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tsintsifas's Sector Ratio Inequality

For a compact convex planar body `A` with an interior point `o ∈ interior A` and three
concurrent lines through `o` dividing `A` into six alternating open sectors of areas
`σ₀, τ₂, σ₁, τ₀, σ₂, τ₁`, Tsintsifas's theorem (1985, Theorem 1; resolving the
Gardner–Kwapień–Laurie 1982 conjecture) asserts that `∑ j, τ j / σ j ≥ 3 / 2`.

We state and prove the inequality for arbitrary two-dimensional real inner product spaces `E`,
together with the opposite-orientation symmetric form, an arbitrary three-line formulation, a
`ConvexBody` projection lemma, and explicit concrete witnesses.

## Main declarations

- `Convex.singleSector`, `Convex.doubleSector`: the six alternating open sectors determined by
  three vectors `v : Fin 3 → E` at basepoint `o : E`, with `_def`, `mem_*_iff`, and negation API.
- `Convex.tsintsifas_sector_ratio_sum`, `ConvexBody.tsintsifas_sector_ratio_sum`: Tsintsifas's
  inequality `3 / 2 ≤ ∑ j : Fin 3, volume.real (A ∩ doubleSector o v j) / volume.real
  (A ∩ singleSector o v j)`.
- `Convex.tsintsifas_sector_ratio_sum_symm`, `Convex.tsintsifas_threeLines_ratio_sum`: symmetric
  ratio bound and arbitrary pairwise linearly independent normal-triple corollary.
- `Convex.tsintsifas_witness_triangle_eq`, `Convex.tsintsifas_witness_unitBall`: concrete
  witnesses on `TauCeti.fullSimplex 2` (equality `= 3 / 2`) and `closedBall 0 1`.

## References

* Hongyu Cheng, Amitabh Basu, *A centerpoint theorem for three planar convex bodies*,
  arXiv:2609.32953 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Alternating Open Sectors -/

section Sectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `j`-th single-positive open sector based at `o` for normal triple `v : Fin 3 → E`, where
`0 < ⟪v j, x - o⟫` and `⟪v (j + 1), x - o⟫, ⟪v (j + 2), x - o⟫ < 0`. -/
def singleSector (o : E) (v : Fin 3 → E) (j : Fin 3) : Set E :=
  {x : E | 0 < ⟪v j, x - o⟫ ∧ ⟪v (j + 1), x - o⟫ < 0 ∧ ⟪v (j + 2), x - o⟫ < 0}

/-- Definitional unfolding of `Convex.singleSector`. -/
theorem singleSector_def (o : E) (v : Fin 3 → E) (j : Fin 3) :
    singleSector o v j =
      {x : E | 0 < ⟪v j, x - o⟫ ∧ ⟪v (j + 1), x - o⟫ < 0 ∧ ⟪v (j + 2), x - o⟫ < 0} := by
  rfl

/-- Membership characterization for `Convex.singleSector`. -/
@[simp, grind =]
theorem mem_singleSector_iff (o : E) (v : Fin 3 → E) (j : Fin 3) (x : E) :
    x ∈ singleSector o v j ↔
      0 < ⟪v j, x - o⟫ ∧ ⟪v (j + 1), x - o⟫ < 0 ∧ ⟪v (j + 2), x - o⟫ < 0 := by
  rfl

/-- The `j`-th double-positive (single-negative) open sector based at `o` for normal triple
`v : Fin 3 → E`, opposite `Convex.singleSector o v j`. -/
def doubleSector (o : E) (v : Fin 3 → E) (j : Fin 3) : Set E :=
  {x : E | ⟪v j, x - o⟫ < 0 ∧ 0 < ⟪v (j + 1), x - o⟫ ∧ 0 < ⟪v (j + 2), x - o⟫}

/-- Definitional unfolding of `Convex.doubleSector`. -/
theorem doubleSector_def (o : E) (v : Fin 3 → E) (j : Fin 3) :
    doubleSector o v j =
      {x : E | ⟪v j, x - o⟫ < 0 ∧ 0 < ⟪v (j + 1), x - o⟫ ∧ 0 < ⟪v (j + 2), x - o⟫} := by
  rfl

/-- Membership characterization for `Convex.doubleSector`. -/
@[simp, grind =]
theorem mem_doubleSector_iff (o : E) (v : Fin 3 → E) (j : Fin 3) (x : E) :
    x ∈ doubleSector o v j ↔
      ⟪v j, x - o⟫ < 0 ∧ 0 < ⟪v (j + 1), x - o⟫ ∧ 0 < ⟪v (j + 2), x - o⟫ := by
  rfl

/-- Negating the normal triple swaps `Convex.singleSector` into `Convex.doubleSector`. -/
@[simp, grind =]
theorem singleSector_neg (o : E) (v : Fin 3 → E) (j : Fin 3) :
    singleSector o (-v) j = doubleSector o v j := by
  ext x; simp [inner_neg_left]

/-- Negating the normal triple swaps `Convex.doubleSector` into `Convex.singleSector`. -/
@[simp, grind =]
theorem doubleSector_neg (o : E) (v : Fin 3 → E) (j : Fin 3) :
    doubleSector o (-v) j = singleSector o v j := by
  ext x; simp [inner_neg_left]

/-- Every `Convex.singleSector` is open. -/
theorem isOpen_singleSector (o : E) (v : Fin 3 → E) (j : Fin 3) :
    IsOpen (singleSector o v j) := by
  have h1 : IsOpen {x : E | 0 < ⟪v j, x - o⟫} :=
    isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
  have h2 : IsOpen {x : E | ⟪v (j + 1), x - o⟫ < 0} :=
    isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have h3 : IsOpen {x : E | ⟪v (j + 2), x - o⟫ < 0} :=
    isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  simpa only [singleSector_def, ofPred_and] using h1.inter (h2.inter h3)

/-- Every `Convex.doubleSector` is open. -/
theorem isOpen_doubleSector (o : E) (v : Fin 3 → E) (j : Fin 3) :
    IsOpen (doubleSector o v j) := by
  simpa using isOpen_singleSector o (-v) j

/-- Every `Convex.singleSector` is Borel measurable. -/
theorem measurableSet_singleSector [MeasurableSpace E] [OpensMeasurableSpace E]
    (o : E) (v : Fin 3 → E) (j : Fin 3) : MeasurableSet (singleSector o v j) :=
  (isOpen_singleSector o v j).measurableSet

/-- Every `Convex.doubleSector` is Borel measurable. -/
theorem measurableSet_doubleSector [MeasurableSpace E] [OpensMeasurableSpace E]
    (o : E) (v : Fin 3 → E) (j : Fin 3) : MeasurableSet (doubleSector o v j) :=
  (isOpen_doubleSector o v j).measurableSet

/-- Every `Convex.singleSector` is convex. -/
theorem convex_singleSector (o : E) (v : Fin 3 → E) (j : Fin 3) :
    Convex ℝ (singleSector o v j) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_singleSector_iff] at hx hy ⊢
  have hid : (a • x + b • y) - o = a • (x - o) + b • (y - o) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  have hf : ∀ w : E, ⟪w, (a • x + b • y) - o⟫ = a * ⟪w, x - o⟫ + b * ⟪w, y - o⟫ := fun w ↦ by
    rw [hid, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [hf, zero_mul, zero_add, hb1, one_mul]; first | exact hy.1 | exact hy.2.1 | exact hy.2.2)
  · refine ⟨?_, ?_, ?_⟩ <;> rw [hf]
    · nlinarith [mul_pos ha_pos hx.1, mul_nonneg hb hy.1.le]
    · nlinarith [mul_neg_of_pos_of_neg ha_pos hx.2.1, mul_nonpos_of_nonneg_of_nonpos hb hy.2.1.le]
    · nlinarith [mul_neg_of_pos_of_neg ha_pos hx.2.2, mul_nonpos_of_nonneg_of_nonpos hb hy.2.2.le]

/-- Every `Convex.doubleSector` is convex. -/
theorem convex_doubleSector (o : E) (v : Fin 3 → E) (j : Fin 3) :
    Convex ℝ (doubleSector o v j) := by
  simpa using convex_singleSector o (-v) j

end Sectors

/-! ### 2. Planar Triangle Volume in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarArea

private noncomputable def euclFinTwoToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclFinTwoToProd :
    MeasurePreserving euclFinTwoToProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma volume_fullSimplex_two :
    volume (TauCeti.fullSimplex 2) = ENNReal.ofReal (1 / 2) := by
  simp [Nat.factorial]

private lemma mem_convexHull_zero_two_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u v x : V) :
    x ∈ convexHull ℝ ({(0 : V), u, v} : Set V) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x = a • u + b • v := by
  constructor
  · intro hx
    let S : Set V := {y | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ y = a • u + b • v}
    have hS_conv : Convex ℝ S := by
      rintro p ⟨a₁, b₁, ha₁, hb₁, h1, rfl⟩ q ⟨a₂, b₂, ha₂, hb₂, h2, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₁ + β * a₂, α * b₁ + β * b₂, by positivity, by positivity, by nlinarith, ?_⟩
      simp only [smul_add, smul_smul]; module
    have hsub : ({(0 : V), u, v} : Set V) ⊆ S := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
    exact convexHull_min hsub hS_conv hx
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let w : Fin 3 → ℝ := ![1 - a - b, a, b]
    let z : Fin 3 → V := ![0, u, v]
    have hw0 : ∀ i : Fin 3, 0 ≤ w i := by
      intro i; fin_cases i <;> simp [w] <;> linarith
    have hw1 : ∑ i : Fin 3, w i = 1 := by
      simp [w, Fin.sum_univ_three]; ring
    have hz : ∀ i : Fin 3, z i ∈ ({(0 : V), u, v} : Set V) := by
      intro i; fin_cases i <;> simp [z]
    have hmem := (convex_convexHull ℝ ({(0 : V), u, v} : Set V)).sum_mem
      (fun i _ ↦ hw0 i) (by simpa using hw1) (fun i _ ↦ subset_convexHull ℝ _ (hz i))
    convert hmem using 1
    simp [w, z, Fin.sum_univ_three]

private lemma fullSimplex_two_eq_convexHull :
    TauCeti.fullSimplex 2 = convexHull ℝ ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set _) := by
  apply Subset.antisymm
  · intro x hx
    rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hx
    have hz : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
    rw [hz, mem_convexHull_zero_two_iff]
    exact ⟨x 0, x 1, hx.1.1, hx.1.2, hx.2, by ext i; fin_cases i <;> simp⟩
  · refine convexHull_min ?_ (TauCeti.convex_fullSimplex 2)
    rintro x (rfl | rfl | rfl) <;>
      rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] <;> norm_num

private lemma volume_convexHull_origin_eucl (u v : EuclideanSpace ℝ (Fin 2)) :
    volume (convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), u, v} : Set _)) =
      ENNReal.ofReal (|u 0 * v 1 - u 1 * v 0| / 2) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := b.toBasis.constr ℝ ![u, v]
  have h0' : L (b.toBasis 0) = u := b.toBasis.constr_basis ℝ ![u, v] 0
  have h1' : L (b.toBasis 1) = v := b.toBasis.constr_basis ℝ ![u, v] 1
  have hL0 : L !₂[1, 0] = u := by
    have hb0 : b.toBasis (0 : Fin 2) = !₂[1, 0] := by ext i; fin_cases i <;> simp [b]
    rw [← hb0]; exact h0'
  have hL1 : L !₂[0, 1] = v := by
    have hb1 : b.toBasis (1 : Fin 2) = !₂[0, 1] := by ext i; fin_cases i <;> simp [b]
    rw [← hb1]; exact h1'
  have himg_pts : L '' ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set _) = {0, u, v} := by
    ext w
    have hz : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
    simp [hz, hL0, hL1, eq_comm]
  have himg : L '' TauCeti.fullSimplex 2 = convexHull ℝ ({0, u, v} : Set _) := by
    rw [fullSimplex_two_eq_convexHull, L.image_convexHull, himg_pts]
  have hdet : LinearMap.det L = u 0 * v 1 - u 1 * v 0 := by
    rw [← LinearMap.det_toMatrix b.toBasis L, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, h0', h1', OrthonormalBasis.coe_toBasis_repr_apply]
    simp only [b, EuclideanSpace.basisFun_repr]; ring
  rw [← himg, Measure.addHaar_image_linearMap volume L _, hdet, volume_fullSimplex_two,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

private lemma volume_real_convexHull_origin_eucl (u v : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), u, v} : Set _)) =
      |u 0 * v 1 - u 1 * v 0| / 2 := by
  rw [Measure.real, volume_convexHull_origin_eucl, ENNReal.toReal_ofReal (by positivity)]

end PlanarArea

/-! ### 3. Proof of Tsintsifas's Inequality -/

section GeometryProof

private def rayVec (k : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  match k.val with
  | 0 => !₂[1, -1]
  | 1 => !₂[1, 0]
  | 2 => !₂[0, 1]
  | 3 => !₂[-1, 1]
  | 4 => !₂[-1, 0]
  | _ => !₂[0, -1]

private lemma rayVec_recurrence (k : Fin 6) :
    rayVec k = rayVec (k - 1) + rayVec (k + 1) := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [rayVec]

private lemma rayVec_det (k : Fin 6) :
    (rayVec k) 0 * (rayVec (k + 1)) 1 - (rayVec k) 1 * (rayVec (k + 1)) 0 = 1 := by
  fin_cases k <;> norm_num [rayVec]

private lemma rayVec_ne_zero (k : Fin 6) : rayVec k ≠ 0 := by
  fin_cases k <;> simp [rayVec]

private def canonCone (k : Fin 6) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ x = α • rayVec k + β • rayVec (k + 1)}

private def rayCoord₀ (k : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 * (rayVec (k + 1)) 1 - x 1 * (rayVec (k + 1)) 0

private def rayCoord₁ (k : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (rayVec k) 0 * x 1 - (rayVec k) 1 * x 0

private lemma rayCoord_repr (k : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) :
    rayCoord₀ k x • rayVec k + rayCoord₁ k x • rayVec (k + 1) = x := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [rayCoord₀, rayCoord₁, rayVec]

private lemma rayCoord_basis (k : Fin 6) (α β : ℝ) :
    rayCoord₀ k (α • rayVec k + β • rayVec (k + 1)) = α ∧
    rayCoord₁ k (α • rayVec k + β • rayVec (k + 1)) = β := by
  fin_cases k <;> constructor <;> simp [rayCoord₀, rayCoord₁, rayVec]

private lemma mem_canonCone_iff (k : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ canonCone k ↔ 0 < rayCoord₀ k x ∧ 0 < rayCoord₁ k x :=
  ⟨fun ⟨α, β, hα, hβ, hx⟩ ↦ by
    obtain ⟨h0, h1⟩ := rayCoord_basis k α β
    rw [hx, h0, h1]; exact ⟨hα, hβ⟩,
   fun ⟨h0, h1⟩ ↦ ⟨rayCoord₀ k x, rayCoord₁ k x, h0, h1, (rayCoord_repr k x).symm⟩⟩

private lemma canonCone_eq_doubleSector (j : Fin 3) :
    let w : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1], !₂[-1, -1]]
    canonCone (Fin.castAdd 3 j * 2 + 3) = doubleSector 0 w j := by
  intro w; ext x
  fin_cases j
  · change x ∈ canonCone ⟨3, by decide⟩ ↔
      (⟪w 0, x - 0⟫ < 0 ∧ 0 < ⟪w 1, x - 0⟫ ∧ 0 < ⟪w 2, x - 0⟫)
    rw [mem_canonCone_iff]
    have hc0 : rayCoord₀ ⟨3, by decide⟩ x = x 1 := by simp [rayCoord₀, rayVec]
    have hc1 : rayCoord₁ ⟨3, by decide⟩ x = -x 0 - x 1 := by simp [rayCoord₁, rayVec]; ring
    have hw0 : ⟪w 0, x - 0⟫ = x 0 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw1 : ⟪w 1, x - 0⟫ = x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw2 : ⟪w 2, x - 0⟫ = -x 0 - x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    rw [hc0, hc1, hw0, hw1, hw2]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · change x ∈ canonCone ⟨5, by decide⟩ ↔
      (⟪w 1, x - 0⟫ < 0 ∧ 0 < ⟪w 2, x - 0⟫ ∧ 0 < ⟪w 0, x - 0⟫)
    rw [mem_canonCone_iff]
    have hc0 : rayCoord₀ ⟨5, by decide⟩ x = -x 0 - x 1 := by simp [rayCoord₀, rayVec]
    have hc1 : rayCoord₁ ⟨5, by decide⟩ x = x 0 := by simp [rayCoord₁, rayVec]
    have hw0 : ⟪w 0, x - 0⟫ = x 0 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw1 : ⟪w 1, x - 0⟫ = x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw2 : ⟪w 2, x - 0⟫ = -x 0 - x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    rw [hc0, hc1, hw0, hw1, hw2]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · change x ∈ canonCone ⟨1, by decide⟩ ↔
      (⟪w 2, x - 0⟫ < 0 ∧ 0 < ⟪w 0, x - 0⟫ ∧ 0 < ⟪w 1, x - 0⟫)
    rw [mem_canonCone_iff]
    have hc0 : rayCoord₀ ⟨1, by decide⟩ x = x 0 := by simp [rayCoord₀, rayVec]
    have hc1 : rayCoord₁ ⟨1, by decide⟩ x = x 1 := by simp [rayCoord₁, rayVec]
    have hw0 : ⟪w 0, x - 0⟫ = x 0 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw1 : ⟪w 1, x - 0⟫ = x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw2 : ⟪w 2, x - 0⟫ = -x 0 - x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    rw [hc0, hc1, hw0, hw1, hw2]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma canonCone_eq_singleSector (j : Fin 3) :
    let w : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1], !₂[-1, -1]]
    canonCone (Fin.castAdd 3 j * 2) = singleSector 0 w j := by
  intro w; ext x
  fin_cases j
  · change x ∈ canonCone ⟨0, by decide⟩ ↔
      (0 < ⟪w 0, x - 0⟫ ∧ ⟪w 1, x - 0⟫ < 0 ∧ ⟪w 2, x - 0⟫ < 0)
    rw [mem_canonCone_iff]
    have hc0 : rayCoord₀ ⟨0, by decide⟩ x = -x 1 := by simp [rayCoord₀, rayVec]
    have hc1 : rayCoord₁ ⟨0, by decide⟩ x = x 0 + x 1 := by simp [rayCoord₁, rayVec]; ring
    have hw0 : ⟪w 0, x - 0⟫ = x 0 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw1 : ⟪w 1, x - 0⟫ = x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw2 : ⟪w 2, x - 0⟫ = -x 0 - x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    rw [hc0, hc1, hw0, hw1, hw2]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · change x ∈ canonCone ⟨2, by decide⟩ ↔
      (0 < ⟪w 1, x - 0⟫ ∧ ⟪w 2, x - 0⟫ < 0 ∧ ⟪w 0, x - 0⟫ < 0)
    rw [mem_canonCone_iff]
    have hc0 : rayCoord₀ ⟨2, by decide⟩ x = x 0 + x 1 := by simp [rayCoord₀, rayVec]
    have hc1 : rayCoord₁ ⟨2, by decide⟩ x = -x 0 := by simp [rayCoord₁, rayVec]
    have hw0 : ⟪w 0, x - 0⟫ = x 0 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw1 : ⟪w 1, x - 0⟫ = x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw2 : ⟪w 2, x - 0⟫ = -x 0 - x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    rw [hc0, hc1, hw0, hw1, hw2]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · change x ∈ canonCone ⟨4, by decide⟩ ↔
      (0 < ⟪w 2, x - 0⟫ ∧ ⟪w 0, x - 0⟫ < 0 ∧ ⟪w 1, x - 0⟫ < 0)
    rw [mem_canonCone_iff]
    have hc0 : rayCoord₀ ⟨4, by decide⟩ x = -x 0 := by simp [rayCoord₀, rayVec]
    have hc1 : rayCoord₁ ⟨4, by decide⟩ x = -x 1 := by simp [rayCoord₁, rayVec]
    have hw0 : ⟪w 0, x - 0⟫ = x 0 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw1 : ⟪w 1, x - 0⟫ = x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hw2 : ⟪w 2, x - 0⟫ = -x 0 - x 1 := by
      simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
    rw [hc0, hc1, hw0, hw1, hw2]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma ray_sup_radius_spec {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K)
    (k : Fin 6) :
    let r := sSup {t : ℝ | 0 ≤ t ∧ t • rayVec k ∈ K}
    0 < r ∧ r • rayVec k ∈ K ∧ ∀ t : ℝ, 0 ≤ t → t • rayVec k ∈ K → t ≤ r := by
  intro r
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • rayVec k ∈ K}
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hK_int
  have hnorm_pos : 0 < ‖rayVec k‖ := norm_pos_iff.mpr (rayVec_ne_zero k)
  have ht₀_mem : δ / (2 * ‖rayVec k‖) ∈ S := by
    refine ⟨by positivity, hball.trans interior_subset ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : δ / (2 * ‖rayVec k‖) * ‖rayVec k‖ = δ / 2 := by field_simp [hnorm_pos.ne']
    linarith
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hbdd : BddAbove S := ⟨max 0 R / ‖rayVec k‖, fun t ⟨ht0, hmem⟩ ↦ by
    have hnorm : ‖t • rayVec k‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    rw [norm_smul, Real.norm_of_nonneg ht0] at hnorm
    exact (le_div_iff₀ hnorm_pos).mpr (hnorm.trans (le_max_right 0 R))⟩
  have hclosed : IsClosed S :=
    isClosed_Ici.inter (hK_comp.isClosed.preimage (continuous_id.smul continuous_const))
  have hr_mem : r ∈ S := hclosed.csSup_mem ⟨_, ht₀_mem⟩ hbdd
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) (le_csSup hbdd ht₀_mem)
  exact ⟨hr_pos, hr_mem.2, fun t ht hmem ↦ le_csSup hbdd ⟨ht, hmem⟩⟩

private lemma volume_span_singleton_zero (u : EuclideanSpace ℝ (Fin 2)) :
    volume ((ℝ ∙ u : Submodule ℝ _) : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
  have hne : (ℝ ∙ u) ≠ ⊤ := fun htop ↦ by
    let v : EuclideanSpace ℝ (Fin 2) := !₂[-u 1, u 0]
    have hv_mem : v ∈ (ℝ ∙ u) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hv_mem
    rcases hv_mem with ⟨c, hc⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
    simp only [PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsq : (1 + c ^ 2) * u 0 = 0 := by
      linear_combination c * h0 - h1
    have hu0 : u 0 = 0 := (mul_eq_zero.mp hsq).resolve_left (by positivity)
    have hu1 : u 1 = 0 := by
      rw [hu0, mul_zero] at h0
      linarith
    have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [hu0, hu1]
    have he1 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ (ℝ ∙ u) := htop ▸ Submodule.mem_top
    rw [hu_zero, Submodule.span_zero_singleton, Submodule.mem_bot] at he1
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) he1
    norm_num at this
  exact Measure.addHaar_submodule volume (ℝ ∙ u) hne

private lemma sector_triangle_lower_bound {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K)
    (r : Fin 6 → ℝ) (hr_pos : ∀ k, 0 < r k) (hr_mem : ∀ k, r k • rayVec k ∈ K) (k : Fin 6) :
    r k * r (k + 1) / 2 ≤ volume.real (K ∩ canonCone k) := by
  have hz_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := interior_subset hK_int
  let p₀ := r k • rayVec k
  let p₁ := r (k + 1) • rayVec (k + 1)
  let Δ := convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), p₀, p₁} : Set _)
  let L₀ : Set (EuclideanSpace ℝ (Fin 2)) := (ℝ ∙ rayVec k : Submodule ℝ _)
  let L₁ : Set (EuclideanSpace ℝ (Fin 2)) := (ℝ ∙ rayVec (k + 1) : Submodule ℝ _)
  have hΔ_sub_K : Δ ⊆ K := convexHull_min (fun x hx ↦ by
    rcases hx with rfl | rfl | rfl <;> [exact hz_mem; exact hr_mem k; exact hr_mem (k + 1)]) hK_conv
  have hΔ_sub_union : Δ ⊆ (K ∩ canonCone k) ∪ L₀ ∪ L₁ := by
    intro x hx
    rw [mem_convexHull_zero_two_iff] at hx
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    have hx_K : a • p₀ + b • p₁ ∈ K :=
      hΔ_sub_K ((mem_convexHull_zero_two_iff _ _ _).mpr ⟨a, b, ha, hb, hab, rfl⟩)
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · right; simp only [zero_smul, zero_add, p₁, smul_smul, L₁, SetLike.mem_coe]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · left; right; simp only [zero_smul, add_zero, p₀, smul_smul, L₀, SetLike.mem_coe]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · left; left; refine ⟨hx_K, a * r k, b * r (k + 1), mul_pos ha_pos (hr_pos k),
          mul_pos hb_pos (hr_pos (k + 1)), ?_⟩
        simp [p₀, p₁, smul_smul]
  have hmeas_le : volume Δ ≤ volume (K ∩ canonCone k) := by
    calc volume Δ ≤ volume ((K ∩ canonCone k) ∪ L₀ ∪ L₁) := measure_mono hΔ_sub_union
      _ ≤ volume ((K ∩ canonCone k) ∪ L₀) + volume L₁ := measure_union_le _ _
      _ ≤ volume (K ∩ canonCone k) + volume L₀ + volume L₁ :=
          add_le_add_left (measure_union_le _ _) _
      _ = volume (K ∩ canonCone k) := by
          dsimp [L₀, L₁]
          rw [volume_span_singleton_zero, volume_span_singleton_zero, add_zero, add_zero]
  have hfin : volume (K ∩ canonCone k) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) hK_comp.measure_lt_top).ne
  have hreal_le : volume.real Δ ≤ volume.real (K ∩ canonCone k) :=
    ENNReal.toReal_mono hfin hmeas_le
  have hvolΔ : volume.real Δ = r k * r (k + 1) / 2 := by
    rw [volume_real_convexHull_origin_eucl]
    have hdet_eq : p₀ 0 * p₁ 1 - p₀ 1 * p₁ 0 = r k * r (k + 1) := by
      have := rayVec_det k
      simp only [p₀, p₁, PiLp.smul_apply, smul_eq_mul]
      linear_combination (r k * r (k + 1)) * this
    rw [hdet_eq, abs_of_pos (mul_pos (hr_pos k) (hr_pos (k + 1)))]
  linarith

private lemma inv_radius_convex_ineq {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_conv : Convex ℝ K) (r : Fin 6 → ℝ) (hr_pos : ∀ k, 0 < r k)
    (hr_mem : ∀ k, r k • rayVec k ∈ K)
    (hr_max : ∀ k t, 0 ≤ t → t • rayVec k ∈ K → t ≤ r k) (k : Fin 6) :
    (r k)⁻¹ ≤ (r (k - 1))⁻¹ + (r (k + 1))⁻¹ := by
  have hr0 := hr_pos k
  have hr1 := hr_pos (k - 1)
  have hr2 := hr_pos (k + 1)
  have hden : 0 < r (k - 1) + r (k + 1) := add_pos hr1 hr2
  let α := r (k + 1) / (r (k - 1) + r (k + 1))
  let β := r (k - 1) / (r (k - 1) + r (k + 1))
  have hcomb : α • (r (k - 1) • rayVec (k - 1)) + β • (r (k + 1) • rayVec (k + 1)) =
      (r (k - 1) * r (k + 1) / (r (k - 1) + r (k + 1))) • rayVec k := by
    rw [rayVec_recurrence k, smul_add, smul_smul, smul_smul]
    congr 1 <;> [dsimp [α]; dsimp [β]] <;> ring_nf
  have hmem : (r (k - 1) * r (k + 1) / (r (k - 1) + r (k + 1))) • rayVec k ∈ K := by
    rw [← hcomb]
    exact hK_conv (hr_mem _) (hr_mem _) (div_nonneg hr2.le hden.le) (div_nonneg hr1.le hden.le)
      (by dsimp [α, β]; field_simp [hden.ne']; ring)
  have hle := hr_max k (r (k - 1) * r (k + 1) / (r (k - 1) + r (k + 1)))
    (div_nonneg (mul_nonneg hr1.le hr2.le) hden.le) hmem
  rw [div_le_iff₀ hden] at hle
  calc (r k)⁻¹ = (r (k - 1) * r (k + 1)) / (r k * r (k - 1) * r (k + 1)) := by
        field_simp [hr0.ne', hr1.ne', hr2.ne']
    _ ≤ (r k * (r (k - 1) + r (k + 1))) / (r k * r (k - 1) * r (k + 1)) := by
        exact div_le_div_of_nonneg_right hle (by positivity)
    _ = (r (k - 1))⁻¹ + (r (k + 1))⁻¹ := by
        field_simp [hr0.ne', hr1.ne', hr2.ne']; ring

private lemma sector_upper_bound {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_conv : Convex ℝ K) (r : Fin 6 → ℝ) (hr_pos : ∀ k, 0 < r k)
    (hr_mem : ∀ k, r k • rayVec k ∈ K)
    (hr_max : ∀ k t, 0 ≤ t → t • rayVec k ∈ K → t ≤ r k)
    (k : Fin 6) :
    let s : Fin 6 → ℝ := fun m ↦ (r m)⁻¹
    let a : Fin 6 → ℝ := fun m ↦ s (m - 1) + s (m + 1) - s m
    let D : ℝ := s k * a k + s (k + 1) * a (k + 1)
    let N : ℝ := D - a k * a (k + 1)
    0 < N → volume.real (K ∩ canonCone k) ≤ D / (2 * s k * s (k + 1) * N) := by
  intro s a D N hN_pos
  have hs_pos : ∀ m, 0 < s m := fun m ↦ inv_pos.mpr (hr_pos m)
  have hfin_sub : (k + 1 : Fin 6) - 1 = k := (by decide : ∀ m : Fin 6, (m + 1) - 1 = m) k
  have hfin_add : (k + 1 : Fin 6) + 1 = k + 2 := (by decide : ∀ m : Fin 6, (m + 1) + 1 = m + 2) k
  have hlin₁ : ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      t₁ • rayVec k + t₂ • rayVec (k + 1) ∈ K →
      s k * t₁ + (s (k + 1) - a k) * t₂ ≤ 1 := by
    intro t₁ t₂ ht₁ ht₂ hmem
    have hr_km1 := hr_pos (k - 1)
    have hden : 0 < t₂ + r (k - 1) := by linarith
    let α := r (k - 1) / (t₂ + r (k - 1))
    let β := t₂ / (t₂ + r (k - 1))
    have hray : rayVec (k - 1) = rayVec k - rayVec (k + 1) :=
      eq_sub_iff_add_eq.mpr (rayVec_recurrence k).symm
    have hcomb : α • (t₁ • rayVec k + t₂ • rayVec (k + 1)) +
        β • (r (k - 1) • rayVec (k - 1)) =
        (r (k - 1) * (t₁ + t₂) / (t₂ + r (k - 1))) • rayVec k := by
      rw [hray]
      ext i; simp only [α, β, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne']; ring
    have hpt : (r (k - 1) * (t₁ + t₂) / (t₂ + r (k - 1))) • rayVec k ∈ K := by
      rw [← hcomb]
      exact hK_conv hmem (hr_mem _) (by positivity) (by positivity)
        (by dsimp [α, β]; field_simp [hden.ne']; ring)
    have hle := hr_max k _ (by positivity) hpt
    rw [div_le_iff₀ hden] at hle
    have hclear : s k * t₁ + (s (k + 1) - a k) * t₂ =
        (r (k - 1) * (t₁ + t₂) - r k * t₂) / (r k * r (k - 1)) := by
      have : s (k + 1) - a k = s k - s (k - 1) := by dsimp [a]; ring
      rw [this]; dsimp [s]; field_simp [(hr_pos k).ne', hr_km1.ne']; ring
    rw [hclear, div_le_one (mul_pos (hr_pos k) hr_km1)]
    linarith
  have hlin₂ : ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      t₁ • rayVec k + t₂ • rayVec (k + 1) ∈ K →
      (s k - a (k + 1)) * t₁ + s (k + 1) * t₂ ≤ 1 := by
    intro t₁ t₂ ht₁ ht₂ hmem
    have hr_kp2 := hr_pos (k + 2)
    have hden : 0 < t₁ + r (k + 2) := by linarith
    let α := r (k + 2) / (t₁ + r (k + 2))
    let β := t₁ / (t₁ + r (k + 2))
    have hray : rayVec (k + 2) = rayVec (k + 1) - rayVec k := by
      have hrec := rayVec_recurrence (k + 1)
      rw [hfin_sub, hfin_add] at hrec
      exact eq_sub_iff_add_eq'.mpr hrec.symm
    have hcomb : α • (t₁ • rayVec k + t₂ • rayVec (k + 1)) +
        β • (r (k + 2) • rayVec (k + 2)) =
        (r (k + 2) * (t₁ + t₂) / (t₁ + r (k + 2))) • rayVec (k + 1) := by
      rw [hray]
      ext i; simp only [α, β, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne']; ring
    have hpt : (r (k + 2) * (t₁ + t₂) / (t₁ + r (k + 2))) • rayVec (k + 1) ∈ K := by
      rw [← hcomb]
      exact hK_conv hmem (hr_mem _) (by positivity) (by positivity)
        (by dsimp [α, β]; field_simp [hden.ne']; ring)
    have hle := hr_max (k + 1) _ (by positivity) hpt
    rw [div_le_iff₀ hden] at hle
    have hclear : (s k - a (k + 1)) * t₁ + s (k + 1) * t₂ =
        (r (k + 2) * (t₁ + t₂) - r (k + 1) * t₁) / (r (k + 1) * r (k + 2)) := by
      have : s k - a (k + 1) = s (k + 1) - s (k + 2) := by
        dsimp [a]; rw [hfin_sub, hfin_add]; ring
      rw [this]; dsimp [s]; field_simp [(hr_pos (k + 1)).ne', hr_kp2.ne']; ring
    rw [hclear, div_le_one (mul_pos (hr_pos (k + 1)) hr_kp2)]
    linarith
  have ha_nn : ∀ m : Fin 6, 0 ≤ a m := fun m ↦
    sub_nonneg.mpr (inv_radius_convex_ineq hK_conv r hr_pos hr_mem hr_max m)
  let p₀ := r k • rayVec k
  let p₁ := r (k + 1) • rayVec (k + 1)
  let qstar := (a k / N) • rayVec k + (a (k + 1) / N) • rayVec (k + 1)
  let Δ₁ := convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), p₀, qstar} : Set _)
  let Δ₂ := convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), qstar, p₁} : Set _)
  have hsub : K ∩ canonCone k ⊆ Δ₁ ∪ Δ₂ := by
    rintro x ⟨hxK, t₁, t₂, ht₁, ht₂, rfl⟩
    have h1 := hlin₁ t₁ t₂ ht₁ ht₂ hxK
    have h2 := hlin₂ t₁ t₂ ht₁ ht₂ hxK
    rcases eq_or_lt_of_le (ha_nn (k + 1)) with ha1_0 | ha1_pos
    · right
      have hN_eq : N = s k * a k := by dsimp [N, D]; rw [← ha1_0]; ring
      have ha0_pos : 0 < a k := by nlinarith [hs_pos k]
      have hq : qstar = p₀ := by
        simp only [qstar, p₀, ← ha1_0, zero_div, zero_smul, add_zero, hN_eq]
        congr 1; dsimp [s]; field_simp [(hr_pos k).ne', ha0_pos.ne']
      dsimp only [Δ₂]
      rw [hq, mem_convexHull_zero_two_iff]
      refine ⟨s k * t₁, s (k + 1) * t₂, mul_nonneg (hs_pos k).le ht₁.le,
        mul_nonneg (hs_pos (k + 1)).le ht₂.le, by simpa [← ha1_0, sub_zero] using h2, ?_⟩
      simp only [p₀, p₁, smul_smul, s]
      congr 1 <;> congr 1 <;> [field_simp [(hr_pos k).ne']; field_simp [(hr_pos (k + 1)).ne']]
    · rcases eq_or_lt_of_le (ha_nn k) with ha0_0 | ha0_pos
      · left
        have hN_eq : N = s (k + 1) * a (k + 1) := by dsimp [N, D]; rw [← ha0_0]; ring
        have hq : qstar = p₁ := by
          simp only [qstar, p₁, ← ha0_0, zero_div, zero_smul, zero_add, hN_eq]
          congr 1; dsimp [s]; field_simp [(hr_pos (k + 1)).ne', ha1_pos.ne']
        dsimp only [Δ₁]
        rw [hq, mem_convexHull_zero_two_iff]
        refine ⟨s k * t₁, s (k + 1) * t₂, mul_nonneg (hs_pos k).le ht₁.le,
          mul_nonneg (hs_pos (k + 1)).le ht₂.le, by simpa [← ha0_0, sub_zero] using h1, ?_⟩
        simp only [p₀, p₁, smul_smul, s]
        congr 1 <;> congr 1 <;> [field_simp [(hr_pos k).ne']; field_simp [(hr_pos (k + 1)).ne']]
      · rcases le_total (a k * t₂) (a (k + 1) * t₁) with hle | hle
        · left
          rw [mem_convexHull_zero_two_iff]
          let α := s k * t₁ - (s k * a k / a (k + 1)) * t₂
          let β := N * t₂ / a (k + 1)
          have hα_nn : 0 ≤ α := by
            have : α = s k * (a (k + 1) * t₁ - a k * t₂) / a (k + 1) := by
              dsimp [α]; field_simp [ha1_pos.ne']
            rw [this]
            exact div_nonneg (mul_nonneg (hs_pos k).le (sub_nonneg.mpr hle)) ha1_pos.le
          have hsum : α + β ≤ 1 := by
            have heq : α + β = s k * t₁ + (s (k + 1) - a k) * t₂ := by
              dsimp [α, β, N, D]; field_simp [ha1_pos.ne']; ring
            linarith
          refine ⟨α, β, hα_nn, by positivity, hsum, ?_⟩
          have hvec : α • p₀ + β • qstar =
              (α * r k + β * (a k / N)) • rayVec k +
                (β * (a (k + 1) / N)) • rayVec (k + 1) := by
            simp only [p₀, qstar, smul_add, smul_smul]; module
          have hc1 : α * r k + β * (a k / N) = t₁ := by
            dsimp [α, β, s]
            field_simp [(hr_pos k).ne', ha1_pos.ne', hN_pos.ne']; ring
          have hc2 : β * (a (k + 1) / N) = t₂ := by
            dsimp [β]; field_simp [ha1_pos.ne', hN_pos.ne']
          rw [hvec, hc1, hc2]
        · right
          rw [mem_convexHull_zero_two_iff]
          let α := N * t₁ / a k
          let β := s (k + 1) * t₂ - (s (k + 1) * a (k + 1) / a k) * t₁
          have hβ_nn : 0 ≤ β := by
            have : β = s (k + 1) * (a k * t₂ - a (k + 1) * t₁) / a k := by
              dsimp [β]; field_simp [ha0_pos.ne']
            rw [this]
            exact div_nonneg (mul_nonneg (hs_pos (k + 1)).le (sub_nonneg.mpr hle)) ha0_pos.le
          have hsum : α + β ≤ 1 := by
            have heq : α + β = (s k - a (k + 1)) * t₁ + s (k + 1) * t₂ := by
              dsimp [α, β, N, D]; field_simp [ha0_pos.ne']; ring
            linarith
          refine ⟨α, β, by positivity, hβ_nn, hsum, ?_⟩
          have hvec : α • qstar + β • p₁ =
              (α * (a k / N)) • rayVec k +
                (α * (a (k + 1) / N) + β * r (k + 1)) • rayVec (k + 1) := by
            simp only [p₁, qstar, smul_add, smul_smul]; module
          have hc1 : α * (a k / N) = t₁ := by
            dsimp [α]; field_simp [ha0_pos.ne', hN_pos.ne']
          have hc2 : α * (a (k + 1) / N) + β * r (k + 1) = t₂ := by
            dsimp [α, β, s]
            field_simp [(hr_pos (k + 1)).ne', ha0_pos.ne', hN_pos.ne']; ring
          rw [hvec, hc1, hc2]
  have hΔ₁_vol : volume.real Δ₁ = a (k + 1) / (2 * s k * N) := by
    rw [volume_real_convexHull_origin_eucl]
    have hdet : p₀ 0 * qstar 1 - p₀ 1 * qstar 0 = r k * (a (k + 1) / N) := by
      have := rayVec_det k
      simp only [p₀, qstar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (r k * (a (k + 1) / N)) * this
    rw [hdet, abs_of_nonneg (mul_nonneg (hr_pos k).le (div_nonneg (ha_nn _) hN_pos.le))]
    dsimp [s]; field_simp [(hr_pos k).ne', hN_pos.ne']
  have hΔ₂_vol : volume.real Δ₂ = a k / (2 * s (k + 1) * N) := by
    rw [volume_real_convexHull_origin_eucl]
    have hdet : qstar 0 * p₁ 1 - qstar 1 * p₁ 0 = (a k / N) * r (k + 1) := by
      have := rayVec_det k
      simp only [p₁, qstar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination ((a k / N) * r (k + 1)) * this
    rw [hdet, abs_of_nonneg (mul_nonneg (div_nonneg (ha_nn _) hN_pos.le) (hr_pos (k + 1)).le)]
    dsimp [s]; field_simp [(hr_pos (k + 1)).ne', hN_pos.ne']
  have hΔ₁_comp : IsCompact Δ₁ :=
    ({(0 : EuclideanSpace ℝ (Fin 2)), p₀, qstar} : Set _).toFinite.isCompact_convexHull (𝕜 := ℝ)
  have hΔ₂_comp : IsCompact Δ₂ :=
    ({(0 : EuclideanSpace ℝ (Fin 2)), qstar, p₁} : Set _).toFinite.isCompact_convexHull (𝕜 := ℝ)
  have hΔ₁_fin : volume Δ₁ ≠ ⊤ := hΔ₁_comp.measure_lt_top.ne
  have hΔ₂_fin : volume Δ₂ ≠ ⊤ := hΔ₂_comp.measure_lt_top.ne
  have hmeas_le : volume.real (K ∩ canonCone k) ≤ volume.real Δ₁ + volume.real Δ₂ := by
    have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le Δ₁ Δ₂)
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hΔ₁_fin hΔ₂_fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hΔ₁_fin, hΔ₂_fin⟩) h1
  have hsum_vol : volume.real Δ₁ + volume.real Δ₂ = D / (2 * s k * s (k + 1) * N) := by
    rw [hΔ₁_vol, hΔ₂_vol]
    dsimp [D]; field_simp [(hs_pos k).ne', (hs_pos (k + 1)).ne', hN_pos.ne']; ring
  linarith

private lemma tsintsifas_eucl_canonical {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K) :
    (∀ j : Fin 3, 0 < volume.real (K ∩ canonCone (Fin.castAdd 3 j * 2)) ∧
      0 < volume.real (K ∩ canonCone (Fin.castAdd 3 j * 2 + 3))) ∧
    3 / 2 ≤ ∑ j : Fin 3,
      volume.real (K ∩ canonCone (Fin.castAdd 3 j * 2 + 3)) /
        volume.real (K ∩ canonCone (Fin.castAdd 3 j * 2)) := by
  let r : Fin 6 → ℝ := fun k ↦ sSup {t : ℝ | 0 ≤ t ∧ t • rayVec k ∈ K}
  have hr_spec : ∀ k, 0 < r k ∧ r k • rayVec k ∈ K ∧ ∀ t, 0 ≤ t → t • rayVec k ∈ K → t ≤ r k :=
    fun k ↦ ray_sup_radius_spec hK_comp hK_int k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ (hr_spec k).1
  have hr_mem : ∀ k, r k • rayVec k ∈ K := fun k ↦ (hr_spec k).2.1
  have hr_max : ∀ k t, 0 ≤ t → t • rayVec k ∈ K → t ≤ r k := fun k ↦ (hr_spec k).2.2
  have hpos_all : ∀ k : Fin 6, 0 < volume.real (K ∩ canonCone k) := fun k ↦
    lt_of_lt_of_le (div_pos (mul_pos (hr_pos k) (hr_pos (k + 1))) two_pos)
      (sector_triangle_lower_bound hK_conv hK_comp hK_int r hr_pos hr_mem k)
  refine ⟨fun j ↦ ⟨hpos_all _, hpos_all _⟩, ?_⟩
  let s : Fin 6 → ℝ := fun k ↦ (r k)⁻¹
  have hs_pos : ∀ k, 0 < s k := fun k ↦ inv_pos.mpr (hr_pos k)
  have hs_conv : ∀ k : Fin 6, s k ≤ s (k - 1) + s (k + 1) :=
    fun k ↦ inv_radius_convex_ineq hK_conv r hr_pos hr_mem hr_max k
  have halg := tsintsifas_algebra_ineq s hs_pos hs_conv
  dsimp only at halg
  refine halg.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  set k := Fin.castAdd 3 j * 2
  have hk4 : (k + 3) + 1 = k + 4 := (by decide : ∀ m : Fin 6, (m + 3) + 1 = m + 4) k
  let a : Fin 6 → ℝ := fun m ↦ s (m - 1) + s (m + 1) - s m
  let D : ℝ := s k * a k + s (k + 1) * a (k + 1)
  let N : ℝ := D - a k * a (k + 1)
  let T : ℝ := s k * s (k + 1) * N / (s (k + 3) * s (k + 4) * D)
  have hD_pos : 0 < D := tsintsifas_algebra_denom_pos s hs_pos hs_conv j
  have hlow := sector_triangle_lower_bound hK_conv hK_comp hK_int r hr_pos hr_mem (k + 3)
  have hpos_den : 0 < volume.real (K ∩ canonCone k) := hpos_all k
  have hs3 := hs_pos (k + 3)
  have hs4 := hs_pos (k + 4)
  have htau_ge : 1 / (2 * s (k + 3) * s (k + 4)) ≤ volume.real (K ∩ canonCone (k + 3)) := by
    rw [hk4] at hlow
    convert hlow using 1
    dsimp [s]; field_simp [(hr_pos (k + 3)).ne', (hr_pos (k + 4)).ne']
  rcases le_or_gt N 0 with hN_le | hN_pos
  · have hT_nonpos : T ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_pos (hs_pos k) (hs_pos (k + 1))).le hN_le)
        (mul_nonneg (mul_pos hs3 hs4).le hD_pos.le)
    rw [max_eq_left hT_nonpos]
    exact div_nonneg (hpos_all _).le hpos_den.le
  · have hup := sector_upper_bound hK_conv r hr_pos hr_mem hr_max k hN_pos
    have hfrac : T ≤ volume.real (K ∩ canonCone (k + 3)) / volume.real (K ∩ canonCone k) := by
      have h1 : (1 / (2 * s (k + 3) * s (k + 4))) / (D / (2 * s k * s (k + 1) * N)) ≤
          volume.real (K ∩ canonCone (k + 3)) / volume.real (K ∩ canonCone k) :=
        div_le_div₀ (by positivity) htau_ge hpos_den hup
      have h2 : (1 / (2 * s (k + 3) * s (k + 4))) / (D / (2 * s k * s (k + 1) * N)) = T := by
        dsimp [T]
        field_simp [(hs_pos k).ne', (hs_pos (k + 1)).ne', hs3.ne', hs4.ne', hD_pos.ne', hN_pos.ne']
      linarith
    exact max_le (div_nonneg (hpos_all _).le hpos_den.le) hfrac

end GeometryProof

/-! ### 4. Main Theorems and Corollaries -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Tsintsifas's inequality (1985)**: for any planar compact convex set `A` with an interior
point `o ∈ interior A` in a two-dimensional real inner product space `E`, and three vectors
`v₀, v₁, v₂` with `v₀, v₁` linearly independent and `c₀ v₀ + c₁ v₁ + c₂ v₂ = 0` (`cⱼ > 0`),
every alternating open sector has strictly positive area and
`3 / 2 ≤ ∑ j, volume.real (A ∩ doubleSector o v j) / volume.real (A ∩ singleSector o v j)`. -/
theorem tsintsifas_sector_ratio_sum (hrank : Module.finrank ℝ E = 2)
    {A : Set E} (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
    {o : E} (ho : o ∈ interior A) {v : Fin 3 → E} {c : Fin 3 → ℝ}
    (hc : ∀ j, 0 < c j) (hsum : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0)
    (hli : LinearIndependent ℝ ![v 0, v 1]) :
    (∀ j : Fin 3, 0 < volume.real (A ∩ singleSector o v j) ∧
      0 < volume.real (A ∩ doubleSector o v j)) ∧
    3 / 2 ≤ ∑ j : Fin 3,
      volume.real (A ∩ doubleSector o v j) / volume.real (A ∩ singleSector o v j) := by
  let bE : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hrank)
  let e : E ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ (-o)).trans bE.repr.toAffineIsometryEquiv
  have he_apply : ∀ x : E, e x = bE.repr (x - o) := fun x ↦ by
    simp [e, vadd_eq_add, sub_eq_add_neg]
  have he_mp : MeasurePreserving e volume volume := by
    have hfun : (e : E → EuclideanSpace ℝ (Fin 2)) = bE.repr ∘ fun x ↦ (-o) + x := by
      ext x i; simp [he_apply, sub_eq_add_neg, add_comm]
    rw [hfun]
    exact bE.measurePreserving_repr.comp (measurePreserving_add_left volume (-o))
  let A' : Set (EuclideanSpace ℝ (Fin 2)) := e '' A
  have hA'_conv : Convex ℝ A' := hA_conv.affine_image e.toAffineEquiv.toAffineMap
  have hA'_comp : IsCompact A' := hA_comp.image e.continuous
  have hA'_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A' := by
    have hz : e o = 0 := by simp [he_apply]
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (e.toHomeomorph '' A)
    rw [← hz, ← e.toHomeomorph.image_interior]
    exact mem_image_of_mem _ ho
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦ c j • bE.repr (v j)
  have hw_sum : w 0 + w 1 + w 2 = 0 := by
    have hmap := congrArg bE.repr hsum
    simpa [w, map_add, map_smul, map_zero] using hmap
  have hw_li : LinearIndependent ℝ ![w 0, w 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ k : Fin 2, (g k * c (Fin.castSucc k)) • (![v 0, v 1] k) = 0 := by
      apply bE.repr.injective
      rw [map_zero]
      have h0 : g 0 • w 0 + g 1 • w 1 = 0 := by simpa [Fin.sum_univ_two] using hg
      simpa [Fin.sum_univ_two, w, smul_smul, map_add, map_smul] using h0
    have hgc0 := Fintype.linearIndependent_iff.mp hli (fun k ↦ g k * c (Fin.castSucc k)) hg' i
    exact (mul_eq_zero.mp hgc0).resolve_right (hc (Fin.castSucc i)).ne'
  let Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[⟪w 0, x⟫, ⟪w 1, x⟫]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : ⟪w 0, x⟫ = 0 := by simpa [Φ] using congrArg (fun y ↦ y 0) hx
    have h1 : ⟪w 1, x⟫ = 0 := by simpa [Φ] using congrArg (fun y ↦ y 1) hx
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ (Set.range ![w 0, w 1])
    have hrank_S : Module.finrank ℝ S = 2 := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hrank_S, finrank_euclideanSpace_fin])
    have hxS : x ∈ S := by rw [hS_top]; trivial
    have hpair : Set.range ![w 0, w 1] = {w 0, w 1} := by
      ext y; simp [or_comm]
    change x ∈ Submodule.span ℝ (Set.range ![w 0, w 1]) at hxS
    rw [hpair, Submodule.mem_span_pair] at hxS
    rcases hxS with ⟨a, b, rfl⟩
    have hxx : ⟪a • w 0 + b • w 1, a • w 0 + b • w 1⟫ = 0 := by
      rw [inner_add_left, real_inner_smul_left (x := w 0), real_inner_smul_left (x := w 1),
        h0, h1, mul_zero, mul_zero, add_zero]
    exact inner_self_eq_zero.mp hxx
  let Φe : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInjectiveEndo Φ (LinearMap.ker_eq_bot.mp hker)
  have hdet_ne : LinearMap.det Φ ≠ 0 := (LinearEquiv.isUnit_det' Φe).ne_zero
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Φe '' A'
  have hK_conv : Convex ℝ K := hA'_conv.linear_image Φe.toLinearMap
  have hK_comp : IsCompact K := hA'_comp.image Φe.toContinuousLinearEquiv.continuous
  have hK_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K := by
    have hz : Φe 0 = 0 := map_zero Φe
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (Φe.toContinuousLinearEquiv.toHomeomorph '' A')
    rw [← hz, ← Φe.toContinuousLinearEquiv.toHomeomorph.image_interior]
    exact mem_image_of_mem _ hA'_int
  obtain ⟨hposK, hineqK⟩ := tsintsifas_eucl_canonical hK_conv hK_comp hK_int
  have hinner_Φ : ∀ (x : E) (j : Fin 3),
      ⟪![!₂[(1 : ℝ), 0], !₂[0, 1], !₂[-1, -1]] j, Φe (e x)⟫ = c j * ⟪v j, x - o⟫ := fun x j ↦ by
    have h0_coord : (Φe (e x)) 0 = ⟪w 0, e x⟫ := rfl
    have h1_coord : (Φe (e x)) 1 = ⟪w 1, e x⟫ := rfl
    have hwi : ∀ k : Fin 3, ⟪w k, e x⟫ = c k * ⟪v k, x - o⟫ := fun k ↦ by
      rw [he_apply]
      dsimp [w]
      rw [real_inner_smul_left, bE.repr.inner_map_map]
    fin_cases j
    · change ⟪!₂[(1 : ℝ), 0], Φe (e x)⟫ = c 0 * ⟪v 0, x - o⟫
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
        h0_coord, h1_coord]
      linarith [hwi 0]
    · change ⟪!₂[(0 : ℝ), 1], Φe (e x)⟫ = c 1 * ⟪v 1, x - o⟫
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
        h0_coord, h1_coord]
      linarith [hwi 1]
    · change ⟪!₂[(-1 : ℝ), -1], Φe (e x)⟫ = c 2 * ⟪v 2, x - o⟫
      have hw2 : w 2 = -(w 0 + w 1) :=
        eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hw_sum)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
        h0_coord, h1_coord]
      have hsub2 : -⟪w 0, e x⟫ - ⟪w 1, e x⟫ = ⟪w 2, e x⟫ := by
        rw [hw2, inner_neg_left, inner_add_left]; ring
      linarith [hsub2, hwi 2]
  have hmap_single : ∀ j : Fin 3,
      (Φe ∘ e) '' (A ∩ singleSector o v j) = K ∩ canonCone (Fin.castAdd 3 j * 2) := fun j ↦ by
    rw [canonCone_eq_singleSector j]
    ext y
    constructor
    · rintro ⟨x, ⟨hxA, hxs⟩, rfl⟩
      refine ⟨⟨e x, ⟨x, hxA, rfl⟩, rfl⟩, ?_⟩
      simp only [Function.comp_apply, mem_singleSector_iff, sub_zero, hinner_Φ] at hxs ⊢
      exact ⟨mul_pos (hc j) hxs.1,
        mul_neg_of_pos_of_neg (hc (j + 1)) hxs.2.1,
        mul_neg_of_pos_of_neg (hc (j + 2)) hxs.2.2⟩
    · rintro ⟨⟨x', ⟨x, hxA, rfl⟩, rfl⟩, hy⟩
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      simp only [mem_singleSector_iff, sub_zero, hinner_Φ] at hy ⊢
      exact ⟨pos_of_mul_pos_right hy.1 (hc j).le,
        neg_of_mul_neg_right hy.2.1 (hc (j + 1)).le,
        neg_of_mul_neg_right hy.2.2 (hc (j + 2)).le⟩
  have hmap_double : ∀ j : Fin 3,
      (Φe ∘ e) '' (A ∩ doubleSector o v j) = K ∩ canonCone (Fin.castAdd 3 j * 2 + 3) := fun j ↦ by
    rw [canonCone_eq_doubleSector j]
    ext y
    constructor
    · rintro ⟨x, ⟨hxA, hxd⟩, rfl⟩
      refine ⟨⟨e x, ⟨x, hxA, rfl⟩, rfl⟩, ?_⟩
      simp only [Function.comp_apply, mem_doubleSector_iff, sub_zero, hinner_Φ] at hxd ⊢
      exact ⟨mul_neg_of_pos_of_neg (hc j) hxd.1,
        mul_pos (hc (j + 1)) hxd.2.1,
        mul_pos (hc (j + 2)) hxd.2.2⟩
    · rintro ⟨⟨x', ⟨x, hxA, rfl⟩, rfl⟩, hy⟩
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      simp only [mem_doubleSector_iff, sub_zero, hinner_Φ] at hy ⊢
      exact ⟨neg_of_mul_neg_right hy.1 (hc j).le,
        pos_of_mul_pos_right hy.2.1 (hc (j + 1)).le,
        pos_of_mul_pos_right hy.2.2 (hc (j + 2)).le⟩
  have hvol_scale : ∀ S : Set E,
      volume.real ((Φe ∘ e) '' S) = |LinearMap.det Φ| * volume.real S := fun S ↦ by
    have himgΦ : Φe '' (e '' S) = Φe.toLinearMap '' (e '' S) := rfl
    have he_vol : volume.real (e '' S) = volume.real S := by
      rw [Measure.real, Measure.real,
        show e '' S = e.symm ⁻¹' S from e.toEquiv.image_eq_preimage_symm S]
      let em : E ≃ᵐ EuclideanSpace ℝ (Fin 2) := e.toHomeomorph.toMeasurableEquiv
      have hem : MeasurePreserving em volume volume := he_mp
      have hsymm_mp : MeasurePreserving em.symm volume volume := hem.symm
      exact congrArg ENNReal.toReal (hsymm_mp.measure_preimage_emb em.symm.measurableEmbedding S)
    rw [Set.image_comp, himgΦ, Measure.real,
      Measure.addHaar_image_linearMap volume Φe.toLinearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real, he_vol]
    rfl
  have hdet_pos : 0 < |LinearMap.det Φ| := abs_pos.mpr hdet_ne
  refine ⟨fun j ↦ ?_, ?_⟩
  · have h1 := (hposK j).1
    have h2 := (hposK j).2
    rw [← hmap_single j, hvol_scale] at h1
    rw [← hmap_double j, hvol_scale] at h2
    exact ⟨pos_of_mul_pos_right h1 hdet_pos.le, pos_of_mul_pos_right h2 hdet_pos.le⟩
  · refine hineqK.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← hmap_single j, ← hmap_double j, hvol_scale, hvol_scale]
    field_simp [hdet_pos.ne']

/-- Symmetric form of Tsintsifas's inequality: under the same hypotheses, swapping single- and
double-positive sectors also yields ratio sum at least `3 / 2`. -/
theorem tsintsifas_sector_ratio_sum_symm (hrank : Module.finrank ℝ E = 2)
    {A : Set E} (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
    {o : E} (ho : o ∈ interior A) {v : Fin 3 → E} {c : Fin 3 → ℝ}
    (hc : ∀ j, 0 < c j) (hsum : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0)
    (hli : LinearIndependent ℝ ![v 0, v 1]) :
    3 / 2 ≤ ∑ j : Fin 3,
      volume.real (A ∩ singleSector o v j) / volume.real (A ∩ doubleSector o v j) := by
  have hsum_neg : c 0 • (-v 0) + c 1 • (-v 1) + c 2 • (-v 2) = 0 := by
    rw [smul_neg, smul_neg, smul_neg, ← neg_add, ← neg_add, hsum, neg_zero]
  have hli_neg : LinearIndependent ℝ ![(-v) 0, (-v) 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ k : Fin 2, (-g k) • (![v 0, v 1] k) = 0 := by
      rw [Fin.sum_univ_two] at hg ⊢
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, neg_smul, smul_neg]
        using hg
    exact neg_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun k ↦ -g k) hg' i)
  have h := (tsintsifas_sector_ratio_sum hrank hA_conv hA_comp ho (v := -v) hc
    hsum_neg hli_neg).2
  simpa only [singleSector_neg, doubleSector_neg] using h

/-- Arbitrary three-line form of Tsintsifas's inequality: for any three pairwise linearly
independent vectors `w : Fin 3 → E`, there exists a sign choice `ε : Fin 3 → {-1, 1}` satisfying
the positive-combination hypothesis and hence `3 / 2 ≤ ∑ j, τ j / σ j`. -/
theorem tsintsifas_threeLines_ratio_sum (hrank : Module.finrank ℝ E = 2)
    {A : Set E} (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
    {o : E} (ho : o ∈ interior A) {w : Fin 3 → E}
    (hw : ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![w i, w j]) :
    ∃ ε : Fin 3 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∀ j, 0 < volume.real (A ∩ singleSector o (fun k ↦ ε k • w k) j) ∧
        0 < volume.real (A ∩ doubleSector o (fun k ↦ ε k • w k) j)) ∧
      3 / 2 ≤ ∑ j : Fin 3,
        volume.real (A ∩ doubleSector o (fun k ↦ ε k • w k) j) /
          volume.real (A ∩ singleSector o (fun k ↦ ε k • w k) j) := by
  classical
  let bE : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hrank)
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦ bE.repr (w j)
  have hu_det : ∀ i j : Fin 3, i ≠ j → u i 0 * u j 1 - u i 1 * u j 0 ≠ 0 := by
    intro i j hij hdet
    have hli_ij := Fintype.linearIndependent_iff.mp (hw i j hij)
    by_cases h1 : u i 1 = 0 ∧ u j 1 = 0
    · have hr2 : (u j 0) • w i + (-u i 0) • w j = 0 := by
        apply bE.repr.injective
        rw [map_add, map_smul, map_smul, map_zero]
        ext m; fin_cases m
        · change u j 0 * u i 0 + (-u i 0) * u j 0 = 0; ring
        · change u j 0 * u i 1 + (-u i 0) * u j 1 = 0; rw [h1.1, h1.2]; ring
      have hzi : u i 0 = 0 := by
        have hz1 := hli_ij ![u j 0, -u i 0] (by simpa [Fin.sum_univ_two] using hr2) 1
        simpa [Matrix.cons_val_one, Matrix.cons_val_fin_one] using hz1
      have hwi0 : w i = 0 := bE.repr.injective (by
        rw [map_zero]; ext m; fin_cases m
        · simpa using hzi
        · simpa using h1.1)
      have := hli_ij ![1, 0] (by simp [Fin.sum_univ_two, hwi0]) 0
      norm_num at this
    · have hr1 : (u j 1) • w i + (-u i 1) • w j = 0 := by
        apply bE.repr.injective
        rw [map_add, map_smul, map_smul, map_zero]
        ext m; fin_cases m
        · change u j 1 * u i 0 + (-u i 1) * u j 0 = 0; linarith
        · change u j 1 * u i 1 + (-u i 1) * u j 1 = 0; ring
      have hz0 := hli_ij ![u j 1, -u i 1] (by simpa [Fin.sum_univ_two] using hr1) 0
      have hz1 := hli_ij ![u j 1, -u i 1] (by simpa [Fin.sum_univ_two] using hr1) 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_eq_zero] at hz0 hz1
      exact h1 ⟨hz1, hz0⟩
  let d01 := u 0 0 * u 1 1 - u 0 1 * u 1 0
  let d12 := u 1 0 * u 2 1 - u 1 1 * u 2 0
  let d20 := u 2 0 * u 0 1 - u 2 1 * u 0 0
  have hd01 : d01 ≠ 0 := hu_det 0 1 (by decide)
  have hd12 : d12 ≠ 0 := hu_det 1 2 (by decide)
  have hd20 : d20 ≠ 0 := hu_det 2 0 (by decide)
  have hrel_d : d12 • w 0 + d20 • w 1 + d01 • w 2 = 0 := by
    apply bE.repr.injective
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero]
    ext m; fin_cases m
    · change d12 * u 0 0 + d20 * u 1 0 + d01 * u 2 0 = 0; dsimp [d01, d12, d20]; ring
    · change d12 * u 0 1 + d20 * u 1 1 + d01 * u 2 1 = 0; dsimp [d01, d12, d20]; ring
  let c : Fin 3 → ℝ := ![|d12|, |d20|, |d01|]
  have hc : ∀ j, 0 < c j := fun j ↦ by
    fin_cases j <;> simp [c, hd12, hd20, hd01]
  obtain ⟨ε, hε, hsum⟩ : ∃ ε : Fin 3 → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      c 0 • (ε 0 • w 0) + c 1 • (ε 1 • w 1) + c 2 • (ε 2 • w 2) = 0 := by
    let sgn (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1
    have hsgn_or : ∀ r, sgn r = 1 ∨ sgn r = -1 := fun r ↦ by
      dsimp [sgn]; split_ifs <;> simp
    have hsgn_mul : ∀ r, |r| * sgn r = r := fun r ↦ by
      dsimp [sgn]; split_ifs with hr
      · rw [abs_of_nonneg hr, mul_one]
      · rw [abs_of_neg (not_le.mp hr), mul_neg_one, neg_neg]
    refine ⟨![sgn d12, sgn d20, sgn d01], fun j ↦ by fin_cases j <;> exact hsgn_or _, ?_⟩
    have h0 : c 0 • ((![sgn d12, sgn d20, sgn d01] : Fin 3 → ℝ) 0 • w 0) = d12 • w 0 := by
      change |d12| • (sgn d12 • w 0) = d12 • w 0
      rw [smul_smul, hsgn_mul]
    have h1 : c 1 • ((![sgn d12, sgn d20, sgn d01] : Fin 3 → ℝ) 1 • w 1) = d20 • w 1 := by
      change |d20| • (sgn d20 • w 1) = d20 • w 1
      rw [smul_smul, hsgn_mul]
    have h2 : c 2 • ((![sgn d12, sgn d20, sgn d01] : Fin 3 → ℝ) 2 • w 2) = d01 • w 2 := by
      change |d01| • (sgn d01 • w 2) = d01 • w 2
      rw [smul_smul, hsgn_mul]
    rw [h0, h1, h2, hrel_d]
  have hli' : LinearIndependent ℝ ![(fun k ↦ ε k • w k) 0, (fun k ↦ ε k • w k) 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ k : Fin 2, (g k * ε (Fin.castSucc k)) • (![w 0, w 1] k) = 0 := by
      simpa [Fin.sum_univ_two, smul_smul] using hg
    have hge0 := Fintype.linearIndependent_iff.mp (hw 0 1 (by decide))
      (fun k ↦ g k * ε (Fin.castSucc k)) hg' i
    have hε_ne : ε (Fin.castSucc i) ≠ 0 := by
      rcases hε (Fin.castSucc i) with h | h <;> simp [h]
    exact (mul_eq_zero.mp hge0).resolve_right hε_ne
  obtain ⟨hpos, hineq⟩ :=
    tsintsifas_sector_ratio_sum hrank hA_conv hA_comp ho (v := fun k ↦ ε k • w k) (c := c)
      hc hsum hli'
  exact ⟨ε, hε, hpos, hineq⟩

end MainTheorems

/-! ### 5. Concrete Equality and Strictness Witnesses -/

section Witnesses

private lemma volume_real_eq_sandwich {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S₁ M S₂ : Set E}
    (h1 : S₁ ⊆ M) (h2 : M ⊆ S₂) (hfin : volume S₂ ≠ ⊤) (heq : volume.real S₁ = volume.real S₂) :
    volume.real M = volume.real S₂ := by
  have hm1 : volume.real S₁ ≤ volume.real M := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin
    (measure_mono h2)) (measure_mono h1)
  have hm2 : volume.real M ≤ volume.real S₂ := ENNReal.toReal_mono hfin (measure_mono h2)
  linarith

private lemma volume_real_affine_sandwich
    (A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdet : |LinearMap.det A.linear.toLinearMap| = 1)
    {S₁ M S₂ : Set (EuclideanSpace ℝ (Fin 2))} (h1 : A '' S₁ ⊆ M) (h2 : M ⊆ A '' S₂)
    (hfin : volume S₂ ≠ ⊤) {c : ℝ} (hc1 : volume.real S₁ = c) (hc2 : volume.real S₂ = c) :
    volume.real M = c := by
  have hvol1 : volume.real (A '' S₁) = c := by
    rw [Measure.real, Measure.addHaar_image_affineEquiv volume A S₁, hdet,
      ENNReal.ofReal_one, one_mul, ← Measure.real, hc1]
  have hvol2 : volume.real (A '' S₂) = c := by
    rw [Measure.real, Measure.addHaar_image_affineEquiv volume A S₂, hdet,
      ENNReal.ofReal_one, one_mul, ← Measure.real, hc2]
  have hfin2 : volume (A '' S₂) ≠ ⊤ := by
    rw [Measure.addHaar_image_affineEquiv volume A S₂, hdet, ENNReal.ofReal_one, one_mul]
    exact hfin
  exact (volume_real_eq_sandwich h1 h2 hfin2 (hvol1.trans hvol2.symm)).trans hvol2

private lemma volume_real_fullSimplex_sub_lines_eq :
    volume.real
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 / 3} = 1 / 18 := by
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := (1 / 3 : ℝ) • TauCeti.fullSimplex 2
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 / 3}
  have hS₁_sub : S₁ ⊆ S₂ := by
    intro x ⟨h0, h1, h01⟩
    rw [Set.mem_smul_set]
    refine ⟨(3 : ℝ) • x, ?_, by simp [smul_smul]⟩
    rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith⟩
  let Z₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
  let Z₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
  let Z₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 + x 1 = 1 / 3}
  have hline0 : volume Z₀ = 0 := by
    have : Z₀ = ((ℝ ∙ !₂[(0 : ℝ), 1] : Submodule ℝ _) : Set _) := by
      ext x; simp only [Z₀, mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨fun hx ↦ ⟨x 1, ?_⟩, fun ⟨_, h⟩ ↦ by rw [← h]; simp⟩
      ext i; fin_cases i
      · simpa using hx.symm
      · simp
    rw [this]; exact volume_span_singleton_zero _
  have hline1 : volume Z₁ = 0 := by
    have : Z₁ = ((ℝ ∙ !₂[(1 : ℝ), 0] : Submodule ℝ _) : Set _) := by
      ext x; simp only [Z₁, mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨_, h⟩ ↦ by rw [← h]; simp⟩
      ext i; fin_cases i
      · simp
      · simpa using hx.symm
    rw [this]; exact volume_span_singleton_zero _
  have hline2 : volume Z₂ = 0 := by
    have : Z₂ = (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[(1 / 3 : ℝ), 0] +ᵥ y) ''
        ((ℝ ∙ !₂[(1 : ℝ), -1] : Submodule ℝ _) : Set _) := by
      ext x; simp only [Z₂, mem_ofPred_eq, mem_image, SetLike.mem_coe, Submodule.mem_span_singleton,
        vadd_eq_add]
      refine ⟨fun hx ↦ ⟨(-x 1) • !₂[(1 : ℝ), -1], ⟨-x 1, rfl⟩, ?_⟩,
        fun ⟨_, ⟨a, rfl⟩, h⟩ ↦ by rw [← h]; simp⟩
      ext i; fin_cases i
      · simp; linarith
      · simp
    rw [this, Set.image_vadd, measure_vadd]; exact volume_span_singleton_zero _
  have hdiff_sub : S₂ \ S₁ ⊆ Z₀ ∪ Z₁ ∪ Z₂ := by
    rintro x ⟨hxS2, hxnot⟩
    rw [Set.mem_smul_set] at hxS2
    rcases hxS2 with ⟨y, hy, rfl⟩
    rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hy
    have h0 : 0 ≤ ((1 / 3 : ℝ) • y) 0 := by simp; linarith [hy.1.1]
    have h1 : 0 ≤ ((1 / 3 : ℝ) • y) 1 := by simp; linarith [hy.1.2]
    have h01 : ((1 / 3 : ℝ) • y) 0 + ((1 / 3 : ℝ) • y) 1 ≤ 1 / 3 := by simp; linarith [hy.2]
    by_contra hnot
    simp only [Z₀, Z₁, Z₂, mem_union, mem_ofPred_eq, not_or] at hnot
    exact hxnot ⟨lt_of_le_of_ne h0 (Ne.symm hnot.1.1),
      lt_of_le_of_ne h1 (Ne.symm hnot.1.2), lt_of_le_of_ne h01 hnot.2⟩
  have hdiff0 : volume (S₂ \ S₁) = 0 := measure_mono_null hdiff_sub (by
    rw [← nonpos_iff_eq_zero]
    calc volume (Z₀ ∪ Z₁ ∪ Z₂) ≤ volume (Z₀ ∪ Z₁) + volume Z₂ := measure_union_le _ _
      _ ≤ volume Z₀ + volume Z₁ + volume Z₂ := add_le_add_left (measure_union_le _ _) _
      _ = 0 := by rw [hline0, hline1, hline2, add_zero, add_zero])
  have hvolS2 : volume.real S₂ = 1 / 18 := by
    rw [Measure.real, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 3),
      finrank_euclideanSpace_fin, volume_fullSimplex_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hfin : volume S₂ ≠ ⊤ :=
    ((TauCeti.isCompact_fullSimplex 2).smul (1 / 3 : ℝ)).measure_lt_top.ne
  have hle1 : volume.real S₁ ≤ volume.real S₂ := ENNReal.toReal_mono hfin (measure_mono hS₁_sub)
  have hsub_union : S₂ ⊆ S₁ ∪ (S₂ \ S₁) := fun x hx ↦
    by_cases (fun h : x ∈ S₁ ↦ Or.inl h) (fun h ↦ Or.inr ⟨hx, h⟩)
  have hle2 : volume S₂ ≤ volume S₁ := by
    calc volume S₂ ≤ volume (S₁ ∪ (S₂ \ S₁)) := measure_mono hsub_union
      _ ≤ volume S₁ + volume (S₂ \ S₁) := measure_union_le _ _
      _ = volume S₁ := by rw [hdiff0, add_zero]
  have hfin1 : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hS₁_sub)
  have hle2_real : volume.real S₂ ≤ volume.real S₁ := ENNReal.toReal_mono hfin1 hle2
  linarith

/-- Equality witness for `Convex.tsintsifas_sector_ratio_sum`: on `TauCeti.fullSimplex 2` with
centroid `(1/3, 1/3)` and side-parallel normals `![(1, 0), (0, 1), (-1, -1)]`, the three
double-positive sectors have area `1/18` and the three single-positive sectors have area `1/9`,
achieving exact equality `∑ j, τ j / σ j = 3 / 2`. -/
theorem tsintsifas_witness_triangle_eq :
    let o : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3]
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1], !₂[-1, -1]]
    (∀ j : Fin 3,
      volume.real (TauCeti.fullSimplex 2 ∩ doubleSector o v j) = 1 / 18 ∧
      volume.real (TauCeti.fullSimplex 2 ∩ singleSector o v j) = 1 / 9) ∧
    ∑ j : Fin 3,
      volume.real (TauCeti.fullSimplex 2 ∩ doubleSector o v j) /
        volume.real (TauCeti.fullSimplex 2 ∩ singleSector o v j) = 3 / 2 := by
  intro o v
  let sq₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Ioo (0 : ℝ) (1 / 3) ∧ x 1 ∈ Ioo (0 : ℝ) (1 / 3)}
  let sq₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (0 : ℝ) (1 / 3) ∧ x 1 ∈ Icc (0 : ℝ) (1 / 3)}
  have hsq1_eq : sq₁ = euclFinTwoToProd ⁻¹' (Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (0 : ℝ) (1 / 3)) := by
    ext x; simp [sq₁, euclFinTwoToProd]
  have hsq2_eq : sq₂ = euclFinTwoToProd ⁻¹' (Icc (0 : ℝ) (1 / 3) ×ˢ Icc (0 : ℝ) (1 / 3)) := by
    ext x
    suffices (0 ≤ x 0 ∧ x 0 ≤ 3⁻¹) ∧ 0 ≤ x 1 ∧ x 1 ≤ 3⁻¹ ↔
        (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ x 0 ≤ 3⁻¹ ∧ x 1 ≤ 3⁻¹ by
      simpa [sq₂, euclFinTwoToProd] using this
    tauto
  have hsq1_vol : volume.real sq₁ = 1 / 9 := by
    rw [hsq1_eq, Measure.real, measurePreserving_euclFinTwoToProd.measure_preimage_emb
        euclFinTwoToProd.measurableEmbedding,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), sub_zero]
    norm_num
  have hsq2_vol : volume.real sq₂ = 1 / 9 := by
    rw [hsq2_eq, Measure.real, measurePreserving_euclFinTwoToProd.measure_preimage_emb
        euclFinTwoToProd.measurableEmbedding,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), sub_zero]
    norm_num
  have hsq2_fin : volume sq₂ ≠ ⊤ := by
    rw [hsq2_eq, measurePreserving_euclFinTwoToProd.measure_preimage_emb
        euclFinTwoToProd.measurableEmbedding,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  let L₀ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[-x 0 - x 1, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring
      invFun := fun x ↦ !₂[-x 0 - x 1, x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  let L₁ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[x 0, -x 0 - x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring
      invFun := fun x ↦ !₂[x 0, -x 0 - x 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  let A₀ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L₀.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ !₂[(1 : ℝ), 0])
  let A₁ : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L₁.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ !₂[(0 : ℝ), 1])
  have hdet_unit : ∀ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      L.toLinearMap.det = -1 → |L.toLinearMap.det| = 1 := fun L h ↦ by rw [h]; norm_num
  have hdetA₀ : |LinearMap.det A₀.linear.toLinearMap| = 1 := by
    have hlin : A₀.linear.toLinearMap = L₀.toLinearMap := by
      ext x i
      have hv := congrArg (fun y ↦ y i) (A₀.toAffineMap.map_vadd 0 x)
      simp only [vadd_eq_add, add_zero, AffineEquiv.coe_toAffineMap, A₀,
        AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, AffineEquiv.vaddConst_apply,
        map_zero, PiLp.add_apply, zero_add] at hv
      change (L₀ x) i + ![1, 0] i = (A₀.linear x) i + ![1, 0] i at hv
      exact (add_right_cancel hv).symm
    rw [hlin]
    refine hdet_unit L₀ ?_
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis L₀.toLinearMap, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    simp [b, L₀]
  have hdetA₁ : |LinearMap.det A₁.linear.toLinearMap| = 1 := by
    have hlin : A₁.linear.toLinearMap = L₁.toLinearMap := by
      ext x i
      have hv := congrArg (fun y ↦ y i) (A₁.toAffineMap.map_vadd 0 x)
      simp only [vadd_eq_add, add_zero, AffineEquiv.coe_toAffineMap, A₁,
        AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, AffineEquiv.vaddConst_apply,
        map_zero, PiLp.add_apply, zero_add] at hv
      change (L₁ x) i + ![0, 1] i = (A₁.linear x) i + ![0, 1] i at hv
      exact (add_right_cancel hv).symm
    rw [hlin]
    refine hdet_unit L₁ ?_
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis L₁.toLinearMap, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    simp [b, L₁]
  let tri₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 / 3}
  let tri₂ : Set (EuclideanSpace ℝ (Fin 2)) := (1 / 3 : ℝ) • TauCeti.fullSimplex 2
  have htri1_vol : volume.real tri₁ = 1 / 18 := volume_real_fullSimplex_sub_lines_eq
  have htri2_vol : volume.real tri₂ = 1 / 18 := by
    rw [Measure.real, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 3),
      finrank_euclideanSpace_fin, volume_fullSimplex_two, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have htri2_fin : volume tri₂ ≠ ⊤ :=
    ((TauCeti.isCompact_fullSimplex 2).smul (1 / 3 : ℝ)).measure_lt_top.ne
  have hv0_eq : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪v 0, z - o⟫ = z 0 - 1 / 3 := fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v, o, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      PiLp.sub_apply]; ring
  have hv1_eq : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪v 1, z - o⟫ = z 1 - 1 / 3 := fun z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [v, o, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      PiLp.sub_apply]; ring
  have hv2_eq : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪v 2, z - o⟫ = 2 / 3 - z 0 - z 1 := fun z ↦ by
    have hv2 : v 2 = !₂[-1, -1] := rfl
    rw [hv2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [o, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      PiLp.sub_apply]; ring
  have hsec : ∀ j : Fin 3,
      volume.real (TauCeti.fullSimplex 2 ∩ doubleSector o v j) = 1 / 18 ∧
      volume.real (TauCeti.fullSimplex 2 ∩ singleSector o v j) = 1 / 9 := by
    intro j; fin_cases j
    · constructor
      · refine volume_real_affine_sandwich (AffineEquiv.vaddConst ℝ !₂[(0 : ℝ), 1 / 3])
          (by simp) ?_ ?_ htri2_fin htri1_vol htri2_vol
        · rintro _ ⟨x, ⟨hx0, hx1, hx01⟩, rfl⟩
          refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
            by simp [Fin.sum_univ_two]; linarith⟩, ?_⟩
          rw [mem_doubleSector_iff]
          change ⟪v 0, _ - o⟫ < 0 ∧ 0 < ⟪v 1, _ - o⟫ ∧ 0 < ⟪v 2, _ - o⟫
          rw [hv0_eq, hv1_eq, hv2_eq]
          simp only [AffineEquiv.vaddConst_apply, vadd_eq_add, PiLp.add_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith, by linarith, by linarith⟩
        · rintro y ⟨hyK, hyd⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hyK
          rw [mem_doubleSector_iff] at hyd
          change ⟪v 0, y - o⟫ < 0 ∧ 0 < ⟪v 1, y - o⟫ ∧ 0 < ⟪v 2, y - o⟫ at hyd
          rw [hv0_eq, hv1_eq, hv2_eq] at hyd
          refine ⟨y - !₂[(0 : ℝ), 1 / 3], ⟨(3 : ℝ) • (y - !₂[(0 : ℝ), 1 / 3]), ?_, by
            simp [smul_smul]⟩, by simp [vadd_eq_add]⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨⟨by linarith [hyK.1.1], by linarith [hyd.2.1]⟩, by linarith [hyd.2.2]⟩
      · refine volume_real_affine_sandwich A₀ hdetA₀ ?_ ?_ hsq2_fin hsq1_vol hsq2_vol
        · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
          have hy0 : (A₀ x) 0 = 1 - x 0 - x 1 := by simp [A₀, L₀, vadd_eq_add]; ring
          have hy1 : (A₀ x) 1 = x 1 := by simp [A₀, L₀, vadd_eq_add]
          refine ⟨?_, ?_⟩
          · rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two, hy0, hy1]
            exact ⟨⟨by linarith [hx0.2, hx1.2], hx1.1.le⟩, by linarith [hx0.1]⟩
          · rw [mem_singleSector_iff]
            change 0 < ⟪v 0, A₀ x - o⟫ ∧ ⟪v 1, A₀ x - o⟫ < 0 ∧ ⟪v 2, A₀ x - o⟫ < 0
            rw [hv0_eq, hv1_eq, hv2_eq, hy0, hy1]
            exact ⟨by linarith [hx0.2, hx1.2], by linarith [hx1.2], by linarith [hx0.2]⟩
        · rintro y ⟨hyK, hys⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hyK
          rw [mem_singleSector_iff] at hys
          change 0 < ⟪v 0, y - o⟫ ∧ ⟪v 1, y - o⟫ < 0 ∧ ⟪v 2, y - o⟫ < 0 at hys
          rw [hv0_eq, hv1_eq, hv2_eq] at hys
          refine ⟨!₂[1 - y 0 - y 1, y 1], ?_, by
            ext i; fin_cases i <;> simp [A₀, L₀, vadd_eq_add]⟩
          simp only [sq₂, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          exact ⟨⟨by linarith [hyK.2], by linarith [hys.2.2]⟩,
            ⟨hyK.1.2, by linarith [hys.2.1]⟩⟩
    · constructor
      · refine volume_real_affine_sandwich (AffineEquiv.vaddConst ℝ !₂[(1 / 3 : ℝ), 0])
          (by simp) ?_ ?_ htri2_fin htri1_vol htri2_vol
        · rintro _ ⟨x, ⟨hx0, hx1, hx01⟩, rfl⟩
          refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
            by simp [Fin.sum_univ_two]; linarith⟩, ?_⟩
          rw [mem_doubleSector_iff]
          change ⟪v 1, _ - o⟫ < 0 ∧ 0 < ⟪v 2, _ - o⟫ ∧ 0 < ⟪v 0, _ - o⟫
          rw [hv0_eq, hv1_eq, hv2_eq]
          simp only [AffineEquiv.vaddConst_apply, vadd_eq_add, PiLp.add_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith, by linarith, by linarith⟩
        · rintro y ⟨hyK, hyd⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hyK
          rw [mem_doubleSector_iff] at hyd
          change ⟪v 1, y - o⟫ < 0 ∧ 0 < ⟪v 2, y - o⟫ ∧ 0 < ⟪v 0, y - o⟫ at hyd
          rw [hv0_eq, hv1_eq, hv2_eq] at hyd
          refine ⟨y - !₂[(1 / 3 : ℝ), 0], ⟨(3 : ℝ) • (y - !₂[(1 / 3 : ℝ), 0]), ?_, by
            simp [smul_smul]⟩, by simp [vadd_eq_add]⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨⟨by linarith [hyd.2.2], by linarith [hyK.1.2]⟩, by linarith [hyd.2.1]⟩
      · refine volume_real_affine_sandwich A₁ hdetA₁ ?_ ?_ hsq2_fin hsq1_vol hsq2_vol
        · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
          have hy0 : (A₁ x) 0 = x 0 := by simp [A₁, L₁, vadd_eq_add]
          have hy1 : (A₁ x) 1 = 1 - x 0 - x 1 := by simp [A₁, L₁, vadd_eq_add]; ring
          refine ⟨?_, ?_⟩
          · rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two, hy0, hy1]
            exact ⟨⟨hx0.1.le, by linarith [hx0.2, hx1.2]⟩, by linarith [hx1.1]⟩
          · rw [mem_singleSector_iff]
            change 0 < ⟪v 1, A₁ x - o⟫ ∧ ⟪v 2, A₁ x - o⟫ < 0 ∧ ⟪v 0, A₁ x - o⟫ < 0
            rw [hv0_eq, hv1_eq, hv2_eq, hy0, hy1]
            exact ⟨by linarith [hx0.2, hx1.2], by linarith [hx1.2], by linarith [hx0.2]⟩
        · rintro y ⟨hyK, hys⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hyK
          rw [mem_singleSector_iff] at hys
          change 0 < ⟪v 1, y - o⟫ ∧ ⟪v 2, y - o⟫ < 0 ∧ ⟪v 0, y - o⟫ < 0 at hys
          rw [hv0_eq, hv1_eq, hv2_eq] at hys
          refine ⟨!₂[y 0, 1 - y 0 - y 1], ?_, by
            ext i; fin_cases i <;> simp [A₁, L₁, vadd_eq_add]; ring⟩
          simp only [sq₂, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          exact ⟨⟨hyK.1.1, by linarith [hys.2.2]⟩,
            ⟨by linarith [hyK.2], by linarith [hys.2.1]⟩⟩
    · constructor
      · refine volume_real_affine_sandwich (AffineEquiv.vaddConst ℝ !₂[(1 / 3 : ℝ), 1 / 3])
          (by simp) ?_ ?_ htri2_fin htri1_vol htri2_vol
        · rintro _ ⟨x, ⟨hx0, hx1, hx01⟩, rfl⟩
          refine ⟨TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
            by simp [Fin.sum_univ_two]; linarith⟩, ?_⟩
          rw [mem_doubleSector_iff]
          change ⟪v 2, _ - o⟫ < 0 ∧ 0 < ⟪v 0, _ - o⟫ ∧ 0 < ⟪v 1, _ - o⟫
          rw [hv0_eq, hv1_eq, hv2_eq]
          simp only [AffineEquiv.vaddConst_apply, vadd_eq_add, PiLp.add_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨by linarith, by linarith, by linarith⟩
        · rintro y ⟨hyK, hyd⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hyK
          rw [mem_doubleSector_iff] at hyd
          change ⟪v 2, y - o⟫ < 0 ∧ 0 < ⟪v 0, y - o⟫ ∧ 0 < ⟪v 1, y - o⟫ at hyd
          rw [hv0_eq, hv1_eq, hv2_eq] at hyd
          refine ⟨y - !₂[(1 / 3 : ℝ), 1 / 3], ⟨(3 : ℝ) • (y - !₂[(1 / 3 : ℝ), 1 / 3]), ?_, by
            simp [smul_smul]⟩, by simp [vadd_eq_add]⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨⟨by linarith [hyd.2.1], by linarith [hyd.2.2]⟩, by linarith [hyK.2]⟩
      · refine volume_real_affine_sandwich (AffineEquiv.refl ℝ _) (by simp)
          ?_ ?_ hsq2_fin hsq1_vol hsq2_vol
        · rintro _ ⟨x, hx, rfl⟩
          change x ∈ TauCeti.fullSimplex 2 ∩ singleSector o v 2
          refine ⟨?_, ?_⟩
          · rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
            exact ⟨⟨hx.1.1.le, hx.2.1.le⟩, by linarith [hx.1.2, hx.2.2]⟩
          · rw [mem_singleSector_iff]
            change 0 < ⟪v 2, x - o⟫ ∧ ⟪v 0, x - o⟫ < 0 ∧ ⟪v 1, x - o⟫ < 0
            rw [hv0_eq, hv1_eq, hv2_eq]
            exact ⟨by linarith [hx.1.2, hx.2.2], by linarith [hx.1.2], by linarith [hx.2.2]⟩
        · rintro y ⟨hyK, hys⟩
          rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two] at hyK
          rw [mem_singleSector_iff] at hys
          change 0 < ⟪v 2, y - o⟫ ∧ ⟪v 0, y - o⟫ < 0 ∧ ⟪v 1, y - o⟫ < 0 at hys
          rw [hv0_eq, hv1_eq, hv2_eq] at hys
          exact ⟨y, ⟨⟨hyK.1.1, by linarith [hys.2.1]⟩, ⟨hyK.1.2, by linarith [hys.2.2]⟩⟩, rfl⟩
  refine ⟨hsec, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, (hsec 0).1, (hsec 0).2, (hsec 1).1, (hsec 1).2, (hsec 2).1, (hsec 2).2]
  norm_num

/-- Non-vacuity witness on the closed unit disk `Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`
with basepoint `0` and normals `!₂[-1, 0], !₂[0, -1], !₂[1, 1]`. -/
theorem tsintsifas_witness_unitBall :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1, 0], !₂[0, -1], !₂[1, 1]]
    (∀ j : Fin 3, 0 < volume.real (K ∩ singleSector 0 v j) ∧
      0 < volume.real (K ∩ doubleSector 0 v j)) ∧
    3 / 2 ≤ ∑ j : Fin 3,
      volume.real (K ∩ doubleSector 0 v j) / volume.real (K ∩ singleSector 0 v j) := by
  intro K v
  have hli : LinearIndependent ℝ ![v 0, v 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hg
    fin_cases i
    · simpa [Fin.sum_univ_two, v] using h0
    · simpa [Fin.sum_univ_two, v] using h1
  have ho : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  have hsum : (1 : ℝ) • v 0 + (1 : ℝ) • v 1 + (1 : ℝ) • v 2 = 0 := by
    ext i; fin_cases i <;> simp [v]
  exact tsintsifas_sector_ratio_sum finrank_euclideanSpace_fin (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) ho (c := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hsum hli

end Witnesses

end Convex

namespace ConvexBody

/-- `ConvexBody` dot-notation version of `Convex.tsintsifas_sector_ratio_sum`. -/
theorem tsintsifas_sector_ratio_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : ConvexBody E) (hrank : Module.finrank ℝ E = 2) {o : E} (ho : o ∈ interior (A : Set E))
    {v : Fin 3 → E} {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hsum : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0) (hli : LinearIndependent ℝ ![v 0, v 1]) :
    (∀ j : Fin 3, 0 < volume.real ((A : Set E) ∩ Convex.singleSector o v j) ∧
      0 < volume.real ((A : Set E) ∩ Convex.doubleSector o v j)) ∧
    3 / 2 ≤ ∑ j : Fin 3,
      volume.real ((A : Set E) ∩ Convex.doubleSector o v j) /
        volume.real ((A : Set E) ∩ Convex.singleSector o v j) :=
  Convex.tsintsifas_sector_ratio_sum hrank A.convex A.isCompact ho hc hsum hli

end ConvexBody
