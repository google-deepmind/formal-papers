module

public import PaperLib.Combinatorics.SimpleGraph.OuterString.Basic
public import Mathlib.Analysis.Convex.Segment
public import TauCeti.Geometry.Sphere.Circle

import Mathlib.Tactic.FinCases
import TauCeti.Topology.Circle.Arc

/-!
# Half-Plane Box-to-Disk Embeddings and Polygonal Proper Crossings

Reusable planar homeomorphism and piecewise-linear geometry toolkit on `EuclideanSpace ℝ (Fin 2)`
for lifting box embeddings to outer-string / outer-`k`-string representations and verifying
transverse proper crossings of segments and polygonal paths.

## Main definitions

* `PaperLib.SimpleGraph.linfNorm2`: $\ell^\infty$ norm on `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.SimpleGraph.squareToDisk`: radial plane homeomorphism sending `[-1, 1]^2` onto the
  closed unit disk and `(-1, 1)^2` onto the open unit ball.
* `PaperLib.SimpleGraph.unitVecToCircle`: conversion of unit vectors in `EuclideanSpace ℝ (Fin 2)`
  to `Circle`.
* `PaperLib.SimpleGraph.boxToSquare`, `PaperLib.SimpleGraph.boxToDisk`: affine box-to-square and
  composite box-to-disk plane homeomorphisms.
* `PaperLib.SimpleGraph.segParam`, `PaperLib.SimpleGraph.polygonalPath`: linear segment and
  uniform-speed piecewise-linear polygonal path parametrizations.
* `PaperLib.SimpleGraph.det2d`, `PaperLib.SimpleGraph.orient2d`: planar $2 \times 2$ determinant
  and signed orientation predicates.

## Main results

* `PaperLib.SimpleGraph.weightedCrossingCount_symm`,
  `PaperLib.SimpleGraph.weightedCrossingCount_eq_one_of_singleton_proper`,
  `PaperLib.SimpleGraph.weightedCrossingCount_le_one_of_subsingleton_proper`: symmetry and `≤ 1`
  crossing bounds for `weightedCrossingCount`.
* `PaperLib.SimpleGraph.norm_squareToDisk_le_one_iff`,
  `PaperLib.SimpleGraph.norm_squareToDisk_lt_one_iff`,
  `PaperLib.SimpleGraph.circle_squareToDisk_bottom_triple`,
  `PaperLib.SimpleGraph.norm_boxToDisk_bottom`, `PaperLib.SimpleGraph.norm_boxToDisk_lt_one`,
  `PaperLib.SimpleGraph.circle_boxToDisk_bottom_triple`: disk-membership and counterclockwise
  boundary-order properties.
* `PaperLib.SimpleGraph.isOuterStringGraph_of_box_curves`,
  `PaperLib.SimpleGraph.isOuterKStringGraph_of_box_curves`,
  `PaperLib.SimpleGraph.isOuterKStringGraph_one_of_box_curves`: lifting box-embedded curves to
  outer-string and outer-`k`-string graphs.
* `PaperLib.SimpleGraph.continuous_polygonalPath`, `PaperLib.SimpleGraph.range_polygonalPath`,
  `PaperLib.SimpleGraph.injective_polygonalPath`: basic polygonal path properties.
* `PaperLib.SimpleGraph.segParam_inter_unique`,
  `PaperLib.SimpleGraph.isProperCrossing_segment_transverse_on_open`,
  `PaperLib.SimpleGraph.isProperCrossing_segment_transverse`,
  `PaperLib.SimpleGraph.isProperCrossing_segment_of_orient2d`,
  `PaperLib.SimpleGraph.isProperCrossing_polygonalPath`: transverse proper-crossing criteria.
* `PaperLib.SimpleGraph.squareToDisk_south`,
  `PaperLib.SimpleGraph.not_squareToDisk_bottom_triple_reversed`: boundary geometry witnesses.

## References

* J. Kratochvíl, *String graphs. I. The number of critical nonstring graphs is infinite*,
  J. Combin. Theory Ser. B 52 (1991), 53–66. DOI: `10.1016/0095-8956(91)90090-7`.
* J. Kratochvíl, *String graphs. II. Recognizing string graphs is NP-hard*,
  J. Combin. Theory Ser. B 52 (1991), 67–78. DOI: `10.1016/0095-8956(91)90091-w`.
* M. M. Sysło, *Characterizations of outerplanar graphs*, Discrete Math. 26 (1979), 47–53.
  DOI: `10.1016/0012-365x(79)90060-8`.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002. DOI: `10.1007/978-1-4613-0039-7`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Symmetry of `weightedCrossingCount` in its two planar sets. -/
theorem weightedCrossingCount_symm (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    weightedCrossingCount C₁ C₂ = weightedCrossingCount C₂ C₁ := by
  rw [weightedCrossingCount_def, weightedCrossingCount_def]
  congr 1; · congr 1; exact Set.ext fun _ ↦
      ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨b, a⟩, c.symm⟩, fun ⟨⟨b, a⟩, c⟩ ↦ ⟨⟨a, b⟩, c.symm⟩⟩
  · congr 2; exact Set.ext fun _ ↦
      ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨b, a⟩, (c ·.symm)⟩, fun ⟨⟨b, a⟩, c⟩ ↦ ⟨⟨a, b⟩, (c ·.symm)⟩⟩

/-- If `C₁ ∩ C₂ = {p}` and `IsProperCrossing C₁ C₂ p`, then `weightedCrossingCount C₁ C₂ = 1`. -/
theorem weightedCrossingCount_eq_one_of_singleton_proper
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (heq : C₁ ∩ C₂ = {p}) (hcross : IsProperCrossing C₁ C₂ p) :
    weightedCrossingCount C₁ C₂ = 1 := by
  have hp : {q ∈ C₁ ∩ C₂ | IsProperCrossing C₁ C₂ q} = {p} := by
    ext q; rw [Set.mem_ofPred_eq, heq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hcross⟩⟩
  have ht : {q ∈ C₁ ∩ C₂ | ¬ IsProperCrossing C₁ C₂ q} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hm, hnp⟩ ↦
      hnp ((Set.mem_singleton_iff.mp (heq ▸ hm)) ▸ hcross)
  rw [weightedCrossingCount_def, hp, ht, Set.encard_singleton, Set.encard_empty, mul_zero, add_zero]

/-- If `C₁ ∩ C₂` is subsingleton and every point of `C₁ ∩ C₂` is a proper crossing, then
`weightedCrossingCount C₁ C₂ ≤ 1`. -/
theorem weightedCrossingCount_le_one_of_subsingleton_proper
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : (C₁ ∩ C₂).Subsingleton)
    (hcross : ∀ p ∈ C₁ ∩ C₂, IsProperCrossing C₁ C₂ p) : weightedCrossingCount C₁ C₂ ≤ 1 := by
  rcases hsub.eq_empty_or_singleton with hemp | ⟨p, hp⟩
  · rw [weightedCrossingCount_eq_zero_iff.mpr hemp]; exact zero_le
  · rw [weightedCrossingCount_eq_one_of_singleton_proper hp (hcross p (hp ▸ Set.mem_singleton p))]

/-- The $\ell^\infty$ norm `max |x₀| |x₁|` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def linfNorm2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max |x.ofLp 0| |x.ofLp 1|

lemma linfNorm2_def (x : EuclideanSpace ℝ (Fin 2)) : linfNorm2 x = max |x.ofLp 0| |x.ofLp 1| := rfl

@[simp, grind =] lemma linfNorm2_zero : linfNorm2 0 = 0 := by simp [linfNorm2]

lemma linfNorm2_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ linfNorm2 x :=
  le_max_of_le_left (abs_nonneg _)

lemma linfNorm2_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} : linfNorm2 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ linfNorm2_zero⟩
  ext i; fin_cases i
  · exact abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans_eq h) (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans_eq h) (abs_nonneg _))

lemma linfNorm2_pos_iff {x : EuclideanSpace ℝ (Fin 2)} : 0 < linfNorm2 x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, linfNorm2_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨linfNorm2_nonneg x, h⟩⟩

lemma linfNorm2_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linfNorm2 (c • x) = |c| * linfNorm2 x := by
  simp only [linfNorm2, PiLp.smul_apply, smul_eq_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

lemma linfNorm2_le_norm (x : EuclideanSpace ℝ (Fin 2)) : linfNorm2 x ≤ ‖x‖ :=
  max_le (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1)

lemma norm_le_sqrt_two_mul_linfNorm2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ Real.sqrt 2 * linfNorm2 x := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * linfNorm2 x) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), mul_pow,
      Real.sq_sqrt zero_le_two]; simp only [Real.norm_eq_abs, linfNorm2]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (le_max_left |x.ofLp 0| |x.ofLp 1|) 2,
      pow_le_pow_left₀ (abs_nonneg _) (le_max_right |x.ofLp 0| |x.ofLp 1|) 2]
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg 2) (linfNorm2_nonneg x)]

@[continuity, fun_prop] lemma continuous_linfNorm2 : Continuous linfNorm2 :=
  (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).max
    (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))

private lemma norm_radial_sq_to_disk (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(linfNorm2 x / ‖x‖) • x‖ = linfNorm2 x := by
  by_cases hx : x = 0; · subst hx; simp
  have hn := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (linfNorm2_nonneg x) hn.le),
    div_mul_cancel₀ _ hn.ne']

private lemma linfNorm2_radial_disk_to_sq (y : EuclideanSpace ℝ (Fin 2)) :
    linfNorm2 ((‖y‖ / linfNorm2 y) • y) = ‖y‖ := by
  by_cases hy : y = 0; · subst hy; simp
  have hl := linfNorm2_pos_iff.mpr hy
  rw [linfNorm2_smul, abs_of_nonneg (div_nonneg (norm_nonneg y) hl.le), div_mul_cancel₀ _ hl.ne']

/-- Global radial plane homeomorphism `squareToDisk : ℝ² ≃ₜ ℝ²` sending each ray
$x \mapsto (\max(|x_0|, |x_1|) / \|x\|_2) x$ (with $0 \mapsto 0$), mapping $[-1, 1]^2$ onto the
closed unit disk and $(-1, 1)^2$ onto the open unit ball. -/
@[expose] noncomputable def squareToDisk :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := (linfNorm2 x / ‖x‖) • x
  invFun y := (‖y‖ / linfNorm2 y) • y
  left_inv x := by
    by_cases hx : x = 0; · subst hx; simp
    dsimp only; have hn := norm_pos_iff.mpr hx; have hl := linfNorm2_pos_iff.mpr hx
    rw [norm_radial_sq_to_disk, linfNorm2_smul, abs_of_pos (div_pos hl hn), smul_smul,
      show linfNorm2 x / (linfNorm2 x / ‖x‖ * linfNorm2 x) * (linfNorm2 x / ‖x‖) = 1 by
        have := hn.ne'; have := hl.ne'; field_simp, one_smul]
  right_inv y := by
    by_cases hy : y = 0; · subst hy; simp
    dsimp only; have hn := norm_pos_iff.mpr hy; have hl := linfNorm2_pos_iff.mpr hy
    rw [linfNorm2_radial_disk_to_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hn hl),
      smul_smul, show ‖y‖ / (‖y‖ / linfNorm2 y * ‖y‖) * (‖y‖ / linfNorm2 y) = 1 by
        have := hn.ne'; have := hl.ne'; field_simp, one_smul]
  continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x = 0
    · subst hx; refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
      simp only [linfNorm2_zero, norm_zero, div_zero, zero_smul, dist_zero_right,
        norm_radial_sq_to_disk]
      exact (linfNorm2_le_norm y).trans_lt (by simpa [dist_zero_right] using hy)
    · exact (continuous_linfNorm2.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
  continuous_invFun := continuous_iff_continuousAt.mpr fun y ↦ by
    by_cases hy : y = 0
    · subst hy; refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      refine ⟨ε / Real.sqrt 2, div_pos hε hs2, fun z hz ↦ ?_⟩
      simp only [norm_zero, linfNorm2_zero, div_zero, zero_smul, dist_zero_right]
      by_cases hz0 : z = 0; · subst hz0; simpa using hε
      have hl := linfNorm2_pos_iff.mpr hz0
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg z) hl.le)]
      exact ((mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mpr (norm_le_sqrt_two_mul_linfNorm2 z))
        (norm_nonneg z)).trans_lt (mul_lt_mul_of_pos_left
          (by simpa [dist_zero_right] using hz) hs2)).trans_eq (mul_div_cancel₀ ε hs2.ne')
    · exact (continuous_norm.continuousAt.div continuous_linfNorm2.continuousAt
        (linfNorm2_eq_zero_iff.not.mpr hy)).smul continuousAt_id

lemma squareToDisk_apply (x : EuclideanSpace ℝ (Fin 2)) :
    squareToDisk x = (linfNorm2 x / ‖x‖) • x := rfl

lemma squareToDisk_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    squareToDisk.symm y = (‖y‖ / linfNorm2 y) • y := rfl

@[simp, grind =] lemma squareToDisk_zero : squareToDisk 0 = 0 := by simp [squareToDisk_apply]

@[simp, grind =] lemma norm_squareToDisk (x : EuclideanSpace ℝ (Fin 2)) :
    ‖squareToDisk x‖ = max |x.ofLp 0| |x.ofLp 1| := norm_radial_sq_to_disk x

@[simp, grind =] lemma linfNorm2_squareToDisk_symm (y : EuclideanSpace ℝ (Fin 2)) :
    linfNorm2 (squareToDisk.symm y) = ‖y‖ := linfNorm2_radial_disk_to_sq y

/-- `squareToDisk` maps `[-1, 1]^2` onto the closed Euclidean unit disk `‖·‖ ≤ 1`. -/
theorem norm_squareToDisk_le_one_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ‖squareToDisk x‖ ≤ 1 ↔ x.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [norm_squareToDisk, max_le_iff, abs_le, abs_le, Set.mem_Icc, Set.mem_Icc]

/-- `squareToDisk` maps `(-1, 1)^2` onto the open Euclidean unit ball `‖·‖ < 1`. -/
theorem norm_squareToDisk_lt_one_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ‖squareToDisk x‖ < 1 ↔ x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [norm_squareToDisk, max_lt_iff, abs_lt, abs_lt, Set.mem_Ioo, Set.mem_Ioo]

/-- On the bottom edge `[-1, 1] × {-1}`, `squareToDisk` lands on the unit sphere `‖·‖ = 1`. -/
theorem norm_squareToDisk_bottom {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖squareToDisk (WithLp.toLp 2 ![x, -1])‖ = 1 := by
  rw [norm_squareToDisk]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg, abs_one]
  exact max_eq_right (abs_le.mpr hx)

/-- Conversion of a unit vector `v ∈ EuclideanSpace ℝ (Fin 2)` (`‖v‖ = 1`) to `Circle`. -/
@[expose] noncomputable def unitVecToCircle (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    Circle :=
  TauCeti.EuclideanSpace.sphereHomeomorphCircle ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩

@[simp, grind =] lemma unitVecToCircle_coe (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    (unitVecToCircle v hv : ℂ) = Complex.orthonormalBasisOneI.repr.symm v :=
  TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply _

/-- Exact angle of `squareToDisk ![x, -1]` on `Circle`: `Circle.exp (arctan x - π / 2)`. -/
theorem unitVecToCircle_squareToDisk_bottom {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    unitVecToCircle (squareToDisk (WithLp.toLp 2 ![x, -1])) (norm_squareToDisk_bottom hx) =
      Circle.exp (Real.arctan x - Real.pi / 2) := by
  apply Subtype.ext
  have hlinf : linfNorm2 (WithLp.toLp 2 ![x, -1]) = 1 := by
    rw [linfNorm2_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg, abs_one]
    exact max_eq_right (abs_le.mpr hx)
  have hnorm : ‖WithLp.toLp 2 ![x, (-1 : ℝ)]‖ = Real.sqrt (1 + x ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq, one_pow]
    ring_nf
  have hsq : squareToDisk (WithLp.toLp 2 ![x, -1]) =
      WithLp.toLp 2 ![x / Real.sqrt (1 + x ^ 2), -(1 / Real.sqrt (1 + x ^ 2))] := by
    rw [squareToDisk_apply, hlinf, hnorm]; ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  rw [unitVecToCircle_coe, hsq, Circle.coe_exp]
  exact Complex.ext
    (by
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two, Real.sin_arctan]
      simp [Complex.orthonormalBasisOneI])
    (by
      rw [Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, Real.cos_arctan]
      simp [Complex.orthonormalBasisOneI])

/-- Increasing points `x₁ < x₂ < x₃` on `[-1, 1] × {-1}` map under `squareToDisk` to a strict
counterclockwise cyclic triple on `Circle`. -/
theorem circle_squareToDisk_bottom_triple {x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hx₃ : x₃ ∈ Set.Icc (-1 : ℝ) 1) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    Circle.IsStrictCyclicTriple
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![x₁, -1])) (norm_squareToDisk_bottom hx₁))
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![x₂, -1])) (norm_squareToDisk_bottom hx₂))
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![x₃, -1]))
        (norm_squareToDisk_bottom hx₃)) := by
  have hdiff {a b : ℝ} (h0 : 0 ≤ b - a) (h2 : b - a < 2 * Real.pi) :
      Circle.angleDiff (Circle.exp a) (Circle.exp b) = b - a :=
    Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨Circle.angleDiff_nonneg _ _, Circle.angleDiff_lt_two_pi _ _⟩ ⟨h0, h2⟩
      (mul_right_cancel <| by rw [Circle.exp_angleDiff_mul, ← Circle.exp_add, sub_add_cancel])
  rw [unitVecToCircle_squareToDisk_bottom hx₁, unitVecToCircle_squareToDisk_bottom hx₂,
    unitVecToCircle_squareToDisk_bottom hx₃, Circle.isStrictCyclicTriple_iff_angleDiff_lt]
  have := Real.arctan_strictMono h12; have := Real.arctan_strictMono h23
  have := Real.neg_pi_div_two_lt_arctan x₁; have := Real.arctan_lt_pi_div_two x₃
  rw [hdiff (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    hdiff (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  exact ⟨by linarith, by linarith⟩

/-- Global affine homeomorphism `boxToSquare a b H hab hH : ℝ² ≃ₜ ℝ²` sending `[a, b] × [0, H]`
bijectively onto `[-1, 1] × [-1, 1]`. -/
@[expose] noncomputable def boxToSquare (a b H : ℝ) (hab : a < b) (hH : 0 < H) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![2 * (p.ofLp 0 - a) / (b - a) - 1, 2 * p.ofLp 1 / H - 1]
  invFun q := WithLp.toLp 2 ![a + (q.ofLp 0 + 1) * (b - a) / 2, (q.ofLp 1 + 1) * H / 2]
  left_inv p := by
    have := (sub_pos.mpr hab).ne'; have := hH.ne'
    ext i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp; ring)
  right_inv q := by
    have := (sub_pos.mpr hab).ne'; have := hH.ne'
    ext i; fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp; ring)
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ by fin_cases i <;> fun_prop

lemma boxToSquare_apply (a b H : ℝ) (hab : a < b) (hH : 0 < H) (p : EuclideanSpace ℝ (Fin 2)) :
    boxToSquare a b H hab hH p =
      WithLp.toLp 2 ![2 * (p.ofLp 0 - a) / (b - a) - 1, 2 * p.ofLp 1 / H - 1] := rfl

lemma boxToSquare_symm_apply (a b H : ℝ) (hab : a < b) (hH : 0 < H)
    (q : EuclideanSpace ℝ (Fin 2)) : (boxToSquare a b H hab hH).symm q =
      WithLp.toLp 2 ![a + (q.ofLp 0 + 1) * (b - a) / 2, (q.ofLp 1 + 1) * H / 2] := rfl

/-- Global plane homeomorphism `boxToDisk a b H hab hH : ℝ² ≃ₜ ℝ²` sending `[a, b] × [0, H]` onto
the closed unit disk, `(a, b) × (0, H)` onto the open unit ball, and `[a, b] × {0}` monotonically
counterclockwise into `Circle`. -/
@[expose] noncomputable def boxToDisk (a b H : ℝ) (hab : a < b) (hH : 0 < H) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (boxToSquare a b H hab hH).trans squareToDisk

lemma boxToDisk_def (a b H : ℝ) (hab : a < b) (hH : 0 < H) :
    boxToDisk a b H hab hH = (boxToSquare a b H hab hH).trans squareToDisk := rfl

lemma boxToDisk_apply (a b H : ℝ) (hab : a < b) (hH : 0 < H) (p : EuclideanSpace ℝ (Fin 2)) :
    boxToDisk a b H hab hH p = squareToDisk (boxToSquare a b H hab hH p) := rfl

private lemma affineCoord_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    2 * (x - a) / (b - a) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd := sub_pos.mpr hab
  exact ⟨by linarith [div_nonneg (by linarith [hx.1] : 0 ≤ 2 * (x - a)) hd.le],
    by linarith [(div_le_iff₀ hd).mpr (by linarith [hx.2] : 2 * (x - a) ≤ 2 * (b - a))]⟩

private lemma affineCoord_mem_Ioo {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Ioo a b) :
    2 * (x - a) / (b - a) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hd := sub_pos.mpr hab
  exact ⟨by linarith [div_pos (by linarith [hx.1] : 0 < 2 * (x - a)) hd],
    by linarith [(div_lt_iff₀ hd).mpr (by linarith [hx.2] : 2 * (x - a) < 2 * (b - a))]⟩

/-- Points on `[a, b] × {0}` map under `boxToDisk` to the unit circle `‖·‖ = 1`. -/
theorem norm_boxToDisk_bottom {a b H : ℝ} (hab : a < b) (hH : 0 < H)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : p.ofLp 0 ∈ Set.Icc a b) (hy : p.ofLp 1 = 0) :
    ‖boxToDisk a b H hab hH p‖ = 1 := by
  rw [boxToDisk_apply, boxToSquare_apply,
    show WithLp.toLp 2 ![2 * (p.ofLp 0 - a) / (b - a) - 1, 2 * p.ofLp 1 / H - 1] =
      WithLp.toLp 2 ![2 * (p.ofLp 0 - a) / (b - a) - 1, -1] by ext i; fin_cases i <;> simp [hy]]
  exact norm_squareToDisk_bottom (affineCoord_mem_Icc hab hx)

/-- Interior box points `(a, b) × (0, H)` map under `boxToDisk` to the open unit ball `‖·‖ < 1`. -/
theorem norm_boxToDisk_lt_one {a b H : ℝ} (hab : a < b) (hH : 0 < H)
    {p : EuclideanSpace ℝ (Fin 2)} (hx : p.ofLp 0 ∈ Set.Ioo a b) (hy : p.ofLp 1 ∈ Set.Ioo 0 H) :
    ‖boxToDisk a b H hab hH p‖ < 1 := by
  rw [boxToDisk_apply, norm_squareToDisk_lt_one_iff, boxToSquare_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨affineCoord_mem_Ioo hab hx, by simpa using affineCoord_mem_Ioo hH hy⟩

/-- Increasing points `x₁ < x₂ < x₃` in `[a, b]` on `y = 0` map under `boxToDisk` to a strict
counterclockwise cyclic triple on `Circle`. -/
theorem circle_boxToDisk_bottom_triple {a b H : ℝ} (hab : a < b) (hH : 0 < H)
    {x₁ x₂ x₃ : ℝ} (hx₁ : x₁ ∈ Set.Icc a b) (hx₂ : x₂ ∈ Set.Icc a b) (hx₃ : x₃ ∈ Set.Icc a b)
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    Circle.IsStrictCyclicTriple
      (unitVecToCircle (boxToDisk a b H hab hH (WithLp.toLp 2 ![x₁, 0]))
        (norm_boxToDisk_bottom hab hH (by simpa using hx₁) (by simp)))
      (unitVecToCircle (boxToDisk a b H hab hH (WithLp.toLp 2 ![x₂, 0]))
        (norm_boxToDisk_bottom hab hH (by simpa using hx₂) (by simp)))
      (unitVecToCircle (boxToDisk a b H hab hH (WithLp.toLp 2 ![x₃, 0]))
        (norm_boxToDisk_bottom hab hH (by simpa using hx₃) (by simp))) := by
  have heq (x : ℝ) (hx : x ∈ Set.Icc a b) :
      unitVecToCircle (boxToDisk a b H hab hH (WithLp.toLp 2 ![x, 0]))
        (norm_boxToDisk_bottom hab hH (by simpa using hx) (by simp)) =
      unitVecToCircle (squareToDisk (WithLp.toLp 2 ![2 * (x - a) / (b - a) - 1, -1]))
        (norm_squareToDisk_bottom (affineCoord_mem_Icc hab hx)) := by
    apply Subtype.ext; rw [unitVecToCircle_coe, unitVecToCircle_coe]; congr 1
    rw [boxToDisk_apply, boxToSquare_apply]; congr 1; ext i; fin_cases i <;> simp
  rw [heq x₁ hx₁, heq x₂ hx₂, heq x₃ hx₃]; have hd := sub_pos.mpr hab
  exact circle_squareToDisk_bottom_triple (affineCoord_mem_Icc hab hx₁)
    (affineCoord_mem_Icc hab hx₂) (affineCoord_mem_Icc hab hx₃)
    (by linarith [div_lt_div_of_pos_right (show 2 * (x₁ - a) < 2 * (x₂ - a) by linarith) hd])
    (by linarith [div_lt_div_of_pos_right (show 2 * (x₂ - a) < 2 * (x₃ - a) by linarith) hd])

private lemma range_comp_homeo (φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (f : unitInterval → EuclideanSpace ℝ (Fin 2)) :
    Set.range (fun t ↦ φ (f t)) = φ '' Set.range f := by ext x; simp

private lemma inter_nonempty_comp_homeo (φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (f g : unitInterval → EuclideanSpace ℝ (Fin 2)) :
    (Set.range f ∩ Set.range g).Nonempty ↔
      (Set.range (fun t ↦ φ (f t)) ∩ Set.range (fun t ↦ φ (g t))).Nonempty := by
  rw [range_comp_homeo, range_comp_homeo, ← Set.image_inter φ.injective]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨φ x, x, hx, rfl⟩, fun ⟨_, x, hx, _⟩ ↦ ⟨x, hx⟩⟩

/-- Lifting grounded curves inside the box `[a, b] × [0, H)` to `SimpleGraph.IsOuterStringGraph`. -/
theorem isOuterStringGraph_of_box_curves {V : Type*} {G : SimpleGraph V}
    {a b H : ℝ} (hab : a < b) (hH : 0 < H) (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2))
    (hγ : ∀ v, Continuous (γ v) ∧ Function.Injective (γ v))
    (hanc : ∀ v, (γ v 0).ofLp 0 ∈ Set.Icc a b ∧ (γ v 0).ofLp 1 = 0)
    (hinj : Function.Injective (fun v ↦ γ v 0))
    (hint : ∀ v (t : unitInterval), t ≠ 0 →
      (γ v t).ofLp 0 ∈ Set.Ioo a b ∧ (γ v t).ofLp 1 ∈ Set.Ioo 0 H)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) :
    G.IsOuterStringGraph :=
  let φ := boxToDisk a b H hab hH
  ⟨fun v t ↦ φ (γ v t), fun v ↦ ⟨φ.continuous.comp (hγ v).1, φ.injective.comp (hγ v).2⟩,
    fun v ↦ norm_boxToDisk_bottom hab hH (hanc v).1 (hanc v).2, fun _ _ h ↦ hinj (φ.injective h),
    fun v t ht ↦ norm_boxToDisk_lt_one hab hH (hint v t ht).1 (hint v t ht).2,
    fun u v hne ↦ (hadj u v hne).trans (inter_nonempty_comp_homeo φ (γ u) (γ v))⟩

/-- Lifting grounded curves inside `[a, b] × [0, H)` with bounded `weightedCrossingCount` to
`SimpleGraph.IsOuterKStringGraph k`. -/
theorem isOuterKStringGraph_of_box_curves {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {a b H : ℝ} (hab : a < b) (hH : 0 < H) (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2))
    (hγ : ∀ v, Continuous (γ v) ∧ Function.Injective (γ v))
    (hanc : ∀ v, (γ v 0).ofLp 0 ∈ Set.Icc a b ∧ (γ v 0).ofLp 1 = 0)
    (hinj : Function.Injective (fun v ↦ γ v 0))
    (hint : ∀ v (t : unitInterval), t ≠ 0 →
      (γ v t).ofLp 0 ∈ Set.Ioo a b ∧ (γ v t).ofLp 1 ∈ Set.Ioo 0 H)
    (hadj : ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty))
    (hcr : ∀ u v, u ≠ v → weightedCrossingCount (Set.range (γ u)) (Set.range (γ v)) ≤ k) :
    G.IsOuterKStringGraph k :=
  let φ := boxToDisk a b H hab hH
  ⟨fun v t ↦ φ (γ v t), fun v ↦ ⟨φ.continuous.comp (hγ v).1, φ.injective.comp (hγ v).2⟩,
    fun v ↦ norm_boxToDisk_bottom hab hH (hanc v).1 (hanc v).2, fun _ _ h ↦ hinj (φ.injective h),
    fun v t ht ↦ norm_boxToDisk_lt_one hab hH (hint v t ht).1 (hint v t ht).2,
    fun u v hne ↦ (hadj u v hne).trans (inter_nonempty_comp_homeo φ (γ u) (γ v)),
    fun u v hne ↦ by
      rw [range_comp_homeo, range_comp_homeo, PaperLib.Homeomorph.weightedCrossingCount_image]
      exact hcr u v hne⟩

/-- Special case `k = 1`: adjacent box curves meet in a unique proper crossing and non-adjacent
curves are disjoint. -/
theorem isOuterKStringGraph_one_of_box_curves {V : Type*} {G : SimpleGraph V}
    {a b H : ℝ} (hab : a < b) (hH : 0 < H) (γ : V → unitInterval → EuclideanSpace ℝ (Fin 2))
    (hγ : ∀ v, Continuous (γ v) ∧ Function.Injective (γ v))
    (hanc : ∀ v, (γ v 0).ofLp 0 ∈ Set.Icc a b ∧ (γ v 0).ofLp 1 = 0)
    (hinj : Function.Injective (fun v ↦ γ v 0))
    (hint : ∀ v (t : unitInterval), t ≠ 0 →
      (γ v t).ofLp 0 ∈ Set.Ioo a b ∧ (γ v t).ofLp 1 ∈ Set.Ioo 0 H)
    (hadj_meet : ∀ u v, G.Adj u v → ∃ p, Set.range (γ u) ∩ Set.range (γ v) = {p} ∧
      IsProperCrossing (Set.range (γ u)) (Set.range (γ v)) p)
    (hnonadj : ∀ u v, u ≠ v → ¬ G.Adj u v → Set.range (γ u) ∩ Set.range (γ v) = ∅) :
    G.IsOuterKStringGraph 1 := by
  refine isOuterKStringGraph_of_box_curves hab hH γ hγ hanc hinj hint
    (fun u v hne ↦ ⟨fun h ↦ let ⟨p, hp, _⟩ := hadj_meet u v h; ⟨p, hp ▸ Set.mem_singleton p⟩,
      fun hi ↦ by_contra fun hna ↦ Set.not_nonempty_empty (hnonadj u v hne hna ▸ hi)⟩)
    fun u v hne ↦ ?_
  by_cases h : G.Adj u v
  · obtain ⟨p, hp, hc⟩ := hadj_meet u v h
    simpa using (weightedCrossingCount_eq_one_of_singleton_proper hp hc).le
  · rw [weightedCrossingCount_eq_zero_iff.mpr (hnonadj u v hne h)]; exact zero_le

/-- Linear segment parametrization `(1 - t) • p + t • q` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def segParam (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • p + t • q

lemma segParam_def (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    segParam p q t = (1 - t) • p + t • q := rfl

@[simp, grind =] lemma segParam_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    segParam p q 0 = p := by simp [segParam]

@[simp, grind =] lemma segParam_one (p q : EuclideanSpace ℝ (Fin 2)) :
    segParam p q 1 = q := by simp [segParam]

@[continuity, fun_prop] lemma continuous_segParam (p q : EuclideanSpace ℝ (Fin 2)) :
    Continuous (segParam p q) := by unfold segParam; fun_prop

lemma injective_segParam {p q : EuclideanSpace ℝ (Fin 2)} (hne : p ≠ q) :
    Function.Injective (segParam p q) := fun s t hst ↦ by
  have h0 : segParam p q s - segParam p q t = 0 := sub_eq_zero.mpr hst
  have hsub : (s - t) • (q - p) = 0 := by dsimp only [segParam] at h0; rw [← h0]; module
  exact (smul_eq_zero.mp hsub).elim sub_eq_zero.mp fun hqp ↦ (hne (sub_eq_zero.mp hqp).symm).elim

lemma range_segParam_unitInterval (p q : EuclideanSpace ℝ (Fin 2)) :
    Set.range (fun t : unitInterval ↦ segParam p q t) = segment ℝ p q := by
  rw [segment_eq_image]; ext x; simp [segParam]

lemma segParam_mem_segment (p q : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : segParam p q t ∈ segment ℝ p q :=
  range_segParam_unitInterval p q ▸ ⟨⟨t, ht⟩, rfl⟩

/-- Uniform-speed piecewise-linear polygonal path `unitInterval → EuclideanSpace ℝ (Fin 2)`
joining `pts 0, ..., pts m` (`0 < m`) with breakpoints at `k / m`. -/
@[expose] noncomputable def polygonalPath {m : ℕ} (hm : 0 < m)
    (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (t : unitInterval) :
    EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := (t : ℝ) * m; let idx : ℕ := min (Nat.floor s) (m - 1)
  let k : Fin m := ⟨idx, by omega⟩
  segParam (pts k.castSucc) (pts k.succ) (s - (idx : ℝ))

private lemma polygonalIdx_bounds {m : ℕ} (hm : 0 < m) (t : unitInterval) :
    let idx := min (Nat.floor ((t : ℝ) * m)) (m - 1)
    (idx : ℝ) ≤ (t : ℝ) * m ∧ (t : ℝ) * m ≤ (idx : ℝ) + 1 := by
  intro idx; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs0 : 0 ≤ (t : ℝ) * m := mul_nonneg (unitInterval.nonneg t) hm_pos.le
  have hs1 : (t : ℝ) * m ≤ m := by
    simpa using mul_le_mul_of_nonneg_right (unitInterval.le_one t) hm_pos.le
  refine ⟨(Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hs0), ?_⟩
  by_cases hfl : Nat.floor ((t : ℝ) * m) < m
  · rw [show idx = Nat.floor ((t : ℝ) * m) by dsimp [idx]; omega]; exact (Nat.lt_floor_add_one _).le
  · linarith [show (idx : ℝ) + 1 = (m : ℝ) by exact_mod_cast (by dsimp [idx]; omega : idx + 1 = m)]

/-- On `[k / m, (k + 1) / m]`, `polygonalPath` agrees with `segParam` on segment `k`. -/
theorem polygonalPath_eq_segParam {m : ℕ} (hm : 0 < m)
    (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (k : Fin m) (t : unitInterval)
    (hlo : (k : ℝ) / m ≤ t) (hhi : (t : ℝ) ≤ ((k : ℕ) + 1 : ℝ) / m) :
    polygonalPath hm pts t = segParam (pts k.castSucc) (pts k.succ) ((t : ℝ) * m - k) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_lo : (k : ℝ) ≤ (t : ℝ) * m := (div_le_iff₀ hm_pos).mp hlo
  have hs_hi : (t : ℝ) * m ≤ (k : ℝ) + 1 := (le_div_iff₀ hm_pos).mp hhi
  rcases eq_or_lt_of_le hs_hi with heq | hlt
  · have hfl : Nat.floor ((t : ℝ) * m) = k.val + 1 := by
      rw [heq]; exact_mod_cast Nat.floor_natCast (k.val + 1)
    by_cases hkm : k.val + 1 < m
    · have hmin : min (Nat.floor ((t : ℝ) * m)) (m - 1) = k.val + 1 := by omega
      have hsub : (t : ℝ) * m - ((k.val + 1 : ℕ) : ℝ) = 0 := by push_cast; linarith
      dsimp only [polygonalPath]; simp only [hmin, hsub, segParam_zero]
      rw [show (t : ℝ) * m - k = 1 by linarith, segParam_one]; exact congrArg pts (Fin.ext rfl)
    · dsimp only [polygonalPath]; simp only [show min (Nat.floor ((t : ℝ) * m)) (m - 1) = k.val by
        have := k.isLt; omega]
  · have hfl : Nat.floor ((t : ℝ) * m) = k.val :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k.val) hs_lo)).mpr ⟨hs_lo, by exact_mod_cast hlt⟩
    dsimp only [polygonalPath]; simp only [show min (Nat.floor ((t : ℝ) * m)) (m - 1) = k.val by
      have := k.isLt; omega]

@[simp, grind =] theorem polygonalPath_zero {m : ℕ} (hm : 0 < m)
    (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : polygonalPath hm pts 0 = pts 0 := by
  simpa using polygonalPath_eq_segParam hm pts ⟨0, hm⟩ 0 (by simp) (by simp)

@[simp, grind =] theorem polygonalPath_one {m : ℕ} (hm : 0 < m)
    (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : polygonalPath hm pts 1 = pts (Fin.last m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; let k : Fin m := ⟨m - 1, by omega⟩
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
  rw [polygonalPath_eq_segParam hm pts k 1
      ((div_le_one hm_pos).mpr (by exact_mod_cast (by omega : m - 1 ≤ m)))
      (by dsimp [k]; rw [hcast, div_self hm_pos.ne']),
    show ((1 : unitInterval) : ℝ) * m - (k : ℝ) = 1 by dsimp [k]; linarith, segParam_one,
    show k.succ = Fin.last m from Fin.ext (by dsimp [k]; omega)]

/-- Every polygonal path `polygonalPath hm pts` is continuous on `unitInterval`. -/
@[continuity, fun_prop] theorem continuous_polygonalPath {m : ℕ} (hm : 0 < m)
    (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : Continuous (polygonalPath hm pts) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; rw [continuous_iff_isClosed]; intro C hC
  let S (k : Fin m) : Set unitInterval := {t | (k : ℝ) / m ≤ t ∧ (t : ℝ) ≤ ((k : ℕ) + 1 : ℝ) / m}
  let g (k : Fin m) (t : unitInterval) := segParam (pts k.castSucc) (pts k.succ) ((t : ℝ) * m - k)
  have heq : polygonalPath hm pts ⁻¹' C = ⋃ k : Fin m, S k ∩ g k ⁻¹' C := by
    ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ht ↦ ?_, fun ⟨k, hk, hg⟩ ↦ by rwa [polygonalPath_eq_segParam hm pts k t hk.1 hk.2]⟩
    obtain ⟨hlo, hhi⟩ := polygonalIdx_bounds hm t
    let k : Fin m := ⟨min (Nat.floor ((t : ℝ) * m)) (m - 1), by omega⟩
    have hk : t ∈ S k := ⟨(div_le_iff₀ hm_pos).mpr hlo, (le_div_iff₀ hm_pos).mpr hhi⟩
    exact ⟨k, hk, by dsimp only [g]; rwa [← polygonalPath_eq_segParam hm pts k t hk.1 hk.2]⟩
  rw [heq]; refine isClosed_iUnion_of_finite fun k ↦ IsClosed.inter
    ((isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const))
    (hC.preimage ((continuous_segParam _ _).comp
      ((continuous_subtypeVal.mul continuous_const).sub continuous_const)))

/-- The image of `polygonalPath hm pts` is the union of its `m` closed segments. -/
theorem range_polygonalPath {m : ℕ} (hm : 0 < m)
    (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    Set.range (polygonalPath hm pts) = ⋃ k : Fin m, segment ℝ (pts k.castSucc) (pts k.succ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; ext x; simp only [Set.mem_range, Set.mem_iUnion]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · subst ht; obtain ⟨hlo, hhi⟩ := polygonalIdx_bounds hm t
    let k : Fin m := ⟨min (Nat.floor ((t : ℝ) * m)) (m - 1), by omega⟩
    exact ⟨k, by rw [polygonalPath_eq_segParam hm pts k t ((div_le_iff₀ hm_pos).mpr hlo)
      ((le_div_iff₀ hm_pos).mpr hhi)]; exact segParam_mem_segment _ _ ⟨by linarith, by linarith⟩⟩
  · rw [← range_segParam_unitInterval] at hk; obtain ⟨u, rfl⟩ := hk
    have := unitInterval.nonneg u; have := unitInterval.le_one u
    have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
    refine ⟨⟨((k : ℝ) + (u : ℝ)) / m,
      ⟨div_nonneg (by positivity) hm_pos.le, (div_le_one hm_pos).mpr (by linarith)⟩⟩, ?_⟩
    rw [polygonalPath_eq_segParam hm pts k _ (div_le_div_of_nonneg_right (by linarith) hm_pos.le)
      (div_le_div_of_nonneg_right (by linarith) hm_pos.le),
      show ((k : ℝ) + (u : ℝ)) / m * m - (k : ℝ) = (u : ℝ) by
        rw [div_mul_cancel₀ _ hm_pos.ne']; ring]

/-- Injectivity criterion for `polygonalPath`: non-degenerate segments where consecutive segments
meet only at their shared vertex and non-adjacent segments are disjoint. -/
theorem injective_polygonalPath {m : ℕ} (hm : 0 < m)
    (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ∀ k : Fin m, pts k.castSucc ≠ pts k.succ)
    (hcons : ∀ i j : Fin m, j.val = i.val + 1 →
      segment ℝ (pts i.castSucc) (pts i.succ) ∩ segment ℝ (pts j.castSucc) (pts j.succ) ⊆
        {pts i.succ})
    (hdisj : ∀ i j : Fin m, i.val + 1 < j.val →
      Disjoint (segment ℝ (pts i.castSucc) (pts i.succ))
        (segment ℝ (pts j.castSucc) (pts j.succ))) :
    Function.Injective (polygonalPath hm pts) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let segOf (u : unitInterval) : Fin m := ⟨min (Nat.floor ((u : ℝ) * m)) (m - 1), by omega⟩
  have hseg (u : unitInterval) : polygonalPath hm pts u =
      segParam (pts (segOf u).castSucc) (pts (segOf u).succ) ((u : ℝ) * m - (segOf u : ℝ)) ∧
      polygonalPath hm pts u ∈ segment ℝ (pts (segOf u).castSucc) (pts (segOf u).succ) := by
    have hb := polygonalIdx_bounds hm u
    have he := polygonalPath_eq_segParam hm pts (segOf u) u ((div_le_iff₀ hm_pos).mpr hb.1)
      ((le_div_iff₀ hm_pos).mpr hb.2)
    exact ⟨he, he ▸ segParam_mem_segment _ _ ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  have hle_case (s t : unitInterval) (hst : s ≤ t)
      (heq : polygonalPath hm pts s = polygonalPath hm pts t) : s = t := by
    obtain ⟨hes, hms⟩ := hseg s; obtain ⟨het, hmt⟩ := hseg t; rw [← heq] at hmt
    set i := segOf s; set j := segOf t
    rcases lt_or_eq_of_le (min_le_min_right (m - 1) (Nat.floor_mono
        (mul_le_mul_of_nonneg_right hst hm_pos.le)) : i.val ≤ j.val) with hlt | heq_ij
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hfar
      · have hp := Set.mem_singleton_iff.mp (hcons i j hsucc.symm ⟨hms, hmt⟩)
        have hs1 : (s : ℝ) * m - i.val = 1 :=
          injective_segParam (hne i) (by rw [← hes, hp, segParam_one])
        have ht0 : (t : ℝ) * m - j.val = 0 := injective_segParam (hne j) (by
          rw [← het, ← heq, hp, ← show j.castSucc = i.succ from Fin.ext hsucc.symm, segParam_zero])
        have : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hsucc.symm
        exact Subtype.ext (mul_right_cancel₀ hm_pos.ne' (by linarith))
      · exact (Set.disjoint_left.mp (hdisj i j hfar) hms hmt).elim
    · have harg := injective_segParam (hne i)
        (hes.symm.trans (heq.trans ((Fin.ext heq_ij : i = j) ▸ het)))
      exact Subtype.ext (mul_right_cancel₀ hm_pos.ne' (by linarith))
  exact fun s t h ↦ (le_total s t).elim (hle_case s t · h) fun h' ↦ (hle_case t s h' h.symm).symm

/-- Planar $2 \times 2$ determinant `u₀ v₁ - u₁ v₀` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def det2d (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

lemma det2d_def (u v : EuclideanSpace ℝ (Fin 2)) :
    det2d u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := rfl

/-- Signed $2\times$ area (orientation determinant) of the planar triple `(p, q, r)`. -/
@[expose] def orient2d (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q.ofLp 0 - p.ofLp 0) * (r.ofLp 1 - p.ofLp 1) - (q.ofLp 1 - p.ofLp 1) * (r.ofLp 0 - p.ofLp 0)

lemma orient2d_def (p q r : EuclideanSpace ℝ (Fin 2)) : orient2d p q r =
    (q.ofLp 0 - p.ofLp 0) * (r.ofLp 1 - p.ofLp 1) -
      (q.ofLp 1 - p.ofLp 1) * (r.ofLp 0 - p.ofLp 0) := rfl

lemma orient2d_eq_det2d (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient2d p q r = det2d (q - p) (r - p) := rfl

lemma orient2d_sub_eq_det2d (a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)) :
    orient2d a₁ b₁ b₂ - orient2d a₁ b₁ a₂ = det2d (b₁ - a₁) (b₂ - a₂) := by
  simp only [orient2d, det2d, PiLp.sub_apply]; ring

private noncomputable def basisEquiv2d {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hdet : det2d v₁ v₂ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let d : ℝ := det2d v₁ v₂; have hd : d ≠ 0 := hdet
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ x.ofLp 0 • v₁ + x.ofLp 1 • v₂
      invFun := fun w ↦ WithLp.toLp 2
        ![(w.ofLp 0 * v₂.ofLp 1 - w.ofLp 1 * v₂.ofLp 0) / d,
          (v₁.ofLp 0 * w.ofLp 1 - v₁.ofLp 1 * w.ofLp 0) / d]
      left_inv := fun _ ↦ by ext i; fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; dsimp only [d, det2d]; ring)
      right_inv := fun _ ↦ by ext i; fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; dsimp only [d, det2d]; ring)
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }

/-- Uniqueness of intersection parameters for non-parallel planar segments. -/
theorem segParam_inter_unique {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)} {s₀ s₁ t₀ t₁ : ℝ}
    (hdet : det2d (b₁ - a₁) (b₂ - a₂) ≠ 0) (heq₀ : segParam a₁ b₁ s₀ = segParam a₂ b₂ t₀)
    (heq₁ : segParam a₁ b₁ s₁ = segParam a₂ b₂ t₁) : s₁ = s₀ ∧ t₁ = t₀ := by
  have hL : basisEquiv2d hdet (WithLp.toLp 2 ![s₁ - s₀, -(t₁ - t₀)]) = 0 := by
    have hdiff : segParam a₁ b₁ s₁ - segParam a₁ b₁ s₀ -
        (segParam a₂ b₂ t₁ - segParam a₂ b₂ t₀) = 0 := by rw [heq₁, heq₀, sub_self]
    change (s₁ - s₀) • (b₁ - a₁) + -(t₁ - t₀) • (b₂ - a₂) = 0
    dsimp only [segParam] at hdiff; rw [← hdiff]; module
  have hz := (basisEquiv2d hdet).injective (hL.trans (map_zero _).symm)
  have h0 := congrArg (·.ofLp 0) hz; have h1 := congrArg (·.ofLp 1) hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- Local transverse segment crossing: if planar sets `C₁, C₂` agree with two closed segments on
an open neighborhood `V` of their transverse open-interior intersection `p₀`, then
`IsProperCrossing C₁ C₂ p₀`. -/
theorem isProperCrossing_segment_transverse_on_open
    {C₁ C₂ V : Set (EuclideanSpace ℝ (Fin 2))} {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)}
    {s₀ t₀ : ℝ} (hV : IsOpen V) (hpV : segParam a₁ b₁ s₀ ∈ V)
    (h1 : C₁ ∩ V = segment ℝ a₁ b₁ ∩ V) (h2 : C₂ ∩ V = segment ℝ a₂ b₂ ∩ V)
    (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : segParam a₁ b₁ s₀ = segParam a₂ b₂ t₀) (hdet : det2d (b₁ - a₁) (b₂ - a₂) ≠ 0) :
    IsProperCrossing C₁ C₂ (segParam a₁ b₁ s₀) := by
  let p₀ := segParam a₁ b₁ s₀; let L := basisEquiv2d hdet
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp
    (hV.preimage (continuous_const.add L.continuous)) 0 (by simpa [p₀] using hpV)
  let r : ℝ := min (min (min s₀ (1 - s₀)) (min t₀ (1 - t₀))) δ
  have hr : 0 < r := lt_min (lt_min (lt_min hs₀.1 (sub_pos.mpr hs₀.2))
    (lt_min ht₀.1 (sub_pos.mpr ht₀.2))) hδ
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ r⁻¹ • L.symm (x - p₀), invFun := fun y ↦ p₀ + r • L y
      left_inv := fun x ↦ by dsimp only; rw [map_smul, L.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      right_inv := fun y ↦ by dsimp only; rw [add_sub_cancel_left, map_smul, L.symm_apply_apply,
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hψp₀ : ψ p₀ = 0 := by simp [ψ]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ψ ⁻¹' Metric.ball 0 1
  have hUV : U ⊆ V := fun x hx ↦ by
    have hm : p₀ + L (r • ψ x) ∈ V := hδ_sub <| by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr).trans_eq (mul_one r)).trans_le
        (min_le_right _ _)
    rwa [map_smul, show p₀ + r • L (ψ x) = x from ψ.left_inv x] at hm
  have hinv (y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) : ψ.symm y.val ∈ U := by
    rw [Set.mem_preimage, ψ.apply_symm_apply]; exact y.property
  let φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun x ↦ ⟨ψ x.val, x.property⟩, invFun := fun y ↦ ⟨ψ.symm y.val, hinv y⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.val)
      continuous_toFun := (ψ.continuous.comp continuous_subtypeVal).subtype_mk (·.property)
      continuous_invFun := (ψ.symm.continuous.comp continuous_subtypeVal).subtype_mk hinv }
  have coord_lt (y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Fin 2) :
      |y.val.ofLp i| < 1 := lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y.val i) (mem_ball_zero_iff.mp y.property)
  have hiff (C D : Set (EuclideanSpace ℝ (Fin 2))) (hCD : C ∩ V = D ∩ V) {x : U} :
      x.val ∈ C ↔ x.val ∈ D := ⟨fun hx ↦ ((Set.ext_iff.mp hCD x.val).mp ⟨hx, hUV x.property⟩).1,
        fun hx ↦ ((Set.ext_iff.mp hCD x.val).mpr ⟨hx, hUV x.property⟩).1⟩
  have hr_le : r ≤ min (min s₀ (1 - s₀)) (min t₀ (1 - t₀)) := min_le_left _ _
  have hseg (x : U) (v : EuclideanSpace ℝ (Fin 2)) (hv : x.val - p₀ = L v) :
      (φ x).val = r⁻¹ • v := by change r⁻¹ • L.symm (x.val - p₀) = _; rw [hv, L.symm_apply_apply]
  refine ⟨⟨((Set.ext_iff.mp h1 p₀).mpr ⟨segParam_mem_segment _ _ ⟨hs₀.1.le, hs₀.2.le⟩, hpV⟩).1,
      ((Set.ext_iff.mp h2 p₀).mpr ⟨(by
        dsimp only [p₀]; rw [heq]; exact segParam_mem_segment _ _ ⟨ht₀.1.le, ht₀.2.le⟩), hpV⟩).1⟩,
    U, Metric.isOpen_ball.preimage ψ.continuous, by rw [Set.mem_preimage, hψp₀]; simp, φ, hψp₀,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hiff C₁ _ h1, ← range_segParam_unitInterval]; refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hy1 ↦ ?_⟩
    · simp [hseg x (WithLp.toLp 2 ![(s : ℝ) - s₀, 0]) (by
        change x.val - p₀ = ((s : ℝ) - s₀) • (b₁ - a₁) + (0 : ℝ) • (b₂ - a₂)
        rw [zero_smul, add_zero, ← hs]; dsimp only [p₀, segParam]; module)]
    · have := abs_lt.mp (coord_lt (φ x) 0)
      have := hr_le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have := hr_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      refine ⟨⟨s₀ + r * (φ x).val.ofLp 0, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
      dsimp only; rw [(ψ.symm_apply_apply x.val).symm]
      change segParam a₁ b₁ (s₀ + r * (φ x).val.ofLp 0) =
        p₀ + r • ((φ x).val.ofLp 0 • (b₁ - a₁) + (φ x).val.ofLp 1 • (b₂ - a₂))
      rw [hy1, zero_smul, add_zero]; dsimp only [p₀, segParam]; module
  · rw [hiff C₂ _ h2, ← range_segParam_unitInterval]; refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hy0 ↦ ?_⟩
    · simp [hseg x (WithLp.toLp 2 ![0, (t : ℝ) - t₀]) (by
        change x.val - p₀ = (0 : ℝ) • (b₁ - a₁) + ((t : ℝ) - t₀) • (b₂ - a₂)
        rw [zero_smul, zero_add, ← ht]; dsimp only [p₀]; rw [heq]; dsimp only [segParam]; module)]
    · have := abs_lt.mp (coord_lt (φ x) 1)
      have := hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have := hr_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨⟨t₀ + r * (φ x).val.ofLp 1, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
      dsimp only; rw [(ψ.symm_apply_apply x.val).symm]
      change segParam a₂ b₂ (t₀ + r * (φ x).val.ofLp 1) =
        p₀ + r • ((φ x).val.ofLp 0 • (b₁ - a₁) + (φ x).val.ofLp 1 • (b₂ - a₂))
      rw [hy0, zero_smul, zero_add]; dsimp only [p₀]; rw [heq]; dsimp only [segParam]; module

/-- Two closed segments intersecting transversely (`det2d (b₁ - a₁) (b₂ - a₂) ≠ 0`) at an open
interior point of both (`s₀, t₀ ∈ (0, 1)`) cross properly at that point. -/
theorem isProperCrossing_segment_transverse {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)}
    {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : segParam a₁ b₁ s₀ = segParam a₂ b₂ t₀) (hdet : det2d (b₁ - a₁) (b₂ - a₂) ≠ 0) :
    IsProperCrossing (segment ℝ a₁ b₁) (segment ℝ a₂ b₂) (segParam a₁ b₁ s₀) :=
  isProperCrossing_segment_transverse_on_open isOpen_univ trivial rfl rfl hs₀ ht₀ heq hdet

/-- Strict orientation-straddling criterion: if each closed segment strictly separates the endpoints
of the other (`orient2d` products strictly negative), they meet in a unique interior proper
crossing. -/
theorem isProperCrossing_segment_of_orient2d {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : orient2d a₁ b₁ a₂ * orient2d a₁ b₁ b₂ < 0)
    (h2 : orient2d a₂ b₂ a₁ * orient2d a₂ b₂ b₁ < 0) :
    ∃ (p : EuclideanSpace ℝ (Fin 2)) (s₀ t₀ : ℝ), s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ p = segParam a₁ b₁ s₀ ∧ p = segParam a₂ b₂ t₀ ∧
      det2d (b₁ - a₁) (b₂ - a₂) ≠ 0 ∧ segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂ = {p} ∧
      IsProperCrossing (segment ℝ a₁ b₁) (segment ℝ a₂ b₂) p := by
  set o1a := orient2d a₁ b₁ a₂; set o1b := orient2d a₁ b₁ b₂
  set o2a := orient2d a₂ b₂ a₁; set o2b := orient2d a₂ b₂ b₁
  have h1ne : o1b - o1a ≠ 0 := fun _ ↦ by
    rw [show o1a = o1b by linarith] at h1; linarith [sq_nonneg o1b]
  have hdet : det2d (b₁ - a₁) (b₂ - a₂) ≠ 0 := by rwa [← orient2d_sub_eq_det2d a₁ b₁ a₂ b₂]
  have hsum : o2b - o2a = -(o1b - o1a) := by simp only [o1a, o1b, o2a, o2b, orient2d]; ring
  have hioo {u v : ℝ} (huv : u * v < 0) : (-u) / (v - u) ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases mul_neg_iff.mp huv with ⟨_, _⟩ | ⟨_, _⟩
    · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_iff_of_neg (by linarith)).mpr (by linarith)⟩
    · exact ⟨div_pos (by linarith) (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  let t₀ := (-o1a) / (o1b - o1a); let s₀ := (-o2a) / (o2b - o2a)
  have ht₀ := hioo h1; have hs₀ := hioo h2
  have heq : segParam a₁ b₁ s₀ = segParam a₂ b₂ t₀ := by
    ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, segParam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
       dsimp only [s₀, t₀]; rw [hsum]; field_simp [h1ne]; simp only [o1a, o1b, o2a, orient2d]; ring)
  refine ⟨segParam a₁ b₁ s₀, s₀, t₀, hs₀, ht₀, rfl, heq, hdet, ?_,
    isProperCrossing_segment_transverse hs₀ ht₀ heq hdet⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨segParam_mem_segment _ _ ⟨hs₀.1.le, hs₀.2.le⟩,
    heq ▸ segParam_mem_segment _ _ ⟨ht₀.1.le, ht₀.2.le⟩⟩⟩
  rw [← range_segParam_unitInterval] at hx1 hx2; obtain ⟨s, rfl⟩ := hx1; obtain ⟨t, htx⟩ := hx2
  change segParam a₁ b₁ s = segParam a₁ b₁ s₀; rw [(segParam_inter_unique hdet heq htx.symm).1]

/-- **Proper crossing of two polygonal paths**: if `polygonalPath hmP ptsP` and
`polygonalPath hmQ ptsQ` share a point `x` in the open interior of segment `i` of `P` and segment
`j` of `Q` with `det2d ≠ 0`, and `x` avoids all other closed segments of `P` and `Q`, then
`IsProperCrossing (Set.range P) (Set.range Q) x`. -/
theorem isProperCrossing_polygonalPath {mP mQ : ℕ} (hmP : 0 < mP) (hmQ : 0 < mQ)
    (ptsP : Fin (mP + 1) → EuclideanSpace ℝ (Fin 2))
    (ptsQ : Fin (mQ + 1) → EuclideanSpace ℝ (Fin 2)) (i : Fin mP) (j : Fin mQ) {s₀ t₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : segParam (ptsP i.castSucc) (ptsP i.succ) s₀ =
      segParam (ptsQ j.castSucc) (ptsQ j.succ) t₀)
    (hdet : det2d (ptsP i.succ - ptsP i.castSucc) (ptsQ j.succ - ptsQ j.castSucc) ≠ 0)
    (hP_avoid : ∀ k : Fin mP, k ≠ i →
      segParam (ptsP i.castSucc) (ptsP i.succ) s₀ ∉ segment ℝ (ptsP k.castSucc) (ptsP k.succ))
    (hQ_avoid : ∀ l : Fin mQ, l ≠ j →
      segParam (ptsP i.castSucc) (ptsP i.succ) s₀ ∉ segment ℝ (ptsQ l.castSucc) (ptsQ l.succ)) :
    IsProperCrossing (Set.range (polygonalPath hmP ptsP)) (Set.range (polygonalPath hmQ ptsQ))
      (segParam (ptsP i.castSucc) (ptsP i.succ) s₀) := by
  have hseg_cl (a b : EuclideanSpace ℝ (Fin 2)) : IsClosed (segment ℝ a b) :=
    range_segParam_unitInterval a b ▸
      (isCompact_range ((continuous_segParam a b).comp continuous_subtypeVal)).isClosed
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((⋃ k ∈ Finset.univ.erase i, segment ℝ (ptsP k.castSucc) (ptsP k.succ)) ∪
      ⋃ l ∈ Finset.univ.erase j, segment ℝ (ptsQ l.castSucc) (ptsQ l.succ))ᶜ
  have hxV : segParam (ptsP i.castSucc) (ptsP i.succ) s₀ ∈ V := by
    simp only [V, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Finset.mem_erase,
      Finset.mem_univ, and_true, not_or, not_exists]; exact ⟨hP_avoid, hQ_avoid⟩
  have hinter {m : ℕ} (hm : 0 < m) (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (idx : Fin m)
      (hsub : ∀ k ≠ idx, ∀ y ∈ segment ℝ (pts k.castSucc) (pts k.succ), y ∉ V) :
      Set.range (polygonalPath hm pts) ∩ V = segment ℝ (pts idx.castSucc) (pts idx.succ) ∩ V := by
    rw [range_polygonalPath]; ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨⟨k, hyk⟩, hyV⟩ ↦ ⟨if h : k = idx then h ▸ hyk else (hsub k h y hyk hyV).elim, hyV⟩,
      fun ⟨hyi, hyV⟩ ↦ ⟨⟨idx, hyi⟩, hyV⟩⟩
  exact isProperCrossing_segment_transverse_on_open
    (((Finset.univ.erase i).finite_toSet.isClosed_biUnion fun _ _ ↦ hseg_cl _ _).union
      ((Finset.univ.erase j).finite_toSet.isClosed_biUnion fun _ _ ↦ hseg_cl _ _)).isOpen_compl
    hxV (hinter hmP ptsP i fun k hk y hy hyV ↦
      hyV (Or.inl (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hy)))
    (hinter hmQ ptsQ j fun l hl y hy hyV ↦
      hyV (Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩) hy)))
    hs₀ ht₀ heq hdet

/-- Positive witness: `squareToDisk` fixes the south midpoint `(0, -1)`. -/
theorem squareToDisk_south :
    squareToDisk (WithLp.toLp 2 ![0, (-1 : ℝ)]) = WithLp.toLp 2 ![0, -1] := by
  have hnorm : ‖WithLp.toLp 2 ![0, (-1 : ℝ)]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  rw [squareToDisk_apply, show linfNorm2 (WithLp.toLp 2 ![0, (-1 : ℝ)]) = 1 by simp [linfNorm2],
    hnorm, div_one, one_smul]

private lemma squareToDisk_bottom_triple_aux :
    Circle.IsStrictCyclicTriple
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![-1 / 2, -1]))
        (norm_squareToDisk_bottom (by norm_num)))
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![0, -1]))
        (norm_squareToDisk_bottom (by norm_num)))
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![1 / 2, -1]))
        (norm_squareToDisk_bottom (by norm_num))) :=
  circle_squareToDisk_bottom_triple (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Negative witness: reversing `(1/2, 0, -1/2)` fails `Circle.IsStrictCyclicTriple`. -/
theorem not_squareToDisk_bottom_triple_reversed :
    ¬ Circle.IsStrictCyclicTriple
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![1 / 2, -1]))
        (norm_squareToDisk_bottom (by norm_num)))
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![0, -1]))
        (norm_squareToDisk_bottom (by norm_num)))
      (unitVecToCircle (squareToDisk (WithLp.toLp 2 ![-1 / 2, -1]))
        (norm_squareToDisk_bottom (by norm_num))) := squareToDisk_bottom_triple_aux.asymm

example :
    let ptsP := ![WithLp.toLp 2 ![(0 : ℝ), 1 / 2], WithLp.toLp 2 ![1, 1 / 2]]
    let ptsQ := ![WithLp.toLp 2 ![(1 / 2 : ℝ), 0], WithLp.toLp 2 ![1 / 2, 1]]
    IsProperCrossing (Set.range (polygonalPath one_pos ptsP))
      (Set.range (polygonalPath one_pos ptsQ)) (WithLp.toLp 2 ![1 / 2, 1 / 2]) := by
  intro ptsP ptsQ
  have hmid : segParam (ptsP 0) (ptsP 1) (1 / 2 : ℝ) = WithLp.toLp 2 ![1 / 2, 1 / 2] ∧
      segParam (ptsQ 0) (ptsQ 1) (1 / 2 : ℝ) = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    constructor <;> (ext i; fin_cases i <;> norm_num [ptsP, ptsQ, segParam])
  rw [← hmid.1]
  exact isProperCrossing_polygonalPath one_pos one_pos ptsP ptsQ 0 0 (by norm_num) (by norm_num)
    (hmid.1.trans hmid.2.symm) (by simp [ptsP, ptsQ, det2d])
    (fun k hk ↦ (hk (Fin.ext (by omega))).elim) (fun l hl ↦ (hl (Fin.ext (by omega))).elim)

example :
    let ptsP := ![WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![1, 0]]
    ¬ IsProperCrossing (Set.range (polygonalPath one_pos ptsP))
      (Set.range (polygonalPath one_pos ptsP)) 0 := by
  intro ptsP hcross; obtain ⟨_, U, _, _, φ, _, h1, h2⟩ := hcross
  let y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos]
    norm_num⟩
  have h0y := (h2 (φ.symm y)).mp ((h1 (φ.symm y)).mpr (by simp [y])); simp [y] at h0y

end PaperLib.SimpleGraph
