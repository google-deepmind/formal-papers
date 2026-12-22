module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Triangle

import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Euclidean Triangle Angle-Bisector Theorem

The interior angle-bisector construction, strict betweenness, segment-ratio identities,
direct and converse angle-bisector theorems, and uniqueness in real Euclidean affine torsors:

* **Construction and metric ratios**: given points $A, B, C$ in a Euclidean affine torsor $P$,
  `EuclideanGeometry.angleBisectorPoint A B C` divides the opposite segment $[B, C]$ in the
  ratio $d(A, B) : d(A, C)$. When $A \ne B$, $A \ne C$, and $B \ne C$ (in particular when
  $A, B, C$ are non-collinear), this point lies strictly between $B$ and $C$ and satisfies the
  proportionality relation $d(A, B)\, d(D, C) = d(A, C)\, d(B, D)$.
* **Angular bisection**: for any non-collinear triple $A, B, C$, the segment from $A$ to
  `EuclideanGeometry.angleBisectorPoint A B C` bisects the interior angle $\angle B A C$ into two
  equal angles $\angle B A D = \angle D A C = \angle B A C / 2$.
* **Direct, converse, and uniqueness theorems**: every point $D$ strictly between $B$ and $C$
  satisfying $\angle B A D = \angle D A C$ satisfies $d(A, B)\, d(D, C) = d(A, C)\, d(B, D)$,
  $d(B, D) / d(D, C) = d(A, B) / d(A, C)$, and coincides with
  `EuclideanGeometry.angleBisectorPoint A B C`, establishing unique existence on the open segment
  $(B, C)$.
* **Planar coordinate witness**: explicit verification on the $(3, 4, 5)$ right triangle in
  $\mathbb{R}^2$ with vertices $(0, 0), (3, 0), (0, 4)$ and bisector point $(12/7, 12/7)$,
  together with a midpoint non-bisector contrast.

## Main declarations

* `EuclideanGeometry.angleBisectorPoint`, `EuclideanGeometry.angleBisectorPoint_def`,
  `EuclideanGeometry.angleBisectorPoint_comm_right`: definition, unfolding, and right-endpoint
  symmetry of the angle-bisector point.
* `EuclideanGeometry.wbtw_angleBisectorPoint`, `EuclideanGeometry.sbtw_angleBisectorPoint`,
  `EuclideanGeometry.sbtw_angleBisectorPoint_of_not_collinear`: weak and strict betweenness on
  the opposite side.
* `EuclideanGeometry.dist_angleBisectorPoint_left`,
  `EuclideanGeometry.dist_angleBisectorPoint_right`,
  `EuclideanGeometry.dist_mul_dist_angleBisectorPoint_eq`,
  `EuclideanGeometry.dist_div_dist_angleBisectorPoint_eq`: exact subsegment lengths and side-ratio
  identities.
* `EuclideanGeometry.angle_angleBisectorPoint_eq`,
  `EuclideanGeometry.angle_angleBisectorPoint_left`,
  `EuclideanGeometry.angle_angleBisectorPoint_right`: angle bisection at the apex $A$.
* `EuclideanGeometry.dist_mul_dist_eq_of_angle_eq_of_sbtw`,
  `EuclideanGeometry.dist_div_dist_eq_of_angle_eq_of_sbtw`,
  `EuclideanGeometry.eq_angleBisectorPoint_of_sbtw_of_angle_eq`,
  `EuclideanGeometry.existsUnique_angleBisectorPoint`: direct angle-bisector theorem, converse
  identification, and unique existence.
* `EuclideanGeometry.not_collinear_rightTriangle345`,
  `EuclideanGeometry.angleBisectorPoint_rightTriangle345`,
  `EuclideanGeometry.rightTriangle345_angleBisector_witness`: explicit planar witness in
  $\mathbb{R}^2$.

## References

* Shoya Kise, Takesa Uehara, Takashi Shinzato, *Trigonometric Ratios Can Prove the Pythagorean
  Theorem*, arXiv:2506.06304 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace EuclideanGeometry

section GeneralSpace

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The point on the line $BC$ dividing $[B, C]$ in the ratio $d(A, B) : d(A, C)$, defined as
`AffineMap.lineMap B C (dist A B / (dist A B + dist A C))`. When $A, B, C$ are non-collinear, this
is the foot of the interior angle bisector from $A$ on side $BC$. -/
noncomputable def angleBisectorPoint (A B C : P) : P :=
  AffineMap.lineMap B C (dist A B / (dist A B + dist A C))

/-- Definitional unfolding of `EuclideanGeometry.angleBisectorPoint`. -/
theorem angleBisectorPoint_def (A B C : P) :
    angleBisectorPoint A B C = AffineMap.lineMap B C (dist A B / (dist A B + dist A C)) := by
  rfl

private lemma dist_add_dist_pos_of_ne {A B C : P} (h : A ≠ B ∨ A ≠ C) :
    0 < dist A B + dist A C := by
  rcases h with hab | hac
  · exact add_pos_of_pos_of_nonneg (dist_pos.mpr hab) dist_nonneg
  · exact add_pos_of_nonneg_of_pos dist_nonneg (dist_pos.mpr hac)

/-- Symmetry of `EuclideanGeometry.angleBisectorPoint` under swapping the base vertices $B$ and
$C$. -/
theorem angleBisectorPoint_comm_right (A B C : P) :
    angleBisectorPoint A C B = angleBisectorPoint A B C := by
  rw [angleBisectorPoint_def, angleBisectorPoint_def]
  by_cases h : dist A B + dist A C = 0
  · have hab : dist A B = 0 :=
      le_antisymm (by linarith [dist_nonneg (x := A) (y := C)]) dist_nonneg
    have hac : dist A C = 0 :=
      le_antisymm (by linarith [dist_nonneg (x := A) (y := B)]) dist_nonneg
    have hba : A = B := dist_eq_zero.mp hab
    have hca : A = C := dist_eq_zero.mp hac
    simp [← hba, ← hca]
  · rw [← AffineMap.lineMap_apply_one_sub B C]
    congr 1
    have hsum : dist A C + dist A B ≠ 0 := by rw [add_comm]; exact h
    field_simp [h, hsum]
    ring

/-- The point `EuclideanGeometry.angleBisectorPoint A B C` always lies weakly between $B$ and
$C$. -/
theorem wbtw_angleBisectorPoint (A B C : P) :
    Wbtw ℝ B (angleBisectorPoint A B C) C := by
  rw [angleBisectorPoint_def, wbtw_lineMap_iff]
  by_cases h : A ≠ B ∨ A ≠ C
  · have hpos : 0 < dist A B + dist A C := dist_add_dist_pos_of_ne h
    refine Or.inr ⟨div_nonneg dist_nonneg hpos.le, ?_⟩
    exact (div_le_one hpos).mpr (le_add_of_nonneg_right dist_nonneg)
  · push Not at h
    rcases h with ⟨rfl, rfl⟩
    exact Or.inl rfl

/-- When $A \ne B$, $A \ne C$, and $B \ne C$, `EuclideanGeometry.angleBisectorPoint A B C` lies
strictly between $B$ and $C$. -/
theorem sbtw_angleBisectorPoint {A B C : P} (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    Sbtw ℝ B (angleBisectorPoint A B C) C := by
  rw [angleBisectorPoint_def, sbtw_lineMap_iff]
  have hdab : 0 < dist A B := dist_pos.mpr hab
  have hdac : 0 < dist A C := dist_pos.mpr hac
  have hsum : 0 < dist A B + dist A C := add_pos hdab hdac
  exact ⟨hbc, div_pos hdab hsum, (div_lt_one hsum).mpr (lt_add_of_pos_right _ hdac)⟩

/-- For any non-collinear triple $A, B, C$, `EuclideanGeometry.angleBisectorPoint A B C` lies
strictly between $B$ and $C$. -/
theorem sbtw_angleBisectorPoint_of_not_collinear {A B C : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    Sbtw ℝ B (angleBisectorPoint A B C) C :=
  sbtw_angleBisectorPoint (ne₁₂_of_not_collinear hnc) (ne₁₃_of_not_collinear hnc)
    (ne₂₃_of_not_collinear hnc)

/-- Distance from $B$ to `EuclideanGeometry.angleBisectorPoint A B C` when $A \ne B$ or
$A \ne C$. -/
theorem dist_angleBisectorPoint_left {A B C : P} (h : A ≠ B ∨ A ≠ C) :
    dist B (angleBisectorPoint A B C) = dist B C * dist A B / (dist A B + dist A C) := by
  have hpos : 0 < dist A B + dist A C := dist_add_dist_pos_of_ne h
  have hr : 0 ≤ dist A B / (dist A B + dist A C) := div_nonneg dist_nonneg hpos.le
  rw [angleBisectorPoint_def, dist_comm, dist_lineMap_left, Real.norm_of_nonneg hr]
  ring

/-- Distance from `EuclideanGeometry.angleBisectorPoint A B C` to $C$ when $A \ne B$ or
$A \ne C$. -/
theorem dist_angleBisectorPoint_right {A B C : P} (h : A ≠ B ∨ A ≠ C) :
    dist (angleBisectorPoint A B C) C = dist B C * dist A C / (dist A B + dist A C) := by
  rw [← angleBisectorPoint_comm_right, dist_comm, dist_angleBisectorPoint_left h.symm,
    dist_comm C B, add_comm (dist A C)]

/-- Multiplicative segment-ratio identity for `EuclideanGeometry.angleBisectorPoint`:
$d(A, B)\, d(D, C) = d(A, C)\, d(B, D)$. -/
theorem dist_mul_dist_angleBisectorPoint_eq (A B C : P) :
    dist A B * dist (angleBisectorPoint A B C) C =
      dist A C * dist B (angleBisectorPoint A B C) := by
  by_cases h : A ≠ B ∨ A ≠ C
  · rw [dist_angleBisectorPoint_right h, dist_angleBisectorPoint_left h]
    ring
  · push Not at h
    rcases h with ⟨rfl, rfl⟩
    simp

/-- Fractional segment-ratio identity for `EuclideanGeometry.angleBisectorPoint` when $A \ne C$
and $B \ne C$. -/
theorem dist_div_dist_angleBisectorPoint_eq {A B C : P} (hac : A ≠ C) (hbc : B ≠ C) :
    dist B (angleBisectorPoint A B C) / dist (angleBisectorPoint A B C) C =
      dist A B / dist A C := by
  have hdisj : A ≠ B ∨ A ≠ C := Or.inr hac
  have hdc : dist (angleBisectorPoint A B C) C ≠ 0 := by
    rw [dist_angleBisectorPoint_right hdisj]
    exact div_ne_zero (mul_ne_zero (dist_ne_zero.mpr hbc) (dist_ne_zero.mpr hac))
      (dist_add_dist_pos_of_ne hdisj).ne'
  rw [div_eq_div_iff hdc (dist_ne_zero.mpr hac)]
  linarith [dist_mul_dist_angleBisectorPoint_eq A B C]

private lemma not_collinear_right_of_sbtw {A B C D : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C) :
    ¬Collinear ℝ ({A, D, C} : Set P) := by
  intro hc
  have hB_mem : B ∈ affineSpan ℝ ({A, D, C} : Set P) := by
    have hle : line[ℝ, C, D] ≤ affineSpan ℝ ({A, D, C} : Set P) := by
      refine affineSpan_mono ℝ ?_
      simp [Set.insert_subset_iff]
    exact hle hD.symm.right_mem_affineSpan
  have hc_ins : Collinear ℝ (insert B ({A, D, C} : Set P)) :=
    (collinear_insert_iff_of_mem_affineSpan hB_mem).mpr hc
  exact hnc (hc_ins.subset (by simp [Set.insert_subset_iff]))

private lemma not_collinear_left_of_sbtw {A B C D : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C) :
    ¬Collinear ℝ ({A, B, D} : Set P) := by
  have hnc' : ¬Collinear ℝ ({A, C, B} : Set P) :=
    fun hc ↦ hnc (hc.subset (by simp [Set.insert_subset_iff]))
  have hncADB : ¬Collinear ℝ ({A, D, B} : Set P) :=
    not_collinear_right_of_sbtw hnc' hD.symm
  exact fun hc ↦ hncADB (hc.subset (by simp [Set.insert_subset_iff]))

private lemma sin_angle_eq_of_sbtw (A : P) {B D C : P} (hD : Sbtw ℝ B D C) :
    Real.sin (∠ A D B) = Real.sin (∠ A D C) := by
  have hpi : ∠ B D A + ∠ C D A = Real.pi :=
    InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (A -ᵥ D) hD.angle₁₂₃_eq_pi
  rw [angle_comm B D A, angle_comm C D A] at hpi
  have heq : ∠ A D B = Real.pi - ∠ A D C := by linarith
  rw [heq, Real.sin_pi_sub]

private lemma eq_of_sin_eq_of_pos_of_add_lt_pi {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y < Real.pi) (hsin : Real.sin x = Real.sin y) : x = y := by
  by_cases hx2 : x ≤ Real.pi / 2
  · by_cases hy2 : y ≤ Real.pi / 2
    · exact Real.strictMonoOn_sin.injOn
        ⟨by linarith [Real.pi_pos], hx2⟩ ⟨by linarith [Real.pi_pos], hy2⟩ hsin
    · have hy_gt : Real.pi / 2 < y := lt_of_not_ge hy2
      have hpiy : Real.pi - y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      have hx_mem : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], hx2⟩
      have heq : x = Real.pi - y :=
        Real.strictMonoOn_sin.injOn hx_mem hpiy (by rw [Real.sin_pi_sub]; exact hsin)
      linarith
  · have hx_gt : Real.pi / 2 < x := lt_of_not_ge hx2
    have hy2 : y ≤ Real.pi / 2 := by linarith
    have hpix : Real.pi - x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hy2⟩
    have heq : Real.pi - x = y :=
      Real.strictMonoOn_sin.injOn hpix hy_mem (by rw [Real.sin_pi_sub]; exact hsin)
    linarith

/-- For any non-collinear triple $A, B, C$, the segment from $A$ to
`EuclideanGeometry.angleBisectorPoint A B C` bisects the angle at $A$:
$\angle B A D = \angle D A C$. -/
theorem angle_angleBisectorPoint_eq {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ B A (angleBisectorPoint A B C) = ∠ (angleBisectorPoint A B C) A C := by
  set D := angleBisectorPoint A B C
  have hD : Sbtw ℝ B D C := sbtw_angleBisectorPoint_of_not_collinear hnc
  have hncABD : ¬Collinear ℝ ({A, B, D} : Set P) := not_collinear_left_of_sbtw hnc hD
  have hncADC : ¬Collinear ℝ ({A, D, C} : Set P) := not_collinear_right_of_sbtw hnc hD
  have hncBAD : ¬Collinear ℝ ({B, A, D} : Set P) :=
    fun hc ↦ hncABD (hc.subset (by simp [Set.insert_subset_iff]))
  have hncDAC : ¬Collinear ℝ ({D, A, C} : Set P) :=
    fun hc ↦ hncADC (hc.subset (by simp [Set.insert_subset_iff]))
  have hncBAC : ¬Collinear ℝ ({B, A, C} : Set P) :=
    fun hc ↦ hnc (hc.subset (by simp [Set.insert_subset_iff]))
  have hpos1 : 0 < ∠ B A D := angle_pos_of_not_collinear hncBAD
  have hpos2 : 0 < ∠ D A C := angle_pos_of_not_collinear hncDAC
  have hadd : ∠ B A D + ∠ D A C = ∠ B A C := angle_add_angle_eq_of_sbtw hD
  have hlt_pi : ∠ B A D + ∠ D A C < Real.pi := by
    rw [hadd]
    exact angle_lt_pi_of_not_collinear hncBAC
  have hlaw1 : Real.sin (∠ A D B) * dist D B = Real.sin (∠ B A D) * dist B A :=
    sin_angle_mul_dist_eq_sin_angle_mul_dist A D B
  have hlaw2 : Real.sin (∠ A D C) * dist D C = Real.sin (∠ C A D) * dist C A :=
    sin_angle_mul_dist_eq_sin_angle_mul_dist A D C
  rw [sin_angle_eq_of_sbtw A hD, dist_comm D B, dist_comm B A] at hlaw1
  rw [angle_comm C A D, dist_comm C A] at hlaw2
  have hmul : dist A B * dist D C = dist A C * dist B D :=
    dist_mul_dist_angleBisectorPoint_eq A B C
  have hprod : (dist A B * dist A C) * Real.sin (∠ B A D) =
      (dist A B * dist A C) * Real.sin (∠ D A C) := by
    calc
      (dist A B * dist A C) * Real.sin (∠ B A D)
          = (Real.sin (∠ B A D) * dist A B) * dist A C := by ring
      _ = (Real.sin (∠ A D C) * dist B D) * dist A C := by rw [← hlaw1]
      _ = Real.sin (∠ A D C) * (dist A C * dist B D) := by ring
      _ = Real.sin (∠ A D C) * (dist A B * dist D C) := by rw [← hmul]
      _ = (Real.sin (∠ A D C) * dist D C) * dist A B := by ring
      _ = (Real.sin (∠ D A C) * dist A C) * dist A B := by rw [hlaw2]
      _ = (dist A B * dist A C) * Real.sin (∠ D A C) := by ring
  have hne : dist A B * dist A C ≠ 0 :=
    mul_ne_zero (dist_ne_zero.mpr (ne₁₂_of_not_collinear hnc))
      (dist_ne_zero.mpr (ne₁₃_of_not_collinear hnc))
  exact eq_of_sin_eq_of_pos_of_add_lt_pi hpos1 hpos2 hlt_pi (mul_left_cancel₀ hne hprod)

/-- Left half-angle formula for `EuclideanGeometry.angleBisectorPoint`:
$\angle B A D = \angle B A C / 2$. -/
theorem angle_angleBisectorPoint_left {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ B A (angleBisectorPoint A B C) = ∠ B A C / 2 := by
  have hadd : ∠ B A (angleBisectorPoint A B C) + ∠ (angleBisectorPoint A B C) A C = ∠ B A C :=
    angle_add_angle_eq_of_sbtw (sbtw_angleBisectorPoint_of_not_collinear hnc)
  linarith [angle_angleBisectorPoint_eq hnc]

/-- Right half-angle formula for `EuclideanGeometry.angleBisectorPoint`:
$\angle D A C = \angle B A C / 2$. -/
theorem angle_angleBisectorPoint_right {A B C : P} (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∠ (angleBisectorPoint A B C) A C = ∠ B A C / 2 := by
  rw [← angle_angleBisectorPoint_eq hnc, angle_angleBisectorPoint_left hnc]

/-- **Angle-Bisector Theorem (multiplicative form)**: if $A, B, C$ are non-collinear and $D$ lies
strictly between $B$ and $C$ with $\angle B A D = \angle D A C$, then
$d(A, B)\, d(D, C) = d(A, C)\, d(B, D)$. -/
theorem dist_mul_dist_eq_of_angle_eq_of_sbtw {A B C D : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C)
    (hang : ∠ B A D = ∠ D A C) :
    dist A B * dist D C = dist A C * dist B D := by
  have hncADC : ¬Collinear ℝ ({A, D, C} : Set P) := not_collinear_right_of_sbtw hnc hD
  have hncDAC : ¬Collinear ℝ ({D, A, C} : Set P) :=
    fun hc ↦ hncADC (hc.subset (by simp [Set.insert_subset_iff]))
  have hsin_ang : Real.sin (∠ D A C) ≠ 0 := (sin_pos_of_not_collinear hncDAC).ne'
  have hsin_D : Real.sin (∠ A D C) ≠ 0 := (sin_pos_of_not_collinear hncADC).ne'
  have hlaw1 : Real.sin (∠ A D B) * dist D B = Real.sin (∠ B A D) * dist B A :=
    sin_angle_mul_dist_eq_sin_angle_mul_dist A D B
  have hlaw2 : Real.sin (∠ A D C) * dist D C = Real.sin (∠ C A D) * dist C A :=
    sin_angle_mul_dist_eq_sin_angle_mul_dist A D C
  rw [sin_angle_eq_of_sbtw A hD, dist_comm D B, hang, dist_comm B A] at hlaw1
  rw [angle_comm C A D, dist_comm C A] at hlaw2
  have hprod : (Real.sin (∠ D A C) * Real.sin (∠ A D C)) * (dist A B * dist D C) =
      (Real.sin (∠ D A C) * Real.sin (∠ A D C)) * (dist A C * dist B D) := by
    calc
      (Real.sin (∠ D A C) * Real.sin (∠ A D C)) * (dist A B * dist D C)
          = (Real.sin (∠ D A C) * dist A B) * (Real.sin (∠ A D C) * dist D C) := by ring
      _ = (Real.sin (∠ A D C) * dist B D) * (Real.sin (∠ D A C) * dist A C) := by
          rw [hlaw1, hlaw2]
      _ = (Real.sin (∠ D A C) * Real.sin (∠ A D C)) * (dist A C * dist B D) := by ring
  exact mul_left_cancel₀ (mul_ne_zero hsin_ang hsin_D) hprod

/-- **Angle-Bisector Theorem (ratio form)**: if $A, B, C$ are non-collinear and $D$ lies strictly
between $B$ and $C$ with $\angle B A D = \angle D A C$, then
$d(B, D) / d(D, C) = d(A, B) / d(A, C)$. -/
theorem dist_div_dist_eq_of_angle_eq_of_sbtw {A B C D : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C)
    (hang : ∠ B A D = ∠ D A C) :
    dist B D / dist D C = dist A B / dist A C := by
  have hdc : dist D C ≠ 0 := dist_ne_zero.mpr hD.ne_right
  have hac : dist A C ≠ 0 := dist_ne_zero.mpr (ne₁₃_of_not_collinear hnc)
  rw [div_eq_div_iff hdc hac]
  linarith [dist_mul_dist_eq_of_angle_eq_of_sbtw hnc hD hang]

/-- **Converse identification**: any point $D$ strictly between $B$ and $C$ satisfying
$\angle B A D = \angle D A C$ equals `EuclideanGeometry.angleBisectorPoint A B C`. -/
theorem eq_angleBisectorPoint_of_sbtw_of_angle_eq {A B C D : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) (hD : Sbtw ℝ B D C)
    (hang : ∠ B A D = ∠ D A C) :
    D = angleBisectorPoint A B C := by
  obtain ⟨t, ht, rfl⟩ := hD.mem_image_Ioo
  have hbc : dist B C ≠ 0 := dist_ne_zero.mpr (ne₂₃_of_not_collinear hnc)
  have habc : dist A B + dist A C ≠ 0 :=
    (add_pos (dist_pos.mpr (ne₁₂_of_not_collinear hnc))
      (dist_pos.mpr (ne₁₃_of_not_collinear hnc))).ne'
  have hmul := dist_mul_dist_eq_of_angle_eq_of_sbtw hnc hD hang
  have hbd : dist B (AffineMap.lineMap B C t) = t * dist B C := by
    rw [dist_comm, dist_lineMap_left, Real.norm_of_nonneg ht.1.le]
  have hdc : dist (AffineMap.lineMap B C t) C = (1 - t) * dist B C := by
    rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
  rw [hbd, hdc] at hmul
  have hlin : (dist A B * (1 - t) - dist A C * t) * dist B C = 0 := by linarith
  have hlin' : dist A B * (1 - t) - dist A C * t = 0 := (mul_eq_zero.mp hlin).resolve_right hbc
  have ht_eq : t = dist A B / (dist A B + dist A C) := by
    rw [eq_div_iff habc]
    linarith
  rw [angleBisectorPoint_def, ht_eq]

/-- **Unique existence of the interior angle-bisector foot**: for any non-collinear triple
$A, B, C$, there exists a unique point $D$ strictly between $B$ and $C$ satisfying
$\angle B A D = \angle D A C$. -/
theorem existsUnique_angleBisectorPoint {A B C : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P)) :
    ∃! D : P, Sbtw ℝ B D C ∧ ∠ B A D = ∠ D A C :=
  ⟨angleBisectorPoint A B C,
    ⟨sbtw_angleBisectorPoint_of_not_collinear hnc, angle_angleBisectorPoint_eq hnc⟩,
    fun _ ⟨hD, hang⟩ ↦ eq_angleBisectorPoint_of_sbtw_of_angle_eq hnc hD hang⟩

end GeneralSpace

section PlanarWitness

/-- The standard $(3, 4, 5)$ right-triangle vertices $(0, 0), (3, 0), (0, 4)$ in $\mathbb{R}^2$
are non-collinear. -/
theorem not_collinear_rightTriangle345 :
    ¬Collinear ℝ ({!₂[(0 : ℝ), 0], !₂[3, 0], !₂[0, 4]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← affineIndependent_iff_not_collinear_set,
    affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 0}),
    g x • (![!₂[(0 : ℝ), 0], !₂[3, 0], !₂[0, 4]] x -ᵥ
      ![!₂[(0 : ℝ), 0], !₂[3, 0], !₂[0, 4]] 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨1, by decide⟩ = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    simp [vsub_eq_sub] at h0
    linarith
  have hc1 : g ⟨2, by decide⟩ = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp [vsub_eq_sub] at h1
    linarith
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hc0
  · exact hc1

/-- Exact coordinates of `EuclideanGeometry.angleBisectorPoint` for the $(3, 4, 5)$ triangle
$(0, 0), (3, 0), (0, 4)$ in $\mathbb{R}^2$: it equals $(12/7, 12/7)$. -/
theorem angleBisectorPoint_rightTriangle345 :
    angleBisectorPoint (!₂[(0 : ℝ), 0]) !₂[3, 0] !₂[0, 4] = !₂[12 / 7, 12 / 7] := by
  have hdAB : dist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 0] = 3 := by
    have hsq : dist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 0] ^ 2 = 3 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      norm_num [Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hdAC : dist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 4] = 4 := by
    have hsq : dist (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 4] ^ 2 = 4 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      norm_num [Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  rw [angleBisectorPoint_def, hdAB, hdAC]
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> norm_num

/-- Non-trivial planar witness on the $(3, 4, 5)$ triangle $(0, 0), (3, 0), (0, 4)$ in
$\mathbb{R}^2$: $(12/7, 12/7)$ lies strictly between $(3, 0)$ and $(0, 4)$, divides the
hypotenuse into segments of lengths $15/7$ and $20/7$ in ratio $3 : 4$, bisects the right angle at
$(0, 0)$ into equal $\pi / 4$ angles, and differs from the hypotenuse midpoint $(3/2, 2)$ which
does not bisect the angle. -/
theorem rightTriangle345_angleBisector_witness :
    Sbtw ℝ (!₂[(3 : ℝ), 0]) !₂[12 / 7, 12 / 7] !₂[0, 4] ∧
    dist (!₂[(3 : ℝ), 0]) !₂[12 / 7, 12 / 7] = 15 / 7 ∧
    dist (!₂[(12 / 7 : ℝ), 12 / 7]) !₂[0, 4] = 20 / 7 ∧
    ∠ (!₂[(3 : ℝ), 0]) !₂[0, 0] !₂[12 / 7, 12 / 7] = Real.pi / 4 ∧
    ∠ (!₂[(12 / 7 : ℝ), 12 / 7]) !₂[0, 0] !₂[0, 4] = Real.pi / 4 ∧
    Sbtw ℝ (!₂[(3 : ℝ), 0]) !₂[3 / 2, 2] !₂[0, 4] ∧
    ∠ (!₂[(3 : ℝ), 0]) !₂[0, 0] !₂[3 / 2, 2] ≠ ∠ (!₂[(3 / 2 : ℝ), 2]) !₂[0, 0] !₂[0, 4] := by
  have hnc := not_collinear_rightTriangle345
  have hbis := angleBisectorPoint_rightTriangle345
  have hsbtw : Sbtw ℝ (!₂[(3 : ℝ), 0]) !₂[12 / 7, 12 / 7] !₂[0, 4] := by
    rw [← hbis]
    exact sbtw_angleBisectorPoint_of_not_collinear hnc
  have hd1 : dist (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[12 / 7, 12 / 7] = 15 / 7 := by
    have hsq : dist (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[12 / 7, 12 / 7] ^ 2 =
        (15 / 7) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      norm_num [Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hd2 : dist (!₂[(12 / 7 : ℝ), 12 / 7] : EuclideanSpace ℝ (Fin 2)) !₂[0, 4] = 20 / 7 := by
    have hsq : dist (!₂[(12 / 7 : ℝ), 12 / 7] : EuclideanSpace ℝ (Fin 2)) !₂[0, 4] ^ 2 =
        (20 / 7) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      norm_num [Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hang_right : ∠ (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] !₂[0, 4] =
      Real.pi / 2 := by
    rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [vsub_eq_sub]
  have hang_l : ∠ (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] !₂[12 / 7, 12 / 7] =
      Real.pi / 4 := by
    rw [← hbis, angle_angleBisectorPoint_left hnc, hang_right]
    ring
  have hang_r : ∠ (!₂[(12 / 7 : ℝ), 12 / 7] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] !₂[0, 4] =
      Real.pi / 4 := by
    rw [← hbis, angle_angleBisectorPoint_right hnc, hang_right]
    ring
  have hsbtw_mid : Sbtw ℝ (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[3 / 2, 2] !₂[0, 4] := by
    have hmid : (!₂[(3 / 2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) =
        AffineMap.lineMap (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 4] (1 / 2 : ℝ) := by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> norm_num
    rw [hmid, sbtw_lineMap_iff]
    refine ⟨?_, by norm_num⟩
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num at h0
  have hnot_bis : ∠ (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] !₂[3 / 2, 2] ≠
      ∠ (!₂[(3 / 2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] !₂[0, 4] := by
    intro hbad
    have heq := eq_angleBisectorPoint_of_sbtw_of_angle_eq hnc hsbtw_mid hbad
    rw [hbis] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num at h0
  exact ⟨hsbtw, hd1, hd2, hang_l, hang_r, hsbtw_mid, hnot_bis⟩

end PlanarWitness

end EuclideanGeometry
