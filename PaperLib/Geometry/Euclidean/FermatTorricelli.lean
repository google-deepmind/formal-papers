module

public import PaperLib.Geometry.Euclidean.FermatTorricelli.NormedSpace
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Fermat--Torricelli Points in Euclidean Affine Spaces

This module develops the convex-analytic and Euclidean-geometric foundations of the Fermat--Weber
(Fermat--Torricelli) location problem in real inner product and Euclidean affine spaces, extending
and bridging `PaperLib.Geometry.Euclidean.FermatTorricelli.NormedSpace` from normed vector spaces
to Euclidean affine torsors under standard Lean axioms:

* **Fermat objective, bridge to `PaperLib.NormedSpace`, and unit rays**:
  `PaperLib.EuclideanGeometry.fermatObjective`, `PaperLib.EuclideanGeometry.IsFermatPoint`, and
  `PaperLib.EuclideanGeometry.unitVec`, together with basic algebraic identities and
  affine-to-normed reductions (`PaperLib.EuclideanGeometry.fermatObjective_isometryEquiv`,
  `PaperLib.EuclideanGeometry.isFermatPoint_isometryEquiv_iff`,
  `PaperLib.EuclideanGeometry.fermatObjective_eq_fermatTorricelliObjective`,
  `PaperLib.EuclideanGeometry.isFermatPoint_iff_mem_fermatTorricelliSet`).
* **Convexity**: convexity of the Euclidean distance along affine segments
  (`PaperLib.EuclideanGeometry.dist_lineMap_le`,
  `PaperLib.EuclideanGeometry.convexOn_dist_prod`) and strict convexity along lines whose factor
  projections do not span the same affine line
  (`PaperLib.EuclideanGeometry.strictConvexOn_dist_lineMap`,
  `PaperLib.EuclideanGeometry.strictConvexOn_fermatObjective`).
* **Existence and uniqueness**: for any non-collinear finite family of points in a
  finite-dimensional Euclidean affine space, the Fermat point exists and is unique
  (`PaperLib.EuclideanGeometry.existsUnique_isFermatPoint`,
  `PaperLib.EuclideanGeometry.fermatPoint`,
  `PaperLib.EuclideanGeometry.fermatTorricelliSet_eq_singleton_fermatPoint`).
* **Unit-vector equilibrium and simplex interiority**: Sturm--Lindelöf characterization of
  interior Fermat--Torricelli points via vanishing of the unit-vector sum
  (`PaperLib.EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero`), vertex Fermat--Cavalieri
  optimality (`PaperLib.EuclideanGeometry.isFermatPoint_of_norm_sum_unitVec_le_one`),
  non-optimality of vertices with resultant unit-vector norm exceeding $1$
  (`PaperLib.EuclideanGeometry.not_isFermatPoint_of_one_lt_norm_sum_unitVec`), and strict simplex
  interiority (`PaperLib.Affine.Simplex.isFermatPoint_mem_interior`).
* **Spira--Synge and Torricelli angle relations**: opposite-angle cosine equalities and
  $1 + \cos \angle A_1 A_0 A_2 + \cos \angle A_1 A_0 A_3 + \cos \angle A_2 A_0 A_3 = 0$ for four
  balanced unit rays (`PaperLib.EuclideanGeometry.cos_angle_zero_one_eq_two_three`,
  `PaperLib.EuclideanGeometry.one_add_cos_angle_sum_eq_zero`), the planar $2\pi/3$ equiangular
  property for three balanced unit rays
  (`PaperLib.EuclideanGeometry.angle_eq_two_pi_div_three_of_sum_unitVec_eq_zero`), and invariance
  of Fermat--Torricelli points under positive radial scaling along rays
  (`PaperLib.EuclideanGeometry.isFermatPoint_of_ray_scale`).

## Main declarations

* `PaperLib.EuclideanGeometry.fermatObjective`, `PaperLib.EuclideanGeometry.fermatObjective_eq_sum`,
  `PaperLib.EuclideanGeometry.IsFermatPoint`, `PaperLib.EuclideanGeometry.unitVec`,
  `PaperLib.EuclideanGeometry.unitVec_eq_smul_vsub`,
  `PaperLib.EuclideanGeometry.unitVec_eq_smul_sub`, `PaperLib.EuclideanGeometry.unitVec_self`,
  `PaperLib.EuclideanGeometry.unitVec_symm`
* `PaperLib.EuclideanGeometry.fermatObjective_isometryEquiv`,
  `PaperLib.EuclideanGeometry.isFermatPoint_isometryEquiv_iff`,
  `PaperLib.EuclideanGeometry.fermatObjective_eq_fermatTorricelliObjective`,
  `PaperLib.EuclideanGeometry.isFermatPoint_iff_mem_fermatTorricelliSet`
* `PaperLib.EuclideanGeometry.dist_lineMap_le`, `PaperLib.EuclideanGeometry.convexOn_dist_prod`,
  `PaperLib.EuclideanGeometry.strictConvexOn_dist_lineMap`,
  `PaperLib.EuclideanGeometry.strictConvexOn_fermatObjective`
* `PaperLib.EuclideanGeometry.existsUnique_isFermatPoint`,
  `PaperLib.EuclideanGeometry.fermatPoint`,
  `PaperLib.EuclideanGeometry.fermatTorricelliSet_eq_singleton_fermatPoint`
* `PaperLib.EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero`,
  `PaperLib.EuclideanGeometry.isFermatPoint_of_norm_sum_unitVec_le_one`,
  `PaperLib.EuclideanGeometry.not_isFermatPoint_of_one_lt_norm_sum_unitVec`,
  `PaperLib.Affine.Simplex.isFermatPoint_mem_interior`
* `PaperLib.EuclideanGeometry.cos_angle_zero_one_eq_two_three`,
  `PaperLib.EuclideanGeometry.cos_angle_one_two_eq_zero_three`,
  `PaperLib.EuclideanGeometry.cos_angle_zero_two_eq_one_three`,
  `PaperLib.EuclideanGeometry.one_add_cos_angle_sum_eq_zero`,
  `PaperLib.EuclideanGeometry.angle_eq_two_pi_div_three_of_sum_unitVec_eq_zero`,
  `PaperLib.EuclideanGeometry.isFermatPoint_of_ray_scale`

## References

* [R. Sturm, *Ueber den Punkt kleinster Entfernungssumme von gegebenen Punkten*][Sturm1884] (1884),
  Journal für die reine und angewandte Mathematik 97, 49–62, doi:10.1515/crll.1884.97.49.
* [H. S. M. Coxeter and S. L. Greitzer, *Geometry Revisited*][CoxeterGreitzer1967] (1967),
  Mathematical Association of America, doi:10.5948/upo9780883859346.
* [E. N. Gilbert and H. O. Pollak, *Steiner minimal trees*][GilbertPollak1968] (1968),
  SIAM Journal on Applied Mathematics 16(1), 1–29, doi:10.1137/0116001.
* [M. Hajja, *An Advanced Calculus Approach to Finding the Fermat Point*][Hajja1994] (1994),
  Mathematics Magazine 67(1), 29–34, doi:10.1080/0025570x.1994.11996176.
* [H. Martini, K. J. Swanepoel, and G. Weiss, *The Fermat--Torricelli Problem in Normed Planes
  and Spaces*][MartiniSwanepoelWeiss2002] (2002), Journal of Optimization Theory and Applications
  115, 283–314, doi:10.1023/a:1020884004689.
* [A. Beck and S. Sabach, *Weiszfeld's Method: Old and New Results*][BeckSabach2014] (2014),
  Journal of Optimization Theory and Applications 164, 1–40, doi:10.1007/s10957-014-0586-7.
* Anastasios N. Zachos, *A class of explicit solutions for the Fermat problem for tetrahedra*,
  arXiv:2405.08004 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

section Definitions

section Objective

variable {P : Type*} [PseudoMetricSpace P]

/-- The Fermat--Weber objective function $x \mapsto \sum_{i} d(x, p_i)$ measuring the total
Euclidean distance from $x$ to a finite family of points $p : \iota \to P$. -/
def fermatObjective {ι : Type*} [Fintype ι] (p : ι → P) (x : P) : ℝ :=
  ∑ i : ι, dist x (p i)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.fermatObjective`. -/
theorem fermatObjective_def {ι : Type*} [Fintype ι] (p : ι → P) (x : P) :
    fermatObjective p x = ∑ i : ι, dist x (p i) := by
  unfold fermatObjective
  rfl

/-- Sum expansion of `PaperLib.EuclideanGeometry.fermatObjective`. -/
theorem fermatObjective_eq_sum {ι : Type*} [Fintype ι] (p : ι → P) (x : P) :
    fermatObjective p x = ∑ i : ι, dist x (p i) :=
  fermatObjective_def p x

/-- The Fermat objective is always nonnegative. -/
theorem fermatObjective_nonneg {ι : Type*} [Fintype ι] (p : ι → P) (x : P) :
    0 ≤ fermatObjective p x := by
  rw [fermatObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- The Fermat objective is continuous. -/
@[fun_prop]
theorem continuous_fermatObjective {ι : Type*} [Fintype ι] (p : ι → P) :
    Continuous (fermatObjective p) := by
  unfold fermatObjective
  fun_prop

/-- A point $x \in P$ is a Fermat point of a finite family $p : \iota \to P$ if it globally
minimizes `fermatObjective p`. -/
def IsFermatPoint {ι : Type*} [Fintype ι] (p : ι → P) (x : P) : Prop :=
  ∀ y : P, fermatObjective p x ≤ fermatObjective p y

/-- Unfolding characterization of `PaperLib.EuclideanGeometry.IsFermatPoint`. -/
@[grind =]
theorem isFermatPoint_iff {ι : Type*} [Fintype ι] (p : ι → P) (x : P) :
    IsFermatPoint p x ↔ ∀ y : P, fermatObjective p x ≤ fermatObjective p y := by
  unfold IsFermatPoint
  rfl

end Objective

section NormedBridge

variable {V P : Type*} [NormedAddCommGroup V] [MetricSpace P]

/-- Transferring `fermatObjective` across an isometric equivalence `φ : V ≃ᵢ P` to
`PaperLib.NormedSpace.fermatTorricelliObjective`. -/
theorem fermatObjective_isometryEquiv {ι : Type*} [Fintype ι]
    (φ : V ≃ᵢ P) (p : ι → P) (v : V) :
    fermatObjective p (φ v) =
      PaperLib.NormedSpace.fermatTorricelliObjective (fun i ↦ φ.symm (p i)) v := by
  rw [fermatObjective_def, PaperLib.NormedSpace.fermatTorricelliObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    dist (φ v) (p i) = dist (φ v) (φ (φ.symm (p i))) := by rw [φ.apply_symm_apply]
    _ = dist v (φ.symm (p i)) := φ.dist_eq v (φ.symm (p i))
    _ = ‖v - φ.symm (p i)‖ := dist_eq_norm v (φ.symm (p i))

/-- Characterization of `PaperLib.EuclideanGeometry.IsFermatPoint` via
`PaperLib.NormedSpace.fermatTorricelliSet` under an isometric equivalence `φ : V ≃ᵢ P`. -/
theorem isFermatPoint_isometryEquiv_iff {ι : Type*} [Fintype ι]
    (φ : V ≃ᵢ P) {p : ι → P} {v : V} :
    IsFermatPoint p (φ v) ↔
      v ∈ PaperLib.NormedSpace.fermatTorricelliSet (fun i ↦ φ.symm (p i)) := by
  rw [isFermatPoint_iff, PaperLib.NormedSpace.mem_fermatTorricelliSet_iff_objective]
  constructor
  · intro h w
    simpa only [fermatObjective_isometryEquiv] using h (φ w)
  · intro h y
    have hy := h (φ.symm y)
    rwa [← fermatObjective_isometryEquiv φ p v, ← fermatObjective_isometryEquiv φ p (φ.symm y),
      φ.apply_symm_apply] at hy

/-- On a normed vector space viewed as a Euclidean affine space over itself,
`PaperLib.EuclideanGeometry.fermatObjective` coincides with
`PaperLib.NormedSpace.fermatTorricelliObjective`. -/
theorem fermatObjective_eq_fermatTorricelliObjective {ι : Type*} [Fintype ι]
    (p : ι → V) (x : V) :
    fermatObjective (P := V) p x = PaperLib.NormedSpace.fermatTorricelliObjective p x := by
  rw [fermatObjective_def, PaperLib.NormedSpace.fermatTorricelliObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ dist_eq_norm x (p i)

/-- On a normed vector space viewed as a Euclidean affine space over itself,
`PaperLib.EuclideanGeometry.IsFermatPoint` coincides with membership in
`PaperLib.NormedSpace.fermatTorricelliSet`. -/
theorem isFermatPoint_iff_mem_fermatTorricelliSet {ι : Type*} [Fintype ι]
    (p : ι → V) (x : V) :
    IsFermatPoint (P := V) p x ↔ x ∈ PaperLib.NormedSpace.fermatTorricelliSet p := by
  rw [isFermatPoint_iff, PaperLib.NormedSpace.mem_fermatTorricelliSet_iff_objective]
  simp only [fermatObjective_eq_fermatTorricelliObjective]

end NormedBridge

section UnitVec

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The unit direction vector $d(x, y)^{-1} (y -_{\mathrm{v}} x)$ from $x$ toward $y$
(totalized to $0$ when $x = y$). -/
noncomputable def unitVec (x y : P) : V :=
  (dist x y)⁻¹ • (y -ᵥ x)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.unitVec`. -/
theorem unitVec_def (x y : P) :
    unitVec x y = (dist x y)⁻¹ • (y -ᵥ x) := by
  unfold unitVec
  rfl

/-- Torsor-difference expansion of `PaperLib.EuclideanGeometry.unitVec`. -/
theorem unitVec_eq_smul_vsub (x y : P) :
    (unitVec x y : V) = (dist x y)⁻¹ • (y -ᵥ x) := by
  rfl

/-- Vector-subtraction expansion of `PaperLib.EuclideanGeometry.unitVec` on a normed vector
space. -/
theorem unitVec_eq_smul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    unitVec x y = (dist x y)⁻¹ • (y - x) := by
  rfl

/-- At coincident points, `unitVec x x = 0`. -/
@[simp]
theorem unitVec_self (x : P) : (unitVec x x : V) = 0 := by
  rw [unitVec_eq_smul_vsub, vsub_self, smul_zero]

/-- Reversing the endpoints negates `unitVec`. -/
theorem unitVec_symm (x y : P) : (unitVec x y : V) = -unitVec y x := by
  rw [unitVec_eq_smul_vsub, unitVec_eq_smul_vsub, dist_comm x y,
    ← neg_vsub_eq_vsub_rev y x, smul_neg, neg_neg]

/-- When $x \ne y$, `PaperLib.EuclideanGeometry.unitVec x y` has unit norm. -/
@[simp]
theorem norm_unitVec {x y : P} (hxy : x ≠ y) :
    ‖(unitVec x y : V)‖ = 1 := by
  have hd : ‖y -ᵥ x‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hxy.symm)
  rw [unitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg),
    dist_eq_norm_vsub' V x y, inv_mul_cancel₀ hd]

end UnitVec

end Definitions

section Convexity

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Convexity of the Euclidean distance along simultaneous affine segments in $P \times P$:
$d(\mathrm{lineMap}\,x_1\,x_2\,b, \mathrm{lineMap}\,y_1\,y_2\,b) \le
  a\,d(x_1, y_1) + b\,d(x_2, y_2)$ for $a, b \ge 0$ with $a + b = 1$. -/
theorem dist_lineMap_le (x₁ x₂ y₁ y₂ : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dist (AffineMap.lineMap x₁ x₂ b) (AffineMap.lineMap y₁ y₂ b) ≤
      a * dist x₁ y₁ + b * dist x₂ y₂ := by
  have hdiff : AffineMap.lineMap x₁ x₂ b -ᵥ AffineMap.lineMap y₁ y₂ b =
      a • (x₁ -ᵥ y₁) + b • (x₂ -ᵥ y₂) := by
    have ha' : a = 1 - b := by linarith
    subst ha'
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_comm]
    have hsub : (x₂ -ᵥ x₁) - (y₂ -ᵥ y₁) = (x₂ -ᵥ y₂) - (x₁ -ᵥ y₁) := by
      rw [← vsub_sub_vsub_cancel_right x₂ x₁ y₁, ← vsub_sub_vsub_cancel_right x₂ y₂ y₁]
      abel
    rw [← smul_sub, hsub]
    module
  rw [dist_eq_norm_vsub V, hdiff, dist_eq_norm_vsub V, dist_eq_norm_vsub V]
  calc
    ‖a • (x₁ -ᵥ y₁) + b • (x₂ -ᵥ y₂)‖
        ≤ ‖a • (x₁ -ᵥ y₁)‖ + ‖b • (x₂ -ᵥ y₂)‖ := norm_add_le _ _
    _ = a * ‖x₁ -ᵥ y₁‖ + b * ‖x₂ -ᵥ y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- The Euclidean distance function $(x, y) \mapsto d(x, y)$ is convex on $V \times V$. -/
theorem convexOn_dist_prod :
    ConvexOn ℝ Set.univ (fun q : V × V ↦ dist q.1 q.2) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  have h := dist_lineMap_le q₁.1 q₂.1 q₁.2 q₂.2 ha hb hab
  have ha' : a = 1 - b := by linarith
  subst ha'
  simpa [AffineMap.lineMap_apply_module] using h

/-- In a strictly convex normed affine space, composing the distance function with a line
$t \mapsto (\mathrm{lineMap}\,x_1\,x_2\,t, \mathrm{lineMap}\,y_1\,y_2\,t)$ yields a strictly convex
function on $\mathbb{R}$ whenever the two endpoint segments have distinct velocity vectors and do
not lie on a common affine line. -/
theorem strictConvexOn_dist_lineMap [StrictConvexSpace ℝ V]
    {x₁ x₂ y₁ y₂ : P}
    (hv_ne : (x₂ -ᵥ x₁) - (y₂ -ᵥ y₁) ≠ 0)
    (hnot_line : ∀ c : ℝ,
      (x₁ -ᵥ y₁) + c • ((x₂ -ᵥ x₁) - (y₂ -ᵥ y₁)) ≠ 0) :
    StrictConvexOn ℝ Set.univ
      (fun t : ℝ ↦ dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t)) := by
  refine ⟨convex_univ, fun s _ t _ hst a b ha hb hab ↦ ?_⟩
  let u : V := x₁ -ᵥ y₁
  let v : V := (x₂ -ᵥ x₁) - (y₂ -ᵥ y₁)
  have heval : ∀ r : ℝ,
      dist (AffineMap.lineMap x₁ x₂ r) (AffineMap.lineMap y₁ y₂ r) = ‖u + r • v‖ := by
    intro r
    rw [dist_eq_norm_vsub V]
    congr 1
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_comm, ← smul_sub, add_comm]
  have hlin : u + (a * s + b * t) • v = a • (u + s • v) + b • (u + t • v) := by
    calc
      u + (a * s + b * t) • v = (1 : ℝ) • u + (a * s + b * t) • v := by rw [one_smul]
      _ = (a + b) • u + (a * s + b * t) • v := by rw [hab]
      _ = a • (u + s • v) + b • (u + t • v) := by module
  have hnot_sameRay : ¬ SameRay ℝ (u + s • v) (u + t • v) := by
    rintro (h1 | h2 | ⟨r₁, r₂, hr₁, hr₂, hr_eq⟩)
    · exact hnot_line s h1
    · exact hnot_line t h2
    · by_cases hr_diff : r₁ = r₂
      · subst hr_diff
        have heq := smul_right_injective V hr₁.ne' hr_eq
        have hst_v : (s - t) • v = 0 := by
          calc
            (s - t) • v = (u + s • v) - (u + t • v) := by module
            _ = 0 := sub_eq_zero.mpr heq
        rcases smul_eq_zero.mp hst_v with hst0 | hv0
        · exact hst (sub_eq_zero.mp hst0)
        · exact hv_ne hv0
      · have hdenom : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr_diff
        have hcomb : (r₁ - r₂) • u + (r₁ * s - r₂ * t) • v = 0 := by
          calc
            (r₁ - r₂) • u + (r₁ * s - r₂ * t) • v
                = r₁ • (u + s • v) - r₂ • (u + t • v) := by module
            _ = 0 := sub_eq_zero.mpr hr_eq
        apply hnot_line ((r₁ - r₂)⁻¹ * (r₁ * s - r₂ * t))
        apply smul_right_injective V hdenom
        calc
          (r₁ - r₂) • (u + ((r₁ - r₂)⁻¹ * (r₁ * s - r₂ * t)) • v)
              = (r₁ - r₂) • u + ((r₁ - r₂) * (r₁ - r₂)⁻¹ * (r₁ * s - r₂ * t)) • v := by module
          _ = (r₁ - r₂) • u + (r₁ * s - r₂ * t) • v := by
              rw [mul_inv_cancel₀ hdenom, one_mul]
          _ = 0 := hcomb
          _ = (r₁ - r₂) • (0 : V) := (smul_zero _).symm
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    heval (a * s + b * t), heval s, heval t, hlin]
  have hlt := norm_add_lt_of_not_sameRay (x := a • (u + s • v)) (y := b • (u + t • v)) fun hsr ↦ by
    apply hnot_sameRay
    rcases hsr with h1 | h2 | ⟨r₁, r₂, hr₁, hr₂, hr_eq⟩
    · exact Or.inl ((smul_eq_zero.mp h1).resolve_left ha.ne')
    · exact Or.inr (Or.inl ((smul_eq_zero.mp h2).resolve_left hb.ne'))
    · refine Or.inr (Or.inr ⟨r₁ * a, r₂ * b, mul_pos hr₁ ha, mul_pos hr₂ hb, ?_⟩)
      simpa [mul_smul] using hr_eq
  rwa [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le] at hlt

/-- For a fixed point $p_0 \in P$, the distance function $x \mapsto d(x, p_0)$ satisfies
$d(\mathrm{lineMap}\,x\,y\,b, p_0) \le a\,d(x, p_0) + b\,d(y, p_0)$. -/
private lemma dist_lineMap_right_le (x y p₀ : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    dist (AffineMap.lineMap x y b) p₀ ≤ a * dist x p₀ + b * dist y p₀ := by
  simpa using dist_lineMap_le x y p₀ p₀ ha hb hab

/-- The Fermat objective $x \mapsto \sum_i d(x, p_i)$ satisfies the line-map convexity inequality
on $P$. -/
theorem fermatObjective_lineMap_le {ι : Type*} [Fintype ι] (p : ι → P) (x y : P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    fermatObjective p (AffineMap.lineMap x y b) ≤
      a * fermatObjective p x + b * fermatObjective p y := by
  simp only [fermatObjective_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ dist_lineMap_right_le x y (p i) ha hb hab

/-- If a finite family $p : \iota \to P$ is not collinear in a strictly convex normed affine space,
then `fermatObjective p` is strictly convex along every non-constant affine segment. -/
theorem fermatObjective_lineMap_lt [StrictConvexSpace ℝ V] {ι : Type*} [Fintype ι]
    (p : ι → P) (hnot_col : ¬ Collinear ℝ (Set.range p))
    {x y : P} (hxy : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    fermatObjective p (AffineMap.lineMap x y b) <
      a * fermatObjective p x + b * fermatObjective p y := by
  have hex : ∃ i : ι, ∀ c : ℝ, (x -ᵥ p i) + c • (y -ᵥ x) ≠ 0 := by
    by_contra! hall
    apply hnot_col
    have hne : Nonempty ι := by
      by_contra h
      rw [Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp h)] at hnot_col
      exact hnot_col (collinear_empty ℝ P)
    obtain ⟨i₀⟩ := hne
    have hsub_x : ∀ j : ι, ∃ c : ℝ, p j -ᵥ x = c • (y -ᵥ x) := by
      intro j
      obtain ⟨c, hc⟩ := hall j
      refine ⟨c, ?_⟩
      calc
        p j -ᵥ x = -(x -ᵥ p j) := (neg_vsub_eq_vsub_rev x (p j)).symm
        _ = c • (y -ᵥ x) := neg_eq_of_add_eq_zero_right hc
    obtain ⟨c₀, hc₀⟩ := hsub_x i₀
    rw [collinear_iff_of_mem (Set.mem_range_self i₀)]
    refine ⟨y -ᵥ x, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := hsub_x i
    refine ⟨c - c₀, ?_⟩
    rw [← vsub_eq_zero_iff_eq, vsub_vadd_eq_vsub_sub]
    calc
      (p i -ᵥ p i₀) - (c - c₀) • (y -ᵥ x)
          = ((p i -ᵥ x) - (p i₀ -ᵥ x)) - (c - c₀) • (y -ᵥ x) := by rw [vsub_sub_vsub_cancel_right]
      _ = (c • (y -ᵥ x) - c₀ • (y -ᵥ x)) - (c - c₀) • (y -ᵥ x) := by rw [hc, hc₀]
      _ = 0 := by module
  obtain ⟨i₀, hi₀⟩ := hex
  simp only [fermatObjective_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ dist_lineMap_right_le x y (p i) ha.le hb.le hab)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hsc := strictConvexOn_dist_lineMap (x₁ := x) (x₂ := y) (y₁ := p i₀) (y₂ := p i₀)
    (by simp [vsub_ne_zero.mpr hxy.symm]) (fun c ↦ by simpa using hi₀ c)
  have h01 := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  simpa [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using h01

/-- On a strictly convex normed vector space $V$, `fermatObjective p` is strictly convex on $V$
whenever $p : \iota \to V$ is not collinear. -/
theorem strictConvexOn_fermatObjective [StrictConvexSpace ℝ V] {ι : Type*} [Fintype ι]
    (p : ι → V) (hnot_col : ¬ Collinear ℝ (Set.range p)) :
    StrictConvexOn ℝ Set.univ (fermatObjective p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hlt := fermatObjective_lineMap_lt p hnot_col hxy ha hb hab
  have ha' : a = 1 - b := by linarith
  subst ha'
  simpa [AffineMap.lineMap_apply_module] using hlt

end Convexity

section ExistenceUniqueness

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Every non-collinear finite family of points in a finite-dimensional Euclidean affine space
admits a unique Fermat point. -/
theorem existsUnique_isFermatPoint [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (p : ι → P) (hnot_col : ¬ Collinear ℝ (Set.range p)) :
    ∃! x : P, IsFermatPoint p x := by
  have hne : Nonempty ι := by
    by_contra h
    rw [Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp h)] at hnot_col
    exact hnot_col (collinear_empty ℝ P)
  obtain ⟨i₀⟩ := hne
  let φ : V ≃ᵢ P := IsometryEquiv.vaddConst (p i₀)
  obtain ⟨v₀, hv₀⟩ := PaperLib.NormedSpace.fermatTorricelliSet_nonempty (fun i ↦ φ.symm (p i))
  let x₀ : P := φ v₀
  have hmin : IsFermatPoint p x₀ := (isFermatPoint_isometryEquiv_iff φ).mpr hv₀
  refine ⟨x₀, hmin, fun x₁ hx₁ ↦ ?_⟩
  by_contra hne_x
  have hlt := fermatObjective_lineMap_lt (a := 1 / 2) (b := 1 / 2) p hnot_col hne_x
    (by norm_num) (by norm_num) (by norm_num)
  have h0 : fermatObjective p x₀ ≤ fermatObjective p (AffineMap.lineMap x₁ x₀ (1 / 2 : ℝ)) :=
    hmin _
  have h1 : fermatObjective p x₁ ≤ fermatObjective p x₀ := hx₁ x₀
  linarith

/-- The unique Fermat point of a non-collinear finite point family in a finite-dimensional
Euclidean affine space. -/
noncomputable def fermatPoint [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (p : ι → P) (hnot_col : ¬ Collinear ℝ (Set.range p)) : P :=
  Classical.choose (existsUnique_isFermatPoint p hnot_col)

/-- `PaperLib.EuclideanGeometry.fermatPoint` satisfies
`PaperLib.EuclideanGeometry.IsFermatPoint`. -/
theorem fermatPoint_spec [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (p : ι → P) (hnot_col : ¬ Collinear ℝ (Set.range p)) :
    IsFermatPoint p (fermatPoint p hnot_col) :=
  (Classical.choose_spec (existsUnique_isFermatPoint p hnot_col)).1

/-- Any Fermat point of a non-collinear finite family equals
`PaperLib.EuclideanGeometry.fermatPoint`. -/
theorem fermatPoint_eq [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    {p : ι → P} (hnot_col : ¬ Collinear ℝ (Set.range p)) {x : P} (hx : IsFermatPoint p x) :
    x = fermatPoint p hnot_col :=
  (Classical.choose_spec (existsUnique_isFermatPoint p hnot_col)).2 x hx

/-- Equivalence between `IsFermatPoint` and equality with `fermatPoint`. -/
theorem isFermatPoint_iff_eq_fermatPoint [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (p : ι → P) (hnot_col : ¬ Collinear ℝ (Set.range p)) (x : P) :
    IsFermatPoint p x ↔ x = fermatPoint p hnot_col :=
  ⟨fermatPoint_eq hnot_col, fun h ↦ h ▸ fermatPoint_spec p hnot_col⟩

/-- For a non-collinear finite family in a finite-dimensional real inner product space,
`PaperLib.NormedSpace.fermatTorricelliSet p` is the singleton `{fermatPoint p hnot_col}`. -/
theorem fermatTorricelliSet_eq_singleton_fermatPoint [FiniteDimensional ℝ V] {ι : Type*}
    [Fintype ι] (p : ι → V) (hnot_col : ¬ Collinear ℝ (Set.range p)) :
    PaperLib.NormedSpace.fermatTorricelliSet p = {fermatPoint (V := V) (P := V) p hnot_col} := by
  ext x
  rw [← isFermatPoint_iff_mem_fermatTorricelliSet, isFermatPoint_iff_eq_fermatPoint p hnot_col,
    Set.mem_singleton_iff]

end ExistenceUniqueness

section Equilibrium

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Inner product of two unit direction vectors from a common vertex equals the cosine of the
unoriented Euclidean angle between the rays. -/
theorem inner_unitVec_eq_cos_angle {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) :
    ⟪(unitVec x y : V), (unitVec x z : V)⟫ = Real.cos (∠ y x z) := by
  rw [unitVec_def, unitVec_def, real_inner_smul_left, real_inner_smul_right,
    _root_.EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
    dist_eq_norm_vsub' V x y, dist_eq_norm_vsub' V x z]
  have hy : ‖y -ᵥ x‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hxy.symm)
  have hz : ‖z -ᵥ x‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hxz.symm)
  field_simp [hy, hz]

/-- Supporting subgradient inequality for Euclidean distance: for any $x \ne q$ and $y \in P$,
$d(y, q) - d(x, q) \ge \langle \mathrm{unitVec}(x, q), x -_{\mathrm{v}} y \rangle$. -/
private lemma dist_sub_dist_ge_inner_unitVec {x y q : P} (hxq : x ≠ q) :
    ⟪(unitVec x q : V), x -ᵥ y⟫ ≤ dist y q - dist x q := by
  have hd : 0 < dist x q := dist_pos.mpr hxq
  rw [unitVec_def, real_inner_smul_left]
  have h1 : ⟪q -ᵥ x, q -ᵥ x⟫ + ⟪q -ᵥ x, x -ᵥ y⟫ = ⟪q -ᵥ x, q -ᵥ y⟫ := by
    rw [← inner_add_right, vsub_add_vsub_cancel]
  have h2 : ⟪q -ᵥ x, q -ᵥ y⟫ ≤ dist x q * dist y q := by
    rw [dist_eq_norm_vsub' V x q, dist_eq_norm_vsub' V y q]
    exact real_inner_le_norm _ _
  have hself : ⟪q -ᵥ x, q -ᵥ x⟫ = dist x q * dist x q := by
    rw [real_inner_self_eq_norm_sq, dist_eq_norm_vsub' V x q, sq]
  have hinner : ⟪q -ᵥ x, x -ᵥ y⟫ ≤ dist x q * (dist y q - dist x q) := by linarith
  calc
    (dist x q)⁻¹ * ⟪q -ᵥ x, x -ᵥ y⟫
        ≤ (dist x q)⁻¹ * (dist x q * (dist y q - dist x q)) :=
      mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hd.le)
    _ = dist y q - dist x q := inv_mul_cancel_left₀ hd.ne' _

/-- Second-order quadratic upper bound on radial perturbations of Euclidean distance:
for $x \ne q$, $v \in V$, and $t \in \mathbb{R}$,
$d((t • v) +_{\mathrm{v}} x, q) - d(x, q) \le
  -t \langle \mathrm{unitVec}(x, q), v \rangle + \frac{t^2 \|v\|^2}{2 d(x, q)}$. -/
private lemma dist_vadd_smul_sub_le {x q : P} (hxq : x ≠ q) (v : V) (t : ℝ) :
    dist ((t • v) +ᵥ x) q - dist x q ≤
      -t * ⟪(unitVec x q : V), v⟫ + t ^ 2 * ‖v‖ ^ 2 / (2 * dist x q) := by
  have hd : 0 < dist x q := dist_pos.mpr hxq
  have hsq_nonneg : 0 ≤ (dist ((t • v) +ᵥ x) q - dist x q) ^ 2 := sq_nonneg _
  have hsq_expand : dist ((t • v) +ᵥ x) q ^ 2 =
      dist x q ^ 2 + 2 * t * ⟪x -ᵥ q, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, vadd_vsub_assoc, add_comm,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hlin : 2 * dist x q * (dist ((t • v) +ᵥ x) q - dist x q) ≤
      2 * t * ⟪x -ᵥ q, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [hsq_nonneg]
  have hunit : ⟪x -ᵥ q, v⟫ = -dist x q * ⟪(unitVec x q : V), v⟫ := by
    rw [unitVec_def, real_inner_smul_left, ← neg_vsub_eq_vsub_rev q x, inner_neg_left]
    field_simp [hd.ne']
  rw [hunit] at hlin
  have h2d : 0 < 2 * dist x q := by positivity
  have hdiv : dist ((t • v) +ᵥ x) q - dist x q ≤
      (2 * t * (-dist x q * ⟪(unitVec x q : V), v⟫) + t ^ 2 * ‖v‖ ^ 2) / (2 * dist x q) :=
    (le_div_iff₀ h2d).mpr (by linarith)
  have hsimp : (2 * t * (-dist x q * ⟪(unitVec x q : V), v⟫) + t ^ 2 * ‖v‖ ^ 2) / (2 * dist x q) =
      -t * ⟪(unitVec x q : V), v⟫ + t ^ 2 * ‖v‖ ^ 2 / (2 * dist x q) := by
    field_simp [hd.ne']
  linarith

/-- **Sturm--Lindelöf interior equilibrium theorem**: if $x \notin \mathrm{range}(p)$, then $x$ is a
Fermat point of $p$ if and only if the unit direction vectors from $x$ to the $p_i$ sum to $0$. -/
theorem isFermatPoint_iff_sum_unitVec_eq_zero {ι : Type*} [Fintype ι]
    {p : ι → P} {x : P} (hx : x ∉ Set.range p) :
    IsFermatPoint p x ↔ ∑ i : ι, (unitVec x (p i) : V) = 0 := by
  have hxi : ∀ i : ι, x ≠ p i := fun i h ↦ hx ⟨i, h.symm⟩
  constructor
  · intro hmin
    let S : V := ∑ i : ι, (unitVec x (p i) : V)
    by_contra hS
    have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS
    let C : ℝ := ∑ i : ι, ‖S‖ ^ 2 / (2 * dist x (p i))
    have hC_nonneg : 0 ≤ C :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (by positivity)
    let t : ℝ := ‖S‖ ^ 2 / (2 * (C + 1))
    have ht_pos : 0 < t := by positivity
    have hstep : fermatObjective p ((t • S) +ᵥ x) - fermatObjective p x ≤
        -t * ‖S‖ ^ 2 + t ^ 2 * C := by
      rw [fermatObjective_def, fermatObjective_def, ← Finset.sum_sub_distrib]
      calc
        ∑ i : ι, (dist ((t • S) +ᵥ x) (p i) - dist x (p i))
            ≤ ∑ i : ι, (-t * ⟪(unitVec x (p i) : V), S⟫ +
                t ^ 2 * (‖S‖ ^ 2 / (2 * dist x (p i)))) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h := dist_vadd_smul_sub_le (hxi i) S t
              rwa [mul_div_assoc] at h
        _ = -t * ∑ i : ι, ⟪(unitVec x (p i) : V), S⟫ +
              t ^ 2 * ∑ i : ι, ‖S‖ ^ 2 / (2 * dist x (p i)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = -t * ‖S‖ ^ 2 + t ^ 2 * C := by
              rw [← sum_inner, real_inner_self_eq_norm_sq]
    have ht_mul : t * (C + 1) = ‖S‖ ^ 2 / 2 := by
      dsimp [t]
      have hne : C + 1 ≠ 0 := by linarith
      field_simp [hne]
    have hlt : fermatObjective p ((t • S) +ᵥ x) < fermatObjective p x := by
      nlinarith
    exact not_lt_of_ge (hmin ((t • S) +ᵥ x)) hlt
  · intro hsum y
    have hge : ∀ i : ι, ⟪(unitVec x (p i) : V), x -ᵥ y⟫ ≤ dist y (p i) - dist x (p i) :=
      fun i ↦ dist_sub_dist_ge_inner_unitVec (hxi i)
    have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hge i
    rw [← sum_inner, hsum, inner_zero_left, Finset.sum_sub_distrib, sub_nonneg] at htot
    exact htot

/-- **Sturm--Lindelöf vertex optimality (Fermat--Cavalieri criterion)**: if
$\left\|\sum_{j \ne i} \mathrm{unitVec}(p_i, p_j)\right\| \le 1$, then $p_i$ is a Fermat point of
$p$. -/
theorem isFermatPoint_of_norm_sum_unitVec_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → P) (i : ι)
    (hle : ‖∑ j ∈ Finset.univ.erase i, (unitVec (p i) (p j) : V)‖ ≤ 1) :
    IsFermatPoint p (p i) := by
  intro y
  by_cases hpi_eq : ∃ j ∈ Finset.univ.erase i, p i = p j
  · obtain ⟨j, hj, hij⟩ := hpi_eq
    have hd0 : dist (p i) (p j) = 0 := dist_eq_zero.mpr hij
    have hunit0 : (unitVec (p i) (p j) : V) = 0 := by
      simp [unitVec_def, hd0]
    have hle' : ‖∑ k ∈ (Finset.univ.erase i).erase j, (unitVec (p i) (p k) : V)‖ ≤ 1 := by
      rwa [← Finset.add_sum_erase _ _ hj, hunit0, zero_add] at hle
    have h2 : ∑ k ∈ (Finset.univ.erase i).erase j,
        ⟪(unitVec (p i) (p k) : V), p i -ᵥ y⟫ ≤
        ∑ k ∈ (Finset.univ.erase i).erase j, (dist y (p k) - dist (p i) (p k)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hik : p i = p k
      · simp [hik]
      · exact dist_sub_dist_ge_inner_unitVec hik
    rw [← sum_inner] at h2
    have hcs : -‖∑ k ∈ (Finset.univ.erase i).erase j, (unitVec (p i) (p k) : V)‖ *
        dist y (p i) ≤
        ⟪∑ k ∈ (Finset.univ.erase i).erase j, (unitVec (p i) (p k) : V), p i -ᵥ y⟫ := by
      have hneg := real_inner_le_norm
        (-(∑ k ∈ (Finset.univ.erase i).erase j, (unitVec (p i) (p k) : V))) (p i -ᵥ y)
      rw [inner_neg_left, norm_neg, ← dist_eq_norm_vsub' V y (p i)] at hneg
      linarith
    have hsum_split : ∀ g : ι → ℝ,
        ∑ k : ι, g k = (g i + g j) + ∑ k ∈ (Finset.univ.erase i).erase j, g k := by
      intro g
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) g hj, add_assoc]
    rw [fermatObjective_def, fermatObjective_def, hsum_split (fun k ↦ dist (p i) (p k)),
      hsum_split (fun k ↦ dist y (p k)), dist_self, hd0, ← hij, Finset.sum_sub_distrib] at *
    have hnonneg : 0 ≤ dist y (p i) := dist_nonneg
    nlinarith
  · push Not at hpi_eq
    have hsum : ∑ j ∈ Finset.univ.erase i,
        ⟪(unitVec (p i) (p j) : V), p i -ᵥ y⟫ ≤
        ∑ j ∈ Finset.univ.erase i, (dist y (p j) - dist (p i) (p j)) :=
      Finset.sum_le_sum fun j hj ↦ dist_sub_dist_ge_inner_unitVec (hpi_eq j hj)
    rw [← sum_inner] at hsum
    have hcs : -‖∑ j ∈ Finset.univ.erase i, (unitVec (p i) (p j) : V)‖ * dist y (p i) ≤
        ⟪∑ j ∈ Finset.univ.erase i, (unitVec (p i) (p j) : V), p i -ᵥ y⟫ := by
      have hneg := real_inner_le_norm
        (-(∑ j ∈ Finset.univ.erase i, (unitVec (p i) (p j) : V))) (p i -ᵥ y)
      rw [inner_neg_left, norm_neg, ← dist_eq_norm_vsub' V y (p i)] at hneg
      linarith
    rw [fermatObjective_def, fermatObjective_def,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ dist (p i) (p j)) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ dist y (p j)) (Finset.mem_univ i),
      dist_self, zero_add, Finset.sum_sub_distrib] at *
    have hnonneg : 0 ≤ dist y (p i) := dist_nonneg
    nlinarith

/-- If $p_i$ is distinct from every $p_j$ ($j \ne i$) and
$\left\|\sum_{j \ne i} \mathrm{unitVec}(p_i, p_j)\right\| > 1$, then $p_i$ cannot be a Fermat
point of $p$. -/
theorem not_isFermatPoint_of_one_lt_norm_sum_unitVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → P) (i : ι) (hdistinct : ∀ j ∈ Finset.univ.erase i, p i ≠ p j)
    (hgt : 1 < ‖∑ j ∈ Finset.univ.erase i, (unitVec (p i) (p j) : V)‖) :
    ¬ IsFermatPoint p (p i) := by
  intro hmin
  let S : V := ∑ j ∈ Finset.univ.erase i, (unitVec (p i) (p j) : V)
  have hS_pos : 0 < ‖S‖ := lt_trans zero_lt_one hgt
  let C : ℝ := ∑ j ∈ Finset.univ.erase i, ‖S‖ ^ 2 / (2 * dist (p i) (p j))
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (by positivity)
  let t : ℝ := ‖S‖ * (‖S‖ - 1) / (2 * (C + 1))
  have ht_pos : 0 < t := by
    have : 0 < ‖S‖ - 1 := sub_pos.mpr hgt
    positivity
  have hstep : fermatObjective p ((t • S) +ᵥ p i) - fermatObjective p (p i) ≤
      t * ‖S‖ * (1 - ‖S‖) + t ^ 2 * C := by
    rw [fermatObjective_def, fermatObjective_def,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ dist ((t • S) +ᵥ p i) (p j))
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ dist (p i) (p j)) (Finset.mem_univ i),
      dist_self, zero_add]
    have hdi : dist ((t • S) +ᵥ p i) (p i) = t * ‖S‖ := by
      rw [dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [hdi, add_sub_assoc, ← Finset.sum_sub_distrib]
    have hsum_le : ∑ j ∈ Finset.univ.erase i, (dist ((t • S) +ᵥ p i) (p j) - dist (p i) (p j)) ≤
        -t * ‖S‖ ^ 2 + t ^ 2 * C := by
      calc
        ∑ j ∈ Finset.univ.erase i, (dist ((t • S) +ᵥ p i) (p j) - dist (p i) (p j))
            ≤ ∑ j ∈ Finset.univ.erase i, (-t * ⟪(unitVec (p i) (p j) : V), S⟫ +
                t ^ 2 * (‖S‖ ^ 2 / (2 * dist (p i) (p j)))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have h := dist_vadd_smul_sub_le (hdistinct j hj) S t
              rwa [mul_div_assoc] at h
        _ = -t * ∑ j ∈ Finset.univ.erase i, ⟪(unitVec (p i) (p j) : V), S⟫ +
              t ^ 2 * ∑ j ∈ Finset.univ.erase i, ‖S‖ ^ 2 / (2 * dist (p i) (p j)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = -t * ‖S‖ ^ 2 + t ^ 2 * C := by
              rw [← sum_inner, real_inner_self_eq_norm_sq]
    linarith
  have ht_mul : t * (C + 1) = ‖S‖ * (‖S‖ - 1) / 2 := by
    dsimp [t]
    have hne : C + 1 ≠ 0 := by linarith
    field_simp [hne]
  have hlt : fermatObjective p ((t • S) +ᵥ p i) < fermatObjective p (p i) := by
    nlinarith
  exact not_lt_of_ge (hmin ((t • S) +ᵥ p i)) hlt

/-- **Invariance under positive radial ray scaling**: if $x \notin \mathrm{range}(p)$ is a Fermat
point of $p$ and each $q_i$ lies on the open ray from $x$ through $p_i$
($q_i -_{\mathrm{v}} x = t_i (p_i -_{\mathrm{v}} x)$ with $t_i > 0$), then $x$ is also a Fermat
point of $q$. -/
theorem isFermatPoint_of_ray_scale {ι : Type*} [Fintype ι]
    {p q : ι → P} {x : P} (hx : x ∉ Set.range p) (hp : IsFermatPoint p x)
    {t : ι → ℝ} (ht : ∀ i : ι, 0 < t i)
    (hray : ∀ i : ι, q i -ᵥ x = t i • (p i -ᵥ x)) :
    IsFermatPoint q x := by
  have hxi : ∀ i : ι, x ≠ p i := fun i h ↦ hx ⟨i, h.symm⟩
  have hxq : x ∉ Set.range q := by
    rintro ⟨i, hqi⟩
    have h0 : t i • (p i -ᵥ x) = 0 := by
      rw [← hray i, hqi, vsub_self]
    rcases smul_eq_zero.mp h0 with hti | hpi
    · exact (ht i).ne' hti
    · exact hxi i (vsub_eq_zero_iff_eq.mp hpi).symm
  have hunit_eq : ∀ i : ι, (unitVec x (q i) : V) = unitVec x (p i) := by
    intro i
    rw [unitVec_def, unitVec_def, hray i, dist_eq_norm_vsub' V x (q i),
      dist_eq_norm_vsub' V x (p i), hray i, norm_smul, Real.norm_of_nonneg (ht i).le,
      mul_inv, smul_smul]
    congr 1
    have hti : t i ≠ 0 := (ht i).ne'
    field_simp [hti]
  rw [isFermatPoint_iff_sum_unitVec_eq_zero hxq]
  simp_rw [hunit_eq]
  exact (isFermatPoint_iff_sum_unitVec_eq_zero hx).mp hp

private theorem nonvacuity_fermatPoint_fin2 :
    ∃ (p : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
      p 0 ≠ p 1 ∧ IsFermatPoint p x := by
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 1
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![-v, v]
  have hne : p 0 ≠ p 1 := by
    intro h
    have h0 : (-v) 0 = v 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    change -(1 : ℝ) = 1 at h0
    norm_num at h0
  have hx_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Set.range p := by
    rintro ⟨i, hi⟩
    fin_cases i
    · have h0 : (-v) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (· 0) hi
      change -(1 : ℝ) = 0 at h0
      norm_num at h0
    · have h0 : v 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (· 0) hi
      change (1 : ℝ) = 0 at h0
      norm_num at h0
  refine ⟨p, 0, hne, (isFermatPoint_iff_sum_unitVec_eq_zero hx_not).mpr ?_⟩
  rw [Fin.sum_univ_two]
  have hd_eq : dist (0 : EuclideanSpace ℝ (Fin 2)) (-v) = dist 0 v := by
    rw [dist_zero_left, dist_zero_left, norm_neg]
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, unitVec_eq_smul_sub, sub_zero,
    hd_eq, smul_neg, neg_add_cancel]

end Equilibrium

section Angles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Spira--Synge relation (I)**: if four points $p_0, p_1, p_2, p_3 \ne x$ have balanced unit
direction vectors from $x$, then $\cos \angle p_0 x p_1 = \cos \angle p_2 x p_3$. -/
theorem cos_angle_zero_one_eq_two_three {p : Fin 4 → P} {x : P}
    (hx : x ∉ Set.range p) (hsum : ∑ i : Fin 4, (unitVec x (p i) : V) = 0) :
    Real.cos (∠ (p 0) x (p 1)) = Real.cos (∠ (p 2) x (p 3)) := by
  have hxi : ∀ i : Fin 4, x ≠ p i := fun i h ↦ hx ⟨i, h.symm⟩
  let u : Fin 4 → V := fun i ↦ unitVec x (p i)
  have hu_norm : ∀ i : Fin 4, ‖u i‖ = 1 := fun i ↦ norm_unitVec (hxi i)
  have hsplit : u 0 + u 1 = -(u 2 + u 3) := by
    rw [Fin.sum_univ_four] at hsum
    exact eq_neg_of_add_eq_zero_left (by simpa [u, add_assoc] using hsum)
  have hsq : ‖u 0 + u 1‖ ^ 2 = ‖u 2 + u 3‖ ^ 2 := by
    rw [hsplit, norm_neg]
  rw [norm_add_sq_real, norm_add_sq_real, hu_norm 0, hu_norm 1, hu_norm 2, hu_norm 3] at hsq
  have h01 : ⟪u 0, u 1⟫ = Real.cos (∠ (p 0) x (p 1)) := inner_unitVec_eq_cos_angle (hxi 0) (hxi 1)
  have h23 : ⟪u 2, u 3⟫ = Real.cos (∠ (p 2) x (p 3)) := inner_unitVec_eq_cos_angle (hxi 2) (hxi 3)
  linarith

/-- **Spira--Synge relation (II)**: if four points $p_0, p_1, p_2, p_3 \ne x$ have balanced unit
direction vectors from $x$, then $\cos \angle p_1 x p_2 = \cos \angle p_0 x p_3$. -/
theorem cos_angle_one_two_eq_zero_three {p : Fin 4 → P} {x : P}
    (hx : x ∉ Set.range p) (hsum : ∑ i : Fin 4, (unitVec x (p i) : V) = 0) :
    Real.cos (∠ (p 1) x (p 2)) = Real.cos (∠ (p 0) x (p 3)) := by
  have hxi : ∀ i : Fin 4, x ≠ p i := fun i h ↦ hx ⟨i, h.symm⟩
  let u : Fin 4 → V := fun i ↦ unitVec x (p i)
  have hu_norm : ∀ i : Fin 4, ‖u i‖ = 1 := fun i ↦ norm_unitVec (hxi i)
  have hsplit : u 1 + u 2 = -(u 0 + u 3) := by
    rw [Fin.sum_univ_four] at hsum
    apply eq_neg_of_add_eq_zero_left
    calc
      (u 1 + u 2) + (u 0 + u 3) = u 0 + u 1 + u 2 + u 3 := by abel
      _ = 0 := hsum
  have hsq : ‖u 1 + u 2‖ ^ 2 = ‖u 0 + u 3‖ ^ 2 := by
    rw [hsplit, norm_neg]
  rw [norm_add_sq_real, norm_add_sq_real, hu_norm 0, hu_norm 1, hu_norm 2, hu_norm 3] at hsq
  have h12 : ⟪u 1, u 2⟫ = Real.cos (∠ (p 1) x (p 2)) := inner_unitVec_eq_cos_angle (hxi 1) (hxi 2)
  have h03 : ⟪u 0, u 3⟫ = Real.cos (∠ (p 0) x (p 3)) := inner_unitVec_eq_cos_angle (hxi 0) (hxi 3)
  linarith

/-- **Spira--Synge relation (III)**: if four points $p_0, p_1, p_2, p_3 \ne x$ have balanced unit
direction vectors from $x$, then $\cos \angle p_0 x p_2 = \cos \angle p_1 x p_3$. -/
theorem cos_angle_zero_two_eq_one_three {p : Fin 4 → P} {x : P}
    (hx : x ∉ Set.range p) (hsum : ∑ i : Fin 4, (unitVec x (p i) : V) = 0) :
    Real.cos (∠ (p 0) x (p 2)) = Real.cos (∠ (p 1) x (p 3)) := by
  have hxi : ∀ i : Fin 4, x ≠ p i := fun i h ↦ hx ⟨i, h.symm⟩
  let u : Fin 4 → V := fun i ↦ unitVec x (p i)
  have hu_norm : ∀ i : Fin 4, ‖u i‖ = 1 := fun i ↦ norm_unitVec (hxi i)
  have hsplit : u 0 + u 2 = -(u 1 + u 3) := by
    rw [Fin.sum_univ_four] at hsum
    apply eq_neg_of_add_eq_zero_left
    calc
      (u 0 + u 2) + (u 1 + u 3) = u 0 + u 1 + u 2 + u 3 := by abel
      _ = 0 := hsum
  have hsq : ‖u 0 + u 2‖ ^ 2 = ‖u 1 + u 3‖ ^ 2 := by
    rw [hsplit, norm_neg]
  rw [norm_add_sq_real, norm_add_sq_real, hu_norm 0, hu_norm 1, hu_norm 2, hu_norm 3] at hsq
  have h02 : ⟪u 0, u 2⟫ = Real.cos (∠ (p 0) x (p 2)) := inner_unitVec_eq_cos_angle (hxi 0) (hxi 2)
  have h13 : ⟪u 1, u 3⟫ = Real.cos (∠ (p 1) x (p 3)) := inner_unitVec_eq_cos_angle (hxi 1) (hxi 3)
  linarith

/-- **Spira--Synge cosine sum identity**: if four points $p_0, p_1, p_2, p_3 \ne x$ have balanced
unit direction vectors from $x$, then
$1 + \cos \angle p_0 x p_1 + \cos \angle p_0 x p_2 + \cos \angle p_1 x p_2 = 0$. -/
theorem one_add_cos_angle_sum_eq_zero {p : Fin 4 → P} {x : P}
    (hx : x ∉ Set.range p) (hsum : ∑ i : Fin 4, (unitVec x (p i) : V) = 0) :
    1 + Real.cos (∠ (p 0) x (p 1)) + Real.cos (∠ (p 0) x (p 2)) +
      Real.cos (∠ (p 1) x (p 2)) = 0 := by
  have hxi : ∀ i : Fin 4, x ≠ p i := fun i h ↦ hx ⟨i, h.symm⟩
  let u : Fin 4 → V := fun i ↦ unitVec x (p i)
  have hu_norm : ∀ i : Fin 4, ‖u i‖ = 1 := fun i ↦ norm_unitVec (hxi i)
  have hu3 : u 3 = -(u 0 + u 1 + u 2) := by
    rw [Fin.sum_univ_four] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  have hsq : ‖u 0 + u 1 + u 2‖ ^ 2 = 1 := by
    have h1 : ‖u 3‖ ^ 2 = 1 := by rw [hu_norm 3]; norm_num
    rwa [hu3, norm_neg] at h1
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
    hu_norm 0, hu_norm 1, hu_norm 2] at hsq
  have h01 : ⟪u 0, u 1⟫ = Real.cos (∠ (p 0) x (p 1)) := inner_unitVec_eq_cos_angle (hxi 0) (hxi 1)
  have h02 : ⟪u 0, u 2⟫ = Real.cos (∠ (p 0) x (p 2)) := inner_unitVec_eq_cos_angle (hxi 0) (hxi 2)
  have h12 : ⟪u 1, u 2⟫ = Real.cos (∠ (p 1) x (p 2)) := inner_unitVec_eq_cos_angle (hxi 1) (hxi 2)
  linarith

/-- **Torricelli's planar equiangular identity**: if three points $p_0, p_1, p_2 \ne x$ have
balanced unit direction vectors from $x$, then each pairwise angle at $x$ equals $2\pi/3$. -/
theorem angle_eq_two_pi_div_three_of_sum_unitVec_eq_zero {p : Fin 3 → P} {x : P}
    (hx : x ∉ Set.range p) (hsum : ∑ i : Fin 3, (unitVec x (p i) : V) = 0) :
    ∠ (p 0) x (p 1) = 2 * Real.pi / 3 ∧
      ∠ (p 1) x (p 2) = 2 * Real.pi / 3 ∧
      ∠ (p 0) x (p 2) = 2 * Real.pi / 3 := by
  have hxi : ∀ i : Fin 3, x ≠ p i := fun i h ↦ hx ⟨i, h.symm⟩
  let u : Fin 3 → V := fun i ↦ unitVec x (p i)
  have hu_norm : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ norm_unitVec (hxi i)
  have hsum' : u 0 + u 1 + u 2 = 0 := by
    rw [Fin.sum_univ_three] at hsum
    exact hsum
  have hcos_pair : ∀ (i j k : Fin 3),
      u i + u j = -u k → Real.cos (∠ (p i) x (p j)) = Real.cos (2 * Real.pi / 3) := by
    intro i j k hijk
    have hsq : ‖u i + u j‖ ^ 2 = 1 := by
      rw [hijk, norm_neg, hu_norm k]
      norm_num
    rw [norm_add_sq_real, hu_norm i, hu_norm j] at hsq
    have hij : ⟪u i, u j⟫ = Real.cos (∠ (p i) x (p j)) :=
      inner_unitVec_eq_cos_angle (hxi i) (hxi j)
    have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  have hang_eq : ∀ i j : Fin 3,
      Real.cos (∠ (p i) x (p j)) = Real.cos (2 * Real.pi / 3) →
      ∠ (p i) x (p j) = 2 * Real.pi / 3 := by
    intro i j hcos
    exact Real.injOn_cos
      ⟨_root_.EuclideanGeometry.angle_nonneg _ _ _, _root_.EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
  refine ⟨?_, ?_, ?_⟩
  · apply hang_eq 0 1
    exact hcos_pair 0 1 2 (eq_neg_of_add_eq_zero_left hsum')
  · apply hang_eq 1 2
    apply hcos_pair 1 2 0
    apply eq_neg_of_add_eq_zero_left
    calc
      (u 1 + u 2) + u 0 = u 0 + u 1 + u 2 := by abel
      _ = 0 := hsum'
  · apply hang_eq 0 2
    apply hcos_pair 0 2 1
    apply eq_neg_of_add_eq_zero_left
    calc
      (u 0 + u 2) + u 1 = u 0 + u 1 + u 2 := by abel
      _ = 0 := hsum'

end Angles

end PaperLib.EuclideanGeometry

namespace PaperLib.Affine.Simplex

section SimplexInterior

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If $x \notin \mathrm{range}(s.\mathrm{points})$ is a Fermat point of an $n$-simplex $s$
($n \ge 1$) in a real inner product space, then $x$ lies in the open simplex interior
$s.\mathrm{interior}$ (all barycentric coordinates of $x$ are strictly positive). -/
theorem isFermatPoint_mem_interior {n : ℕ} [NeZero n] (s : _root_.Affine.Simplex ℝ V n)
    {x : V} (hx_not : x ∉ Set.range s.points)
    (hmin : EuclideanGeometry.IsFermatPoint s.points x) :
    x ∈ s.interior := by
  have hxi : ∀ i : Fin (n + 1), x ≠ s.points i := fun i h ↦ hx_not ⟨i, h.symm⟩
  have hsum := (EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hx_not).mp hmin
  let r : Fin (n + 1) → ℝ := fun i ↦ (dist x (s.points i))⁻¹
  have hr_pos : ∀ i : Fin (n + 1), 0 < r i := fun i ↦ inv_pos.mpr (dist_pos.mpr (hxi i))
  let R : ℝ := ∑ i : Fin (n + 1), r i
  have hR_pos : 0 < R := Finset.sum_pos (fun i _ ↦ hr_pos i) Finset.univ_nonempty
  let w : Fin (n + 1) → ℝ := fun i ↦ r i / R
  have hw_pos : ∀ i : Fin (n + 1), 0 < w i := fun i ↦ div_pos (hr_pos i) hR_pos
  have hw_sum : ∑ i : Fin (n + 1), w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hR_pos.ne'
  have hcomb : Finset.univ.affineCombination ℝ s.points w = x := by
    rw [s.affineCombination_univ_eq_sum_smul hw_sum]
    have hsub : ∑ i : Fin (n + 1), w i • (s.points i - x) = 0 := by
      have hunit : ∀ i : Fin (n + 1),
          w i • (s.points i - x) = R⁻¹ • (EuclideanGeometry.unitVec x (s.points i) : V) := by
        intro i
        simp only [w, r, EuclideanGeometry.unitVec_def, vsub_eq_sub, div_eq_inv_mul, mul_smul]
      simp_rw [hunit, ← Finset.smul_sum, hsum, smul_zero]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul] at hsub
    exact sub_eq_zero.mp hsub
  rw [← hcomb, s.affineCombination_mem_interior_iff hw_sum]
  intro i
  refine ⟨hw_pos i, ?_⟩
  have hle : w i ≤ ∑ j : Fin (n + 1), w j :=
    Finset.single_le_sum (fun j _ ↦ (hw_pos j).le) (Finset.mem_univ i)
  have hne : w i ≠ 1 := by
    intro hwi
    have hother : ∀ j ∈ Finset.univ.erase i, w j = 0 := by
      have hsum' : w i + ∑ j ∈ Finset.univ.erase i, w j = 1 := by
        rwa [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
      have hrem : ∑ j ∈ Finset.univ.erase i, w j = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hw_pos j).le).mp hrem
    have h1_ne_0 : ∃ j : Fin (n + 1), j ≠ i := by
      have hcard : 1 < Fintype.card (Fin (n + 1)) := by
        simp [NeZero.pos n]
      exact Fintype.exists_ne_of_one_lt_card hcard i
    obtain ⟨j, hji⟩ := h1_ne_0
    have hj0 := hother j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    linarith [hw_pos j]
  rw [hw_sum] at hle
  exact lt_of_le_of_ne hle hne

end SimplexInterior

end PaperLib.Affine.Simplex
