module

public import PaperLib.Geometry.Hyperbolic.TriangleExistence
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

import TauCeti.LinearAlgebra.CrossProduct

/-!
# Spherical Triangles, Excess, Euler–Cagnoli Formulas, and Gram Realization

This module develops Euclidean 3D cross-product and scalar triple-product infrastructure on
`EuclideanSpace ℝ (Fin 3)` together with intrinsic spherical triangle geometry on the unit
$2$-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:

- **3D Euclidean cross and triple products**: `EuclideanSpace.cross` and
  `EuclideanSpace.tripleProd`, equipped with antisymmetry, bilinearity, orthogonality, the
  Lagrange/Binet–Cauchy inner-product identity, BAC–CAB vector triple product identities,
  determinant and Gram-determinant formulas, and linear-independence equivalences.
- **Gram matrix realization and rigidity on $S^2$**: the polynomial identity linking
  $2(1+p)(1+q)(1+r) - (1+p+q+r)^2$ to the Gram determinant $1 + 2pqr - p^2 - q^2 - r^2$,
  explicit realization of any admissible triple $(p, q, r) \in (-1, 1)^3$ by unit vectors on
  $S^2$ with positive orientation (`InnerProductGeometry.exists_unit_vectors_inner_eq`), and
  uniqueness up to a linear isometric equivalence of $\mathbb{R}^3$
  (`InnerProductGeometry.exists_linearIsometryEquiv_of_inner_eq`).
- **Spherical excess and Euler–Cagnoli / van Oosterom–Strackee formulas**: the spherical excess
  `InnerProductGeometry.sphericalExcess` on the unit sphere of any real inner product space,
  Girard's strict excess bounds $0 < \Omega < 2\pi$, Euler's half-area cosine formula, Cagnoli's
  half-area sine formula, the van Oosterom–Strackee complex identity and argument formula, and
  the $\tan(\Omega / 2)$ / $\alpha = 0$ specializations.
- **Napier's rules and spherical circumcenter**: the three right-spherical-triangle identities
  (`InnerProductGeometry.napier_right_triangle_rules`), the circumcenter central-angle identity,
  and existence and uniqueness of the spherical circumcenter of any nondegenerate spherical
  triangle on $S^2$, accompanied by concrete positive and negative witnesses.

## Main declarations

- `EuclideanSpace.cross`, `EuclideanSpace.tripleProd`, `EuclideanSpace.inner_cross_cross`,
  `EuclideanSpace.cross_cross_right`, `EuclideanSpace.cross_cross_left`,
  `EuclideanSpace.cross_ne_zero_iff_linearIndependent`, `EuclideanSpace.tripleProd_sq`,
  `EuclideanSpace.tripleProd_sq_of_norm_one`,
  `EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent`,
  `EuclideanSpace.cross_cross_eq_tripleProd_smul`: 3D Euclidean cross and scalar triple products.
- `InnerProductGeometry.two_mul_one_add_prod_sub_sq`,
  `InnerProductGeometry.exists_unit_vectors_inner_eq`,
  `InnerProductGeometry.exists_linearIsometryEquiv_of_inner_eq`: Gram realization and congruence
  rigidity on $S^2$.
- `InnerProductGeometry.sphericalExcess`, `InnerProductGeometry.sphericalExcess_pos`,
  `InnerProductGeometry.sphericalExcess_lt_two_pi`,
  `InnerProductGeometry.cos_sphericalExcess_div_two`,
  `InnerProductGeometry.sin_sphericalExcess_div_two`,
  `InnerProductGeometry.vanOosterom_strackee_complex`,
  `InnerProductGeometry.arg_vanOosterom_strackee`,
  `InnerProductGeometry.tan_sphericalExcess_div_two`,
  `InnerProductGeometry.sphericalExcess_eq_pi_of_sum_eq_zero`: spherical excess bounds and
  Euler–Cagnoli / van Oosterom–Strackee formulas.
- `InnerProductGeometry.napier_right_triangle_rules`,
  `InnerProductGeometry.sphericalAngle_eq_angle_sub_smul`,
  `InnerProductGeometry.existsUnique_sphericalCircumcenter`: Napier's rules and spherical
  circumcenter existence and uniqueness.
- `InnerProductGeometry.sphericalExcess_octant_witness`,
  `InnerProductGeometry.sphericalExcess_pi_witness`,
  `EuclideanSpace.exists_tripleProd_eq_zero_witness`: concrete positive and negative witnesses.

## References

* Giovanni Federico Gronchi, *Orbit determination with the Keplerian integrals*,
  arXiv:2111.02406 (2021) (source licensed under CC BY 4.0).
-/

public section

open Real Matrix WithLp
open scoped Matrix RealInnerProductSpace

/-! ### 1. Euclidean 3D cross product and scalar triple product -/

namespace EuclideanSpace

/-- The Euclidean cross product $u \times v$ of two vectors in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def cross (u v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  toLp 2 (ofLp u ⨯₃ ofLp v)

/-- Definitional unfolding of `EuclideanSpace.cross`. -/
theorem cross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    u.cross v = toLp 2 (ofLp u ⨯₃ ofLp v) := rfl

@[simp, grind =]
theorem ofLp_cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ofLp (u.cross v) = ofLp u ⨯₃ ofLp v := rfl

private lemma inner_eq_dot (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Antisymmetry of the 3D Euclidean cross product: `v.cross u = -(u.cross v)`. -/
theorem cross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    v.cross u = -(u.cross v) := by
  ext i
  have h := congr_fun (_root_.cross_anticomm (ofLp u) (ofLp v)) i
  simpa [ofLp_cross] using h.symm

@[simp, grind =]
theorem cross_self (u : EuclideanSpace ℝ (Fin 3)) : u.cross u = 0 := by
  ext i
  simp [ofLp_cross]

/-- Left additivity of the 3D Euclidean cross product. -/
theorem cross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    (u₁ + u₂).cross v = u₁.cross v + u₂.cross v := by
  ext i
  simp [ofLp_cross, map_add]

/-- Right additivity of the 3D Euclidean cross product. -/
theorem cross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    u.cross (v₁ + v₂) = u.cross v₁ + u.cross v₂ := by
  ext i
  simp [ofLp_cross, map_add]

/-- Left scalar linearity of the 3D Euclidean cross product. -/
theorem cross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    (c • u).cross v = c • u.cross v := by
  ext i
  simp [ofLp_cross, map_smul]

/-- Right scalar linearity of the 3D Euclidean cross product. -/
theorem cross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    u.cross (c • v) = c • u.cross v := by
  ext i
  simp [ofLp_cross, map_smul]

@[simp, grind =]
theorem inner_self_cross (u v : EuclideanSpace ℝ (Fin 3)) : ⟪u, u.cross v⟫ = 0 := by
  rw [inner_eq_dot, ofLp_cross, dot_self_cross]

@[simp, grind =]
theorem inner_cross_self (u v : EuclideanSpace ℝ (Fin 3)) : ⟪v, u.cross v⟫ = 0 := by
  rw [inner_eq_dot, ofLp_cross, dot_cross_self]

/-- **Lagrange / Binet–Cauchy identity** for the 3D Euclidean cross product. -/
theorem inner_cross_cross (u v w z : EuclideanSpace ℝ (Fin 3)) :
    ⟪u.cross v, w.cross z⟫ = ⟪u, w⟫ * ⟪v, z⟫ - ⟪u, z⟫ * ⟪v, w⟫ := by
  simp only [inner_eq_dot, ofLp_cross, cross_dot_cross]

/-- Squared norm of the 3D Euclidean cross product:
`‖u.cross v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2`. -/
theorem norm_sq_cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u.cross v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross_cross, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- **BAC–CAB vector triple product identity** (right-associated):
`u.cross (v.cross w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem cross_cross_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    u.cross (v.cross w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  have h := congr_fun (_root_.cross_cross_eq_smul_sub_smul' (ofLp u) (ofLp v) (ofLp w)) i
  simpa [ofLp_cross, inner_eq_dot, dotProduct_comm (ofLp v) (ofLp u)] using h

/-- **BAC–CAB vector triple product identity** (left-associated):
`(u.cross v).cross w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem cross_cross_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    (u.cross v).cross w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i
  have h := congr_fun (_root_.cross_cross_eq_smul_sub_smul (ofLp u) (ofLp v) (ofLp w)) i
  simpa [ofLp_cross, inner_eq_dot] using h

/-- Two vectors in `EuclideanSpace ℝ (Fin 3)` have nonzero cross product if and only if they are
linearly independent over `ℝ`. -/
theorem cross_ne_zero_iff_linearIndependent {u v : EuclideanSpace ℝ (Fin 3)} :
    u.cross v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  have h0 : u.cross v ≠ 0 ↔ ofLp u ⨯₃ ofLp v ≠ 0 := by
    constructor <;> intro h h0 <;> apply h
    · ext i; simpa [ofLp_cross] using congr_fun h0 i
    · simpa [ofLp_cross] using congrArg ofLp h0
  rw [h0, _root_.crossProduct_ne_zero_iff_linearIndependent]
  have hcomp : ![ofLp u, ofLp v] = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) ∘ ![u, v] := by
    ext i j
    fin_cases i <;> rfl
  rw [hcomp]
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).linearIndependent_iff (by simp)

/-- The scalar triple product $\langle u, v \times w \rangle$ of three vectors in
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def tripleProd (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪u, v.cross w⟫

/-- Definitional unfolding of `EuclideanSpace.tripleProd`. -/
theorem tripleProd_def (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProd u v w = ⟪u, v.cross w⟫ := rfl

/-- Cyclic invariance of the 3D scalar triple product. -/
theorem tripleProd_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProd u v w = tripleProd v w u := by
  simp only [tripleProd_def, inner_eq_dot, ofLp_cross]
  exact triple_product_permutation (ofLp u) (ofLp v) (ofLp w)

/-- Swapping the last two arguments negates the 3D scalar triple product. -/
theorem tripleProd_swap_last (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProd u w v = -tripleProd u v w := by
  rw [tripleProd_def, tripleProd_def, cross_anticomm, inner_neg_right]

/-- The 3D scalar triple product equals the determinant of the $3 \times 3$ matrix whose rows are
the coordinate vectors of `u`, `v`, and `w`. -/
theorem tripleProd_eq_det (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProd u v w = Matrix.det (Matrix.of ![ofLp u, ofLp v, ofLp w]) := by
  rw [tripleProd_def, inner_eq_dot, ofLp_cross]
  exact triple_product_eq_det (ofLp u) (ofLp v) (ofLp w)

/-- **Gram determinant identity** for the 3D scalar triple product: the square of
`tripleProd u v w` equals the determinant of the $3 \times 3$ Gram matrix of `u, v, w`. -/
theorem tripleProd_sq (u v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProd u v w ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 + 2 * ⟪u, v⟫ * ⟪v, w⟫ * ⟪w, u⟫ -
        ‖u‖ ^ 2 * ⟪v, w⟫ ^ 2 - ‖v‖ ^ 2 * ⟪w, u⟫ ^ 2 - ‖w‖ ^ 2 * ⟪u, v⟫ ^ 2 := by
  have hM : (Matrix.of ![ofLp u, ofLp v, ofLp w] * (Matrix.of ![ofLp u, ofLp v, ofLp w])ᵀ).det =
      tripleProd u v w ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, tripleProd_eq_det]
  rw [← hM, Matrix.det_fin_three]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hn (x : EuclideanSpace ℝ (Fin 3)) :
      ‖x‖ ^ 2 = ofLp x 0 * ofLp x 0 + ofLp x 1 * ofLp x 1 + ofLp x 2 * ofLp x 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, dotProduct, Fin.sum_univ_three]
  have hi (x y : EuclideanSpace ℝ (Fin 3)) :
      ⟪x, y⟫ = ofLp x 0 * ofLp y 0 + ofLp x 1 * ofLp y 1 + ofLp x 2 * ofLp y 2 := by
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three]
  rw [hn u, hn v, hn w, hi u v, hi v w, hi w u]
  ring

/-- Unit-vector specialization of the Gram determinant identity `EuclideanSpace.tripleProd_sq`. -/
theorem tripleProd_sq_of_norm_one {A B C : EuclideanSpace ℝ (Fin 3)}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) :
    tripleProd A B C ^ 2 =
      1 + 2 * ⟪B, C⟫ * ⟪C, A⟫ * ⟪A, B⟫ - ⟪B, C⟫ ^ 2 - ⟪C, A⟫ ^ 2 - ⟪A, B⟫ ^ 2 := by
  rw [tripleProd_sq, hA, hB, hC]
  ring

/-- Three vectors in `EuclideanSpace ℝ (Fin 3)` have nonzero scalar triple product if and only if
they are linearly independent over `ℝ`. -/
theorem tripleProd_ne_zero_iff_linearIndependent {u v w : EuclideanSpace ℝ (Fin 3)} :
    tripleProd u v w ≠ 0 ↔ LinearIndependent ℝ ![u, v, w] := by
  rw [tripleProd_eq_det]
  have hcomp : ![ofLp u, ofLp v, ofLp w] =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)) ∘ ![u, v, w] := by
    ext i j
    fin_cases i <;> rfl
  have hli : LinearIndependent ℝ ![u, v, w] ↔
      LinearIndependent ℝ ![ofLp u, ofLp v, ofLp w] := by
    rw [hcomp]
    exact ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).linearIndependent_iff (by simp)).symm
  rw [hli, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit]
  rfl

/-- Cross product of two cross products sharing a common vector:
`(C.cross A).cross (B.cross C) = -(tripleProd A B C) • C`. -/
theorem cross_cross_eq_tripleProd_smul (A B C : EuclideanSpace ℝ (Fin 3)) :
    (C.cross A).cross (B.cross C) = -(tripleProd A B C) • C := by
  ext i
  have h1 : (ofLp C ⨯₃ ofLp A) ⨯₃ (ofLp B ⨯₃ ofLp C) =
      -((ofLp A ⨯₃ ofLp C) ⨯₃ (ofLp B ⨯₃ ofLp C)) := by
    rw [← _root_.cross_anticomm (ofLp A) (ofLp C), map_neg, LinearMap.neg_apply]
  have h2 := TauCeti.cross_cross_cross_eq_smul (ofLp A) (ofLp B) (ofLp C)
  have h3 := congr_fun (h1.trans (congrArg Neg.neg h2)) i
  simpa [ofLp_cross, tripleProd_def, inner_eq_dot, neg_smul] using h3

end EuclideanSpace

/-! ### 2. Gram matrix realization and congruence rigidity on $S^2$ -/

namespace InnerProductGeometry

/-- Polynomial identity relating $2(1+p)(1+q)(1+r) - (1+p+q+r)^2$ to the $3 \times 3$ unit-vector
Gram determinant $1 + 2pqr - p^2 - q^2 - r^2$. -/
theorem two_mul_one_add_prod_sub_sq (p q r : ℝ) :
    2 * (1 + p) * (1 + q) * (1 + r) - (1 + p + q + r) ^ 2 =
      1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 := by
  ring

private lemma mk_euc3_norm_sq (x y z : ℝ) :
    ‖toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma mk_euc3_inner (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪toLp 2 (![x₁, y₁, z₁] : Fin 3 → ℝ), toLp 2 (![x₂, y₂, z₂] : Fin 3 → ℝ)⟫ =
      x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- **Gram matrix realization on $S^2$.**
Given $p, q, r \in \mathbb{R}$ with $r \in (-1, 1)$ and positive $3 \times 3$ unit-diagonal Gram
determinant $\Delta = 1 + 2pqr - p^2 - q^2 - r^2 > 0$ (which automatically implies
$p, q \in (-1, 1)$), there exist positively oriented unit vectors $A, B, C \in \mathbb{R}^3$
realizing inner products $\langle B, C \rangle = p$, $\langle C, A \rangle = q$, and
$\langle A, B \rangle = r$ with $0 < \mathrm{tripleProd}(A, B, C)$ (and hence linear
independence). -/
theorem exists_unit_vectors_inner_eq {p q r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hΔ : 0 < 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) :
    ∃ A B C : EuclideanSpace ℝ (Fin 3),
      ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧
      ⟪B, C⟫ = p ∧ ⟪C, A⟫ = q ∧ ⟪A, B⟫ = r ∧
      0 < EuclideanSpace.tripleProd A B C ∧
      LinearIndependent ℝ ![A, B, C] := by
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr hr2
  have hs_ne : √(1 - r ^ 2) ≠ 0 := hs.ne'
  set Δ : ℝ := 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2
  have hΔ_div : 0 < Δ / (1 - r ^ 2) := div_pos hΔ hr2
  have hz : 0 < √(Δ / (1 - r ^ 2)) := Real.sqrt_pos.mpr hΔ_div
  let A : EuclideanSpace ℝ (Fin 3) := toLp 2 ![1, 0, 0]
  let B : EuclideanSpace ℝ (Fin 3) := toLp 2 ![r, √(1 - r ^ 2), 0]
  let C : EuclideanSpace ℝ (Fin 3) :=
    toLp 2 ![q, (p - q * r) / √(1 - r ^ 2), √(Δ / (1 - r ^ 2))]
  have hA : ‖A‖ = 1 := by
    have hsq : ‖A‖ ^ 2 = 1 ^ 2 := by rw [mk_euc3_norm_sq]; ring
    nlinarith [norm_nonneg A]
  have hB : ‖B‖ = 1 := by
    have hsq : ‖B‖ ^ 2 = 1 ^ 2 := by
      rw [mk_euc3_norm_sq, Real.sq_sqrt hr2.le]; ring
    nlinarith [norm_nonneg B]
  have hC : ‖C‖ = 1 := by
    have hsq : ‖C‖ ^ 2 = 1 ^ 2 := by
      rw [mk_euc3_norm_sq, div_pow, Real.sq_sqrt hr2.le, Real.sq_sqrt hΔ_div.le]
      have hne : 1 - r ^ 2 ≠ 0 := hr2.ne'
      field_simp
      dsimp [Δ]; ring
    nlinarith [norm_nonneg C]
  have hBC : ⟪B, C⟫ = p := by
    rw [mk_euc3_inner]
    field_simp
    ring
  have hCA : ⟪C, A⟫ = q := by
    rw [mk_euc3_inner]; ring
  have hAB : ⟪A, B⟫ = r := by
    rw [mk_euc3_inner]; ring
  have htp : 0 < EuclideanSpace.tripleProd A B C := by
    rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]
    simp only [A, B, C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hval : 1 * √(1 - r ^ 2) * √(Δ / (1 - r ^ 2)) - 1 * 0 * ((p - q * r) / √(1 - r ^ 2)) -
        0 * r * √(Δ / (1 - r ^ 2)) + 0 * 0 * q + 0 * r * ((p - q * r) / √(1 - r ^ 2)) -
        0 * √(1 - r ^ 2) * q = √(1 - r ^ 2) * √(Δ / (1 - r ^ 2)) := by ring
    rw [hval]
    exact mul_pos hs hz
  have hli : LinearIndependent ℝ ![A, B, C] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp htp.ne'
  exact ⟨A, B, C, hA, hB, hC, hBC, hCA, hAB, htp, hli⟩

/-- **Congruence rigidity of spherical triangles on $S^2$.**
Two linearly independent triples of unit vectors in `EuclideanSpace ℝ (Fin 3)` with equal pairwise
inner products are carried into one another by a linear isometric equivalence of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_linearIsometryEquiv_of_inner_eq
    {A B C A' B' C' : EuclideanSpace ℝ (Fin 3)}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (hA' : ‖A'‖ = 1) (hB' : ‖B'‖ = 1) (hC' : ‖C'‖ = 1)
    (hli : LinearIndependent ℝ ![A, B, C])
    (hli' : LinearIndependent ℝ ![A', B', C'])
    (hBC : ⟪B, C⟫ = ⟪B', C'⟫) (hCA : ⟪C, A⟫ = ⟪C', A'⟫) (hAB : ⟪A, B⟫ = ⟪A', B'⟫) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      T A = A' ∧ T B = B' ∧ T C = C' := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  let b' : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hli' hcard
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := b.equiv b' (Equiv.refl _)
  have hb0 : b 0 = A := by simp [b]
  have hb1 : b 1 = B := by simp [b]
  have hb2 : b 2 = C := by simp [b]
  have hb'0 : b' 0 = A' := by simp [b']
  have hb'1 : b' 1 = B' := by simp [b']
  have hb'2 : b' 2 = C' := by simp [b']
  have hinner_basis : ∀ i j : Fin 3, ⟪b' i, b' j⟫ = ⟪b i, b j⟫ := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hb0, hb'0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hA, hA']
    · rw [hb0, hb1, hb'0, hb'1, hAB]
    · rw [hb0, hb2, hb'0, hb'2, real_inner_comm C' A', real_inner_comm C A, hCA]
    · rw [hb1, hb0, hb'1, hb'0, real_inner_comm A' B', real_inner_comm A B, hAB]
    · rw [hb1, hb'1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hB, hB']
    · rw [hb1, hb2, hb'1, hb'2, hBC]
    · rw [hb2, hb0, hb'2, hb'0, hCA]
    · rw [hb2, hb1, hb'2, hb'1, real_inner_comm B' C', real_inner_comm B C, hBC]
    · rw [hb2, hb'2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hC, hC']
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3), ‖e x‖ = ‖x‖ := by
    intro x
    have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      conv_lhs => rw [← b.sum_repr x]
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hei : e (b i) = b' i := by simp [e]
      have hej : e (b j) = b' j := by simp [e]
      rw [hei, hej, hinner_basis j i]
    nlinarith [norm_nonneg (e x), norm_nonneg x]
  refine ⟨{ e with norm_map' := hnorm }, ?_, ?_, ?_⟩
  · change e A = A'; rw [← hb0]; simp [e, hb'0]
  · change e B = B'; rw [← hb1]; simp [e, hb'1]
  · change e C = C'; rw [← hb2]; simp [e, hb'2]

/-! ### 3. Spherical excess, Euler–Cagnoli, and van Oosterom–Strackee formulas -/

section Excess

/-- The **spherical excess** $\Omega = \angle_A + \angle_B + \angle_C - \pi$ of a spherical
triangle with vertices `A, B, C` on the unit sphere `Metric.sphere (0 : E) 1`. -/
@[expose] noncomputable def sphericalExcess {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A B C : Metric.sphere (0 : E) 1) : ℝ :=
  sphericalAngle B A C + sphericalAngle C B A + sphericalAngle A C B - π

/-- Definitional unfolding of `InnerProductGeometry.sphericalExcess`. -/
theorem sphericalExcess_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C : Metric.sphere (0 : E) 1) :
    sphericalExcess A B C =
      sphericalAngle B A C + sphericalAngle C B A + sphericalAngle A C B - π := rfl

private lemma norm_unit_sphere {E : Type*} [NormedAddCommGroup E]
    (A : Metric.sphere (0 : E) 1) : ‖A.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp A.property

private lemma inner_eq_cos_angle_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : Metric.sphere (0 : E) 1) : ⟪A.val, B.val⟫ = cos (angle A.val B.val) := by
  rw [cos_angle, norm_unit_sphere A, norm_unit_sphere B, one_mul, div_one]

private lemma sin_angle_pos_of_linearIndependent
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    0 < sin (angle B.val C.val) ∧ 0 < sin (angle C.val A.val) ∧ 0 < sin (angle A.val B.val) := by
  have hpair : ∀ X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![X.val, Y.val] → 0 < sin (angle X.val Y.val) := by
    intro X Y hXY
    have hcr : X.val.cross Y.val ≠ 0 :=
      EuclideanSpace.cross_ne_zero_iff_linearIndependent.mpr hXY
    have hnorm : ‖X.val.cross Y.val‖ = sin (angle X.val Y.val) := by
      rw [EuclideanSpace.cross_def, norm_ofLp_crossProduct, norm_unit_sphere X,
        norm_unit_sphere Y, one_mul, one_mul]
    rw [← hnorm]
    exact norm_pos_iff.mpr hcr
  have hcomp : ∀ f : Fin 2 → Fin 3, Function.Injective f →
      LinearIndependent ℝ (![A.val, B.val, C.val] ∘ f) := fun f hf ↦ hli.comp f hf
  refine ⟨hpair B C ?_, hpair C A ?_, hpair A B ?_⟩
  · convert hcomp ![1, 2] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl

private lemma spherical_laws_on_sphere
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    let a := angle B.val C.val
    let b := angle C.val A.val
    let c := angle A.val B.val
    let α := sphericalAngle B A C
    let β := sphericalAngle C B A
    let γ := sphericalAngle A C B
    cos a = cos b * cos c + sin b * sin c * cos α ∧
    cos b = cos a * cos c + sin a * sin c * cos β ∧
    cos c = cos a * cos b + sin a * sin b * cos γ := by
  have h := spherical_law_of_cosines A.val B.val C.val (norm_unit_sphere A) (norm_unit_sphere B)
    (norm_unit_sphere C) hli (angle B.val C.val) (angle C.val A.val) (angle A.val B.val)
    (sphericalAngle B A C) (sphericalAngle C B A) (sphericalAngle A C B)
    rfl (angle_comm C.val A.val) rfl (sphericalAngle_def B A C)
    (by rw [sphericalAngle_comm, sphericalAngle_def])
    (sphericalAngle_def A C B)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma sin_sphericalAngle_eq
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.val B.val C.val) :
    let a := angle B.val C.val
    let b := angle C.val A.val
    let c := angle A.val B.val
    let δ := EuclideanSpace.tripleProd A.val B.val C.val
    sin b * sin c * sin (sphericalAngle B A C) = δ ∧
    sin a * sin c * sin (sphericalAngle C B A) = δ ∧
    sin a * sin b * sin (sphericalAngle A C B) = δ := by
  have hli : LinearIndependent ℝ ![A.val, B.val, C.val] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne'
  obtain ⟨hsa, hsb, hsc⟩ := sin_angle_pos_of_linearIndependent hli
  obtain ⟨hl1, hl2, hl3⟩ := spherical_laws_on_sphere hli
  have hδ2 : EuclideanSpace.tripleProd A.val B.val C.val ^ 2 =
      1 + 2 * cos (angle B.val C.val) * cos (angle C.val A.val) * cos (angle A.val B.val) -
        cos (angle B.val C.val) ^ 2 - cos (angle C.val A.val) ^ 2 -
            cos (angle A.val B.val) ^ 2 := by
    rw [EuclideanSpace.tripleProd_sq_of_norm_one (norm_unit_sphere A) (norm_unit_sphere B)
      (norm_unit_sphere C), inner_eq_cos_angle_unit B C, inner_eq_cos_angle_unit C A,
      inner_eq_cos_angle_unit A B]
  have hstep : ∀ x y z sx sy sz cθ sθ : ℝ,
      sx ^ 2 + x ^ 2 = 1 → sy ^ 2 + y ^ 2 = 1 → sθ ^ 2 + cθ ^ 2 = 1 →
      0 < sx → 0 < sy → 0 ≤ sθ →
      z = x * y + sx * sy * cθ →
      EuclideanSpace.tripleProd A.val B.val C.val ^ 2 =
        1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 →
      sx * sy * sθ = EuclideanSpace.tripleProd A.val B.val C.val := by
    intro x y z sx sy sz cθ sθ hx hy hθ hsx hsy hsθ hl hD
    have hsq : (sx * sy * sθ) ^ 2 = EuclideanSpace.tripleProd A.val B.val C.val ^ 2 := by
      linear_combination -hD + (1 - y ^ 2) * hx + sx ^ 2 * hy + sx ^ 2 * sy ^ 2 * hθ +
        (z - x * y + sx * sy * cθ) * hl
    have hnn : 0 ≤ sx * sy * sθ := by positivity
    nlinarith only [hsq, hnn, hδ]
  refine ⟨?_, ?_, ?_⟩
  · exact hstep _ _ _ _ _ (sin (angle B.val C.val)) _ _
      (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _)
      hsb hsc (sin_angle_nonneg _ _) hl1 (by linarith [hδ2])
  · exact hstep _ _ _ _ _ (sin (angle C.val A.val)) _ _
      (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _)
      hsa hsc (sin_angle_nonneg _ _) hl2 (by linarith [hδ2])
  · exact hstep _ _ _ _ _ (sin (angle A.val B.val)) _ _
      (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _)
      hsa hsb (sin_angle_nonneg _ _) hl3 (by linarith [hδ2])

private lemma half_angle_cos_pos
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    0 < cos (angle B.val C.val / 2) ∧ 0 < cos (angle C.val A.val / 2) ∧
        0 < cos (angle A.val B.val / 2) := by
  obtain ⟨hsa, hsb, hsc⟩ := sin_angle_pos_of_linearIndependent hli
  have hlt : ∀ X Y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < sin (angle X.val Y.val) → 0 < cos (angle X.val Y.val / 2) := by
    intro X Y hs
    have h0 : 0 ≤ angle X.val Y.val := angle_nonneg X.val Y.val
    have hπ : angle X.val Y.val < π := by
      have hle : angle X.val Y.val ≤ π := angle_le_pi X.val Y.val
      rcases eq_or_lt_of_le hle with h | h
      · rw [h, sin_pi] at hs; linarith
      · exact h
    exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact ⟨hlt B C hsa, hlt C A hsb, hlt A B hsc⟩

private lemma sphericalExcess_bounds_core
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.val B.val C.val) :
    0 < sphericalExcess A B C ∧ sphericalExcess A B C < 2 * π := by
  have hli : LinearIndependent ℝ ![A.val, B.val, C.val] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne'
  obtain ⟨hsa, hsb, hsc⟩ := sin_angle_pos_of_linearIndependent hli
  obtain ⟨hl1, hl2, hl3⟩ := spherical_laws_on_sphere hli
  obtain ⟨hsα, hsβ, hsγ⟩ := sin_sphericalAngle_eq hδ
  set a := angle B.val C.val
  set b := angle C.val A.val
  set c := angle A.val B.val
  set α := sphericalAngle B A C
  set β := sphericalAngle C B A
  set γ := sphericalAngle A C B
  set δ := EuclideanSpace.tripleProd A.val B.val C.val
  have hα_pos : 0 < α := by
    by_contra h; have h0 : α = 0 := le_antisymm (not_lt.mp h) (angle_nonneg _ _)
    rw [h0, sin_zero, mul_zero] at hsα; linarith
  have hα_lt : α < π := by
    by_contra h; have hπ : α = π := le_antisymm (angle_le_pi _ _) (not_lt.mp h)
    rw [hπ, sin_pi, mul_zero] at hsα; linarith
  have hβ_pos : 0 < β := by
    by_contra h; have h0 : β = 0 := le_antisymm (not_lt.mp h) (angle_nonneg _ _)
    rw [h0, sin_zero, mul_zero] at hsβ; linarith
  have hβ_lt : β < π := by
    by_contra h; have hπ : β = π := le_antisymm (angle_le_pi _ _) (not_lt.mp h)
    rw [hπ, sin_pi, mul_zero] at hsβ; linarith
  have hγ_pos : 0 < γ := by
    by_contra h; have h0 : γ = 0 := le_antisymm (not_lt.mp h) (angle_nonneg _ _)
    rw [h0, sin_zero, mul_zero] at hsγ; linarith
  have hγ_lt : γ < π := by
    by_contra h; have hπ : γ = π := le_antisymm (angle_le_pi _ _) (not_lt.mp h)
    rw [hπ, sin_pi, mul_zero] at hsγ; linarith
  refine ⟨?_, by rw [sphericalExcess_def]; linarith⟩
  rw [sphericalExcess_def]
  by_cases hsum : π < α + β
  · linarith
  · push Not at hsum
    have hkey : sin a * sin b * sin c ^ 2 * (cos (α + β) + cos γ) = -(1 - cos c) * δ ^ 2 := by
      have hδ2 : δ ^ 2 = 1 + 2 * cos a * cos b * cos c - cos a ^ 2 - cos b ^ 2 - cos c ^ 2 := by
        rw [EuclideanSpace.tripleProd_sq_of_norm_one (norm_unit_sphere A) (norm_unit_sphere B)
          (norm_unit_sphere C), inner_eq_cos_angle_unit B C, inner_eq_cos_angle_unit C A,
          inner_eq_cos_angle_unit A B]
      rw [cos_add]
      have h1 : (sin b * sin c * cos α) * (sin a * sin c * cos β) =
          (cos a - cos b * cos c) * (cos b - cos a * cos c) := by
        linear_combination -(cos b - cos a * cos c) * hl1 - (sin b * sin c * cos α) * hl2
      have h2 : (sin b * sin c * sin α) * (sin a * sin c * sin β) = δ ^ 2 := by rw [hsα, hsβ, sq]
      have h3 : sin a * sin b * sin c ^ 2 * cos γ = sin c ^ 2 * (cos c - cos a * cos b) := by
        linear_combination -sin c ^ 2 * hl3
      linear_combination h1 - h2 + h3 - cos c * hδ2 +
        (cos c - cos a * cos b) * sin_sq_add_cos_sq c
    have hcosc_lt : cos c < 1 := by
      rcases eq_or_lt_of_le (cos_le_one c) with h | h
      · have hs0 : sin c ^ 2 = 0 := by have := sin_sq_add_cos_sq c; rw [h] at this; linarith
        nlinarith [hsc]
      · exact h
    have hneg : cos (α + β) + cos γ < 0 := by
      have hrhs : -(1 - cos c) * δ ^ 2 < 0 := by nlinarith [hcosc_lt, sq_pos_of_pos hδ]
      have hfac : 0 < sin a * sin b * sin c ^ 2 := by positivity
      nlinarith only [hkey, hrhs, hfac]
    have hcos_lt : cos (α + β) < cos (π - γ) := by rw [cos_pi_sub]; linarith
    have hgt : π - γ < α + β := by
      by_contra hle; push Not at hle
      have hmono : cos (π - γ) ≤ cos (α + β) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hle
      linarith
    linarith

private lemma sphericalExcess_swap_bc
    (A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalExcess A C B = sphericalExcess A B C := by
  rw [sphericalExcess_def, sphericalExcess_def, sphericalAngle_comm C A B,
    sphericalAngle_comm B C A, sphericalAngle_comm A B C]
  ring

/-- **Girard's lower bound on spherical excess**: every nondegenerate spherical triangle on $S^2$
has strictly positive spherical excess $\Omega > 0$. -/
theorem sphericalExcess_pos
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    0 < sphericalExcess A B C := by
  rcases lt_or_gt_of_ne (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli) with
    hneg | hpos
  · rw [← sphericalExcess_swap_bc]
    exact (sphericalExcess_bounds_core (by rw [EuclideanSpace.tripleProd_swap_last]; linarith)).1
  · exact (sphericalExcess_bounds_core hpos).1

/-- **Girard's upper bound on spherical excess**: every nondegenerate spherical triangle on $S^2$
has spherical excess strictly less than $2\pi$. -/
theorem sphericalExcess_lt_two_pi
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    sphericalExcess A B C < 2 * π := by
  rcases lt_or_gt_of_ne (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli) with
    hneg | hpos
  · rw [← sphericalExcess_swap_bc]
    exact (sphericalExcess_bounds_core (by rw [EuclideanSpace.tripleProd_swap_last]; linarith)).2
  · exact (sphericalExcess_bounds_core hpos).2

private lemma four_mul_half_cos_sq
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    (4 * (cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) * cos
        (angle A.val B.val / 2))) ^ 2 =
      2 * (1 + ⟪B.val, C.val⟫) * (1 + ⟪C.val, A.val⟫) * (1 + ⟪A.val, B.val⟫) := by
  have h1 (θ : ℝ) : 2 * cos (θ / 2) ^ 2 = 1 + cos θ := by
    have h := cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  rw [inner_eq_cos_angle_unit B C, inner_eq_cos_angle_unit C A, inner_eq_cos_angle_unit A B,
    ← h1 (angle B.val C.val), ← h1 (angle C.val A.val), ← h1 (angle A.val B.val)]
  ring

private lemma euler_cagnoli_pair
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.val B.val C.val) :
    let g := cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) * cos (angle A.val B.val / 2)
    cos (sphericalExcess A B C / 2) =
        (1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫) / (4 * g) ∧
    sin (sphericalExcess A B C / 2) = EuclideanSpace.tripleProd A.val B.val C.val / (4 * g) := by
  have hli : LinearIndependent ℝ ![A.val, B.val, C.val] :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne'
  obtain ⟨hsa, hsb, hsc⟩ := sin_angle_pos_of_linearIndependent hli
  obtain ⟨hca2, hcb2, hcc2⟩ := half_angle_cos_pos hli
  obtain ⟨hl1, hl2, hl3⟩ := spherical_laws_on_sphere hli
  obtain ⟨hsα, hsβ, hsγ⟩ := sin_sphericalAngle_eq hδ
  obtain ⟨hΩ_pos, hΩ_lt⟩ := sphericalExcess_bounds_core hδ
  set a := angle B.val C.val; set b := angle C.val A.val; set c := angle A.val B.val
  set p := ⟪B.val, C.val⟫; set q := ⟪C.val, A.val⟫; set r := ⟪A.val, B.val⟫
  set α := sphericalAngle B A C; set β := sphericalAngle C B A; set γ := sphericalAngle A C B
  set δ := EuclideanSpace.tripleProd A.val B.val C.val
  set g := cos (a / 2) * cos (b / 2) * cos (c / 2)
  set Ω := sphericalExcess A B C
  have hp : p = cos a := inner_eq_cos_angle_unit B C
  have hq : q = cos b := inner_eq_cos_angle_unit C A
  have hr : r = cos c := inner_eq_cos_angle_unit A B
  have hg_pos : 0 < g := by positivity
  have hsin_Ω2_pos : 0 < sin (Ω / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4g_sq : (4 * g) ^ 2 = 2 * (1 + p) * (1 + q) * (1 + r) := four_mul_half_cos_sq
  have hδ2 : δ ^ 2 = 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 :=
    EuclideanSpace.tripleProd_sq_of_norm_one (norm_unit_sphere A) (norm_unit_sphere B)
      (norm_unit_sphere C)
  have hnorm_sq : (1 + p + q + r) ^ 2 + δ ^ 2 = (4 * g) ^ 2 := by
    rw [h4g_sq, hδ2]; linarith [two_mul_one_add_prod_sub_sq p q r]
  have hcos_sin_Ω : cos Ω = ((1 + p + q + r) ^ 2 - δ ^ 2) / (4 * g) ^ 2 ∧
      sin Ω = 2 * (1 + p + q + r) * δ / (4 * g) ^ 2 := by
    have hΩ_eq : Ω = α + β + γ - π := sphericalExcess_def A B C
    set P := p - q * r; set Q := q - p * r; set R := r - p * q; set S := sin a * sin b * sin c
    have h1 : S * cos α = sin a * P := by
      dsimp [P, S]; rw [hp, hq, hr]; linear_combination -sin a * hl1
    have h2 : S * cos β = sin b * Q := by
      dsimp [Q, S]; rw [hp, hq, hr]; linear_combination -sin b * hl2
    have h3 : S * cos γ = sin c * R := by
      dsimp [R, S]; rw [hp, hq, hr]; linear_combination -sin c * hl3
    have h4 : S * sin α = sin a * δ := by linear_combination sin a * hsα
    have h5 : S * sin β = sin b * δ := by linear_combination sin b * hsβ
    have h6 : S * sin γ = sin c * δ := by linear_combination sin c * hsγ
    have hsa2 : sin a ^ 2 = 1 - p ^ 2 := by rw [hp]; linarith [sin_sq_add_cos_sq a]
    have hsb2 : sin b ^ 2 = 1 - q ^ 2 := by rw [hq]; linarith [sin_sq_add_cos_sq b]
    have hsc2 : sin c ^ 2 = 1 - r ^ 2 := by rw [hr]; linarith [sin_sq_add_cos_sq c]
    have hs2 : S ^ 2 = (1 - p ^ 2) * (1 - q ^ 2) * (1 - r ^ 2) := by
      linear_combination (sin b ^ 2 * sin c ^ 2) * hsa2 +
        ((1 - p ^ 2) * sin c ^ 2) * hsb2 + ((1 - p ^ 2) * (1 - q ^ 2)) * hsc2
    have hsabc_pos : 0 < S := by positivity
    have h4g2_pos : 0 < (4 * g) ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · have hexp : S ^ 3 * (-cos (α + β + γ)) = S * (-P * Q * R + (P + Q + R) * δ ^ 2) := by
        rw [cos_add, cos_add, sin_add]
        have t1 : (S * cos α) * (S * cos β) * (S * cos γ) = S * (P * Q * R) := by
          rw [h1, h2, h3]; ring
        have t2 : (S * sin α) * (S * sin β) * (S * cos γ) = S * (R * δ ^ 2) := by
          rw [h4, h5, h3]; ring
        have t3 : (S * sin α) * (S * cos β) * (S * sin γ) = S * (Q * δ ^ 2) := by
          rw [h4, h2, h6]; ring
        have t4 : (S * cos α) * (S * sin β) * (S * sin γ) = S * (P * δ ^ 2) := by
          rw [h1, h5, h6]; ring
        linear_combination -t1 + t2 + t3 + t4
      have hpoly : (1 - p ^ 2) * (1 - q ^ 2) * (1 - r ^ 2) * ((1 + p + q + r) ^ 2 - δ ^ 2) =
          2 * (1 + p) * (1 + q) * (1 + r) * (-P * Q * R + (P + Q + R) * δ ^ 2) := by
        rw [hδ2]; dsimp [P, Q, R]; ring
      rw [eq_div_iff h4g2_pos.ne', hΩ_eq, ← cos_neg, neg_sub, cos_pi_sub]
      apply mul_left_cancel₀ (pow_ne_zero 3 hsabc_pos.ne')
      calc S ^ 3 * (-cos (α + β + γ) * (4 * g) ^ 2)
          = (4 * g) ^ 2 * (S ^ 3 * (-cos (α + β + γ))) := by ring
        _ = S * (2 * (1 + p) * (1 + q) * (1 + r) * (-P * Q * R + (P + Q + R) * δ ^ 2)) := by
              rw [hexp, h4g_sq]; ring
        _ = S * ((1 - p ^ 2) * (1 - q ^ 2) * (1 - r ^ 2) * ((1 + p + q + r) ^ 2 - δ ^ 2)) := by
              rw [← hpoly]
        _ = S ^ 3 * ((1 + p + q + r) ^ 2 - δ ^ 2) := by rw [← hs2]; ring
    · have hexp : S ^ 3 * (-sin (α + β + γ)) = S * δ * (δ ^ 2 - P * Q - Q * R - R * P) := by
        rw [sin_add, sin_add, cos_add]
        have t1 : (S * sin α) * (S * cos β) * (S * cos γ) = S * δ * (Q * R) := by
          rw [h4, h2, h3]; ring
        have t2 : (S * cos α) * (S * sin β) * (S * cos γ) = S * δ * (P * R) := by
          rw [h1, h5, h3]; ring
        have t3 : (S * cos α) * (S * cos β) * (S * sin γ) = S * δ * (P * Q) := by
          rw [h1, h2, h6]; ring
        have t4 : (S * sin α) * (S * sin β) * (S * sin γ) = S * δ * δ ^ 2 := by
          rw [h4, h5, h6]; ring
        linear_combination t4 - t1 - t2 - t3
      have hpoly : (1 - p ^ 2) * (1 - q ^ 2) * (1 - r ^ 2) * (2 * (1 + p + q + r) * δ) =
          2 * (1 + p) * (1 + q) * (1 + r) * (δ * (δ ^ 2 - P * Q - Q * R - R * P)) := by
        rw [hδ2]; dsimp [P, Q, R]; ring
      rw [eq_div_iff h4g2_pos.ne', hΩ_eq, sin_sub_pi]
      apply mul_left_cancel₀ (pow_ne_zero 3 hsabc_pos.ne')
      calc S ^ 3 * (-sin (α + β + γ) * (4 * g) ^ 2)
          = (4 * g) ^ 2 * (S ^ 3 * (-sin (α + β + γ))) := by ring
        _ = S * (2 * (1 + p) * (1 + q) * (1 + r) *
              (δ * (δ ^ 2 - P * Q - Q * R - R * P))) := by rw [hexp, h4g_sq]; ring
        _ = S * ((1 - p ^ 2) * (1 - q ^ 2) * (1 - r ^ 2) * (2 * (1 + p + q + r) * δ)) := by
              rw [← hpoly]
        _ = S ^ 3 * (2 * (1 + p + q + r) * δ) := by rw [← hs2]; ring
  obtain ⟨hcos_Ω, hsin_Ω⟩ := hcos_sin_Ω
  have hsin_half : sin (Ω / 2) = δ / (4 * g) := by
    have hdouble : 2 * sin (Ω / 2) ^ 2 = 1 - cos Ω := by
      have h := cos_two_mul' (Ω / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [sin_sq_add_cos_sq (Ω / 2)]
    have hsq : sin (Ω / 2) ^ 2 = (δ / (4 * g)) ^ 2 := by
      rw [hcos_Ω] at hdouble; have h4g_ne : 4 * g ≠ 0 := by positivity
      field_simp at hdouble ⊢; linarith [hnorm_sq]
    have hrhs_pos : 0 < δ / (4 * g) := by positivity
    nlinarith only [hsq, hsin_Ω2_pos, hrhs_pos]
  have hcos_half : cos (Ω / 2) = (1 + p + q + r) / (4 * g) := by
    have hdouble : sin Ω = 2 * sin (Ω / 2) * cos (Ω / 2) := by
      have h := sin_two_mul (Ω / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
    rw [hsin_half, hsin_Ω] at hdouble
    have h4g_ne : 4 * g ≠ 0 := by positivity
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hprod : (2 * δ / (4 * g)) * cos (Ω / 2) =
        (2 * δ / (4 * g)) * ((1 + p + q + r) / (4 * g)) := by
      field_simp at hdouble ⊢; linarith
    exact mul_left_cancel₀ (by positivity) hprod
  exact ⟨hcos_half, hsin_half⟩

/-- **Euler's half-area formula** for a spherical triangle on $S^2$:
$$\cos\left(\frac{\Omega}{2}\right) = \frac{1 + \langle B, C \rangle + \langle C, A \rangle +
\langle A, B \rangle}{4 \cos(a/2) \cos(b/2) \cos(c/2)}.$$ -/
theorem cos_sphericalExcess_div_two
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    cos (sphericalExcess A B C / 2) =
      (1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫) /
        (4 * (cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) *
          cos (angle A.val B.val / 2))) := by
  rcases lt_or_gt_of_ne (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli) with
    hneg | hpos
  · have h := (euler_cagnoli_pair
      (by rw [EuclideanSpace.tripleProd_swap_last]; linarith :
        0 < EuclideanSpace.tripleProd A.val C.val B.val)).1
    rw [sphericalExcess_swap_bc, real_inner_comm B.val C.val, real_inner_comm A.val B.val,
      real_inner_comm C.val A.val, angle_comm C.val B.val, angle_comm B.val A.val, angle_comm
          A.val C.val] at h
    rw [h]; congr 1 <;> ring
  · exact (euler_cagnoli_pair hpos).1

/-- **Cagnoli's half-area formula** for a positively oriented spherical triangle on $S^2$:
$$\sin\left(\frac{\Omega}{2}\right) = \frac{\mathrm{tripleProd}(A, B, C)}{4 \cos(a/2) \cos(b/2)
\cos(c/2)}.$$ -/
theorem sin_sphericalExcess_div_two
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.val B.val C.val) :
    sin (sphericalExcess A B C / 2) =
      EuclideanSpace.tripleProd A.val B.val C.val /
        (4 * (cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) *
          cos (angle A.val B.val / 2))) :=
  (euler_cagnoli_pair hδ).2

/-- **van Oosterom–Strackee complex solid-angle formula** for a positively oriented spherical
triangle on $S^2$:
$$(1 + \langle B, C \rangle + \langle C, A \rangle + \langle A, B \rangle) +
i\,\mathrm{tripleProd}(A, B, C) = 4 g \exp(i \Omega / 2),$$
where $g = \cos(a/2) \cos(b/2) \cos(c/2)$. -/
theorem vanOosterom_strackee_complex
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.val B.val C.val) :
    let g := cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) * cos (angle A.val B.val / 2)
    ((1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫ : ℝ) : ℂ) +
        (EuclideanSpace.tripleProd A.val B.val C.val : ℂ) * Complex.I =
      ((4 * g : ℝ) : ℂ) * Complex.exp (Complex.I * ((sphericalExcess A B C / 2 : ℝ) : ℂ)) := by
  dsimp only
  have hli := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne'
  obtain ⟨hca2, hcb2, hcc2⟩ := half_angle_cos_pos hli
  obtain ⟨hcos, hsin⟩ := euler_cagnoli_pair hδ
  set g := cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) * cos (angle A.val B.val / 2)
  have h4g_ne : (4 * g : ℝ) ≠ 0 := by positivity
  have hre : 1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫ =
      4 * g * cos (sphericalExcess A B C / 2) := by rw [hcos, mul_div_cancel₀ _ h4g_ne]
  have him : EuclideanSpace.tripleProd A.val B.val C.val =
      4 * g * sin (sphericalExcess A B C / 2) := by
    rw [hsin, mul_div_cancel₀ _ h4g_ne]
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hre, him]
  push_cast; ring

/-- **van Oosterom–Strackee argument formula**: for a positively oriented spherical triangle on
$S^2$, the principal argument of $(1 + p + q + r) + i \delta$ equals half the spherical excess
$\Omega / 2$. -/
theorem arg_vanOosterom_strackee
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.val B.val C.val) :
    Complex.arg (((1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫ : ℝ) : ℂ) +
      (EuclideanSpace.tripleProd A.val B.val C.val : ℂ) * Complex.I) =
      sphericalExcess A B C / 2 := by
  obtain ⟨hca2, hcb2, hcc2⟩ := half_angle_cos_pos
    (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne')
  obtain ⟨hΩ_pos, hΩ_lt⟩ := sphericalExcess_bounds_core hδ
  rw [vanOosterom_strackee_complex hδ]
  have h4g_pos : 0 < 4 * (cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) *
      cos (angle A.val B.val / 2)) := by positivity
  rw [Complex.arg_ofReal_mul h4g_pos, mul_comm Complex.I, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]

/-- **van Oosterom–Strackee tangent formula**: when $1 + \langle B, C \rangle + \langle C, A \rangle
+ \langle A, B \rangle \ne 0$, one has $\tan(\Omega / 2) = \mathrm{tripleProd}(A, B, C) /
(1 + \langle B, C \rangle + \langle C, A \rangle + \langle A, B \rangle)$. -/
theorem tan_sphericalExcess_div_two
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hδ : 0 < EuclideanSpace.tripleProd A.val B.val C.val)
    (hα : 1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫ ≠ 0) :
    tan (sphericalExcess A B C / 2) =
      EuclideanSpace.tripleProd A.val B.val C.val /
        (1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫) := by
  obtain ⟨hca2, hcb2, hcc2⟩ := half_angle_cos_pos
    (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mp hδ.ne')
  obtain ⟨hcos, hsin⟩ := euler_cagnoli_pair hδ
  have h4g_ne : 4 * (cos (angle B.val C.val / 2) * cos (angle C.val A.val / 2) *
      cos (angle A.val B.val / 2)) ≠ 0 := by positivity
  rw [tan_eq_sin_div_cos, hsin, hcos]; field_simp

/-- When $1 + \langle B, C \rangle + \langle C, A \rangle + \langle A, B \rangle = 0$, a
nondegenerate spherical triangle on $S^2$ has spherical excess $\Omega = \pi$. -/
theorem sphericalExcess_eq_pi_of_sum_eq_zero
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val])
    (hα : 1 + ⟪B.val, C.val⟫ + ⟪C.val, A.val⟫ + ⟪A.val, B.val⟫ = 0) :
    sphericalExcess A B C = π := by
  have hpos := sphericalExcess_pos hli
  have hlt := sphericalExcess_lt_two_pi hli
  have hcos : cos (sphericalExcess A B C / 2) = 0 := by
    rw [cos_sphericalExcess_div_two hli, hα, zero_div]
  have h := congrArg arccos hcos
  rw [arccos_cos (by linarith) (by linarith), arccos_zero] at h
  linarith

end Excess

/-! ### 4. Napier's rules for right spherical triangles and spherical circumcenter -/

section NapierAndCircumcenter

/-- **Napier's rules for right spherical triangles.**
For a nondegenerate spherical triangle $(A, B, C)$ on $S^2$ with right angle at $A$
(`sphericalAngle C A B = π / 2`), hypotenuse $h = \angle(B, C)$, leg $m = \angle(A, C)$ opposite
angle $\mu = \angle_B$, and other acute/obtuse angle $\nu = \angle_C$:
$$\cos \mu = \cos m \sin \nu, \qquad \cos h = \cot \mu \cot \nu, \qquad \sin m = \sin h \sin \mu.$$
-/
theorem napier_right_triangle_rules
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val])
    (hright : sphericalAngle C A B = π / 2) :
    let h := angle B.val C.val
    let m := angle A.val C.val
    let μ := sphericalAngle C B A
    let ν := sphericalAngle B C A
    cos μ = cos m * sin ν ∧
    cos h = cot μ * cot ν ∧
    sin m = sin h * sin μ := by
  have hlaws := spherical_law_of_cosines A.val B.val C.val (norm_unit_sphere A) (norm_unit_sphere B)
    (norm_unit_sphere C) hli (angle B.val C.val) (angle A.val C.val) (angle A.val B.val)
    (sphericalAngle B A C) (sphericalAngle C B A) (sphericalAngle A C B)
    rfl rfl rfl (sphericalAngle_def B A C)
    (by rw [sphericalAngle_comm, sphericalAngle_def]) (sphericalAngle_def A C B)
  obtain ⟨hsa, hsb, hsc⟩ := sin_angle_pos_of_linearIndependent hli
  have hα : sphericalAngle B A C = π / 2 := by rw [sphericalAngle_comm, hright]
  have hν_eq : sphericalAngle B C A = sphericalAngle A C B := sphericalAngle_comm B C A
  set h := angle B.val C.val; set m := angle A.val C.val; set n := angle A.val B.val
  set μ := sphericalAngle C B A; set ν := sphericalAngle B C A
  have hsb' : 0 < sin m := by rwa [angle_comm C.val A.val] at hsb
  have h1 : cos h = cos m * cos n := by
    have := hlaws.1; rw [hα, cos_pi_div_two] at this; linarith
  have h4 : 0 = -cos μ * cos ν + sin μ * sin ν * cos h := by
    have := hlaws.2.2.2.1; rw [hα, cos_pi_div_two, ← hν_eq] at this; exact this
  have h5 : cos μ = sin ν * cos m := by
    have := hlaws.2.2.2.2.1; rw [hα, cos_pi_div_two, sin_pi_div_two, ← hν_eq] at this; linarith
  have h6 : cos ν = sin μ * cos n := by
    have := hlaws.2.2.2.2.2; rw [hα, cos_pi_div_two, sin_pi_div_two, ← hν_eq] at this; linarith
  have hsin_pos : 0 < sin μ ∧ 0 < sin ν := by
    rcases lt_or_gt_of_ne (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli) with
      hneg | hpos
    · have hpos' : 0 < EuclideanSpace.tripleProd A.val C.val B.val := by
        rw [EuclideanSpace.tripleProd_swap_last]; linarith
      obtain ⟨_, hsν, hsμ⟩ := sin_sphericalAngle_eq hpos'
      rw [sphericalAngle_comm A B C, angle_comm C.val B.val, angle_comm B.val A.val] at hsμ
      rw [angle_comm C.val B.val] at hsν
      exact ⟨by nlinarith [mul_pos hsa hsc], by nlinarith [mul_pos hsa hsb']⟩
    · obtain ⟨_, hsμ, hsν⟩ := sin_sphericalAngle_eq hpos
      rw [← hν_eq] at hsν
      exact ⟨by nlinarith [mul_pos hsa hsc], by nlinarith [mul_pos hsa hsb]⟩
  obtain ⟨hsinμ_pos, hsinν_pos⟩ := hsin_pos
  refine ⟨by linarith, ?_, ?_⟩
  · rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin]
    have hne : sin μ * sin ν ≠ 0 := (mul_pos hsinμ_pos hsinν_pos).ne'
    field_simp; linarith
  · have hsq : (sin h * sin μ) ^ 2 = sin m ^ 2 := by
      linear_combination sin μ ^ 2 * sin_sq_add_cos_sq h -
        sin μ ^ 2 * (cos h + cos m * cos n) * h1 +
        cos m ^ 2 * (cos ν + sin μ * cos n) * h6 - cos m ^ 2 * sin_sq_add_cos_sq ν -
        (cos μ + sin ν * cos m) * h5 + sin_sq_add_cos_sq μ - sin_sq_add_cos_sq m
    nlinarith only [hsq, hsb', mul_pos hsa hsinμ_pos]

/-- If `P` and `Q` lie at equal inner product `t` from `N` on the unit sphere, then the spherical
angle `sphericalAngle P N Q` equals the Euclidean angle between the orthogonal projections
`P - t • N` and `Q - t • N`. -/
theorem sphericalAngle_eq_angle_sub_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N P Q : Metric.sphere (0 : E) 1} {t : ℝ}
    (hNP : ⟪N.val, P.val⟫ = t) (hNQ : ⟪N.val, Q.val⟫ = t) :
    sphericalAngle P N Q = angle (P.val - t • N.val) (Q.val - t • N.val) := by
  rw [sphericalAngle_def, hNP, hNQ]

/-- **Existence and uniqueness of the spherical circumcenter on $S^2$.**
For any linearly independent triple of unit vectors `A, B, C` on $S^2$, there exists a unique unit
vector `N` on $S^2$ lying at equal positive inner product $t \in (0, 1)$ from `A`, `B`, and `C`. -/
theorem existsUnique_sphericalCircumcenter
    {A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    ∃! N : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ⟪N.val, A.val⟫ = t ∧ ⟪N.val, B.val⟫ = t ∧ ⟪N.val, C.val⟫ = t := by
  let v : EuclideanSpace ℝ (Fin 3) := (B.val - A.val).cross (C.val - A.val)
  have hvA : ⟪v, A.val⟫ = EuclideanSpace.tripleProd A.val B.val C.val := by
    have hexp : v = B.val.cross C.val + C.val.cross A.val + A.val.cross B.val := by
      dsimp only [v]
      rw [show B.val - A.val = B.val + (-1 : ℝ) • A.val by module,
        show C.val - A.val = C.val + (-1 : ℝ) • A.val by module]
      simp only [EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_right,
        EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
        EuclideanSpace.cross_self, smul_zero, add_zero]
      rw [EuclideanSpace.cross_anticomm A.val B.val, EuclideanSpace.cross_anticomm C.val A.val];
          module
    rw [hexp, inner_add_left, inner_add_left, real_inner_comm A.val (A.val.cross B.val),
      EuclideanSpace.inner_self_cross, real_inner_comm A.val (C.val.cross A.val),
      EuclideanSpace.inner_cross_self, add_zero, add_zero, real_inner_comm,
      ← EuclideanSpace.tripleProd_def]
  have hvAB : ⟪v, B.val - A.val⟫ = 0 := by
    rw [real_inner_comm]; exact EuclideanSpace.inner_self_cross (B.val - A.val) (C.val - A.val)
  have hvAC : ⟪v, C.val - A.val⟫ = 0 := by
    rw [real_inner_comm]; exact EuclideanSpace.inner_cross_self (B.val - A.val) (C.val - A.val)
  have hvB : ⟪v, B.val⟫ = ⟪v, A.val⟫ := by rw [inner_sub_right] at hvAB; linarith
  have hvC : ⟪v, C.val⟫ = ⟪v, A.val⟫ := by rw [inner_sub_right] at hvAC; linarith
  have hδ_ne : EuclideanSpace.tripleProd A.val B.val C.val ≠ 0 :=
    EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli
  have hv_ne : v ≠ 0 := fun hv0 ↦ by rw [hv0, inner_zero_left] at hvA; exact hδ_ne hvA.symm
  let s : ℝ := if 0 < EuclideanSpace.tripleProd A.val B.val C.val then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_pos : 0 < s * EuclideanSpace.tripleProd A.val B.val C.val := by
    dsimp [s]; split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp h) hδ_ne]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let Nvec : EuclideanSpace ℝ (Fin 3) := (s / ‖v‖) • v
  have hN_norm : ‖Nvec‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, hs_abs, abs_of_pos hv_norm_pos, one_div,
      inv_mul_cancel₀ hv_norm_pos.ne']
  let N : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨Nvec, mem_sphere_zero_iff_norm.mpr hN_norm⟩
  let t : ℝ := s * EuclideanSpace.tripleProd A.val B.val C.val / ‖v‖
  have ht_pos : 0 < t := div_pos hs_pos hv_norm_pos
  have hNA : ⟪N.val, A.val⟫ = t := by
    change ⟪(s / ‖v‖) • v, A.val⟫ = t; rw [real_inner_smul_left, hvA]; dsimp [t]; ring
  have hNB : ⟪N.val, B.val⟫ = t := by
    change ⟪(s / ‖v‖) • v, B.val⟫ = t; rw [real_inner_smul_left, hvB, hvA]; dsimp [t]; ring
  have hNC : ⟪N.val, C.val⟫ = t := by
    change ⟪(s / ‖v‖) • v, C.val⟫ = t; rw [real_inner_smul_left, hvC, hvA]; dsimp [t]; ring
  have ht_lt : t < 1 := by
    have hcs : |⟪N.val, A.val⟫| ≤ ‖N.val‖ * ‖A.val‖ := abs_real_inner_le_norm N.val A.val
    rw [hNA, hN_norm, norm_unit_sphere A, mul_one, abs_of_pos ht_pos] at hcs
    rcases eq_or_lt_of_le hcs with ht1 | hlt
    · have hEq : ∀ X : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ⟪N.val, X.val⟫ = 1 → X.val = N.val := fun X hX ↦ by
        have hsq : ‖X.val - N.val‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_unit_sphere X, hN_norm, real_inner_comm, hX]; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (X.val - N.val)]))
      exact absurd ((hEq A (hNA.trans ht1)).trans (hEq B (hNB.trans ht1)).symm)
        (hli.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    · exact hlt
  refine ⟨N, ⟨t, ⟨ht_pos, ht_lt⟩, hNA, hNB, hNC⟩, ?_⟩
  rintro M ⟨t', ⟨ht'0, _⟩, hMA, hMB, hMC⟩
  have hMAB : ⟪M.val, B.val - A.val⟫ = 0 := by rw [inner_sub_right, hMB, hMA, sub_self]
  have hMAC : ⟪M.val, C.val - A.val⟫ = 0 := by rw [inner_sub_right, hMC, hMA, sub_self]
  have hMcross : M.val.cross v = 0 := by
    rw [EuclideanSpace.cross_cross_right, hMAC, hMAB, zero_smul, zero_smul, sub_self]
  have hnotli : ¬ LinearIndependent ℝ ![M.val, v] := by
    rw [← EuclideanSpace.cross_ne_zero_iff_linearIndependent, not_not]; exact hMcross
  have hM_ne : M.val ≠ 0 := fun h0 ↦ by
    have hn := norm_unit_sphere M; rw [h0, norm_zero] at hn; norm_num at hn
  rw [LinearIndependent.pair_iff' hM_ne, not_forall_not] at hnotli
  obtain ⟨c, hc⟩ := hnotli
  have hc_ne : c ≠ 0 := fun hc0 ↦ by rw [hc0, zero_smul] at hc; exact hv_ne hc.symm
  have hM_eq : M.val = c⁻¹ • v := by rw [← hc, inv_smul_smul₀ hc_ne]
  have hcsgn : 0 < c⁻¹ * EuclideanSpace.tripleProd A.val B.val C.val := by
    rw [hM_eq, real_inner_smul_left, hvA] at hMA; linarith
  have hcnorm : |c⁻¹| * ‖v‖ = 1 := by
    have h := norm_unit_sphere M; rwa [hM_eq, norm_smul, Real.norm_eq_abs] at h
  have hc_eq : c⁻¹ = s / ‖v‖ := by
    have habs : |c⁻¹| = 1 / ‖v‖ := by rw [eq_div_iff hv_norm_pos.ne']; exact hcnorm
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / ‖v‖) |>.mp habs with hpos_c | hneg_c
    · have hδ_pos : 0 < EuclideanSpace.tripleProd A.val B.val C.val := by
        rw [hpos_c] at hcsgn
        have hinv : 0 < 1 / ‖v‖ := by positivity
        nlinarith
      have hs1 : s = 1 := by dsimp [s]; simp [hδ_pos]
      rw [hpos_c, hs1]
    · have hδ_neg : EuclideanSpace.tripleProd A.val B.val C.val < 0 := by
        rw [hneg_c] at hcsgn
        have hinv : 0 < 1 / ‖v‖ := by positivity
        nlinarith
      have hsm1 : s = -1 := by dsimp [s]; simp [not_lt.mpr hδ_neg.le]
      rw [hneg_c, hsm1]; ring
  exact Subtype.ext (by rw [hM_eq, hc_eq])

end NapierAndCircumcenter

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

private noncomputable def mkUnitSphere3 (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨toLp 2 ![x, y, z], mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = 1 ^ 2 := by rw [mk_euc3_norm_sq, h]; ring
    nlinarith [norm_nonneg (toLp 2 (![x, y, z] : Fin 3 → ℝ))])⟩

/-- Positive witness: the standard octant spherical triangle $(e_0, e_1, e_2)$ on $S^2$ is
positively oriented with scalar triple product $1$ and spherical excess $\pi / 2$. -/
theorem sphericalExcess_octant_witness :
    ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      EuclideanSpace.tripleProd A.val B.val C.val = 1 ∧
      sphericalExcess A B C = π / 2 := by
  let A := mkUnitSphere3 1 0 0 (by norm_num)
  let B := mkUnitSphere3 0 1 0 (by norm_num)
  let C := mkUnitSphere3 0 0 1 (by norm_num)
  have hBC : ⟪B.val, C.val⟫ = 0 := by dsimp [B, C, mkUnitSphere3]; rw [mk_euc3_inner]; norm_num
  have hCA : ⟪C.val, A.val⟫ = 0 := by dsimp [C, A, mkUnitSphere3]; rw [mk_euc3_inner]; norm_num
  have hAB : ⟪A.val, B.val⟫ = 0 := by dsimp [A, B, mkUnitSphere3]; rw [mk_euc3_inner]; norm_num
  have hAC : ⟪A.val, C.val⟫ = 0 := by rw [real_inner_comm, hCA]
  have hBA : ⟪B.val, A.val⟫ = 0 := by rw [real_inner_comm, hAB]
  have hCB : ⟪C.val, B.val⟫ = 0 := by rw [real_inner_comm, hBC]
  have htp : EuclideanSpace.tripleProd A.val B.val C.val = 1 := by
    rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp [A, B, C, mkUnitSphere3]
  have hα : sphericalAngle B A C = π / 2 := by
    rw [sphericalAngle_def, hAB, hAC, zero_smul, sub_zero, sub_zero,
      ← inner_eq_zero_iff_angle_eq_pi_div_two]; exact hBC
  have hβ : sphericalAngle C B A = π / 2 := by
    rw [sphericalAngle_def, hBC, hBA, zero_smul, sub_zero, sub_zero,
      ← inner_eq_zero_iff_angle_eq_pi_div_two]; exact hCA
  have hγ : sphericalAngle A C B = π / 2 := by
    rw [sphericalAngle_def, hCA, hCB, zero_smul, sub_zero, sub_zero,
      ← inner_eq_zero_iff_angle_eq_pi_div_two]; exact hAB
  exact ⟨A, B, C, htp, by rw [sphericalExcess_def, hα, hβ, hγ]; ring⟩

/-- Positive witness for the $\alpha = 0$ case: the Gram triple $(p, q, r) = (-3/5, -3/5, 1/5)$
realizes a nondegenerate positively oriented spherical triangle on $S^2$ with
$1 + p + q + r = 0$ and spherical excess $\Omega = \pi$. -/
theorem sphericalExcess_pi_witness :
    ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![A.val, B.val, C.val] ∧
      ⟪B.val, C.val⟫ = -(3 / 5 : ℝ) ∧ ⟪C.val, A.val⟫ = -(3 / 5 : ℝ) ∧ ⟪A.val, B.val⟫ = (1 / 5 : ℝ) ∧
      sphericalExcess A B C = π := by
  have hr : (1 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hΔ : (0 : ℝ) < 1 + 2 * (-(3 / 5)) * (-(3 / 5)) * (1 / 5) - (-(3 / 5)) ^ 2 -
      (-(3 / 5)) ^ 2 - (1 / 5) ^ 2 := by norm_num
  obtain ⟨A, B, C, hA, hB, hC, hBC, hCA, hAB, _, hli⟩ :=
    exists_unit_vectors_inner_eq hr hΔ
  let As : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨A, mem_sphere_zero_iff_norm.mpr hA⟩
  let Bs : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨B, mem_sphere_zero_iff_norm.mpr hB⟩
  let Cs : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨C, mem_sphere_zero_iff_norm.mpr hC⟩
  have hsum : 1 + ⟪Bs.val, Cs.val⟫ + ⟪Cs.val, As.val⟫ + ⟪As.val, Bs.val⟫ = 0 := by
    change 1 + ⟪B, C⟫ + ⟪C, A⟫ + ⟪A, B⟫ = 0; rw [hBC, hCA, hAB]; norm_num
  exact ⟨As, Bs, Cs, hli, hBC, hCA, hAB, sphericalExcess_eq_pi_of_sum_eq_zero hli hsum⟩

end InnerProductGeometry

namespace EuclideanSpace

/-- Negative witness: there exist three pairwise distinct unit vectors in the equatorial plane of
$S^2$ whose scalar triple product vanishes (hence they are linearly dependent). -/
theorem exists_tripleProd_eq_zero_witness :
    ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
      tripleProd A.val B.val C.val = 0 ∧ ¬ LinearIndependent ℝ ![A.val, B.val, C.val] := by
  have hmk : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      ‖toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ = 1 := fun x y z h ↦ by
    have hsq : ‖toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    nlinarith [norm_nonneg (toLp 2 (![x, y, z] : Fin 3 → ℝ))]
  let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨toLp 2 ![1, 0, 0], mem_sphere_zero_iff_norm.mpr (hmk 1 0 0 (by norm_num))⟩
  let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨toLp 2 ![0, 1, 0], mem_sphere_zero_iff_norm.mpr (hmk 0 1 0 (by norm_num))⟩
  let C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨toLp 2 ![-1, 0, 0], mem_sphere_zero_iff_norm.mpr (hmk (-1) 0 0 (by norm_num))⟩
  have htp : tripleProd A.val B.val C.val = 0 := by
    rw [tripleProd_eq_det, Matrix.det_fin_three]; simp [A, B, C]
  have hAB : A ≠ B := fun h ↦ by
    have h0 := congr_fun (congrArg (fun x : Metric.sphere _ 1 ↦ ofLp x.val) h) 0; simp [A, B] at h0
  have hBC : B ≠ C := fun h ↦ by
    have h0 := congr_fun (congrArg (fun x : Metric.sphere _ 1 ↦ ofLp x.val) h) 0; simp [B, C] at h0
  have hCA : C ≠ A := fun h ↦ by
    have h0 := congr_fun (congrArg (fun x : Metric.sphere _ 1 ↦ ofLp x.val) h) 0
    norm_num [C, A] at h0
  refine ⟨A, B, C, hAB, hBC, hCA, htp, ?_⟩
  rw [← tripleProd_ne_zero_iff_linearIndependent, not_not]; exact htp

end EuclideanSpace
