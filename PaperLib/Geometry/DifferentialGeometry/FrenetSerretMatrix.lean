module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Three-Dimensional Cross Product, Right-Handed Frames, and Matrix Frenet–Serret Algebra

Building on `PaperLib.Geometry.DifferentialGeometry.FrenetSerret`, this module develops the
algebraic, differential, and matrix apparatus of oriented Euclidean $3$-space
`EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Euclidean cross product and scalar triple product**: we lift Mathlib's `Matrix.crossProduct`
   (`⨯₃`) directly onto `EuclideanSpace ℝ (Fin 3)` via `InnerProductGeometry.cross3` and
   `InnerProductGeometry.tripleProduct3`, proving bilinearity, anticommutativity, the BAC–CAB
   vector triple product identities, Lagrange's norm identity, Leibniz differentiation rules, the
   bridge to `InnerProductGeometry.curveBinormal`, and the identification of the triple product
   with the standard oriented volume form `EuclideanSpace.volumeForm_basisFun_orientation_three`.
2. **Right-handed orthonormal frames**: `InnerProductGeometry.IsRightHandedFrame3` characterizes
   orthonormal triples $(t, n, b)$ in $\mathbb{R}^3$ with $b = t \times n$, providing positive and
   negative witnesses on `EuclideanSpace ℝ (Fin 3)`, the bridge from classical Frenet frames, all
   six cyclic cross-product relations, unit triple product, and orthonormal coordinate expansion
   via `TauCeti.cross_orthonormal`.
3. **Skew-symmetric Frenet matrix and jet torsion algebra**: `InnerProductGeometry.frenetMatrix3`
   encodes the $3 \times 3$ skew-symmetric Frenet–Serret coefficient matrix, bridges directly to
   `InnerProductGeometry.frenet_serret_equations`, derives the abstract frame differentiation laws
   for right-handed frames, and establishes the algebraic $3$-jet torsion quotient identity
   $[u_1, u_2, u_3] / \|u_1 \times u_2\|^2 = \tau$.

## Main declarations

- `InnerProductGeometry.cross3`, `InnerProductGeometry.hasDerivAt_cross3`,
  `InnerProductGeometry.deriv_cross3`, `InnerProductGeometry.curveBinormal_eq_cross3`: Euclidean
  $3$-space cross product, Leibniz differentiation rules, and binormal bridge.
- `InnerProductGeometry.tripleProduct3`, `InnerProductGeometry.tripleProduct3_eq_volumeForm`:
  scalar triple product and identification with the standard volume form of $\mathbb{R}^3$.
- `InnerProductGeometry.IsRightHandedFrame3`,
  `InnerProductGeometry.isRightHandedFrame3_frenetFrame`,
  `InnerProductGeometry.IsRightHandedFrame3.orthonormal`,
  `InnerProductGeometry.IsRightHandedFrame3.eq_inner_smul_add`: right-handed orthonormal frames,
  Frenet bridge, cyclic cross products, and orthonormal expansion.
- `InnerProductGeometry.frenetMatrix3`, `InnerProductGeometry.transpose_frenetMatrix3`,
  `InnerProductGeometry.frenet_serret_matrix_form`: skew-symmetric $3 \times 3$ Frenet matrix and
  matrix formulation of the Frenet–Serret equations.
- `InnerProductGeometry.IsRightHandedFrame3.db_eq_neg_tau_smul_n`,
  `InnerProductGeometry.IsRightHandedFrame3.dn_eq_neg_kappa_smul_t_add_tau_smul_b`,
  `InnerProductGeometry.IsRightHandedFrame3.torsion_eq_tripleProduct3_div_norm_cross3_sq`:
  abstract frame differentiation laws and the $3$-jet torsion quotient identity.

## Source correspondence

- `InnerProductGeometry.cross3`, `InnerProductGeometry.tripleProduct3`,
  `InnerProductGeometry.IsRightHandedFrame3`, `InnerProductGeometry.frenetMatrix3`,
  `InnerProductGeometry.frenet_serret_matrix_form`
- `InnerProductGeometry.cross3`,
  `InnerProductGeometry.cross3_def`, `InnerProductGeometry.ofLp_cross3`,
  `InnerProductGeometry.cross3_apply_zero`, `InnerProductGeometry.cross3_apply_one`,
  `InnerProductGeometry.cross3_apply_two`, `InnerProductGeometry.tripleProduct3`,
  `InnerProductGeometry.tripleProduct3_def`, `InnerProductGeometry.IsRightHandedFrame3`,
  `InnerProductGeometry.isRightHandedFrame3_def`, `InnerProductGeometry.isRightHandedFrame3_iff`,
  `InnerProductGeometry.frenetMatrix3`, `InnerProductGeometry.frenetMatrix3_def`,
  `InnerProductGeometry.frenetMatrix3_apply_zero_zero`,
  `InnerProductGeometry.frenetMatrix3_apply_zero_one`,
  `InnerProductGeometry.frenetMatrix3_apply_zero_two`,
  `InnerProductGeometry.frenetMatrix3_apply_one_zero`,
  `InnerProductGeometry.frenetMatrix3_apply_one_one`,
  `InnerProductGeometry.frenetMatrix3_apply_one_two`,
  `InnerProductGeometry.frenetMatrix3_apply_two_zero`,
  `InnerProductGeometry.frenetMatrix3_apply_two_one`,
  `InnerProductGeometry.frenetMatrix3_apply_two_two`
- `InnerProductGeometry.cross3_anticomm`,
  `InnerProductGeometry.cross3_self`, `InnerProductGeometry.cross3_zero_left`,
  `InnerProductGeometry.cross3_zero_right`, `InnerProductGeometry.cross3_add_left`,
  `InnerProductGeometry.cross3_add_right`, `InnerProductGeometry.cross3_sub_left`,
  `InnerProductGeometry.cross3_sub_right`, `InnerProductGeometry.cross3_smul_left`,
  `InnerProductGeometry.cross3_smul_right`, `InnerProductGeometry.cross3_neg_left`,
  `InnerProductGeometry.cross3_neg_right`, `InnerProductGeometry.inner_self_cross3`,
  `InnerProductGeometry.inner_cross3_self`, `InnerProductGeometry.inner_cross3_left_self`,
  `InnerProductGeometry.inner_cross3_right_self`, `InnerProductGeometry.cross3_cross3_right`,
  `InnerProductGeometry.cross3_cross3_left`, `InnerProductGeometry.inner_cross3_cross3`,
  `InnerProductGeometry.norm_cross3_sq`, `InnerProductGeometry.norm_cross3_of_inner_eq_zero`,
  `InnerProductGeometry.curveBinormal_eq_cross3`, `InnerProductGeometry.hasDerivAt_cross3`,
  `InnerProductGeometry.deriv_cross3`, `InnerProductGeometry.tripleProduct3_eq_volumeForm`,
  `InnerProductGeometry.tripleProduct3_eq_inner_cross3_left`,
  `InnerProductGeometry.tripleProduct3_cyclic`, `InnerProductGeometry.tripleProduct3_swap_left`,
  `InnerProductGeometry.tripleProduct3_swap_right`,
  `InnerProductGeometry.tripleProduct3_swap_outer`,
  `InnerProductGeometry.tripleProduct3_self_left`,
  `InnerProductGeometry.tripleProduct3_self_right`,
  `InnerProductGeometry.tripleProduct3_self_outer`,
  `InnerProductGeometry.tripleProduct3_zero_left`,
  `InnerProductGeometry.tripleProduct3_zero_mid`,
  `InnerProductGeometry.tripleProduct3_zero_right`,
  `InnerProductGeometry.tripleProduct3_add_left`,
  `InnerProductGeometry.tripleProduct3_add_mid`,
  `InnerProductGeometry.tripleProduct3_add_right`,
  `InnerProductGeometry.tripleProduct3_smul_left`,
  `InnerProductGeometry.tripleProduct3_smul_mid`,
  `InnerProductGeometry.tripleProduct3_smul_right`,
  `InnerProductGeometry.isRightHandedFrame3_basisFun`,
  `InnerProductGeometry.exists_isRightHandedFrame3`,
  `InnerProductGeometry.not_isRightHandedFrame3_zero`,
  `InnerProductGeometry.exists_not_isRightHandedFrame3`,
  `InnerProductGeometry.isRightHandedFrame3_frenetFrame`,
  `InnerProductGeometry.IsRightHandedFrame3.norm_t`,
  `InnerProductGeometry.IsRightHandedFrame3.norm_n`,
  `InnerProductGeometry.IsRightHandedFrame3.norm_b`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_t_t`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_n_n`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_b_b`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_t_n`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_n_t`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_t_b`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_b_t`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_n_b`,
  `InnerProductGeometry.IsRightHandedFrame3.inner_b_n`,
  `InnerProductGeometry.IsRightHandedFrame3.orthonormal`,
  `InnerProductGeometry.IsRightHandedFrame3.cross3_t_n`,
  `InnerProductGeometry.IsRightHandedFrame3.cross3_n_t`,
  `InnerProductGeometry.IsRightHandedFrame3.cross3_n_b`,
  `InnerProductGeometry.IsRightHandedFrame3.cross3_b_n`,
  `InnerProductGeometry.IsRightHandedFrame3.cross3_b_t`,
  `InnerProductGeometry.IsRightHandedFrame3.cross3_t_b`,
  `InnerProductGeometry.IsRightHandedFrame3.tripleProduct3_eq_one`,
  `InnerProductGeometry.IsRightHandedFrame3.eq_inner_smul_add`,
  `InnerProductGeometry.transpose_frenetMatrix3`,
  `InnerProductGeometry.frenetMatrix3_action_zero`,
  `InnerProductGeometry.frenetMatrix3_action_one`,
  `InnerProductGeometry.frenetMatrix3_action_two`,
  `InnerProductGeometry.frenet_serret_matrix_form`,
  `InnerProductGeometry.IsRightHandedFrame3.db_eq_neg_tau_smul_n`,
  `InnerProductGeometry.IsRightHandedFrame3.dn_eq_neg_kappa_smul_t_add_tau_smul_b`,
  `InnerProductGeometry.IsRightHandedFrame3.dn_eq_neg_kappa_smul_t_iff_tau_eq_zero`,
  `InnerProductGeometry.IsRightHandedFrame3.cross3_jet1_jet2`,
  `InnerProductGeometry.IsRightHandedFrame3.norm_cross3_jet1_jet2_sq`,
  `InnerProductGeometry.IsRightHandedFrame3.tripleProduct3_jet1_jet2_jet3`,
  `InnerProductGeometry.IsRightHandedFrame3.torsion_eq_tripleProduct3_div_norm_cross3_sq`

## References

* Alireza Khalili Golmankhaneh, Palle E. T. Jørgensen, Dimiter Prodanov, *Fractal Calculus to
  Derive Fractal Frenet Equations for Fractal Curves*, arXiv:2404.07996 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Matrix WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace InnerProductGeometry

section EuclideanCross3

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_dot (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma hasDerivAt_euclidean_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-- The Euclidean cross product $u \times v$ of two vectors in `EuclideanSpace ℝ (Fin 3)`,
defined by lifting `Matrix.crossProduct` (`⨯₃`) through `WithLp.toLp 2`. -/
def cross3 (u v : ℝ³) : ℝ³ :=
  toLp 2 (ofLp u ⨯₃ ofLp v)

/-- Definitional unfolding of `InnerProductGeometry.cross3`. -/
lemma cross3_def (u v : ℝ³) : cross3 u v = toLp 2 (ofLp u ⨯₃ ofLp v) := by
  rfl

/-- Underlying coordinate vector of `InnerProductGeometry.cross3`. -/
@[simp, grind =]
lemma ofLp_cross3 (u v : ℝ³) : ofLp (cross3 u v) = ofLp u ⨯₃ ofLp v := by
  rfl

/-- First coordinate of `InnerProductGeometry.cross3`. -/
lemma cross3_apply_zero (u v : ℝ³) :
    (cross3 u v).ofLp 0 = u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1 := by
  rfl

/-- Second coordinate of `InnerProductGeometry.cross3`. -/
lemma cross3_apply_one (u v : ℝ³) :
    (cross3 u v).ofLp 1 = u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2 := by
  rfl

/-- Third coordinate of `InnerProductGeometry.cross3`. -/
lemma cross3_apply_two (u v : ℝ³) :
    (cross3 u v).ofLp 2 = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by
  rfl

/-- Anticommutativity of the $3$-dimensional Euclidean cross product:
$u \times v = -(v \times u)$. -/
theorem cross3_anticomm (u v : ℝ³) : cross3 u v = -cross3 v u := by
  rw [cross3_def, cross3_def, ← toLp_neg, cross_anticomm]

/-- Every vector in $\mathbb{R}^3$ has vanishing cross product with itself. -/
@[simp, grind =]
theorem cross3_self (u : ℝ³) : cross3 u u = 0 := by
  ext i
  simp

/-- Left zero absorption for `InnerProductGeometry.cross3`. -/
@[simp, grind =]
theorem cross3_zero_left (u : ℝ³) : cross3 0 u = 0 := by
  ext i
  simp

/-- Right zero absorption for `InnerProductGeometry.cross3`. -/
@[simp, grind =]
theorem cross3_zero_right (u : ℝ³) : cross3 u 0 = 0 := by
  ext i
  simp

/-- Left additivity of `InnerProductGeometry.cross3`. -/
theorem cross3_add_left (u v w : ℝ³) : cross3 (u + v) w = cross3 u w + cross3 v w := by
  ext i
  simp

/-- Right additivity of `InnerProductGeometry.cross3`. -/
theorem cross3_add_right (u v w : ℝ³) : cross3 u (v + w) = cross3 u v + cross3 u w := by
  ext i
  simp [map_add]

/-- Left subtraction linearity of `InnerProductGeometry.cross3`. -/
theorem cross3_sub_left (u v w : ℝ³) : cross3 (u - v) w = cross3 u w - cross3 v w := by
  ext i
  simp

/-- Right subtraction linearity of `InnerProductGeometry.cross3`. -/
theorem cross3_sub_right (u v w : ℝ³) : cross3 u (v - w) = cross3 u v - cross3 u w := by
  ext i
  simp [map_sub]

/-- Left scalar linearity of `InnerProductGeometry.cross3`. -/
@[simp]
theorem cross3_smul_left (c : ℝ) (u v : ℝ³) : cross3 (c • u) v = c • cross3 u v := by
  ext i
  simp

/-- Right scalar linearity of `InnerProductGeometry.cross3`. -/
@[simp]
theorem cross3_smul_right (c : ℝ) (u v : ℝ³) : cross3 u (c • v) = c • cross3 u v := by
  ext i
  simp [map_smul]

/-- Left negation linearity of `InnerProductGeometry.cross3`. -/
@[simp]
theorem cross3_neg_left (u v : ℝ³) : cross3 (-u) v = -cross3 u v := by
  ext i
  simp

/-- Right negation linearity of `InnerProductGeometry.cross3`. -/
@[simp]
theorem cross3_neg_right (u v : ℝ³) : cross3 u (-v) = -cross3 u v := by
  ext i
  simp [map_neg]

/-- The cross product $u \times v$ is orthogonal to its first factor $u$. -/
@[simp, grind =]
theorem inner_self_cross3 (u v : ℝ³) : ⟪u, cross3 u v⟫ = 0 := by
  rw [inner_eq_dot, ofLp_cross3, dot_self_cross]

/-- The cross product $u \times v$ is orthogonal to its second factor $v$. -/
@[simp, grind =]
theorem inner_cross3_self (u v : ℝ³) : ⟪v, cross3 u v⟫ = 0 := by
  rw [inner_eq_dot, ofLp_cross3, dot_cross_self]

/-- Symmetric form of orthogonality between $u \times v$ and $u$. -/
@[simp, grind =]
theorem inner_cross3_left_self (u v : ℝ³) : ⟪cross3 u v, u⟫ = 0 := by
  rw [real_inner_comm, inner_self_cross3]

/-- Symmetric form of orthogonality between $u \times v$ and $v$. -/
@[simp, grind =]
theorem inner_cross3_right_self (u v : ℝ³) : ⟪cross3 u v, v⟫ = 0 := by
  rw [real_inner_comm, inner_cross3_self]

/-- **Vector triple product (BAC–CAB) identity** (right-associated):
$u \times (v \times w) = \langle u, w \rangle v - \langle u, v \rangle w$. -/
theorem cross3_cross3_right (u v w : ℝ³) :
    cross3 u (cross3 v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul' (ofLp u) (ofLp v) (ofLp w)) i
  simpa [inner_eq_dot, dotProduct_comm (ofLp v) (ofLp u)] using h

/-- **Vector triple product identity** (left-associated):
$(u \times v) \times w = \langle u, w \rangle v - \langle v, w \rangle u$. -/
theorem cross3_cross3_left (u v w : ℝ³) :
    cross3 (cross3 u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul (ofLp u) (ofLp v) (ofLp w)) i
  simpa [inner_eq_dot] using h

/-- **Binet–Cauchy identity** for the $3$-dimensional Euclidean cross product:
$\langle u \times v, w \times x \rangle = \langle u, w \rangle \langle v, x \rangle -
\langle u, x \rangle \langle v, w \rangle$. -/
theorem inner_cross3_cross3 (u v w x : ℝ³) :
    ⟪cross3 u v, cross3 w x⟫ = ⟪u, w⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, w⟫ := by
  simp only [inner_eq_dot, ofLp_cross3, cross_dot_cross]

/-- **Lagrange's identity** for the squared Euclidean norm of a cross product:
$\|u \times v\|^2 = \|u\|^2 \|v\|^2 - \langle u, v \rangle^2$. -/
theorem norm_cross3_sq (u v : ℝ³) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cross3_cross3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- The cross product of two orthogonal vectors in $\mathbb{R}^3$ has norm equal to the product
of their norms. -/
theorem norm_cross3_of_inner_eq_zero {u v : ℝ³} (h : ⟪u, v⟫ = 0) :
    ‖cross3 u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_cross3_sq, h]
  ring

/-- The binormal vector `InnerProductGeometry.curveBinormal` of a space curve equals the Euclidean
cross product of its unit tangent and principal normal. -/
theorem curveBinormal_eq_cross3 (γ : ℝ → ℝ³) (t : ℝ) :
    curveBinormal γ t = cross3 (curveTangent γ t) (principalNormal γ t) := by
  rw [curveBinormal_def, cross3_def]

/-- **Leibniz rule** (`HasDerivAt` form) for `InnerProductGeometry.cross3`:
$(f \times g)'(t) = f'(t) \times g(t) + f(t) \times g'(t)$. -/
theorem hasDerivAt_cross3 {f g : ℝ → ℝ³} {f' g' : ℝ³} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ cross3 (f s) (g s)) (cross3 f' (g t) + cross3 (f t) g') t := by
  have hfi := hasDerivAt_euclidean_iff.mp hf
  have hgi := hasDerivAt_euclidean_iff.mp hg
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, cross3_apply_zero]
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv (by ring)
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, cross3_apply_one]
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, cross3_apply_two]
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv (by ring)

/-- **Leibniz rule** (`deriv` form) for `InnerProductGeometry.cross3`: for functions differentiable
at $t$, $(f \times g)'(t) = f'(t) \times g(t) + f(t) \times g'(t)$. -/
theorem deriv_cross3 {f g : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ cross3 (f s) (g s)) t = cross3 (deriv f t) (g t) + cross3 (f t) (deriv g t) :=
  (hasDerivAt_cross3 hf.hasDerivAt hg.hasDerivAt).deriv

/-- The scalar triple product $[u, v, w] = \langle u, v \times w \rangle$ of three vectors in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def tripleProduct3 (u v w : ℝ³) : ℝ :=
  ⟪u, cross3 v w⟫

/-- Definitional unfolding of `InnerProductGeometry.tripleProduct3`. -/
lemma tripleProduct3_def (u v w : ℝ³) : tripleProduct3 u v w = ⟪u, cross3 v w⟫ := by
  rfl

/-- The scalar triple product equals the volume form of the standard orientation of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem tripleProduct3_eq_volumeForm (u v w : ℝ³) :
    tripleProduct3 u v w =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm ![u, v, w] := by
  rw [EuclideanSpace.volumeForm_basisFun_orientation_three, tripleProduct3_def, inner_eq_dot,
    ofLp_cross3]

/-- Cyclic invariance of the scalar triple product: $[u, v, w] = [v, w, u]$. -/
theorem tripleProduct3_cyclic (u v w : ℝ³) :
    tripleProduct3 u v w = tripleProduct3 v w u := by
  simp only [tripleProduct3_def, inner_eq_dot, ofLp_cross3]
  exact triple_product_permutation (ofLp u) (ofLp v) (ofLp w)

/-- Left-cross form of the scalar triple product:
$[u, v, w] = \langle u \times v, w \rangle$. -/
theorem tripleProduct3_eq_inner_cross3_left (u v w : ℝ³) :
    tripleProduct3 u v w = ⟪cross3 u v, w⟫ := by
  rw [tripleProduct3_cyclic, tripleProduct3_cyclic, tripleProduct3_def, real_inner_comm]

/-- Swapping the first two arguments negates the scalar triple product. -/
theorem tripleProduct3_swap_left (u v w : ℝ³) :
    tripleProduct3 u v w = -tripleProduct3 v u w := by
  rw [tripleProduct3_eq_inner_cross3_left, tripleProduct3_eq_inner_cross3_left,
    cross3_anticomm u v, inner_neg_left]

/-- Swapping the last two arguments negates the scalar triple product. -/
theorem tripleProduct3_swap_right (u v w : ℝ³) :
    tripleProduct3 u v w = -tripleProduct3 u w v := by
  rw [tripleProduct3_def, tripleProduct3_def, cross3_anticomm v w, inner_neg_right]

/-- Swapping the first and third arguments negates the scalar triple product. -/
theorem tripleProduct3_swap_outer (u v w : ℝ³) :
    tripleProduct3 u v w = -tripleProduct3 w v u := by
  rw [tripleProduct3_cyclic, tripleProduct3_swap_right, ← tripleProduct3_cyclic]

/-- The scalar triple product vanishes when the first two arguments coincide. -/
@[simp, grind =]
theorem tripleProduct3_self_left (u w : ℝ³) : tripleProduct3 u u w = 0 := by
  rw [tripleProduct3_eq_inner_cross3_left, cross3_self, inner_zero_left]

/-- The scalar triple product vanishes when the last two arguments coincide. -/
@[simp, grind =]
theorem tripleProduct3_self_right (u v : ℝ³) : tripleProduct3 u v v = 0 := by
  rw [tripleProduct3_def, cross3_self, inner_zero_right]

/-- The scalar triple product vanishes when the first and third arguments coincide. -/
@[simp, grind =]
theorem tripleProduct3_self_outer (u v : ℝ³) : tripleProduct3 u v u = 0 := by
  rw [tripleProduct3_cyclic, tripleProduct3_self_right]

/-- Left zero absorption for `InnerProductGeometry.tripleProduct3`. -/
@[simp, grind =]
theorem tripleProduct3_zero_left (v w : ℝ³) : tripleProduct3 0 v w = 0 := by
  rw [tripleProduct3_def, inner_zero_left]

/-- Middle zero absorption for `InnerProductGeometry.tripleProduct3`. -/
@[simp, grind =]
theorem tripleProduct3_zero_mid (u w : ℝ³) : tripleProduct3 u 0 w = 0 := by
  rw [tripleProduct3_def, cross3_zero_left, inner_zero_right]

/-- Right zero absorption for `InnerProductGeometry.tripleProduct3`. -/
@[simp, grind =]
theorem tripleProduct3_zero_right (u v : ℝ³) : tripleProduct3 u v 0 = 0 := by
  rw [tripleProduct3_def, cross3_zero_right, inner_zero_right]

/-- Additivity of `InnerProductGeometry.tripleProduct3` in the first slot. -/
theorem tripleProduct3_add_left (u₁ u₂ v w : ℝ³) :
    tripleProduct3 (u₁ + u₂) v w = tripleProduct3 u₁ v w + tripleProduct3 u₂ v w := by
  simp only [tripleProduct3_def, inner_add_left]

/-- Additivity of `InnerProductGeometry.tripleProduct3` in the second slot. -/
theorem tripleProduct3_add_mid (u v₁ v₂ w : ℝ³) :
    tripleProduct3 u (v₁ + v₂) w = tripleProduct3 u v₁ w + tripleProduct3 u v₂ w := by
  simp only [tripleProduct3_def, cross3_add_left, inner_add_right]

/-- Additivity of `InnerProductGeometry.tripleProduct3` in the third slot. -/
theorem tripleProduct3_add_right (u v w₁ w₂ : ℝ³) :
    tripleProduct3 u v (w₁ + w₂) = tripleProduct3 u v w₁ + tripleProduct3 u v w₂ := by
  simp only [tripleProduct3_def, cross3_add_right, inner_add_right]

/-- Scalar homogeneity of `InnerProductGeometry.tripleProduct3` in the first slot. -/
@[simp]
theorem tripleProduct3_smul_left (c : ℝ) (u v w : ℝ³) :
    tripleProduct3 (c • u) v w = c * tripleProduct3 u v w := by
  simp only [tripleProduct3_def, real_inner_smul_left]

/-- Scalar homogeneity of `InnerProductGeometry.tripleProduct3` in the second slot. -/
@[simp]
theorem tripleProduct3_smul_mid (c : ℝ) (u v w : ℝ³) :
    tripleProduct3 u (c • v) w = c * tripleProduct3 u v w := by
  simp only [tripleProduct3_def, cross3_smul_left, real_inner_smul_right]

/-- Scalar homogeneity of `InnerProductGeometry.tripleProduct3` in the third slot. -/
@[simp]
theorem tripleProduct3_smul_right (c : ℝ) (u v w : ℝ³) :
    tripleProduct3 u v (c • w) = c * tripleProduct3 u v w := by
  simp only [tripleProduct3_def, cross3_smul_right, real_inner_smul_right]

end EuclideanCross3

section RightHandedFrames

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A triple $(t, n, b)$ in `EuclideanSpace ℝ (Fin 3)` is a **right-handed orthonormal frame** if
$t$ and $n$ are orthogonal unit vectors and $b = t \times n$. -/
def IsRightHandedFrame3 (t n b : ℝ³) : Prop :=
  ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫ = 0 ∧ b = cross3 t n

/-- Definitional unfolding of `InnerProductGeometry.IsRightHandedFrame3`. -/
lemma isRightHandedFrame3_def (t n b : ℝ³) :
    IsRightHandedFrame3 t n b ↔ ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫ = 0 ∧ b = cross3 t n := by
  rfl

/-- Characterization of `InnerProductGeometry.IsRightHandedFrame3`. -/
@[simp, grind =]
lemma isRightHandedFrame3_iff (t n b : ℝ³) :
    IsRightHandedFrame3 t n b ↔ ‖t‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪t, n⟫ = 0 ∧ b = cross3 t n := by
  rfl

/-- The standard basis of `EuclideanSpace ℝ (Fin 3)` forms a right-handed orthonormal frame. -/
theorem isRightHandedFrame3_basisFun :
    IsRightHandedFrame3 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  have hon := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  refine ⟨hon.1 0, hon.1 1, hon.2 (by decide), ?_⟩
  ext i
  fin_cases i <;>
    simp [ofLp_cross3, cross_apply, EuclideanSpace.basisFun_apply]

/-- Positive non-vacuity witness for `InnerProductGeometry.IsRightHandedFrame3` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isRightHandedFrame3 : ∃ t n b : ℝ³, IsRightHandedFrame3 t n b :=
  ⟨_, _, _, isRightHandedFrame3_basisFun⟩

/-- The zero triple is not a right-handed orthonormal frame. -/
theorem not_isRightHandedFrame3_zero : ¬ IsRightHandedFrame3 0 0 0 := by
  simp

/-- Negative non-tautology witness for `InnerProductGeometry.IsRightHandedFrame3` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_not_isRightHandedFrame3 : ∃ t n b : ℝ³, ¬ IsRightHandedFrame3 t n b :=
  ⟨0, 0, 0, not_isRightHandedFrame3_zero⟩

/-- At any parameter where $\gamma'(t) \neq 0$ and $(\gamma''(t))^\perp \neq 0$, the Frenet frame
$(T_\gamma(t), N_\gamma(t), B_\gamma(t))$ is a right-handed orthonormal frame in $\mathbb{R}^3$. -/
theorem isRightHandedFrame3_frenetFrame {γ : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    IsRightHandedFrame3 (curveTangent γ t) (principalNormal γ t) (curveBinormal γ t) :=
  ⟨norm_curveTangent hreg, norm_principalNormal hacc, inner_curveTangent_principalNormal γ t,
    curveBinormal_eq_cross3 γ t⟩

namespace IsRightHandedFrame3

variable {t n b : ℝ³}

/-- The first frame vector $t$ has norm $1$. -/
theorem norm_t (hf : IsRightHandedFrame3 t n b) : ‖t‖ = 1 :=
  hf.1

/-- The second frame vector $n$ has norm $1$. -/
theorem norm_n (hf : IsRightHandedFrame3 t n b) : ‖n‖ = 1 :=
  hf.2.1

/-- The third frame vector $b = t \times n$ has norm $1$. -/
theorem norm_b (hf : IsRightHandedFrame3 t n b) : ‖b‖ = 1 := by
  rw [hf.2.2.2, cross3_def]
  exact (TauCeti.cross_orthonormal hf.1 hf.2.1 hf.2.2.1).1

/-- Self inner product of the first frame vector: $\langle t, t \rangle = 1$. -/
theorem inner_t_t (hf : IsRightHandedFrame3 t n b) : ⟪t, t⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hf.norm_t, one_pow]

/-- Self inner product of the second frame vector: $\langle n, n \rangle = 1$. -/
theorem inner_n_n (hf : IsRightHandedFrame3 t n b) : ⟪n, n⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hf.norm_n, one_pow]

/-- Self inner product of the third frame vector: $\langle b, b \rangle = 1$. -/
theorem inner_b_b (hf : IsRightHandedFrame3 t n b) : ⟪b, b⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hf.norm_b, one_pow]

/-- Orthogonality $\langle t, n \rangle = 0$. -/
theorem inner_t_n (hf : IsRightHandedFrame3 t n b) : ⟪t, n⟫ = 0 :=
  hf.2.2.1

/-- Orthogonality $\langle n, t \rangle = 0$. -/
theorem inner_n_t (hf : IsRightHandedFrame3 t n b) : ⟪n, t⟫ = 0 := by
  rw [real_inner_comm, hf.inner_t_n]

/-- Orthogonality $\langle t, b \rangle = 0$. -/
theorem inner_t_b (hf : IsRightHandedFrame3 t n b) : ⟪t, b⟫ = 0 := by
  rw [hf.2.2.2, inner_self_cross3]

/-- Orthogonality $\langle b, t \rangle = 0$. -/
theorem inner_b_t (hf : IsRightHandedFrame3 t n b) : ⟪b, t⟫ = 0 := by
  rw [real_inner_comm, hf.inner_t_b]

/-- Orthogonality $\langle n, b \rangle = 0$. -/
theorem inner_n_b (hf : IsRightHandedFrame3 t n b) : ⟪n, b⟫ = 0 := by
  rw [hf.2.2.2, inner_cross3_self]

/-- Orthogonality $\langle b, n \rangle = 0$. -/
theorem inner_b_n (hf : IsRightHandedFrame3 t n b) : ⟪b, n⟫ = 0 := by
  rw [real_inner_comm, hf.inner_n_b]

/-- A right-handed frame $(t, n, b)$ is an orthonormal family `Orthonormal ℝ ![t, n, b]`. -/
theorem orthonormal (hf : IsRightHandedFrame3 t n b) : Orthonormal ℝ ![t, n, b] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hf.norm_t, hf.norm_n, hf.norm_b, hf.inner_t_n, hf.inner_n_t,
      hf.inner_t_b, hf.inner_b_t, hf.inner_n_b, hf.inner_b_n]

/-- Cyclic cross product $t \times n = b$. -/
theorem cross3_t_n (hf : IsRightHandedFrame3 t n b) : cross3 t n = b :=
  hf.2.2.2.symm

/-- Anti-cyclic cross product $n \times t = -b$. -/
theorem cross3_n_t (hf : IsRightHandedFrame3 t n b) : cross3 n t = -b := by
  rw [cross3_anticomm, hf.cross3_t_n]

/-- Cyclic cross product $n \times b = t$. -/
theorem cross3_n_b (hf : IsRightHandedFrame3 t n b) : cross3 n b = t := by
  rw [← hf.cross3_t_n, cross3_cross3_right, hf.inner_n_n, hf.inner_n_t, one_smul, zero_smul,
    sub_zero]

/-- Anti-cyclic cross product $b \times n = -t$. -/
theorem cross3_b_n (hf : IsRightHandedFrame3 t n b) : cross3 b n = -t := by
  rw [cross3_anticomm, hf.cross3_n_b]

/-- Cyclic cross product $b \times t = n$. -/
theorem cross3_b_t (hf : IsRightHandedFrame3 t n b) : cross3 b t = n := by
  rw [← hf.cross3_t_n, cross3_cross3_left, hf.inner_t_t, hf.inner_n_t, one_smul, zero_smul,
    sub_zero]

/-- Anti-cyclic cross product $t \times b = -n$. -/
theorem cross3_t_b (hf : IsRightHandedFrame3 t n b) : cross3 t b = -n := by
  rw [cross3_anticomm, hf.cross3_b_t]

/-- A right-handed orthonormal frame has unit scalar triple product: $[t, n, b] = 1$. -/
theorem tripleProduct3_eq_one (hf : IsRightHandedFrame3 t n b) : tripleProduct3 t n b = 1 := by
  rw [tripleProduct3_def, hf.cross3_n_b, hf.inner_t_t]

/-- Orthonormal coordinate expansion in a right-handed frame:
$v = \langle t, v \rangle t + \langle n, v \rangle n + \langle b, v \rangle b$. -/
theorem eq_inner_smul_add (hf : IsRightHandedFrame3 t n b) (v : ℝ³) :
    v = ⟪t, v⟫ • t + ⟪n, v⟫ • n + ⟪b, v⟫ • b := by
  have hw_orth : ⟪t, v - ⟪t, v⟫ • t⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hf.inner_t_t, mul_one, sub_self]
  have hw := ((TauCeti.cross_orthonormal hf.norm_t hf.norm_n hf.inner_t_n).2.2.2
    (v - ⟪t, v⟫ • t)).mp hw_orth
  rw [← cross3_def, hf.cross3_t_n] at hw
  have hnw : ⟪n, v - ⟪t, v⟫ • t⟫ = ⟪n, v⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hf.inner_n_t, mul_zero, sub_zero]
  have hbw : ⟪b, v - ⟪t, v⟫ • t⟫ = ⟪b, v⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hf.inner_b_t, mul_zero, sub_zero]
  rw [hnw, hbw] at hw
  calc
    v = ⟪t, v⟫ • t + (v - ⟪t, v⟫ • t) := (add_sub_cancel _ _).symm
    _ = ⟪t, v⟫ • t + (⟪n, v⟫ • n + ⟪b, v⟫ • b) := by rw [hw]
    _ = ⟪t, v⟫ • t + ⟪n, v⟫ • n + ⟪b, v⟫ • b := (add_assoc _ _ _).symm

end IsRightHandedFrame3

end RightHandedFrames

section FrenetMatrixAndJetAlgebra

/-- The $3 \times 3$ skew-symmetric Frenet–Serret coefficient matrix
$\begin{pmatrix} 0 & \kappa & 0 \\ -\kappa & 0 & \tau \\ 0 & -\tau & 0 \end{pmatrix}$. -/
def frenetMatrix3 (κ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, κ, 0; -κ, 0, τ; 0, -τ, 0]

/-- Definitional unfolding of `InnerProductGeometry.frenetMatrix3`. -/
lemma frenetMatrix3_def (κ τ : ℝ) :
    frenetMatrix3 κ τ = !![0, κ, 0; -κ, 0, τ; 0, -τ, 0] := by
  rfl

/-- $(0, 0)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_zero_zero (κ τ : ℝ) : frenetMatrix3 κ τ 0 0 = 0 := by
  rfl

/-- $(0, 1)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_zero_one (κ τ : ℝ) : frenetMatrix3 κ τ 0 1 = κ := by
  rfl

/-- $(0, 2)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_zero_two (κ τ : ℝ) : frenetMatrix3 κ τ 0 2 = 0 := by
  rfl

/-- $(1, 0)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_one_zero (κ τ : ℝ) : frenetMatrix3 κ τ 1 0 = -κ := by
  rfl

/-- $(1, 1)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_one_one (κ τ : ℝ) : frenetMatrix3 κ τ 1 1 = 0 := by
  rfl

/-- $(1, 2)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_one_two (κ τ : ℝ) : frenetMatrix3 κ τ 1 2 = τ := by
  rfl

/-- $(2, 0)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_two_zero (κ τ : ℝ) : frenetMatrix3 κ τ 2 0 = 0 := by
  rfl

/-- $(2, 1)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_two_one (κ τ : ℝ) : frenetMatrix3 κ τ 2 1 = -τ := by
  rfl

/-- $(2, 2)$ entry of `InnerProductGeometry.frenetMatrix3`. -/
@[simp, grind =]
lemma frenetMatrix3_apply_two_two (κ τ : ℝ) : frenetMatrix3 κ τ 2 2 = 0 := by
  rfl

/-- The Frenet–Serret matrix `InnerProductGeometry.frenetMatrix3` is skew-symmetric:
$F(\kappa, \tau)^\top = -F(\kappa, \tau)$. -/
@[simp]
theorem transpose_frenetMatrix3 (κ τ : ℝ) : (frenetMatrix3 κ τ)ᵀ = -frenetMatrix3 κ τ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Row-$0$ linear combination of `InnerProductGeometry.frenetMatrix3` acting on a triple
$(t, n, b)$ in a real vector space: $\sum_j F(\kappa, \tau)_{0 j} e_j = \kappa n$. -/
theorem frenetMatrix3_action_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (κ τ : ℝ) (t n b : V) :
    ∑ j : Fin 3, frenetMatrix3 κ τ 0 j • ![t, n, b] j = κ • n := by
  simp [Fin.sum_univ_three]

/-- Row-$1$ linear combination of `InnerProductGeometry.frenetMatrix3` acting on a triple
$(t, n, b)$ in a real vector space: $\sum_j F(\kappa, \tau)_{1 j} e_j = -\kappa t + \tau b$. -/
theorem frenetMatrix3_action_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (κ τ : ℝ) (t n b : V) :
    ∑ j : Fin 3, frenetMatrix3 κ τ 1 j • ![t, n, b] j = (-κ) • t + τ • b := by
  simp [Fin.sum_univ_three]

/-- Row-$2$ linear combination of `InnerProductGeometry.frenetMatrix3` acting on a triple
$(t, n, b)$ in a real vector space: $\sum_j F(\kappa, \tau)_{2 j} e_j = -\tau n$. -/
theorem frenetMatrix3_action_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (κ τ : ℝ) (t n b : V) :
    ∑ j : Fin 3, frenetMatrix3 κ τ 2 j • ![t, n, b] j = (-τ) • n := by
  simp [Fin.sum_univ_three]

section SpaceCurveMatrixAndJet

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Matrix form of the arbitrary-speed Frenet–Serret equations**: for a $C^3$ space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ at a point $t$ with $\gamma'(t) \neq 0$ and
$(\gamma''(t))^\perp \neq 0$, the derivatives of $(T_\gamma, N_\gamma, B_\gamma)$ are given by the
action of the skew-symmetric matrix `InnerProductGeometry.frenetMatrix3` with parameters
$\|\gamma'(t)\| \kappa_\gamma(t)$ and $\|\gamma'(t)\| \tau_\gamma(t)$. -/
theorem frenet_serret_matrix_form {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0)
    (i : Fin 3) :
    ![deriv (curveTangent γ) t, deriv (principalNormal γ) t, deriv (curveBinormal γ) t] i =
      ∑ j : Fin 3,
        frenetMatrix3 (‖deriv γ t‖ * frenetCurvature γ t) (‖deriv γ t‖ * frenetTorsion γ t) i j •
          ![curveTangent γ t, principalNormal γ t, curveBinormal γ t] j := by
  rcases frenet_serret_equations hγ hreg hacc with ⟨hT, hN, hB⟩
  fin_cases i
  · simpa [frenetMatrix3_action_zero] using hT
  · simpa [frenetMatrix3_action_one, neg_smul] using hN
  · simpa [frenetMatrix3_action_two, neg_smul] using hB

namespace IsRightHandedFrame3

/-- **Abstract third Frenet–Serret derivation**: if a vector $b'$ is orthogonal to $t$ and $b$ in a
right-handed frame $(t, n, b)$ and $\tau = -\langle b', n \rangle$, then $b' = -\tau n$. -/
theorem db_eq_neg_tau_smul_n {t n b db : ℝ³} {τ : ℝ}
    (hf : IsRightHandedFrame3 t n b) (hdbt : ⟪db, t⟫ = 0) (hdbb : ⟪db, b⟫ = 0)
    (hτ : τ = -⟪db, n⟫) :
    db = (-τ) • n := by
  have hexp := hf.eq_inner_smul_add db
  rw [real_inner_comm db t, hdbt, zero_smul, zero_add, real_inner_comm db b, hdbb, zero_smul,
    add_zero, real_inner_comm db n] at hexp
  have hneg : ⟪db, n⟫ = -τ := by linarith
  rw [hneg] at hexp
  exact hexp

/-- **Abstract second Frenet–Serret derivation**: in a right-handed frame $(t, n, b)$, if
$t' = \kappa n$, $b' = -\tau n$, and $n' = b' \times t + b \times t'$, then
$n' = -\kappa t + \tau b$. -/
theorem dn_eq_neg_kappa_smul_t_add_tau_smul_b {t n b dt dn db : ℝ³} {κ τ : ℝ}
    (hf : IsRightHandedFrame3 t n b)
    (hdt : dt = κ • n) (hdb : db = (-τ) • n) (hdn : dn = cross3 db t + cross3 b dt) :
    dn = (-κ) • t + τ • b := by
  rw [hdn, hdb, hdt, cross3_smul_left, cross3_smul_right, hf.cross3_n_t, hf.cross3_b_n,
    smul_neg, neg_smul, neg_neg, smul_neg, ← neg_smul, add_comm]

/-- In a right-handed frame $(t, n, b)$, the normal derivative $-\kappa t + \tau b$ reduces to
$-\kappa t$ if and only if $\tau = 0$. -/
theorem dn_eq_neg_kappa_smul_t_iff_tau_eq_zero {t n b : ℝ³}
    (hf : IsRightHandedFrame3 t n b) (κ τ : ℝ) :
    (-κ) • t + τ • b = (-κ) • t ↔ τ = 0 := by
  have hb0 : b ≠ 0 := by
    intro hb
    have h1 := hf.norm_b
    rw [hb, norm_zero] at h1
    norm_num at h1
  constructor
  · intro h
    have hτb : τ • b = 0 := by
      have := congrArg (fun x ↦ x - (-κ) • t) h
      simpa using this
    exact (smul_eq_zero.mp hτb).resolve_right hb0
  · intro hτ
    rw [hτ, zero_smul, add_zero]

/-- Cross product of the first two $3$-jet vectors $u_1 = v t$ and $u_2 = a t + v^2 \kappa n$ in a
right-handed frame $(t, n, b)$: $u_1 \times u_2 = v^3 \kappa b$. -/
theorem cross3_jet1_jet2 {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) (v a κ : ℝ) :
    cross3 (v • t) (a • t + (v ^ 2 * κ) • n) = (v ^ 3 * κ) • b := by
  rw [cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
    zero_add, cross3_smul_left, cross3_smul_right, hf.cross3_t_n, smul_smul]
  congr 1
  ring

/-- Squared norm of the cross product $u_1 \times u_2$ for $u_1 = v t$ and
$u_2 = a t + v^2 \kappa n$ in a right-handed frame $(t, n, b)$:
$\|u_1 \times u_2\|^2 = v^6 \kappa^2$. -/
theorem norm_cross3_jet1_jet2_sq {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) (v a κ : ℝ) :
    ‖cross3 (v • t) (a • t + (v ^ 2 * κ) • n)‖ ^ 2 = v ^ 6 * κ ^ 2 := by
  rw [hf.cross3_jet1_jet2, norm_smul, hf.norm_b, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Scalar triple product $[u_1, u_2, u_3]$ for $3$-jet vectors $u_1 = v t$,
$u_2 = a t + v^2 \kappa n$, and $u_3 = c_t t + c_n n + v^3 \kappa \tau b$ in a right-handed frame
$(t, n, b)$: $[u_1, u_2, u_3] = v^6 \kappa^2 \tau$. -/
theorem tripleProduct3_jet1_jet2_jet3 {t n b : ℝ³}
    (hf : IsRightHandedFrame3 t n b) (v a κ τ c_t c_n : ℝ) :
    tripleProduct3 (v • t) (a • t + (v ^ 2 * κ) • n)
      (c_t • t + c_n • n + (v ^ 3 * κ * τ) • b) = v ^ 6 * κ ^ 2 * τ := by
  rw [tripleProduct3_eq_inner_cross3_left, hf.cross3_jet1_jet2, real_inner_smul_left,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
  ring

/-- **Algebraic $3$-jet torsion quotient identity**: in a right-handed frame $(t, n, b)$, for
nonzero speed $v \neq 0$ and curvature $\kappa \neq 0$, the torsion $\tau$ is recovered from the
$3$-jet $(u_1, u_2, u_3) = (v t,\; a t + v^2 \kappa n,\; c_t t + c_n n + v^3 \kappa \tau b)$ by
$[u_1, u_2, u_3] / \|u_1 \times u_2\|^2 = \tau$. -/
theorem torsion_eq_tripleProduct3_div_norm_cross3_sq {t n b : ℝ³}
    (hf : IsRightHandedFrame3 t n b) {v κ : ℝ} (hv : v ≠ 0) (hκ : κ ≠ 0)
    (a τ c_t c_n : ℝ) :
    tripleProduct3 (v • t) (a • t + (v ^ 2 * κ) • n)
        (c_t • t + c_n • n + (v ^ 3 * κ * τ) • b) /
      ‖cross3 (v • t) (a • t + (v ^ 2 * κ) • n)‖ ^ 2 = τ := by
  rw [hf.tripleProduct3_jet1_jet2_jet3, hf.norm_cross3_jet1_jet2_sq]
  have hden : v ^ 6 * κ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 6 hv) (pow_ne_zero 2 hκ)
  exact mul_div_cancel_left₀ τ hden

end IsRightHandedFrame3

end SpaceCurveMatrixAndJet

end FrenetMatrixAndJetAlgebra

end InnerProductGeometry
