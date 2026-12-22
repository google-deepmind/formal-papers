module

public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Planar Euclidean Primitives and Dispersing Billiard Collision Differential

This module develops explicit two-dimensional Euclidean inner-product, norm, and determinant
primitives on `ℝ × ℝ` bridged to `EuclideanSpace ℝ (Fin 2)` and `WithLp 2 (ℝ × ℝ)`, together with
the explicit $2 \times 2$ dispersing billiard collision differential matrices, linear maps,
time-reversal inverse formulas, determinant identities, and linear equivalence, following
Bunimovich–Sinai–Chernov, Chernov, and Chernov–Markarian:

- **Planar Euclidean $L^2$ primitives and canonical bridges
**: `Dynamics.planarDot`,
  `Dynamics.planarNormSq`, `Dynamics.planarNorm`, `Dynamics.planarDet`, and
  `Dynamics.planarEuclideanEquiv`, together with inner-product and norm bridges to
  `EuclideanSpace ℝ (Fin 2)` and `WithLp 2 (ℝ × ℝ)`, positivity and homogeneity lemmas
  (`Dynamics.planarNormSq_nonneg`, `Dynamics.planarNormSq_eq_zero_iff`,
  `Dynamics.planarNorm_nonneg`, `Dynamics.planarNorm_pos_iff`,
  `Dynamics.planarNorm_pos_of_ne_zero`, `Dynamics.sq_planarNorm`, `Dynamics.planarNorm_neg_smul`),
  and Lagrange's identity `Dynamics.planarDot_sq_add_planarDet_sq`.
- **Dispersing billiard differential matrices and linear maps
**:
  `Dynamics.billiardDiffMatrix`,
  `Dynamics.billiardDiffSignedMatrix`, `Dynamics.billiardDiffInvMatrix`, `Dynamics.billiardDiffMap`,
  `Dynamics.billiardDiffLinearMap`, `Dynamics.billiardDiffSignedMap`,
  `Dynamics.billiardDiffWeightedMap`, and `Dynamics.billiardDiffInvMap`, sign and time-reversal
  symmetries (`Dynamics.billiardDiffSignedMatrix_eq_neg`, `Dynamics.billiardDiffSignedMap_eq_neg`,
  `Dynamics.billiardDiffInvMap_eq_billiardDiffMap_swap`), and `Matrix.mulVec` coordinate bridges
  (`Dynamics.mulVec_billiardDiffMatrix`, `Dynamics.billiardDiffMap_eq_mulVec`,
  `Dynamics.mulVec_billiardDiffSignedMatrix`, `Dynamics.mulVec_billiardDiffInvMatrix`,
  `Dynamics.billiardDiffInvMap_eq_mulVec`).
- **Determinant and inversion identities**: exact Jacobian
  formulas `Dynamics.det_billiardDiffMatrix`, `Dynamics.det_billiardDiffSignedMatrix`, and
  `Dynamics.det_billiardDiffInvMatrix`, two-sided matrix and map inversion identities
  (`Dynamics.billiardDiffMatrix_mul_inv`, `Dynamics.billiardDiffInvMatrix_mul`,
  `Dynamics.billiardDiffInvMap_billiardDiffMap`, `Dynamics.billiardDiffMap_billiardDiffInvMap`), and
  the bundled linear equivalence `Dynamics.billiardDiffLinearEquiv`.

## Main declarations

- `Dynamics.planarDot`, `Dynamics.planarNormSq`, `Dynamics.planarNorm`, `Dynamics.planarDet`,
  `Dynamics.planarEuclideanEquiv`: explicit planar dot product, squared $L^2$ norm, $L^2$ norm,
  $2 \times 2$ determinant, and linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`.
- `Dynamics.inner_planarEuclideanEquiv`, `Dynamics.norm_planarEuclideanEquiv`,
  `Dynamics.planarDot_eq_inner_planarEuclideanEquiv`,
  `Dynamics.planarNorm_eq_norm_planarEuclideanEquiv`,
  `Dynamics.planarNormSq_eq_norm_sq_planarEuclideanEquiv`, `Dynamics.planarDot_eq_inner_withLp`,
  `Dynamics.planarNorm_eq_norm_withLp`, `Dynamics.planarNormSq_eq_norm_sq_withLp`,
  `Dynamics.planarDot_sq_add_planarDet_sq`: Euclidean $L^2$ bridges and Lagrange's identity.
- `Dynamics.billiardDiffMatrix`, `Dynamics.billiardDiffSignedMatrix`,
  `Dynamics.billiardDiffInvMatrix`, `Dynamics.billiardDiffMap`, `Dynamics.billiardDiffLinearMap`,
  `Dynamics.billiardDiffSignedMap`, `Dynamics.billiardDiffWeightedMap`,
  `Dynamics.billiardDiffInvMap`, `Dynamics.billiardDiffLinearEquiv`: dispersing billiard collision
  differential matrices, linear maps, cosine-weighted map, inverse map, and linear equivalence.
- `Dynamics.det_billiardDiffMatrix`, `Dynamics.det_billiardDiffSignedMatrix`,
  `Dynamics.det_billiardDiffInvMatrix`, `Dynamics.billiardDiffMatrix_mul_inv`,
  `Dynamics.billiardDiffInvMatrix_mul`, `Dynamics.billiardDiffInvMap_billiardDiffMap`,
  `Dynamics.billiardDiffMap_billiardDiffInvMap`: determinant identities $\det(\mathrm{d}F) = c / c'$
  and explicit matrix and map inversion.

## References

* David Blessing, J. D. Mireles James, *Weighted Birkhoff Averages and the Parameterization
  Method*, arXiv:2306.16597 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Planar Euclidean $L^2$ primitives and canonical bridges -/

section PlanarEuclideanPrimitives

/-- Standard Euclidean dot product $\langle u, v \rangle = u_1 v_1 + u_2 v_2$ on $\mathbb{R}^2$. -/
def planarDot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Coordinate formula for `Dynamics.planarDot`. -/
@[simp, grind =]
lemma planarDot_apply (u v : ℝ × ℝ) : planarDot u v = u.1 * v.1 + u.2 * v.2 := rfl

/-- Left zero evaluation of `Dynamics.planarDot`. -/
lemma planarDot_zero_left (v : ℝ × ℝ) : planarDot 0 v = 0 := by simp

/-- Right zero evaluation of `Dynamics.planarDot`. -/
lemma planarDot_zero_right (u : ℝ × ℝ) : planarDot u 0 = 0 := by simp

/-- Symmetry of `Dynamics.planarDot`. -/
lemma planarDot_comm (u v : ℝ × ℝ) : planarDot u v = planarDot v u := by
  simp only [planarDot_apply]; ring

/-- Standard Euclidean squared norm $\|u\|^2 = u_1^2 + u_2^2$ on $\mathbb{R}^2$. -/
def planarNormSq (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- Coordinate formula for `Dynamics.planarNormSq`. -/
@[simp, grind =]
lemma planarNormSq_apply (u : ℝ × ℝ) : planarNormSq u = u.1 ^ 2 + u.2 ^ 2 := rfl

/-- Evaluation of `Dynamics.planarNormSq` at $0$. -/
lemma planarNormSq_zero : planarNormSq 0 = 0 := by simp

/-- Even symmetry of `Dynamics.planarNormSq` under negation. -/
lemma planarNormSq_neg (u : ℝ × ℝ) : planarNormSq (-u) = planarNormSq u := by simp

/-- The self dot product `Dynamics.planarDot u u` equals `Dynamics.planarNormSq u`. -/
lemma planarDot_self (u : ℝ × ℝ) : planarDot u u = planarNormSq u := by simp [sq]

/-- Standard Euclidean norm $\|u\|_2 = \sqrt{u_1^2 + u_2^2}$ on $\mathbb{R}^2$. -/
noncomputable def planarNorm (u : ℝ × ℝ) : ℝ :=
  Real.sqrt (u.1 ^ 2 + u.2 ^ 2)

/-- Coordinate formula for `Dynamics.planarNorm`. -/
@[simp, grind =]
lemma planarNorm_apply (u : ℝ × ℝ) : planarNorm u = Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := rfl

/-- Evaluation of `Dynamics.planarNorm` at $0$. -/
lemma planarNorm_zero : planarNorm 0 = 0 := by simp

/-- Even symmetry of `Dynamics.planarNorm` under negation. -/
lemma planarNorm_neg (u : ℝ × ℝ) : planarNorm (-u) = planarNorm u := by simp

/-- Standard $2 \times 2$ determinant $\det_2(u, v) = u_1 v_2 - u_2 v_1$ on $\mathbb{R}^2$. -/
def planarDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Coordinate formula for `Dynamics.planarDet`. -/
@[simp, grind =]
lemma planarDet_apply (u v : ℝ × ℝ) : planarDet u v = u.1 * v.2 - u.2 * v.1 := rfl

/-- Alternating self-annihilation of `Dynamics.planarDet`. -/
lemma planarDet_self (u : ℝ × ℝ) : planarDet u u = 0 := by
  simp only [planarDet_apply]; ring

/-- Left zero evaluation of `Dynamics.planarDet`. -/
lemma planarDet_zero_left (v : ℝ × ℝ) : planarDet 0 v = 0 := by simp

/-- Right zero evaluation of `Dynamics.planarDet`. -/
lemma planarDet_zero_right (u : ℝ × ℝ) : planarDet u 0 = 0 := by simp

/-- Antisymmetry of `Dynamics.planarDet`. -/
lemma planarDet_swap (u v : ℝ × ℝ) : planarDet u v = -planarDet v u := by
  simp only [planarDet_apply]; ring

/-- Canonical $\mathbb{R}$-linear equivalence $(x, y) \mapsto [x, y]_2$ between
$\mathbb{R} \times \mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarEuclideanEquiv : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := !₂[u.1, u.2]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp
  invFun x := (x 0, x 1)
  left_inv u := by ext <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- Definitional formula for `Dynamics.planarEuclideanEquiv`. -/
lemma planarEuclideanEquiv_apply (u : ℝ × ℝ) : planarEuclideanEquiv u = !₂[u.1, u.2] := rfl

/-- First coordinate evaluation of `Dynamics.planarEuclideanEquiv`. -/
@[simp, grind =]
lemma planarEuclideanEquiv_apply_zero (u : ℝ × ℝ) : planarEuclideanEquiv u 0 = u.1 := rfl

/-- Second coordinate evaluation of `Dynamics.planarEuclideanEquiv`. -/
@[simp, grind =]
lemma planarEuclideanEquiv_apply_one (u : ℝ × ℝ) : planarEuclideanEquiv u 1 = u.2 := rfl

/-- Inverse evaluation formula for `Dynamics.planarEuclideanEquiv`. -/
@[simp, grind =]
lemma planarEuclideanEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarEuclideanEquiv.symm x = (x 0, x 1) := rfl

/-- Real inner product of `Dynamics.planarEuclideanEquiv` images in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
lemma inner_planarEuclideanEquiv (u v : ℝ × ℝ) :
    inner ℝ (planarEuclideanEquiv u) (planarEuclideanEquiv v) = u.1 * v.1 + u.2 * v.2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Euclidean $L^2$ norm of `Dynamics.planarEuclideanEquiv` in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
lemma norm_planarEuclideanEquiv (u : ℝ × ℝ) :
    ‖planarEuclideanEquiv u‖ = Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- Bridge equating `Dynamics.planarDot` with the inner product on `EuclideanSpace ℝ (Fin 2)`. -/
lemma planarDot_eq_inner_planarEuclideanEquiv (u v : ℝ × ℝ) :
    planarDot u v = inner ℝ (planarEuclideanEquiv u) (planarEuclideanEquiv v) := by
  simp

/-- Bridge equating `Dynamics.planarNorm` with the $L^2$ norm on `EuclideanSpace ℝ (Fin 2)`. -/
lemma planarNorm_eq_norm_planarEuclideanEquiv (u : ℝ × ℝ) :
    planarNorm u = ‖planarEuclideanEquiv u‖ := by
  simp

/-- Bridge equating `Dynamics.planarNormSq` with the squared $L^2$ norm on
`EuclideanSpace ℝ (Fin 2)`. -/
lemma planarNormSq_eq_norm_sq_planarEuclideanEquiv (u : ℝ × ℝ) :
    planarNormSq u = ‖planarEuclideanEquiv u‖ ^ 2 := by
  rw [norm_planarEuclideanEquiv, Real.sq_sqrt (by positivity), planarNormSq_apply]

/-- Bridge equating `Dynamics.planarDot` with the $L^2$ inner product on `WithLp 2 (ℝ × ℝ)` via
`WithLp.equiv`. -/
lemma planarDot_eq_inner_withLp (u v : ℝ × ℝ) :
    planarDot u v =
      inner ℝ ((WithLp.equiv 2 (ℝ × ℝ)).symm u) ((WithLp.equiv 2 (ℝ × ℝ)).symm v) := by
  simp [mul_comm]

/-- Bridge equating `Dynamics.planarNorm` with the $L^2$ norm on `WithLp 2 (ℝ × ℝ)` via
`WithLp.equiv`. -/
lemma planarNorm_eq_norm_withLp (u : ℝ × ℝ) :
    planarNorm u = ‖(WithLp.equiv 2 (ℝ × ℝ)).symm u‖ := by
  rw [WithLp.equiv_symm_apply, WithLp.prod_norm_eq_of_L2]
  simp

/-- Bridge equating `Dynamics.planarNormSq` with the squared $L^2$ norm on `WithLp 2 (ℝ × ℝ)` via
`WithLp.equiv`. -/
lemma planarNormSq_eq_norm_sq_withLp (u : ℝ × ℝ) :
    planarNormSq u = ‖(WithLp.equiv 2 (ℝ × ℝ)).symm u‖ ^ 2 := by
  rw [WithLp.equiv_symm_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- The squared Euclidean norm `Dynamics.planarNormSq` is nonnegative for every
$u \in \mathbb{R}^2$. -/
lemma planarNormSq_nonneg (u : ℝ × ℝ) : 0 ≤ planarNormSq u :=
  add_nonneg (sq_nonneg u.1) (sq_nonneg u.2)

/-- The squared Euclidean norm `Dynamics.planarNormSq` vanishes if and only if $u = 0$. -/
lemma planarNormSq_eq_zero_iff {u : ℝ × ℝ} : planarNormSq u = 0 ↔ u = 0 := by
  rw [planarNormSq_apply, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, Prod.ext_iff]
  rfl

/-- The Euclidean norm `Dynamics.planarNorm` is nonnegative for every $u \in \mathbb{R}^2$. -/
lemma planarNorm_nonneg (u : ℝ × ℝ) : 0 ≤ planarNorm u :=
  Real.sqrt_nonneg _

/-- The Euclidean norm `Dynamics.planarNorm` vanishes if and only if $u = 0$. -/
lemma planarNorm_eq_zero_iff {u : ℝ × ℝ} : planarNorm u = 0 ↔ u = 0 := by
  rw [planarNorm_apply, ← planarNormSq_apply, Real.sqrt_eq_zero (planarNormSq_nonneg u),
    planarNormSq_eq_zero_iff]

/-- The Euclidean norm `Dynamics.planarNorm` is strictly positive if and only if $u \ne 0$. -/
lemma planarNorm_pos_iff {u : ℝ × ℝ} : 0 < planarNorm u ↔ u ≠ 0 := by
  rw [planarNorm_apply, ← planarNormSq_apply, Real.sqrt_pos, lt_iff_le_and_ne,
    and_iff_right (planarNormSq_nonneg u), ne_comm, Ne, planarNormSq_eq_zero_iff]

/-- The Euclidean norm `Dynamics.planarNorm` is strictly positive for every nonzero
$u \in \mathbb{R}^2$. -/
lemma planarNorm_pos_of_ne_zero {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < planarNorm u :=
  planarNorm_pos_iff.mpr hu

/-- The square of `Dynamics.planarNorm` at $u$ equals $u_1^2 + u_2^2$. -/
lemma sq_planarNorm (u : ℝ × ℝ) : planarNorm u ^ 2 = u.1 ^ 2 + u.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Scalar homogeneity of `Dynamics.planarNorm`: $\|c \cdot v\|_2 = |c| \, \|v\|_2$. -/
lemma planarNorm_smul (c : ℝ) (v : ℝ × ℝ) :
    planarNorm (c • v) = |c| * planarNorm v := by
  have heq : (c • v).1 ^ 2 + (c • v).2 ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by dsimp; ring
  rw [planarNorm_apply, planarNorm_apply, heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- For $c > 0$ and $v \in \mathbb{R}^2$, the Euclidean norm $\|(-c) v\|_2$ equals
$c \|v\|_2$. -/
lemma planarNorm_neg_smul {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ) :
    planarNorm ((-c) • v) = c * planarNorm v := by
  rw [planarNorm_smul, abs_neg, abs_of_pos hc]

/-- Lagrange's identity in $\mathbb{R}^2$:
$\langle u, v \rangle^2 + \det_2(u, v)^2 = \|u\|^2 \|v\|^2$. -/
theorem planarDot_sq_add_planarDet_sq (u v : ℝ × ℝ) :
    planarDot u v ^ 2 + planarDet u v ^ 2 = planarNormSq u * planarNormSq v := by
  simp only [planarDot_apply, planarDet_apply, planarNormSq_apply]
  ring

end PlanarEuclideanPrimitives

/-! ### Dispersing billiard collision differential matrices and linear maps -/

section BilliardDifferential

/-- The unsigned $2 \times 2$ dispersing billiard differential matrix for free-flight time $\tau$,
curvatures $\kappa, \kappa'$, and cosines $c = \cos\varphi$, $c' = \cos\varphi'$:
$\frac{1}{c'} \begin{pmatrix} \tau \kappa + c & \tau \\
\tau \kappa \kappa' + \kappa c' + \kappa' c & \tau \kappa' + c' \end{pmatrix}.$ -/
noncomputable def billiardDiffMatrix (τ κ κ' c c' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => (τ * κ + c) / c'
    | 0, 1 => τ / c'
    | 1, 0 => (τ * κ * κ' + κ * c' + κ' * c) / c'
    | 1, 1 => (τ * κ' + c') / c'

/-- Definitional matrix formula for `Dynamics.billiardDiffMatrix`. -/
lemma billiardDiffMatrix_def (τ κ κ' c c' : ℝ) :
    billiardDiffMatrix τ κ κ' c c' =
      Matrix.of fun
        | 0, 0 => (τ * κ + c) / c'
        | 0, 1 => τ / c'
        | 1, 0 => (τ * κ * κ' + κ * c' + κ' * c) / c'
        | 1, 1 => (τ * κ' + c') / c' := rfl

/-- The $(0, 0)$ entry of `Dynamics.billiardDiffMatrix`. -/
@[simp, grind =]
lemma billiardDiffMatrix_zero_zero (τ κ κ' c c' : ℝ) :
    billiardDiffMatrix τ κ κ' c c' 0 0 = (τ * κ + c) / c' := rfl

/-- The $(0, 1)$ entry of `Dynamics.billiardDiffMatrix`. -/
@[simp, grind =]
lemma billiardDiffMatrix_zero_one (τ κ κ' c c' : ℝ) :
    billiardDiffMatrix τ κ κ' c c' 0 1 = τ / c' := rfl

/-- The $(1, 0)$ entry of `Dynamics.billiardDiffMatrix`. -/
@[simp, grind =]
lemma billiardDiffMatrix_one_zero (τ κ κ' c c' : ℝ) :
    billiardDiffMatrix τ κ κ' c c' 1 0 = (τ * κ * κ' + κ * c' + κ' * c) / c' := rfl

/-- The $(1, 1)$ entry of `Dynamics.billiardDiffMatrix`. -/
@[simp, grind =]
lemma billiardDiffMatrix_one_one (τ κ κ' c c' : ℝ) :
    billiardDiffMatrix τ κ κ' c c' 1 1 = (τ * κ' + c') / c' := rfl

/-- The signed reflection $2 \times 2$ dispersing billiard differential matrix
$-D(\tau, \kappa, \kappa', c, c')$. -/
noncomputable def billiardDiffSignedMatrix (τ κ κ' c c' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => -((τ * κ + c) / c')
    | 0, 1 => -(τ / c')
    | 1, 0 => -((τ * κ * κ' + κ * c' + κ' * c) / c')
    | 1, 1 => -((τ * κ' + c') / c')

/-- Definitional matrix formula for `Dynamics.billiardDiffSignedMatrix`. -/
lemma billiardDiffSignedMatrix_def (τ κ κ' c c' : ℝ) :
    billiardDiffSignedMatrix τ κ κ' c c' =
      Matrix.of fun
        | 0, 0 => -((τ * κ + c) / c')
        | 0, 1 => -(τ / c')
        | 1, 0 => -((τ * κ * κ' + κ * c' + κ' * c) / c')
        | 1, 1 => -((τ * κ' + c') / c') := rfl

/-- The $(0, 0)$ entry of `Dynamics.billiardDiffSignedMatrix`. -/
@[simp, grind =]
lemma billiardDiffSignedMatrix_zero_zero (τ κ κ' c c' : ℝ) :
    billiardDiffSignedMatrix τ κ κ' c c' 0 0 = -((τ * κ + c) / c') := rfl

/-- The $(0, 1)$ entry of `Dynamics.billiardDiffSignedMatrix`. -/
@[simp, grind =]
lemma billiardDiffSignedMatrix_zero_one (τ κ κ' c c' : ℝ) :
    billiardDiffSignedMatrix τ κ κ' c c' 0 1 = -(τ / c') := rfl

/-- The $(1, 0)$ entry of `Dynamics.billiardDiffSignedMatrix`. -/
@[simp, grind =]
lemma billiardDiffSignedMatrix_one_zero (τ κ κ' c c' : ℝ) :
    billiardDiffSignedMatrix τ κ κ' c c' 1 0 = -((τ * κ * κ' + κ * c' + κ' * c) / c') := rfl

/-- The $(1, 1)$ entry of `Dynamics.billiardDiffSignedMatrix`. -/
@[simp, grind =]
lemma billiardDiffSignedMatrix_one_one (τ κ κ' c c' : ℝ) :
    billiardDiffSignedMatrix τ κ κ' c c' 1 1 = -((τ * κ' + c') / c') := rfl

/-- The signed billiard differential matrix is the negation of `Dynamics.billiardDiffMatrix`. -/
theorem billiardDiffSignedMatrix_eq_neg (τ κ κ' c c' : ℝ) :
    billiardDiffSignedMatrix τ κ κ' c c' = -billiardDiffMatrix τ κ κ' c c' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The explicit inverse $2 \times 2$ dispersing billiard differential matrix:
$\frac{1}{c} \begin{pmatrix} \tau \kappa' + c' & -\tau \\
-(\tau \kappa \kappa' + \kappa c' + \kappa' c) & \tau \kappa + c \end{pmatrix}.$ -/
noncomputable def billiardDiffInvMatrix (τ κ κ' c c' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => (τ * κ' + c') / c
    | 0, 1 => -(τ / c)
    | 1, 0 => -(τ * κ * κ' + κ * c' + κ' * c) / c
    | 1, 1 => (τ * κ + c) / c

/-- Definitional matrix formula for `Dynamics.billiardDiffInvMatrix`. -/
lemma billiardDiffInvMatrix_def (τ κ κ' c c' : ℝ) :
    billiardDiffInvMatrix τ κ κ' c c' =
      Matrix.of fun
        | 0, 0 => (τ * κ' + c') / c
        | 0, 1 => -(τ / c)
        | 1, 0 => -(τ * κ * κ' + κ * c' + κ' * c) / c
        | 1, 1 => (τ * κ + c) / c := rfl

/-- The $(0, 0)$ entry of `Dynamics.billiardDiffInvMatrix`. -/
@[simp, grind =]
lemma billiardDiffInvMatrix_zero_zero (τ κ κ' c c' : ℝ) :
    billiardDiffInvMatrix τ κ κ' c c' 0 0 = (τ * κ' + c') / c := rfl

/-- The $(0, 1)$ entry of `Dynamics.billiardDiffInvMatrix`. -/
@[simp, grind =]
lemma billiardDiffInvMatrix_zero_one (τ κ κ' c c' : ℝ) :
    billiardDiffInvMatrix τ κ κ' c c' 0 1 = -(τ / c) := rfl

/-- The $(1, 0)$ entry of `Dynamics.billiardDiffInvMatrix`. -/
@[simp, grind =]
lemma billiardDiffInvMatrix_one_zero (τ κ κ' c c' : ℝ) :
    billiardDiffInvMatrix τ κ κ' c c' 1 0 = -(τ * κ * κ' + κ * c' + κ' * c) / c := rfl

/-- The $(1, 1)$ entry of `Dynamics.billiardDiffInvMatrix`. -/
@[simp, grind =]
lemma billiardDiffInvMatrix_one_one (τ κ κ' c c' : ℝ) :
    billiardDiffInvMatrix τ κ κ' c c' 1 1 = (τ * κ + c) / c := rfl

/-- The unsigned dispersing billiard differential map on $\mathbb{R} \times \mathbb{R}$ mapping
$(\delta r, \delta\varphi) \mapsto (\delta r', \delta\varphi')$. -/
noncomputable def billiardDiffMap (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (((τ * κ + c) * v.1 + τ * v.2) / c',
    ((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c')

/-- Definitional formula for `Dynamics.billiardDiffMap`. -/
lemma billiardDiffMap_def (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    billiardDiffMap τ κ κ' c c' v =
      (((τ * κ + c) * v.1 + τ * v.2) / c',
        ((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c') := rfl

/-- First coordinate of `Dynamics.billiardDiffMap`. -/
@[simp, grind =]
lemma billiardDiffMap_fst (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    (billiardDiffMap τ κ κ' c c' v).1 = ((τ * κ + c) * v.1 + τ * v.2) / c' := rfl

/-- Second coordinate of `Dynamics.billiardDiffMap`. -/
@[simp, grind =]
lemma billiardDiffMap_snd (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    (billiardDiffMap τ κ κ' c c' v).2 =
      ((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c' := rfl

/-- Evaluation of `Dynamics.billiardDiffMap` at $0$. -/
@[simp, grind =]
lemma billiardDiffMap_zero (τ κ κ' c c' : ℝ) : billiardDiffMap τ κ κ' c c' 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.billiardDiffMap`. -/
lemma billiardDiffMap_add (τ κ κ' c c' : ℝ) (u v : ℝ × ℝ) :
    billiardDiffMap τ κ κ' c c' (u + v) =
      billiardDiffMap τ κ κ' c c' u + billiardDiffMap τ κ κ' c c' v := by
  ext <;> simp <;> ring

/-- Scalar homogeneity of `Dynamics.billiardDiffMap`. -/
lemma billiardDiffMap_smul (τ κ κ' c c' a : ℝ) (v : ℝ × ℝ) :
    billiardDiffMap τ κ κ' c c' (a • v) = a • billiardDiffMap τ κ κ' c c' v := by
  ext <;> simp <;> ring

/-- Negation equivariance of `Dynamics.billiardDiffMap`. -/
lemma billiardDiffMap_neg (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    billiardDiffMap τ κ κ' c c' (-v) = -billiardDiffMap τ κ κ' c c' v := by
  ext <;> simp <;> ring

/-- The unsigned dispersing billiard differential map bundled as an $\mathbb{R}$-linear map on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def billiardDiffLinearMap (τ κ κ' c c' : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun := billiardDiffMap τ κ κ' c c'
  map_add' := billiardDiffMap_add τ κ κ' c c'
  map_smul' := billiardDiffMap_smul τ κ κ' c c'

/-- Evaluation of `Dynamics.billiardDiffLinearMap` agrees with `Dynamics.billiardDiffMap`. -/
@[simp, grind =]
lemma billiardDiffLinearMap_apply (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    billiardDiffLinearMap τ κ κ' c c' v = billiardDiffMap τ κ κ' c c' v := rfl

/-- The signed reflection dispersing billiard differential map on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def billiardDiffSignedMap (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-(((τ * κ + c) * v.1 + τ * v.2) / c'),
    -(((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c'))

/-- Definitional formula for `Dynamics.billiardDiffSignedMap`. -/
lemma billiardDiffSignedMap_def (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    billiardDiffSignedMap τ κ κ' c c' v =
      (-(((τ * κ + c) * v.1 + τ * v.2) / c'),
        -(((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c')) := rfl

/-- First coordinate of `Dynamics.billiardDiffSignedMap`. -/
@[simp, grind =]
lemma billiardDiffSignedMap_fst (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    (billiardDiffSignedMap τ κ κ' c c' v).1 = -(((τ * κ + c) * v.1 + τ * v.2) / c') := rfl

/-- Second coordinate of `Dynamics.billiardDiffSignedMap`. -/
@[simp, grind =]
lemma billiardDiffSignedMap_snd (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    (billiardDiffSignedMap τ κ κ' c c' v).2 =
      -(((τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) / c') := rfl

/-- The signed billiard differential map is the negation of `Dynamics.billiardDiffMap`. -/
theorem billiardDiffSignedMap_eq_neg (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    billiardDiffSignedMap τ κ κ' c c' v = -billiardDiffMap τ κ κ' c c' v := by
  ext <;> rfl

/-- Evaluation of `Dynamics.billiardDiffSignedMap` at $0$. -/
@[simp, grind =]
lemma billiardDiffSignedMap_zero (τ κ κ' c c' : ℝ) : billiardDiffSignedMap τ κ κ' c c' 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.billiardDiffSignedMap`. -/
lemma billiardDiffSignedMap_add (τ κ κ' c c' : ℝ) (u v : ℝ × ℝ) :
    billiardDiffSignedMap τ κ κ' c c' (u + v) =
      billiardDiffSignedMap τ κ κ' c c' u + billiardDiffSignedMap τ κ κ' c c' v := by
  ext <;> simp <;> ring

/-- Scalar homogeneity of `Dynamics.billiardDiffSignedMap`. -/
lemma billiardDiffSignedMap_smul (τ κ κ' c c' a : ℝ) (v : ℝ × ℝ) :
    billiardDiffSignedMap τ κ κ' c c' (a • v) = a • billiardDiffSignedMap τ κ κ' c c' v := by
  ext <;> simp <;> ring

/-- The cosine-weighted dispersing billiard differential map on $\mathbb{R} \times \mathbb{R}$
mapping $(\delta r, \delta\varphi) \mapsto (\delta r', c'\,\delta\varphi')$. -/
noncomputable def billiardDiffWeightedMap (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (((τ * κ + c) * v.1 + τ * v.2) / c',
    (τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2)

/-- Definitional formula for `Dynamics.billiardDiffWeightedMap`. -/
lemma billiardDiffWeightedMap_def (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    billiardDiffWeightedMap τ κ κ' c c' v =
      (((τ * κ + c) * v.1 + τ * v.2) / c',
        (τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2) := rfl

/-- First coordinate of `Dynamics.billiardDiffWeightedMap`. -/
@[simp, grind =]
lemma billiardDiffWeightedMap_fst (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    (billiardDiffWeightedMap τ κ κ' c c' v).1 = ((τ * κ + c) * v.1 + τ * v.2) / c' := rfl

/-- Second coordinate of `Dynamics.billiardDiffWeightedMap`. -/
@[simp, grind =]
lemma billiardDiffWeightedMap_snd (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    (billiardDiffWeightedMap τ κ κ' c c' v).2 =
      (τ * κ * κ' + κ * c' + κ' * c) * v.1 + (τ * κ' + c') * v.2 := rfl

/-- Evaluation of `Dynamics.billiardDiffWeightedMap` at $0$. -/
@[simp, grind =]
lemma billiardDiffWeightedMap_zero (τ κ κ' c c' : ℝ) :
    billiardDiffWeightedMap τ κ κ' c c' 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.billiardDiffWeightedMap`. -/
lemma billiardDiffWeightedMap_add (τ κ κ' c c' : ℝ) (u v : ℝ × ℝ) :
    billiardDiffWeightedMap τ κ κ' c c' (u + v) =
      billiardDiffWeightedMap τ κ κ' c c' u + billiardDiffWeightedMap τ κ κ' c c' v := by
  ext <;> simp <;> ring

/-- Scalar homogeneity of `Dynamics.billiardDiffWeightedMap`. -/
lemma billiardDiffWeightedMap_smul (τ κ κ' c c' a : ℝ) (v : ℝ × ℝ) :
    billiardDiffWeightedMap τ κ κ' c c' (a • v) = a • billiardDiffWeightedMap τ κ κ' c c' v := by
  ext <;> simp <;> ring

/-- The explicit inverse dispersing billiard differential map on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def billiardDiffInvMap (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (((τ * κ' + c') * w.1 - τ * w.2) / c,
    (-(τ * κ * κ' + κ * c' + κ' * c) * w.1 + (τ * κ + c) * w.2) / c)

/-- Definitional formula for `Dynamics.billiardDiffInvMap`. -/
lemma billiardDiffInvMap_def (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) :
    billiardDiffInvMap τ κ κ' c c' w =
      (((τ * κ' + c') * w.1 - τ * w.2) / c,
        (-(τ * κ * κ' + κ * c' + κ' * c) * w.1 + (τ * κ + c) * w.2) / c) := rfl

/-- First coordinate of `Dynamics.billiardDiffInvMap`. -/
@[simp, grind =]
lemma billiardDiffInvMap_fst (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) :
    (billiardDiffInvMap τ κ κ' c c' w).1 = ((τ * κ' + c') * w.1 - τ * w.2) / c := rfl

/-- Second coordinate of `Dynamics.billiardDiffInvMap`. -/
@[simp, grind =]
lemma billiardDiffInvMap_snd (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) :
    (billiardDiffInvMap τ κ κ' c c' w).2 =
      (-(τ * κ * κ' + κ * c' + κ' * c) * w.1 + (τ * κ + c) * w.2) / c := rfl

/-- Evaluation of `Dynamics.billiardDiffInvMap` at $0$. -/
@[simp, grind =]
lemma billiardDiffInvMap_zero (τ κ κ' c c' : ℝ) : billiardDiffInvMap τ κ κ' c c' 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.billiardDiffInvMap`. -/
lemma billiardDiffInvMap_add (τ κ κ' c c' : ℝ) (u w : ℝ × ℝ) :
    billiardDiffInvMap τ κ κ' c c' (u + w) =
      billiardDiffInvMap τ κ κ' c c' u + billiardDiffInvMap τ κ κ' c c' w := by
  ext <;> simp <;> ring

/-- Scalar homogeneity of `Dynamics.billiardDiffInvMap`. -/
lemma billiardDiffInvMap_smul (τ κ κ' c c' a : ℝ) (w : ℝ × ℝ) :
    billiardDiffInvMap τ κ κ' c c' (a • w) = a • billiardDiffInvMap τ κ κ' c c' w := by
  ext <;> simp <;> ring

/-- Negation equivariance of `Dynamics.billiardDiffInvMap`. -/
lemma billiardDiffInvMap_neg (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) :
    billiardDiffInvMap τ κ κ' c c' (-w) = -billiardDiffInvMap τ κ κ' c c' w := by
  ext <;> simp <;> ring

/-- Time-reversal symmetry relating `Dynamics.billiardDiffInvMap` to `Dynamics.billiardDiffMap`
with $(\kappa, c)$ and $(\kappa', c')$ interchanged and the angle coordinate negated. -/
theorem billiardDiffInvMap_eq_billiardDiffMap_swap (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) :
    billiardDiffInvMap τ κ κ' c c' w =
      ((billiardDiffMap τ κ' κ c' c (w.1, -w.2)).1,
        -(billiardDiffMap τ κ' κ c' c (w.1, -w.2)).2) := by
  ext <;> simp <;> ring

/-- Matrix-vector action of `Dynamics.billiardDiffMatrix` on $(v_1, v_2)$ equals the coordinates
of `Dynamics.billiardDiffMap`. -/
theorem mulVec_billiardDiffMatrix (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    Matrix.mulVec (billiardDiffMatrix τ κ κ' c c') ![v.1, v.2] =
      ![(billiardDiffMap τ κ κ' c c' v).1, (billiardDiffMap τ κ κ' c c' v).2] := by
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, billiardDiffMatrix_zero_zero, billiardDiffMatrix_zero_one,
      billiardDiffMatrix_one_zero, billiardDiffMatrix_one_one, billiardDiffMap_fst,
      billiardDiffMap_snd] <;>
    ring

/-- Coordinate bridge expressing `Dynamics.billiardDiffMap` via `Matrix.mulVec` of
`Dynamics.billiardDiffMatrix`. -/
theorem billiardDiffMap_eq_mulVec (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    billiardDiffMap τ κ κ' c c' v =
      (Matrix.mulVec (billiardDiffMatrix τ κ κ' c c') ![v.1, v.2] 0,
        Matrix.mulVec (billiardDiffMatrix τ κ κ' c c') ![v.1, v.2] 1) := by
  rw [mulVec_billiardDiffMatrix]
  rfl

/-- Matrix-vector action of `Dynamics.billiardDiffSignedMatrix` on $(v_1, v_2)$ equals the
coordinates of `Dynamics.billiardDiffSignedMap`. -/
theorem mulVec_billiardDiffSignedMatrix (τ κ κ' c c' : ℝ) (v : ℝ × ℝ) :
    Matrix.mulVec (billiardDiffSignedMatrix τ κ κ' c c') ![v.1, v.2] =
      ![(billiardDiffSignedMap τ κ κ' c c' v).1, (billiardDiffSignedMap τ κ κ' c c' v).2] := by
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, billiardDiffSignedMatrix_zero_zero, billiardDiffSignedMatrix_zero_one,
      billiardDiffSignedMatrix_one_zero, billiardDiffSignedMatrix_one_one,
      billiardDiffSignedMap_fst, billiardDiffSignedMap_snd] <;>
    ring

/-- Matrix-vector action of `Dynamics.billiardDiffInvMatrix` on $(w_1, w_2)$ equals the
coordinates of `Dynamics.billiardDiffInvMap`. -/
theorem mulVec_billiardDiffInvMatrix (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) :
    Matrix.mulVec (billiardDiffInvMatrix τ κ κ' c c') ![w.1, w.2] =
      ![(billiardDiffInvMap τ κ κ' c c' w).1, (billiardDiffInvMap τ κ κ' c c' w).2] := by
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, billiardDiffInvMatrix_zero_zero, billiardDiffInvMatrix_zero_one,
      billiardDiffInvMatrix_one_zero, billiardDiffInvMatrix_one_one, billiardDiffInvMap_fst,
      billiardDiffInvMap_snd] <;>
    ring

/-- Coordinate bridge expressing `Dynamics.billiardDiffInvMap` via `Matrix.mulVec` of
`Dynamics.billiardDiffInvMatrix`. -/
theorem billiardDiffInvMap_eq_mulVec (τ κ κ' c c' : ℝ) (w : ℝ × ℝ) :
    billiardDiffInvMap τ κ κ' c c' w =
      (Matrix.mulVec (billiardDiffInvMatrix τ κ κ' c c') ![w.1, w.2] 0,
        Matrix.mulVec (billiardDiffInvMatrix τ κ κ' c c') ![w.1, w.2] 1) := by
  rw [mulVec_billiardDiffInvMatrix]
  rfl

/-- For any collision parameters $\tau, \kappa, \kappa', c, c' \in \mathbb{R}$ with $c' \ne 0$,
the determinant of the dispersing billiard differential matrix `Dynamics.billiardDiffMatrix` equals
$c / c'$. -/
theorem det_billiardDiffMatrix (τ κ κ' c c' : ℝ) (hc' : c' ≠ 0) :
    (billiardDiffMatrix τ κ κ' c c').det = c / c' := by
  rw [Matrix.det_fin_two]
  simp only [billiardDiffMatrix_zero_zero, billiardDiffMatrix_zero_one,
    billiardDiffMatrix_one_zero, billiardDiffMatrix_one_one]
  field_simp [hc']
  ring

/-- For any collision parameters $\tau, \kappa, \kappa', c, c' \in \mathbb{R}$ with $c' \ne 0$,
the determinant of the signed dispersing billiard differential matrix
`Dynamics.billiardDiffSignedMatrix` equals $c / c'$. -/
theorem det_billiardDiffSignedMatrix (τ κ κ' c c' : ℝ) (hc' : c' ≠ 0) :
    (billiardDiffSignedMatrix τ κ κ' c c').det = c / c' := by
  rw [Matrix.det_fin_two]
  simp only [billiardDiffSignedMatrix_zero_zero, billiardDiffSignedMatrix_zero_one,
    billiardDiffSignedMatrix_one_zero, billiardDiffSignedMatrix_one_one]
  field_simp [hc']
  ring

/-- For any collision parameters $\tau, \kappa, \kappa', c, c' \in \mathbb{R}$ with $c \ne 0$,
the determinant of the inverse billiard differential matrix `Dynamics.billiardDiffInvMatrix` equals
$c' / c$. -/
theorem det_billiardDiffInvMatrix (τ κ κ' c c' : ℝ) (hc : c ≠ 0) :
    (billiardDiffInvMatrix τ κ κ' c c').det = c' / c := by
  rw [Matrix.det_fin_two]
  simp only [billiardDiffInvMatrix_zero_zero, billiardDiffInvMatrix_zero_one,
    billiardDiffInvMatrix_one_zero, billiardDiffInvMatrix_one_one]
  field_simp [hc]
  ring

/-- The product of `Dynamics.billiardDiffMatrix` and `Dynamics.billiardDiffInvMatrix` is the
$2 \times 2$ identity matrix whenever $c \ne 0$ and $c' \ne 0$. -/
theorem billiardDiffMatrix_mul_inv (τ κ κ' c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0) :
    billiardDiffMatrix τ κ κ' c c' * billiardDiffInvMatrix τ κ κ' c c' = 1 := by
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_eq, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
      billiardDiffMatrix_zero_zero, billiardDiffMatrix_zero_one, billiardDiffMatrix_one_zero,
      billiardDiffMatrix_one_one, billiardDiffInvMatrix_zero_zero, billiardDiffInvMatrix_zero_one,
      billiardDiffInvMatrix_one_zero, billiardDiffInvMatrix_one_one] <;>
    field_simp [hc, hc'] <;>
    ring

/-- The product of `Dynamics.billiardDiffInvMatrix` and `Dynamics.billiardDiffMatrix` is the
$2 \times 2$ identity matrix whenever $c \ne 0$ and $c' \ne 0$. -/
theorem billiardDiffInvMatrix_mul (τ κ κ' c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0) :
    billiardDiffInvMatrix τ κ κ' c c' * billiardDiffMatrix τ κ κ' c c' = 1 := by
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply_eq, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
      billiardDiffInvMatrix_zero_zero, billiardDiffInvMatrix_zero_one,
      billiardDiffInvMatrix_one_zero, billiardDiffInvMatrix_one_one, billiardDiffMatrix_zero_zero,
      billiardDiffMatrix_zero_one, billiardDiffMatrix_one_zero, billiardDiffMatrix_one_one] <;>
    field_simp [hc, hc'] <;>
    ring

/-- Applying `Dynamics.billiardDiffInvMap` after `Dynamics.billiardDiffMap` recovers the original
tangent vector whenever $c \ne 0$ and $c' \ne 0$. -/
@[simp]
theorem billiardDiffInvMap_billiardDiffMap (τ κ κ' c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (v : ℝ × ℝ) :
    billiardDiffInvMap τ κ κ' c c' (billiardDiffMap τ κ κ' c c' v) = v := by
  ext <;>
    simp only [billiardDiffMap_fst, billiardDiffMap_snd, billiardDiffInvMap_fst,
      billiardDiffInvMap_snd] <;>
    field_simp [hc, hc'] <;>
    ring

/-- Applying `Dynamics.billiardDiffMap` after `Dynamics.billiardDiffInvMap` recovers the original
tangent vector whenever $c \ne 0$ and $c' \ne 0$. -/
@[simp]
theorem billiardDiffMap_billiardDiffInvMap (τ κ κ' c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (w : ℝ × ℝ) :
    billiardDiffMap τ κ κ' c c' (billiardDiffInvMap τ κ κ' c c' w) = w := by
  ext <;>
    simp only [billiardDiffMap_fst, billiardDiffMap_snd, billiardDiffInvMap_fst,
      billiardDiffInvMap_snd] <;>
    field_simp [hc, hc'] <;>
    ring

/-- The dispersing billiard differential map and its explicit inverse bundled as an
$\mathbb{R}$-linear equivalence on $\mathbb{R} \times \mathbb{R}$ when $c \ne 0$ and
$c' \ne 0$. -/
noncomputable def billiardDiffLinearEquiv (τ κ κ' c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toLinearMap := billiardDiffLinearMap τ κ κ' c c'
  invFun := billiardDiffInvMap τ κ κ' c c'
  left_inv := billiardDiffInvMap_billiardDiffMap τ κ κ' c c' hc hc'
  right_inv := billiardDiffMap_billiardDiffInvMap τ κ κ' c c' hc hc'

/-- Forward evaluation of `Dynamics.billiardDiffLinearEquiv` agrees with
`Dynamics.billiardDiffMap`. -/
@[simp, grind =]
lemma billiardDiffLinearEquiv_apply (τ κ κ' c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0) (v : ℝ × ℝ) :
    billiardDiffLinearEquiv τ κ κ' c c' hc hc' v = billiardDiffMap τ κ κ' c c' v := rfl

/-- Inverse evaluation of `Dynamics.billiardDiffLinearEquiv` agrees with
`Dynamics.billiardDiffInvMap`. -/
@[simp, grind =]
lemma billiardDiffLinearEquiv_symm_apply (τ κ κ' c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (w : ℝ × ℝ) :
    (billiardDiffLinearEquiv τ κ κ' c c' hc hc').symm w = billiardDiffInvMap τ κ κ' c c' w := rfl

end BilliardDifferential

end Dynamics
