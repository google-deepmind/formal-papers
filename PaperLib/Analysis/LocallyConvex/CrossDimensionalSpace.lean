module

public import PaperLib.LinearAlgebra.SemiTensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Data.PNat.Basic

/-!
# Cross-Dimensional Euclidean Quotient Space and Semi-Tensor Inner Product

This module formalizes the disjoint union `CrossDimVec` of finite-dimensional real coordinate
spaces $\bigsqcup_{n \ge 1} \mathbb{R}^n$, its semi-tensor vector addition and scalar
multiplication via least-common-multiple Kronecker lifting `Matrix.vecKronecker`, its
dimension-normalized inner product and seminorm, the equivalence relation identifying vectors up to
right Kronecker multiplication by constant-one vectors, the greatest-common-divisor canonical
representative, the quotient real Hilbert space `CrossDimQuotient`, canonical isometric-up-to-scale
embeddings of $\mathbb{R}^n$, and optimal fixed-dimension cross-dimensional projections.

## Main declarations

* `CrossDimensional.CrossDimVec`, `CrossDimensional.crossDimAdd`, `CrossDimensional.crossDimNeg`,
  `CrossDimensional.crossDimSub`, `CrossDimensional.crossDimSmul`: variable-dimension real vectors
  and semi-tensor vector space operations.
* `CrossDimensional.crossDimInner`, `CrossDimensional.crossDimNorm`,
  `CrossDimensional.crossDimDist`: dimension-normalized inner product, seminorm, and
  pseudometric on `CrossDimVec`, including Kronecker-ones invariance, bilinearity,
  Cauchy–Schwarz, and the triangle inequality.
* `CrossDimensional.CrossDimEquiv`, `CrossDimensional.crossDimSetoid`,
  `CrossDimensional.crossDimEquiv_iff_exists_onesCol`,
  `CrossDimensional.crossDimEquiv_iff_gcd_rep`, `CrossDimensional.minDim`,
  `CrossDimensional.minimalRep`: zero-distance equivalence, greatest-common-divisor canonical
  factorization, and minimal-dimension canonical representatives.
* `CrossDimensional.CrossDimQuotient`, `CrossDimensional.embed`,
  `CrossDimensional.embed_injective`, `CrossDimensional.dist_embed_eq`,
  `CrossDimensional.subspaceOmega`, `CrossDimensional.homeomorphSubspaceOmega`: the quotient real
  inner product space, path-connectedness, and topological embeddings of each $\mathbb{R}^n$.
* `CrossDimensional.crossDimProjVec`, `CrossDimensional.crossDimInner_sub_projVec_eq_zero`,
  `CrossDimensional.crossDimNorm_sq_eq_add_projVec`, `CrossDimensional.crossDimProjVec_isMinOn`:
  cross-dimensional orthogonal projection onto $\mathbb{R}^m$, Pythagorean decomposition, and
  best-approximation optimality.

## References

* Feng Liu, Daizhan Cheng, Xiaoming Hu, Tielong Shen, *On Dimension-Varying Control Systems: A
  Universal State Space Approach*, arXiv:2601.14839 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CrossDimensional

open scoped InnerProductSpace

/-! ### 1. Variable-dimension real vectors and semi-tensor operations -/

/-- A finite-dimensional real vector of arbitrary positive dimension `dim : ℕ+`, representing an
element of the disjoint union `⨆ n : ℕ+, (Fin n → ℝ)`. -/
@[ext]
structure CrossDimVec where
  /-- The positive coordinate dimension of the vector. -/
  dim : ℕ+
  /-- The coordinate vector in `Fin dim → ℝ`. -/
  vec : Fin dim → ℝ

/-- Semi-tensor vector addition of `x` and `y` on their least common multiple dimension
`t = Nat.lcm x.dim y.dim` via right Kronecker products with constant-one vectors. -/
@[expose]
def crossDimAdd (x y : CrossDimVec) : CrossDimVec where
  dim := ⟨Nat.lcm x.dim y.dim, Nat.lcm_pos x.dim.pos y.dim.pos⟩
  vec :=
    (fun i ↦ Matrix.vecKronecker x.vec (fun _ : Fin (Nat.lcm x.dim y.dim / x.dim) ↦ (1 : ℝ))
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim)).symm i)) +
    (fun i ↦ Matrix.vecKronecker y.vec (fun _ : Fin (Nat.lcm x.dim y.dim / y.dim) ↦ (1 : ℝ))
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim)).symm i))

/-- Definitional expansion of `CrossDimensional.crossDimAdd`. -/
theorem crossDimAdd_def (x y : CrossDimVec) :
    crossDimAdd x y =
      { dim := ⟨Nat.lcm x.dim y.dim, Nat.lcm_pos x.dim.pos y.dim.pos⟩
        vec :=
          (fun i ↦ Matrix.vecKronecker x.vec
            (fun _ : Fin (Nat.lcm x.dim y.dim / x.dim) ↦ (1 : ℝ))
            (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim)).symm i)) +
          (fun i ↦ Matrix.vecKronecker y.vec
            (fun _ : Fin (Nat.lcm x.dim y.dim / y.dim) ↦ (1 : ℝ))
            (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim)).symm i)) } := by
  rfl

/-- Dimension of `CrossDimensional.crossDimAdd x y`. -/
@[simp, grind =]
theorem crossDimAdd_dim (x y : CrossDimVec) :
    ((crossDimAdd x y).dim : ℕ) = Nat.lcm x.dim y.dim := by rfl

/-- Coordinate evaluation of `CrossDimensional.crossDimAdd x y`. -/
@[simp, grind =]
theorem crossDimAdd_vec_apply (x y : CrossDimVec) (i : Fin (Nat.lcm x.dim y.dim)) :
    (crossDimAdd x y).vec (Fin.cast (crossDimAdd_dim x y).symm i) =
      Matrix.vecKronecker x.vec (fun _ : Fin (Nat.lcm x.dim y.dim / x.dim) ↦ (1 : ℝ))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim)).symm i) +
      Matrix.vecKronecker y.vec (fun _ : Fin (Nat.lcm x.dim y.dim / y.dim) ↦ (1 : ℝ))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim)).symm i) := by rfl

/-- Entrywise negation of a `CrossDimVec` preserving its dimension. -/
@[expose]
def crossDimNeg (x : CrossDimVec) : CrossDimVec where
  dim := x.dim
  vec := -x.vec

/-- Definitional expansion of `CrossDimensional.crossDimNeg`. -/
theorem crossDimNeg_def (x : CrossDimVec) : crossDimNeg x = ⟨x.dim, -x.vec⟩ := by rfl

/-- Dimension of `CrossDimensional.crossDimNeg x`. -/
@[simp, grind =]
theorem crossDimNeg_dim (x : CrossDimVec) : (crossDimNeg x).dim = x.dim := by rfl

/-- Coordinate evaluation of `CrossDimensional.crossDimNeg x`. -/
@[simp, grind =]
theorem crossDimNeg_vec_apply (x : CrossDimVec) (i : Fin x.dim) :
    (crossDimNeg x).vec (Fin.cast (congrArg PNat.val (crossDimNeg_dim x).symm) i) = -x.vec i := by
  rfl

/-- Semi-tensor vector subtraction `crossDimAdd x (crossDimNeg y)`. -/
@[expose]
def crossDimSub (x y : CrossDimVec) : CrossDimVec := crossDimAdd x (crossDimNeg y)

/-- Definitional expansion of `CrossDimensional.crossDimSub`. -/
theorem crossDimSub_def (x y : CrossDimVec) :
    crossDimSub x y = crossDimAdd x (crossDimNeg y) := by rfl

/-- Dimension of `CrossDimensional.crossDimSub x y`. -/
@[simp, grind =]
theorem crossDimSub_dim (x y : CrossDimVec) :
    ((crossDimSub x y).dim : ℕ) = Nat.lcm x.dim y.dim := by rfl

/-- Coordinate evaluation of `CrossDimensional.crossDimSub x y`. -/
@[simp, grind =]
theorem crossDimSub_vec_apply (x y : CrossDimVec) (i : Fin (Nat.lcm x.dim y.dim)) :
    (crossDimSub x y).vec (Fin.cast (crossDimSub_dim x y).symm i) =
      Matrix.vecKronecker x.vec (fun _ : Fin (Nat.lcm x.dim y.dim / x.dim) ↦ (1 : ℝ))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim)).symm i) -
      Matrix.vecKronecker y.vec (fun _ : Fin (Nat.lcm x.dim y.dim / y.dim) ↦ (1 : ℝ))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim)).symm i) := by
  dsimp [crossDimSub, crossDimAdd, crossDimNeg]
  simp only [Matrix.vecKronecker_apply, Pi.neg_apply, mul_one, sub_eq_add_neg]; rfl

/-- Scalar multiplication on `CrossDimVec` preserving dimension. -/
@[expose]
def crossDimSmul (c : ℝ) (x : CrossDimVec) : CrossDimVec where
  dim := x.dim
  vec := c • x.vec

/-- Definitional expansion of `CrossDimensional.crossDimSmul`. -/
theorem crossDimSmul_def (c : ℝ) (x : CrossDimVec) :
    crossDimSmul c x = ⟨x.dim, c • x.vec⟩ := by rfl

/-- Dimension of `CrossDimensional.crossDimSmul c x`. -/
@[simp, grind =]
theorem crossDimSmul_dim (c : ℝ) (x : CrossDimVec) : (crossDimSmul c x).dim = x.dim := by rfl

/-- Coordinate evaluation of `CrossDimensional.crossDimSmul c x`. -/
@[simp, grind =]
theorem crossDimSmul_vec_apply (c : ℝ) (x : CrossDimVec) (i : Fin x.dim) :
    (crossDimSmul c x).vec (Fin.cast (congrArg PNat.val (crossDimSmul_dim c x).symm) i) =
      c * x.vec i := by rfl

/-! ### 2. Private index and common-multiple lifting helpers -/

section Helpers

private lemma finProdFinEquiv_symm_fst_val {m k : ℕ} (p : Fin (m * k)) :
    ((finProdFinEquiv.symm p).1 : ℕ) = (p : ℕ) / k := rfl

private lemma div_lt_of_dvd {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (hd : m ∣ N) (i : Fin N) :
    (i : ℕ) / (N / m) < m := by
  have hk : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hN hd) hm
  rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_div_cancel' hd]; exact i.isLt

private lemma vecKronecker_ones_cast_apply {m k N : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m * k = N) (x : Fin m → ℝ) (i : Fin N) :
    Matrix.vecKronecker x (fun _ : Fin k ↦ (1 : ℝ)) (Fin.cast hmk.symm i) =
      x ⟨(i : ℕ) / (N / m), div_lt_of_dvd hm (hmk ▸ Nat.mul_pos hm hk)
        (hmk ▸ dvd_mul_right m k) i⟩ := by
  rw [Matrix.vecKronecker_apply, mul_one]; congr 1; ext
  simp only [finProdFinEquiv_symm_fst_val, Fin.val_cast]
  have hNm : N / m = k := by rw [← hmk, Nat.mul_div_cancel_left k hm]
  rw [hNm]

private lemma vecKronecker_ones_apply {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (x : Fin m → ℝ) (i : Fin (m * k)) :
    Matrix.vecKronecker x (fun _ : Fin k ↦ (1 : ℝ)) i =
      x ⟨(i : ℕ) / k, (Nat.div_lt_iff_lt_mul hk).mpr i.isLt⟩ := by
  simpa [Nat.mul_div_cancel_left k hm] using vecKronecker_ones_cast_apply hm hk rfl x i

private def liftAt (x : CrossDimVec) (N : ℕ+) (hd : (x.dim : ℕ) ∣ N) (i : Fin N) : ℝ :=
  x.vec ⟨(i : ℕ) / (N / x.dim), div_lt_of_dvd x.dim.pos N.pos hd i⟩

private lemma liftAt_eq_vecKronecker_ones (x : CrossDimVec) (N : ℕ+) (hd : (x.dim : ℕ) ∣ N) :
    liftAt x N hd = fun i ↦ Matrix.vecKronecker x.vec (fun _ : Fin (N / x.dim) ↦ (1 : ℝ))
      (Fin.cast (Nat.mul_div_cancel' hd).symm i) := by
  ext i
  have hk : 0 < (N : ℕ) / x.dim := Nat.div_pos (Nat.le_of_dvd N.pos hd) x.dim.pos
  exact (vecKronecker_ones_cast_apply x.dim.pos hk (Nat.mul_div_cancel' hd) x.vec i).symm

private lemma liftAt_crossDimAdd (x y : CrossDimVec) (N : ℕ+)
    (hx : (x.dim : ℕ) ∣ N) (hy : (y.dim : ℕ) ∣ N) (hadd : ((crossDimAdd x y).dim : ℕ) ∣ N)
    (i : Fin N) :
    liftAt (crossDimAdd x y) N hadd i = liftAt x N hx i + liftAt y N hy i := by
  have hlcmN : Nat.lcm x.dim y.dim ∣ N := hadd
  dsimp [liftAt, crossDimAdd]
  simp only [Matrix.vecKronecker_apply, mul_one]
  congr 1
  · congr 1; ext
    simp only [finProdFinEquiv_symm_fst_val, Fin.val_cast, Nat.div_div_eq_div_mul]
    congr 1; apply Nat.eq_of_mul_eq_mul_left x.dim.pos
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim),
      Nat.div_mul_cancel hlcmN, Nat.mul_div_cancel' hx]
  · congr 1; ext
    simp only [finProdFinEquiv_symm_fst_val, Fin.val_cast, Nat.div_div_eq_div_mul]
    congr 1; apply Nat.eq_of_mul_eq_mul_left y.dim.pos
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim),
      Nat.div_mul_cancel hlcmN, Nat.mul_div_cancel' hy]

private lemma liftAt_crossDimSub (x y : CrossDimVec) (N : ℕ+)
    (hx : (x.dim : ℕ) ∣ N) (hy : (y.dim : ℕ) ∣ N) (hsub : ((crossDimSub x y).dim : ℕ) ∣ N)
    (i : Fin N) :
    liftAt (crossDimSub x y) N hsub i = liftAt x N hx i - liftAt y N hy i := by
  simpa [crossDimSub, liftAt, crossDimNeg, sub_eq_add_neg] using
    liftAt_crossDimAdd x (crossDimNeg y) N hx hy hsub i

private lemma liftAt_sum_scale (x y : CrossDimVec) (M N : ℕ+)
    (hxM : (x.dim : ℕ) ∣ M) (hyM : (y.dim : ℕ) ∣ M) (hMN : (M : ℕ) ∣ N) :
    (1 / (N : ℝ)) * ∑ i : Fin N, liftAt x N (hxM.trans hMN) i * liftAt y N (hyM.trans hMN) i =
      (1 / (M : ℝ)) * ∑ j : Fin M, liftAt x M hxM j * liftAt y M hyM j := by
  set q := (N : ℕ) / M
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd N.pos hMN) M.pos
  have hMq : (M : ℕ) * q = N := Nat.mul_div_cancel' hMN
  let e : Fin M × Fin q ≃ Fin N := finProdFinEquiv.trans (finCongr hMq)
  have hdiv (d : ℕ+) (hdM : (d : ℕ) ∣ M) (j : Fin M) (r : Fin q) :
      ((e (j, r) : Fin N) : ℕ) / ((N : ℕ) / d) = (j : ℕ) / ((M : ℕ) / d) := by
    have he : ((e (j, r) : Fin N) : ℕ) = q * (j : ℕ) + (r : ℕ) := by
      dsimp [e, finProdFinEquiv]; ring
    have hNd : (N : ℕ) / d = q * ((M : ℕ) / d) := by
      rw [← hMq, Nat.mul_div_right_comm hdM q, mul_comm]
    rw [he, hNd, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner :
      ∑ j : Fin M, ∑ r : Fin q,
        liftAt x N (hxM.trans hMN) (e (j, r)) * liftAt y N (hyM.trans hMN) (e (j, r)) =
        (q : ℝ) * ∑ j : Fin M, liftAt x M hxM j * liftAt y M hyM j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∀ r : Fin q, liftAt x N (hxM.trans hMN) (e (j, r)) *
        liftAt y N (hyM.trans hMN) (e (j, r)) = liftAt x M hxM j * liftAt y M hyM j := fun r ↦ by
      simp only [liftAt]
      congr 2
      · ext; exact hdiv _ hxM j r
      · ext; exact hdiv _ hyM j r
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner]
  have hNreal : (N : ℝ) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hMq.symm
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [hNreal]; field_simp [hqne]

end Helpers

/-! ### 3. Cross-dimensional inner product, norm, and pseudo-metric -/

/-- Dimension-normalized cross-dimensional inner product on `CrossDimVec`:
`⟨x, y⟩_V = (1 / t) * dotProduct (x ⊗ 1_{t / x.dim}) (y ⊗ 1_{t / y.dim})` where
`t = Nat.lcm x.dim y.dim`. -/
noncomputable def crossDimInner (x y : CrossDimVec) : ℝ :=
  (1 / (Nat.lcm x.dim y.dim : ℝ)) *
    dotProduct
      (fun i ↦ Matrix.vecKronecker x.vec (fun _ : Fin (Nat.lcm x.dim y.dim / x.dim) ↦ (1 : ℝ))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim)).symm i))
      (fun i ↦ Matrix.vecKronecker y.vec (fun _ : Fin (Nat.lcm x.dim y.dim / y.dim) ↦ (1 : ℝ))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim)).symm i))

/-- Definitional expansion of `CrossDimensional.crossDimInner`. -/
theorem crossDimInner_def (x y : CrossDimVec) :
    crossDimInner x y =
      (1 / (Nat.lcm x.dim y.dim : ℝ)) *
        dotProduct
          (fun i ↦ Matrix.vecKronecker x.vec
            (fun _ : Fin (Nat.lcm x.dim y.dim / x.dim) ↦ (1 : ℝ))
            (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim)).symm i))
          (fun i ↦ Matrix.vecKronecker y.vec
            (fun _ : Fin (Nat.lcm x.dim y.dim / y.dim) ↦ (1 : ℝ))
            (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim)).symm i)) := by rfl

/-- Dimension-normalized seminorm `‖x‖_V = Real.sqrt (crossDimInner x x)` on `CrossDimVec`. -/
noncomputable def crossDimNorm (x : CrossDimVec) : ℝ := Real.sqrt (crossDimInner x x)

/-- Definitional expansion of `CrossDimensional.crossDimNorm`. -/
theorem crossDimNorm_def (x : CrossDimVec) :
    crossDimNorm x = Real.sqrt (crossDimInner x x) := by rfl

/-- Dimension-normalized pseudometric `d_V(x, y) = crossDimNorm (crossDimSub x y)` on
`CrossDimVec`. -/
noncomputable def crossDimDist (x y : CrossDimVec) : ℝ := crossDimNorm (crossDimSub x y)

/-- Definitional expansion of `CrossDimensional.crossDimDist`. -/
theorem crossDimDist_def (x y : CrossDimVec) :
    crossDimDist x y = crossDimNorm (crossDimSub x y) := by rfl

private lemma crossDimInner_eq_liftAt (x y : CrossDimVec) (N : ℕ+)
    (hx : (x.dim : ℕ) ∣ N) (hy : (y.dim : ℕ) ∣ N) :
    crossDimInner x y = (1 / (N : ℝ)) * ∑ i : Fin N, liftAt x N hx i * liftAt y N hy i := by
  let M : ℕ+ := ⟨Nat.lcm x.dim y.dim, Nat.lcm_pos x.dim.pos y.dim.pos⟩
  have hM : crossDimInner x y = (1 / (M : ℝ)) * ∑ j : Fin M,
      liftAt x M (Nat.dvd_lcm_left x.dim y.dim) j *
        liftAt y M (Nat.dvd_lcm_right x.dim y.dim) j := by
    have hxM := liftAt_eq_vecKronecker_ones x M (Nat.dvd_lcm_left x.dim y.dim)
    have hyM := liftAt_eq_vecKronecker_ones y M (Nat.dvd_lcm_right x.dim y.dim)
    dsimp [crossDimInner, dotProduct, M]; rw [hxM, hyM]; rfl
  rw [hM, ← liftAt_sum_scale x y M N (Nat.dvd_lcm_left x.dim y.dim)
    (Nat.dvd_lcm_right x.dim y.dim) (Nat.lcm_dvd hx hy)]

private lemma crossDimInner_same_dim (n : ℕ+) (u v : Fin n → ℝ) :
    crossDimInner ⟨n, u⟩ ⟨n, v⟩ = (1 / (n : ℝ)) * dotProduct u v := by
  rw [crossDimInner_eq_liftAt ⟨n, u⟩ ⟨n, v⟩ n dvd_rfl dvd_rfl]; congr 1
  dsimp [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (⟨(i : ℕ) / ((n : ℕ) / n), div_lt_of_dvd n.pos n.pos dvd_rfl i⟩ : Fin n) = i := by
    ext; simp [Nat.div_self n.pos]
  dsimp [liftAt]; rw [hi]

/-- Right Kronecker multiplication by a constant-one vector leaves the left argument of
`CrossDimensional.crossDimInner` invariant. -/
@[simp, grind =]
theorem crossDimInner_kronecker_ones_left (x y : CrossDimVec) (k : ℕ+) :
    crossDimInner
        ⟨⟨(x.dim : ℕ) * k, Nat.mul_pos x.dim.pos k.pos⟩,
          Matrix.vecKronecker x.vec (fun _ : Fin k ↦ (1 : ℝ))⟩ y = crossDimInner x y := by
  set xk : CrossDimVec := ⟨⟨(x.dim : ℕ) * k, Nat.mul_pos x.dim.pos k.pos⟩,
    Matrix.vecKronecker x.vec (fun _ : Fin k ↦ (1 : ℝ))⟩
  let N : ℕ+ := ⟨Nat.lcm xk.dim y.dim, Nat.lcm_pos xk.dim.pos y.dim.pos⟩
  have hxkN : (xk.dim : ℕ) ∣ N := Nat.dvd_lcm_left xk.dim y.dim
  rw [crossDimInner_eq_liftAt xk y N hxkN (Nat.dvd_lcm_right xk.dim y.dim),
    crossDimInner_eq_liftAt x y N ((dvd_mul_right (x.dim : ℕ) k).trans hxkN)
      (Nat.dvd_lcm_right xk.dim y.dim)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  dsimp [liftAt, xk]; rw [Matrix.vecKronecker_apply, mul_one]; congr 1; ext
  simp only [finProdFinEquiv_symm_fst_val, Nat.div_div_eq_div_mul]
  have hmul : ((N : ℕ) / ((x.dim : ℕ) * k)) * k = (N : ℕ) / x.dim := by
    rw [← Nat.div_div_eq_div_mul, Nat.div_mul_cancel (Nat.dvd_div_of_mul_dvd hxkN)]
  rw [hmul]

/-- Symmetry of `CrossDimensional.crossDimInner`. -/
theorem crossDimInner_symm (x y : CrossDimVec) : crossDimInner x y = crossDimInner y x := by
  let N : ℕ+ := ⟨Nat.lcm x.dim y.dim, Nat.lcm_pos x.dim.pos y.dim.pos⟩
  rw [crossDimInner_eq_liftAt x y N (Nat.dvd_lcm_left x.dim y.dim) (Nat.dvd_lcm_right x.dim y.dim),
    crossDimInner_eq_liftAt y x N (Nat.dvd_lcm_right x.dim y.dim) (Nat.dvd_lcm_left x.dim y.dim)]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Right Kronecker multiplication by a constant-one vector leaves the right argument of
`CrossDimensional.crossDimInner` invariant. -/
@[simp, grind =]
theorem crossDimInner_kronecker_ones_right (x y : CrossDimVec) (k : ℕ+) :
    crossDimInner x
        ⟨⟨(y.dim : ℕ) * k, Nat.mul_pos y.dim.pos k.pos⟩,
          Matrix.vecKronecker y.vec (fun _ : Fin k ↦ (1 : ℝ))⟩ = crossDimInner x y := by
  rw [crossDimInner_symm, crossDimInner_kronecker_ones_left, crossDimInner_symm]

/-- Right Kronecker multiplication by a constant-one vector preserves
`CrossDimensional.crossDimNorm`. -/
@[simp, grind =]
theorem crossDimNorm_kronecker_ones (x : CrossDimVec) (k : ℕ+) :
    crossDimNorm
        ⟨⟨(x.dim : ℕ) * k, Nat.mul_pos x.dim.pos k.pos⟩,
          Matrix.vecKronecker x.vec (fun _ : Fin k ↦ (1 : ℝ))⟩ = crossDimNorm x := by
  rw [crossDimNorm_def, crossDimNorm_def, crossDimInner_kronecker_ones_left,
    crossDimInner_kronecker_ones_right]

/-- Self inner product of a vector `v : Fin n → ℝ` equals `(1 / n) * ∑ i, v i ^ 2`. -/
theorem crossDimInner_self_eq_norm_sq (n : ℕ+) (v : Fin n → ℝ) :
    crossDimInner ⟨n, v⟩ ⟨n, v⟩ = (1 / (n : ℝ)) * ∑ i : Fin n, v i ^ 2 := by
  rw [crossDimInner_same_dim]; simp [dotProduct, sq]

/-- Left additivity of `CrossDimensional.crossDimInner` with respect to
`CrossDimensional.crossDimAdd`. -/
theorem crossDimInner_add_left (x y z : CrossDimVec) :
    crossDimInner (crossDimAdd x y) z = crossDimInner x z + crossDimInner y z := by
  let M : ℕ+ := ⟨Nat.lcm x.dim y.dim, Nat.lcm_pos x.dim.pos y.dim.pos⟩
  let N : ℕ+ := ⟨Nat.lcm M z.dim, Nat.lcm_pos M.pos z.dim.pos⟩
  have hMN : (M : ℕ) ∣ N := Nat.dvd_lcm_left M z.dim
  have hxN : (x.dim : ℕ) ∣ N := (Nat.dvd_lcm_left x.dim y.dim).trans hMN
  have hyN : (y.dim : ℕ) ∣ N := (Nat.dvd_lcm_right x.dim y.dim).trans hMN
  rw [crossDimInner_eq_liftAt (crossDimAdd x y) z N hMN (Nat.dvd_lcm_right M z.dim),
    crossDimInner_eq_liftAt x z N hxN (Nat.dvd_lcm_right M z.dim),
    crossDimInner_eq_liftAt y z N hyN (Nat.dvd_lcm_right M z.dim),
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [liftAt_crossDimAdd x y N hxN hyN hMN i, add_mul]

/-- Right additivity of `CrossDimensional.crossDimInner` with respect to
`CrossDimensional.crossDimAdd`. -/
theorem crossDimInner_add_right (x y z : CrossDimVec) :
    crossDimInner x (crossDimAdd y z) = crossDimInner x y + crossDimInner x z := by
  rw [crossDimInner_symm, crossDimInner_add_left, crossDimInner_symm x y, crossDimInner_symm x z]

/-- Left scalar linearity of `CrossDimensional.crossDimInner`. -/
theorem crossDimInner_smul_left (c : ℝ) (x y : CrossDimVec) :
    crossDimInner (crossDimSmul c x) y = c * crossDimInner x y := by
  let N : ℕ+ := ⟨Nat.lcm x.dim y.dim, Nat.lcm_pos x.dim.pos y.dim.pos⟩
  rw [crossDimInner_eq_liftAt (crossDimSmul c x) y N (Nat.dvd_lcm_left x.dim y.dim)
      (Nat.dvd_lcm_right x.dim y.dim),
    crossDimInner_eq_liftAt x y N (Nat.dvd_lcm_left x.dim y.dim) (Nat.dvd_lcm_right x.dim y.dim)]
  have hsum : ∑ i : Fin N, liftAt (crossDimSmul c x) N (Nat.dvd_lcm_left x.dim y.dim) i *
      liftAt y N (Nat.dvd_lcm_right x.dim y.dim) i =
      c * ∑ i : Fin N, liftAt x N (Nat.dvd_lcm_left x.dim y.dim) i *
        liftAt y N (Nat.dvd_lcm_right x.dim y.dim) i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [liftAt, crossDimSmul]; simp only [mul_assoc]
  rw [hsum]; ring

/-- Right scalar linearity of `CrossDimensional.crossDimInner`. -/
theorem crossDimInner_smul_right (c : ℝ) (x y : CrossDimVec) :
    crossDimInner x (crossDimSmul c y) = c * crossDimInner x y := by
  rw [crossDimInner_symm, crossDimInner_smul_left, crossDimInner_symm]

/-- Nonnegativity of `CrossDimensional.crossDimInner x x`. -/
theorem crossDimInner_nonneg (x : CrossDimVec) : 0 ≤ crossDimInner x x := by
  rw [crossDimInner_self_eq_norm_sq]
  have hn : (0 : ℝ) < (x.dim : ℝ) := Nat.cast_pos.mpr x.dim.pos
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Vanishing of `CrossDimensional.crossDimInner x x` characterizes `x.vec = 0`. -/
theorem crossDimInner_self_eq_zero_iff (x : CrossDimVec) : crossDimInner x x = 0 ↔ x.vec = 0 := by
  rw [crossDimInner_self_eq_norm_sq]
  have hn : (0 : ℝ) < (x.dim : ℝ) := Nat.cast_pos.mpr x.dim.pos
  rw [mul_eq_zero, one_div, inv_eq_zero, or_iff_right hn.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x.vec i))]
  simp [funext_iff]

/-- Nonnegativity of `CrossDimensional.crossDimNorm`. -/
theorem crossDimNorm_nonneg (x : CrossDimVec) : 0 ≤ crossDimNorm x := Real.sqrt_nonneg _

/-- Squaring `CrossDimensional.crossDimNorm x` recovers `CrossDimensional.crossDimInner x x`. -/
@[simp, grind =]
theorem crossDimNorm_sq (x : CrossDimVec) : crossDimNorm x ^ 2 = crossDimInner x x :=
  Real.sq_sqrt (crossDimInner_nonneg x)

/-- Vanishing of `CrossDimensional.crossDimNorm x` characterizes `x.vec = 0`. -/
theorem crossDimNorm_eq_zero_iff (x : CrossDimVec) : crossDimNorm x = 0 ↔ x.vec = 0 := by
  rw [crossDimNorm_def, Real.sqrt_eq_zero (crossDimInner_nonneg x),
    crossDimInner_self_eq_zero_iff]

/-- Cross-dimensional Cauchy–Schwarz inequality `|⟨x, y⟩_V| ≤ ‖x‖_V * ‖y‖_V`. -/
theorem abs_crossDimInner_le (x y : CrossDimVec) :
    |crossDimInner x y| ≤ crossDimNorm x * crossDimNorm y := by
  let N : ℕ+ := ⟨Nat.lcm x.dim y.dim, Nat.lcm_pos x.dim.pos y.dim.pos⟩
  have hx := Nat.dvd_lcm_left x.dim y.dim; have hy := Nat.dvd_lcm_right x.dim y.dim
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (liftAt x N hx) (liftAt y N hy)
  have hsq : crossDimInner x y ^ 2 ≤ crossDimInner x x * crossDimInner y y := by
    rw [crossDimInner_eq_liftAt x y N hx hy, crossDimInner_eq_liftAt x x N hx hx,
      crossDimInner_eq_liftAt y y N hy hy]
    have h1 : ((1 / (N : ℝ)) * ∑ i : Fin N, liftAt x N hx i * liftAt y N hy i) ^ 2 =
        (1 / (N : ℝ)) ^ 2 * (∑ i : Fin N, liftAt x N hx i * liftAt y N hy i) ^ 2 := by ring
    have h2 : ((1 / (N : ℝ)) * ∑ i : Fin N, liftAt x N hx i * liftAt x N hx i) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, liftAt y N hy i * liftAt y N hy i) =
        (1 / (N : ℝ)) ^ 2 * ((∑ i : Fin N, liftAt x N hx i ^ 2) *
          ∑ i : Fin N, liftAt y N hy i ^ 2) := by simp only [sq]; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  rw [← Real.sqrt_sq_eq_abs, crossDimNorm_def, crossDimNorm_def,
    ← Real.sqrt_mul (crossDimInner_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- Triangle inequality for `CrossDimensional.crossDimNorm` with respect to
`CrossDimensional.crossDimAdd`. -/
theorem crossDimNorm_add_le (x y : CrossDimVec) :
    crossDimNorm (crossDimAdd x y) ≤ crossDimNorm x + crossDimNorm y := by
  have hsq : crossDimNorm (crossDimAdd x y) ^ 2 ≤ (crossDimNorm x + crossDimNorm y) ^ 2 := by
    rw [crossDimNorm_sq, crossDimInner_add_left, crossDimInner_add_right,
      crossDimInner_add_right, crossDimInner_symm y x, ← crossDimNorm_sq x, ← crossDimNorm_sq y]
    linarith [(abs_le.mp (abs_crossDimInner_le x y)).2]
  nlinarith [crossDimNorm_nonneg (crossDimAdd x y), crossDimNorm_nonneg x, crossDimNorm_nonneg y]

/-- Absolute homogeneity of `CrossDimensional.crossDimNorm`. -/
theorem crossDimNorm_smul (c : ℝ) (x : CrossDimVec) :
    crossDimNorm (crossDimSmul c x) = |c| * crossDimNorm x := by
  rw [crossDimNorm_def, crossDimInner_smul_left, crossDimInner_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, crossDimNorm_def]

private lemma crossDimInner_neg_left (a b : CrossDimVec) :
    crossDimInner (crossDimNeg a) b = -crossDimInner a b := by
  have h : crossDimNeg a = crossDimSmul (-1) a :=
    CrossDimVec.ext rfl (heq_of_eq (funext fun i ↦ by dsimp [crossDimNeg, crossDimSmul]; simp))
  rw [h, crossDimInner_smul_left]; ring

private lemma crossDimInner_neg_right (a b : CrossDimVec) :
    crossDimInner a (crossDimNeg b) = -crossDimInner a b := by
  rw [crossDimInner_symm, crossDimInner_neg_left, crossDimInner_symm]

/-- Self distance under `CrossDimensional.crossDimDist` is zero. -/
@[simp, grind =]
theorem crossDimDist_self (x : CrossDimVec) : crossDimDist x x = 0 := by
  rw [crossDimDist_def, crossDimNorm_def, Real.sqrt_eq_zero (crossDimInner_nonneg _),
    crossDimSub_def, crossDimInner_add_left, crossDimInner_neg_left, add_neg_cancel]

/-- Nonnegativity of `CrossDimensional.crossDimDist`. -/
theorem crossDimDist_nonneg (x y : CrossDimVec) : 0 ≤ crossDimDist x y := crossDimNorm_nonneg _

/-- Symmetry of `CrossDimensional.crossDimDist`. -/
theorem crossDimDist_symm (x y : CrossDimVec) : crossDimDist x y = crossDimDist y x := by
  rw [crossDimDist_def, crossDimDist_def, crossDimNorm_def, crossDimNorm_def]; congr 1
  simp only [crossDimSub_def, crossDimInner_add_left, crossDimInner_add_right,
    crossDimInner_neg_left, crossDimInner_neg_right]
  rw [crossDimInner_symm x y]; ring

/-- Triangle inequality for `CrossDimensional.crossDimDist`. -/
theorem crossDimDist_triangle (x y z : CrossDimVec) :
    crossDimDist x z ≤ crossDimDist x y + crossDimDist y z := by
  have h : crossDimNorm (crossDimSub x z) =
      crossDimNorm (crossDimAdd (crossDimSub x y) (crossDimSub y z)) := by
    rw [crossDimNorm_def, crossDimNorm_def]; congr 1
    simp only [crossDimSub_def, crossDimInner_add_left, crossDimInner_add_right,
      crossDimInner_neg_left, crossDimInner_neg_right]
    rw [crossDimInner_symm x y, crossDimInner_symm y z, crossDimInner_symm x z]; ring
  rw [crossDimDist_def, h]; exact crossDimNorm_add_le _ _

/-- Canonical pseudometric space structure on `CrossDimVec` induced by
`CrossDimensional.crossDimDist`. -/
noncomputable instance instPseudoMetricSpaceCrossDimVec : PseudoMetricSpace CrossDimVec where
  dist := crossDimDist
  dist_self := crossDimDist_self
  dist_comm := crossDimDist_symm
  dist_triangle := crossDimDist_triangle

/-! ### 4. Equivalence relation, GCD canonical representation, and minimal representative -/

/-- Two variable-dimension real vectors are equivalent (`CrossDimEquiv x y`) if their
cross-dimensional distance vanishes. -/
def CrossDimEquiv (x y : CrossDimVec) : Prop := crossDimDist x y = 0

/-- Definitional expansion of `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimEquiv_def (x y : CrossDimVec) :
    CrossDimEquiv x y = (crossDimDist x y = 0) := by rfl

/-- Reflexivity of `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimEquiv_refl (x : CrossDimVec) : CrossDimEquiv x x := crossDimDist_self x

/-- Symmetry of `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimEquiv_symm {x y : CrossDimVec} (h : CrossDimEquiv x y) :
    CrossDimEquiv y x := by rw [crossDimEquiv_def, crossDimDist_symm]; exact h

/-- Transitivity of `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimEquiv_trans {x y z : CrossDimVec} (hxy : CrossDimEquiv x y)
    (hyz : CrossDimEquiv y z) : CrossDimEquiv x z := by
  rw [crossDimEquiv_def] at hxy hyz ⊢
  exact le_antisymm (by linarith [crossDimDist_triangle x y z]) (crossDimDist_nonneg x z)

/-- Setoid on `CrossDimVec` induced by `CrossDimensional.CrossDimEquiv`. -/
@[expose] def crossDimSetoid : Setoid CrossDimVec where
  r := CrossDimEquiv
  iseqv := ⟨crossDimEquiv_refl, fun h ↦ crossDimEquiv_symm h, fun h₁ h₂ ↦ crossDimEquiv_trans h₁ h₂⟩

/-- Two vectors in `CrossDimVec` with identical inner products against all test vectors are
equivalent under `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimEquiv_of_inner_eq (x y : CrossDimVec)
    (h : ∀ w : CrossDimVec, crossDimInner x w = crossDimInner y w) : CrossDimEquiv x y := by
  rw [crossDimEquiv_def, crossDimDist_def, crossDimNorm_def,
    Real.sqrt_eq_zero (crossDimInner_nonneg _), crossDimSub_def,
    crossDimInner_add_left, crossDimInner_neg_left, h]; ring

private lemma crossDimEquiv_sub_same_dim (n : ℕ+) (u v : Fin n → ℝ) :
    CrossDimEquiv (crossDimSub ⟨n, u⟩ ⟨n, v⟩) ⟨n, u - v⟩ := by
  refine crossDimEquiv_of_inner_eq _ _ fun w ↦ ?_
  let N : ℕ+ := ⟨Nat.lcm (Nat.lcm n n) w.dim, Nat.lcm_pos (Nat.lcm_pos n.pos n.pos) w.dim.pos⟩
  have hMN : ((crossDimSub ⟨n, u⟩ ⟨n, v⟩).dim : ℕ) ∣ N := Nat.dvd_lcm_left _ _
  have hnN : (n : ℕ) ∣ N := (Nat.dvd_lcm_left n n).trans hMN
  rw [crossDimInner_eq_liftAt _ w N hMN (Nat.dvd_lcm_right _ _),
    crossDimInner_eq_liftAt ⟨n, u - v⟩ w N hnN (Nat.dvd_lcm_right _ _)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [liftAt_crossDimSub ⟨n, u⟩ ⟨n, v⟩ N hnN hnN hMN i]; simp [liftAt, sub_mul]

/-- Characterization of `CrossDimensional.CrossDimEquiv x y` via common Kronecker products with
constant-one vectors: `x ⊗ 1_p = y ⊗ 1_q` up to `Fin.cast`. -/
theorem crossDimEquiv_iff_exists_onesCol (x y : CrossDimVec) :
    CrossDimEquiv x y ↔
      ∃ (p q : ℕ+), ∃ (h : (x.dim : ℕ) * p = (y.dim : ℕ) * q),
        (fun i : Fin ((y.dim : ℕ) * q) ↦
          Matrix.vecKronecker x.vec (fun _ : Fin p ↦ (1 : ℝ)) (Fin.cast h.symm i)) =
        Matrix.vecKronecker y.vec (fun _ : Fin q ↦ (1 : ℝ)) := by
  constructor
  · intro hxy
    rw [crossDimEquiv_def, crossDimDist_def, crossDimNorm_eq_zero_iff] at hxy
    let t : ℕ := Nat.lcm x.dim y.dim
    have ht : 0 < t := Nat.lcm_pos x.dim.pos y.dim.pos
    let p : ℕ+ := ⟨t / x.dim,
      Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_lcm_left x.dim y.dim)) x.dim.pos⟩
    let q : ℕ+ := ⟨t / y.dim,
      Nat.div_pos (Nat.le_of_dvd ht (Nat.dvd_lcm_right x.dim y.dim)) y.dim.pos⟩
    have hp : (x.dim : ℕ) * p = t := Nat.mul_div_cancel' (Nat.dvd_lcm_left x.dim y.dim)
    have hq : (y.dim : ℕ) * q = t := Nat.mul_div_cancel' (Nat.dvd_lcm_right x.dim y.dim)
    refine ⟨p, q, hp.trans hq.symm, ?_⟩; ext i
    have hsub := (crossDimSub_vec_apply x y (Fin.cast hq i)).symm.trans
      (congr_fun hxy (Fin.cast (crossDimSub_dim x y).symm (Fin.cast hq i)))
    dsimp [crossDimSub, crossDimAdd, crossDimNeg] at hsub
    rw [sub_eq_zero, Matrix.vecKronecker_apply, Matrix.vecKronecker_apply] at hsub
    rw [Matrix.vecKronecker_apply, Matrix.vecKronecker_apply]
    simp only [mul_one] at hsub ⊢
    exact hsub.trans (congrArg y.vec (Fin.ext (by
      simp only [finProdFinEquiv_symm_fst_val, Fin.val_cast]; rfl)))
  · rintro ⟨p, q, h, heq⟩
    let N : ℕ+ := ⟨(x.dim : ℕ) * p, Nat.mul_pos x.dim.pos p.pos⟩
    have hxN : (x.dim : ℕ) ∣ N := dvd_mul_right _ _
    have hyN : (y.dim : ℕ) ∣ N := ⟨q, by change (x.dim : ℕ) * p = (y.dim : ℕ) * q; exact h⟩
    have hsubN : ((crossDimSub x y).dim : ℕ) ∣ N := Nat.lcm_dvd hxN hyN
    rw [crossDimEquiv_def, crossDimDist_def, crossDimNorm_def,
      Real.sqrt_eq_zero (crossDimInner_nonneg _), crossDimInner_eq_liftAt _ _ N hsubN hsubN]
    have hzero : ∀ i : Fin N, liftAt (crossDimSub x y) N hsubN i = 0 := by
      intro i; rw [liftAt_crossDimSub x y N hxN hyN hsubN i, sub_eq_zero]
      dsimp [liftAt]
      have hNp : (N : ℕ) / x.dim = p := Nat.mul_div_cancel_left _ x.dim.pos
      have hNq : (N : ℕ) / y.dim = q := by
        change ((x.dim : ℕ) * p) / y.dim = q; rw [h, Nat.mul_div_cancel_left _ y.dim.pos]
      have hlt_yq : (i : ℕ) < (y.dim : ℕ) * q := by rw [← h]; exact i.isLt
      have heqi := congr_fun heq ⟨(i : ℕ), hlt_yq⟩
      rw [vecKronecker_ones_apply x.dim.pos p.pos x.vec,
        vecKronecker_ones_apply y.dim.pos q.pos y.vec] at heqi
      exact (congrArg x.vec (Fin.ext (by simp only [Fin.val_cast, hNp]))).trans
        (heqi.trans (congrArg y.vec (Fin.ext (by simp only [hNq]))))
    simp only [hzero, mul_zero, Finset.sum_const_zero]

private lemma constant_along_coprime_quotients {a b : ℕ} (hab : Nat.Coprime a b) (f h : ℕ → ℝ)
    (hfh : ∀ r < a * b, f (r / b) = h (r / a)) (r : ℕ) (hr : r < a * b) :
    f (r / b) = f 0 := by
  induction r with
  | zero => rw [Nat.zero_div]
  | succ r ih =>
    have hr' : r < a * b := Nat.lt_of_succ_lt hr
    have hnot : ¬ (a ∣ (r + 1) ∧ b ∣ (r + 1)) := by
      rintro ⟨hda, hdb⟩
      exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos r) (hab.mul_dvd_of_dvd_of_dvd hda hdb)) hr
    by_cases hdb : b ∣ (r + 1)
    · rw [hfh (r + 1) hr, Nat.succ_div_of_not_dvd (fun hda ↦ hnot ⟨hda, hdb⟩), ← hfh r hr', ih hr']
    · rw [Nat.succ_div_of_not_dvd hdb, ih hr']

/-- **Greatest-common-divisor canonical representation**: two variable-dimension vectors
`x` and `y` are equivalent if and only if there exists a unique common generator
`z : Fin (Nat.gcd x.dim y.dim) → ℝ` such that `x.vec = z ⊗ 1_{x.dim / gcd}` and
`y.vec = z ⊗ 1_{y.dim / gcd}`. -/
theorem crossDimEquiv_iff_gcd_rep (x y : CrossDimVec) :
    CrossDimEquiv x y ↔
      ∃! z : Fin (Nat.gcd x.dim y.dim) → ℝ,
        ∃ (hx : Nat.gcd x.dim y.dim * (x.dim / Nat.gcd x.dim y.dim) = x.dim)
          (hy : Nat.gcd x.dim y.dim * (y.dim / Nat.gcd x.dim y.dim) = y.dim),
          (fun i : Fin x.dim ↦
            Matrix.vecKronecker z (fun _ : Fin (x.dim / Nat.gcd x.dim y.dim) ↦ (1 : ℝ))
              (Fin.cast hx.symm i)) = x.vec ∧
          (fun i : Fin y.dim ↦
            Matrix.vecKronecker z (fun _ : Fin (y.dim / Nat.gcd x.dim y.dim) ↦ (1 : ℝ))
              (Fin.cast hy.symm i)) = y.vec := by
  let g : ℕ := Nat.gcd x.dim y.dim
  let a : ℕ := (x.dim : ℕ) / g; let b : ℕ := (y.dim : ℕ) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y.dim x.dim.pos
  have ha : 0 < a := Nat.div_pos (Nat.gcd_le_left y.dim x.dim.pos) hg
  have hb : 0 < b := Nat.div_pos (Nat.gcd_le_right x.dim y.dim.pos) hg
  have hx0 : g * a = x.dim := Nat.mul_div_cancel' (Nat.gcd_dvd_left x.dim y.dim)
  have hy0 : g * b = y.dim := Nat.mul_div_cancel' (Nat.gcd_dvd_right x.dim y.dim)
  constructor
  · intro hxy
    have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
    let N : ℕ+ := ⟨g * (a * b), Nat.mul_pos hg (Nat.mul_pos ha hb)⟩
    have hxN : (x.dim : ℕ) ∣ N := ⟨b, by dsimp [N]; rw [← hx0]; ring⟩
    have hyN : (y.dim : ℕ) ∣ N := ⟨a, by dsimp [N]; rw [← hy0]; ring⟩
    have hsubN : ((crossDimSub x y).dim : ℕ) ∣ N := Nat.lcm_dvd hxN hyN
    have hNx : (N : ℕ) / x.dim = b := by
      rw [show (N : ℕ) = (x.dim : ℕ) * b by dsimp [N]; rw [← hx0]; ring,
        Nat.mul_div_cancel_left b x.dim.pos]
    have hNy : (N : ℕ) / y.dim = a := by
      rw [show (N : ℕ) = (y.dim : ℕ) * a by dsimp [N]; rw [← hy0]; ring,
        Nat.mul_div_cancel_left a y.dim.pos]
    rw [crossDimEquiv_def, crossDimDist_def, crossDimNorm_def,
      Real.sqrt_eq_zero (crossDimInner_nonneg _), crossDimInner_eq_liftAt _ _ N hsubN hsubN] at hxy
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
    rw [mul_eq_zero, one_div, inv_eq_zero, or_iff_right hNpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hxy
    have hblock_eq : ∀ u (hu : u < g * (a * b)),
        x.vec ⟨u / b, by rw [Nat.div_lt_iff_lt_mul hb, ← hx0, mul_assoc]; exact hu⟩ =
          y.vec ⟨u / a, by
            rw [Nat.div_lt_iff_lt_mul ha, ← hy0]
            linarith [show (g * b) * a = g * (a * b) by ring]⟩ := by
      intro u hu
      have hu0 := mul_self_eq_zero.mp (hxy ⟨u, hu⟩ (Finset.mem_univ _))
      rw [liftAt_crossDimSub x y N hxN hyN hsubN, sub_eq_zero] at hu0
      dsimp [liftAt] at hu0; convert hu0 using 2 <;> ext <;> simp [hNx, hNy]
    let z : Fin g → ℝ := fun k ↦ x.vec ⟨(k : ℕ) * a, by nlinarith [k.isLt, hx0]⟩
    have hconst_block (k : Fin g) : ∀ r (hr : r < a * b),
        x.vec ⟨(k : ℕ) * a + r / b, by
          have hrb' : r / b < a := (Nat.div_lt_iff_lt_mul hb).mpr hr
          nlinarith [k.isLt, hx0]⟩ = z k := by
      let f : ℕ → ℝ := fun i ↦
        if hi : i < a then x.vec ⟨(k : ℕ) * a + i, by nlinarith [k.isLt, hx0]⟩ else 0
      let h : ℕ → ℝ := fun j ↦
        if hj : j < b then y.vec ⟨(k : ℕ) * b + j, by nlinarith [k.isLt, hy0]⟩ else 0
      have hfh : ∀ r' < a * b, f (r' / b) = h (r' / a) := by
        intro r' hr'
        have hrb : r' / b < a := (Nat.div_lt_iff_lt_mul hb).mpr hr'
        have hra : r' / a < b := (Nat.div_lt_iff_lt_mul ha).mpr (mul_comm a b ▸ hr')
        simp only [f, h, hrb, hra, ↓reduceDIte]
        have heq := hblock_eq ((k : ℕ) * (a * b) + r') (by nlinarith [k.isLt])
        have hub : ((k : ℕ) * (a * b) + r') / b = (k : ℕ) * a + r' / b := by
          rw [show (k : ℕ) * (a * b) + r' = b * ((k : ℕ) * a) + r' by ring, Nat.mul_add_div hb]
        have hua : ((k : ℕ) * (a * b) + r') / a = (k : ℕ) * b + r' / a := by
          rw [show (k : ℕ) * (a * b) + r' = a * ((k : ℕ) * b) + r' by ring, Nat.mul_add_div ha]
        convert heq using 2 <;> ext <;> simp [hub, hua]
      intro r hr
      have hmain := constant_along_coprime_quotients hab f h hfh r hr
      have hrb : r / b < a := (Nat.div_lt_iff_lt_mul hb).mpr hr
      simp only [f, hrb, ha, ↓reduceDIte, add_zero] at hmain; exact hmain
    refine ⟨z, ⟨hx0, hy0, ?_, ?_⟩, ?_⟩
    · ext p
      rw [vecKronecker_ones_cast_apply hg ha hx0 z p]
      let k : Fin g := ⟨(p : ℕ) / a, by rw [Nat.div_lt_iff_lt_mul ha, hx0]; exact p.isLt⟩
      let rem : ℕ := (p : ℕ) % a
      have hc := hconst_block k (rem * b) (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ ha) hb)
      have hk_lt : (k : ℕ) * a + rem < g * a := by
        have hdecomp : (k : ℕ) * a + rem = (p : ℕ) := by
          dsimp [k, rem]; rw [mul_comm, Nat.div_add_mod]
        rw [hdecomp, hx0]; exact p.isLt
      have hidx_p : (⟨(k : ℕ) * a + (rem * b) / b, by
          rw [Nat.mul_div_cancel _ hb, ← hx0]; exact hk_lt⟩ : Fin x.dim) = p := by
        ext; dsimp [k, rem]; rw [Nat.mul_div_cancel _ hb, mul_comm, Nat.div_add_mod]
      have hcp : x.vec p = z k := hidx_p ▸ hc
      rw [hcp]
    · ext q
      rw [vecKronecker_ones_cast_apply hg hb hy0 z q]
      let k : Fin g := ⟨(q : ℕ) / b, by rw [Nat.div_lt_iff_lt_mul hb, hy0]; exact q.isLt⟩
      let rem : ℕ := (q : ℕ) % b
      have hrem : rem < b := Nat.mod_lt _ hb
      have hk_bound : (k : ℕ) < g := k.isLt
      have hr : rem * a < a * b := by
        rw [mul_comm a b]; exact Nat.mul_lt_mul_of_pos_right hrem ha
      have hc := hconst_block k (rem * a) hr
      have heq := hblock_eq ((k : ℕ) * (a * b) + rem * a) (by
        have h1 : ((k : ℕ) + 1) * (a * b) ≤ g * (a * b) :=
          Nat.mul_le_mul_right (a * b) hk_bound
        linarith [show ((k : ℕ) + 1) * (a * b) = (k : ℕ) * (a * b) + a * b by ring])
      have hub : ((k : ℕ) * (a * b) + rem * a) / b = (k : ℕ) * a + (rem * a) / b := by
        rw [show (k : ℕ) * (a * b) + rem * a = b * ((k : ℕ) * a) + rem * a by ring,
          Nat.mul_add_div hb]
      have hua : ((k : ℕ) * (a * b) + rem * a) / a = (k : ℕ) * b + rem := by
        rw [show (k : ℕ) * (a * b) + rem * a = a * ((k : ℕ) * b + rem) by ring,
          Nat.mul_div_cancel_left _ ha]
      have hqeq : (⟨(k : ℕ) * b + rem, by
          have h1 : ((k : ℕ) + 1) * b ≤ g * b := Nat.mul_le_mul_right b hk_bound
          have hgb : (k : ℕ) * b + rem < g * b := by
            linarith [show ((k : ℕ) + 1) * b = (k : ℕ) * b + b by ring]
          rw [← hy0]; exact hgb⟩ : Fin y.dim) = q := by
        ext; dsimp [k, rem]; rw [mul_comm, Nat.div_add_mod]
      have hzk : z ⟨(q : ℕ) / ((y.dim : ℕ) / g),
          div_lt_of_dvd hg y.dim.pos (Nat.gcd_dvd_right x.dim y.dim) q⟩ = z k := by
        congr 1
      rw [hzk, ← hqeq, ← hc]; convert heq using 2 <;> ext <;> simp [hub, hua]
    · rintro z' ⟨hx', _, hzx', _⟩; ext k
      have hk := congr_fun hzx' ⟨(k : ℕ) * a, by nlinarith [k.isLt, hx0]⟩
      rw [vecKronecker_ones_cast_apply hg ha hx' z' _] at hk
      convert hk using 2; ext; exact (Nat.mul_div_cancel _ ha).symm
  · rintro ⟨z, ⟨hx, hy, hzx, hzy⟩, _⟩
    rw [crossDimEquiv_iff_exists_onesCol]
    let bp : ℕ+ := ⟨b, hb⟩
    let ap : ℕ+ := ⟨a, ha⟩
    have hbp : (bp : ℕ) = b := rfl
    have hap : (ap : ℕ) = a := rfl
    refine ⟨bp, ap, ?_, ?_⟩
    · calc (x.dim : ℕ) * (bp : ℕ) = (x.dim : ℕ) * b := by rw [hbp]
        _ = (g * a) * b := by rw [hx0]
        _ = (g * b) * a := by ring
        _ = (y.dim : ℕ) * a := by rw [hy0]
        _ = (y.dim : ℕ) * (ap : ℕ) := by rw [hap]
    · ext i
      have hi_lt : (i : ℕ) < (y.dim : ℕ) * (ap : ℕ) := i.isLt
      have hi_x : (i : ℕ) < (x.dim : ℕ) * (bp : ℕ) := by
        calc (i : ℕ) < (y.dim : ℕ) * (ap : ℕ) := hi_lt
          _ = (g * b) * a := by rw [hap, hy0]
          _ = (g * a) * b := by ring
          _ = (x.dim : ℕ) * (bp : ℕ) := by rw [hbp, hx0]
      have hL := congr_fun hzx ⟨(i : ℕ) / (bp : ℕ), (Nat.div_lt_iff_lt_mul bp.pos).mpr hi_x⟩
      have hR := congr_fun hzy ⟨(i : ℕ) / (ap : ℕ), (Nat.div_lt_iff_lt_mul ap.pos).mpr hi_lt⟩
      rw [vecKronecker_ones_cast_apply hg ha hx z _] at hL
      rw [vecKronecker_ones_cast_apply hg hb hy z _] at hR
      rw [vecKronecker_ones_apply x.dim.pos bp.pos x.vec _,
        vecKronecker_ones_apply y.dim.pos ap.pos y.vec _]
      change x.vec ⟨(i : ℕ) / (bp : ℕ), _⟩ = y.vec ⟨(i : ℕ) / (ap : ℕ), _⟩
      rw [← hL, ← hR]; congr 1; ext
      simp only [Nat.div_div_eq_div_mul, hbp, hap]; congr 1; dsimp [a, b]; ring

private def IsBlockConstant (x : CrossDimVec) (d : ℕ) : Prop :=
  d ∣ x.dim ∧ ∀ i j : Fin x.dim,
    (i : ℕ) / ((x.dim : ℕ) / d) = (j : ℕ) / ((x.dim : ℕ) / d) → x.vec i = x.vec j

private lemma exists_pos_isBlockConstant (x : CrossDimVec) :
    ∃ d : ℕ, 0 < d ∧ IsBlockConstant x d := by
  refine ⟨x.dim, x.dim.pos, dvd_rfl, fun i j hij ↦ ?_⟩
  rw [Nat.div_self x.dim.pos, Nat.div_one, Nat.div_one] at hij; exact congrArg x.vec (Fin.ext hij)

/-- Minimal positive coordinate dimension among all vectors equivalent to `x`. -/
noncomputable def minDim (x : CrossDimVec) : ℕ+ := by
  classical
  exact ⟨Nat.find (exists_pos_isBlockConstant x), (Nat.find_spec (exists_pos_isBlockConstant x)).1⟩

private lemma minDim_isBlockConstant (x : CrossDimVec) : IsBlockConstant x (minDim x) := by
  classical
  exact (Nat.find_spec (exists_pos_isBlockConstant x)).2

private lemma minDim_le_of_isBlockConstant {x : CrossDimVec} {d : ℕ}
    (hd : 0 < d) (hbc : IsBlockConstant x d) : (minDim x : ℕ) ≤ d := by
  classical
  exact Nat.find_min' (exists_pos_isBlockConstant x) ⟨hd, hbc⟩

/-- The minimal dimension `CrossDimensional.minDim x` divides `x.dim`. -/
theorem minDim_dvd_dim (x : CrossDimVec) : (minDim x : ℕ) ∣ x.dim :=
  (minDim_isBlockConstant x).1

/-- Canonical minimal-dimension representative of `x : CrossDimVec` in dimension `minDim x`. -/
@[expose]
noncomputable def minimalRep (x : CrossDimVec) : CrossDimVec where
  dim := minDim x
  vec k := x.vec ⟨(k : ℕ) * ((x.dim : ℕ) / minDim x), by
    calc (k : ℕ) * ((x.dim : ℕ) / minDim x) < (minDim x : ℕ) * ((x.dim : ℕ) / minDim x) :=
          Nat.mul_lt_mul_of_pos_right k.isLt
            (Nat.div_pos (Nat.le_of_dvd x.dim.pos (minDim_dvd_dim x)) (minDim x).pos)
      _ = x.dim := Nat.mul_div_cancel' (minDim_dvd_dim x)⟩

/-- Definitional expansion of `CrossDimensional.minimalRep`. -/
theorem minimalRep_def (x : CrossDimVec) :
    minimalRep x =
      { dim := minDim x
        vec := fun k ↦ x.vec ⟨(k : ℕ) * ((x.dim : ℕ) / minDim x), by
          calc (k : ℕ) * ((x.dim : ℕ) / minDim x) < (minDim x : ℕ) * ((x.dim : ℕ) / minDim x) :=
                Nat.mul_lt_mul_of_pos_right k.isLt
                  (Nat.div_pos (Nat.le_of_dvd x.dim.pos (minDim_dvd_dim x)) (minDim x).pos)
            _ = x.dim := Nat.mul_div_cancel' (minDim_dvd_dim x)⟩ } := rfl

/-- Every vector `x : CrossDimVec` is equivalent to its canonical minimal representative
`CrossDimensional.minimalRep x`. -/
theorem crossDimEquiv_minimalRep (x : CrossDimVec) : CrossDimEquiv x (minimalRep x) := by
  dsimp [minimalRep]
  have hspec := minDim_isBlockConstant x
  let q : ℕ := (x.dim : ℕ) / minDim x
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd x.dim.pos hspec.1) (minDim x).pos
  have hmul : (minDim x : ℕ) * q = x.dim := Nat.mul_div_cancel' hspec.1
  let qp : ℕ+ := ⟨q, hq⟩
  have hdim_eq : (x.dim : ℕ) * (1 : ℕ+) = (minDim x : ℕ) * (qp : ℕ+) := by
    change (x.dim : ℕ) * 1 = (minDim x : ℕ) * q; rw [mul_one, hmul]
  rw [crossDimEquiv_iff_exists_onesCol]
  refine ⟨1, qp, hdim_eq, ?_⟩
  ext i
  rw [Matrix.vecKronecker_apply, Matrix.vecKronecker_apply]
  simp only [mul_one]
  refine hspec.2 _ _ ?_
  dsimp only
  rw [finProdFinEquiv_symm_fst_val, finProdFinEquiv_symm_fst_val, Fin.val_cast]
  have hqp : (qp : ℕ) = q := rfl
  simp only [hqp]
  change (i : ℕ) / 1 / q = (((i : ℕ) / q) * q) / q
  rw [Nat.div_one, Nat.mul_div_cancel _ hq]

/-- The minimal dimension `CrossDimensional.minDim x` divides `y.dim` for any vector `y`
equivalent to `x`. -/
theorem minDim_dvd_of_crossDimEquiv {x y : CrossDimVec} (h : CrossDimEquiv x y) :
    (minDim x : ℕ) ∣ y.dim := by
  have hmy : CrossDimEquiv (minimalRep x) y :=
    crossDimEquiv_trans (crossDimEquiv_symm (crossDimEquiv_minimalRep x)) h
  obtain ⟨z, ⟨hgm, _, hzm, _⟩, _⟩ := (crossDimEquiv_iff_gcd_rep (minimalRep x) y).mp hmy
  let g : ℕ := Nat.gcd (minimalRep x).dim y.dim
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y.dim (minimalRep x).dim.pos
  have hspec := minDim_isBlockConstant x
  let a : ℕ := ((minimalRep x).dim : ℕ) / g
  have ha : 0 < a := Nat.div_pos (Nat.gcd_le_left y.dim (minimalRep x).dim.pos) hg
  let q : ℕ := (x.dim : ℕ) / (minimalRep x).dim
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd x.dim.pos hspec.1) (minimalRep x).dim.pos
  have hdiv_g : (x.dim : ℕ) / g = a * q := by
    have hmul : g * (a * q) = x.dim := by
      calc g * (a * q) = (g * a) * q := by ring
        _ = ((minimalRep x).dim : ℕ) * q := by rw [hgm]
        _ = x.dim := Nat.mul_div_cancel' hspec.1
    rw [← hmul, Nat.mul_div_cancel_left _ hg]
  have hbc : IsBlockConstant x g := by
    refine ⟨(Nat.gcd_dvd_left _ _).trans hspec.1, fun i j hij ↦ ?_⟩
    rw [hdiv_g, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hij
    have hi_lt : (i : ℕ) / q < (minimalRep x).dim :=
      div_lt_of_dvd (minimalRep x).dim.pos x.dim.pos hspec.1 i
    have hj_lt : (j : ℕ) / q < (minimalRep x).dim :=
      div_lt_of_dvd (minimalRep x).dim.pos x.dim.pos hspec.1 j
    have hzi := congr_fun hzm ⟨(i : ℕ) / q, hi_lt⟩
    have hzj := congr_fun hzm ⟨(j : ℕ) / q, hj_lt⟩
    rw [vecKronecker_ones_cast_apply hg ha hgm z _] at hzi hzj
    have hij' : ((i : ℕ) / q) / a = ((j : ℕ) / q) / a := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm q a]
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at hij
    have hidx : (⟨((i : ℕ) / q) / a, by rw [Nat.div_lt_iff_lt_mul ha, hgm]; exact hi_lt⟩ : Fin g) =
        ⟨((j : ℕ) / q) / a, by rw [Nat.div_lt_iff_lt_mul ha, hgm]; exact hj_lt⟩ := Fin.ext hij'
    have hmeq : (minimalRep x).vec ⟨(i : ℕ) / q, hi_lt⟩ =
        (minimalRep x).vec ⟨(j : ℕ) / q, hj_lt⟩ := by
      rw [← hzi, ← hzj]; congr 1
    dsimp [minimalRep] at hmeq
    refine (hspec.2 i _ ?_).trans (hmeq.trans (hspec.2 _ j ?_))
    · change ((i : ℕ) / q) = (((i : ℕ) / q) * q) / q
      exact (Nat.mul_div_cancel _ hq).symm
    · change (((j : ℕ) / q) * q) / q = (j : ℕ) / q
      exact Nat.mul_div_cancel _ hq
  have heq : g = minDim x := le_antisymm (Nat.gcd_le_left y.dim (minDim x).pos)
    (minDim_le_of_isBlockConstant hg hbc)
  rw [← heq]; exact Nat.gcd_dvd_right _ _

/-- Equivalent vectors have identical canonical minimal representatives. -/
theorem minimalRep_congr {x y : CrossDimVec} (h : CrossDimEquiv x y) :
    minimalRep x = minimalRep y := by
  have hd1 : (minDim x : ℕ) ∣ minDim y :=
    minDim_dvd_of_crossDimEquiv (crossDimEquiv_trans h (crossDimEquiv_minimalRep y))
  have hd2 : (minDim y : ℕ) ∣ minDim x :=
    minDim_dvd_of_crossDimEquiv
      (crossDimEquiv_trans (crossDimEquiv_symm h) (crossDimEquiv_minimalRep x))
  have hdim : (minimalRep x).dim = (minimalRep y).dim := PNat.eq (Nat.dvd_antisymm hd1 hd2)
  have heq : CrossDimEquiv (minimalRep x) (minimalRep y) :=
    crossDimEquiv_trans (crossDimEquiv_symm (crossDimEquiv_minimalRep x))
      (crossDimEquiv_trans h (crossDimEquiv_minimalRep y))
  obtain ⟨p, q, hpq, hvec⟩ :=
    (crossDimEquiv_iff_exists_onesCol (minimalRep x) (minimalRep y)).mp heq
  have hpq' : (p : ℕ) = q := by
    rw [congrArg PNat.val hdim] at hpq
    exact Nat.eq_of_mul_eq_mul_left (minimalRep y).dim.pos hpq
  have hveq : ∀ i : Fin (minimalRep y).dim,
      (minimalRep x).vec (Fin.cast (congrArg PNat.val hdim.symm) i) = (minimalRep y).vec i := by
    intro i
    have hsub := congr_fun hvec ⟨(i : ℕ) * q, by nlinarith [i.isLt, q.pos]⟩
    rw [vecKronecker_ones_cast_apply (minimalRep x).dim.pos p.pos hpq (minimalRep x).vec _] at hsub
    rw [vecKronecker_ones_apply (minimalRep y).dim.pos q.pos (minimalRep y).vec _] at hsub
    have hdiv_x :
        ((i : ℕ) * q) / (((minimalRep y).dim : ℕ) * q / (minimalRep x).dim) = (i : ℕ) := by
      rw [congrArg PNat.val hdim, Nat.mul_div_cancel_left _ (minimalRep y).dim.pos,
        Nat.mul_div_cancel _ q.pos]
    convert hsub using 2
    · ext; simp [hdiv_x]
    · ext; simp [Nat.mul_div_cancel _ q.pos]
  rcases hmx_def : minimalRep x with ⟨dx, vx⟩
  rcases hmy_def : minimalRep y with ⟨dy, vy⟩
  have hdx : dx = dy := (congrArg CrossDimVec.dim hmx_def).symm.trans
    (hdim.trans (congrArg CrossDimVec.dim hmy_def))
  subst hdx
  congr 1; ext i
  have hx_i :
      vx i = (minimalRep x).vec
        (Fin.cast (congrArg PNat.val (congrArg CrossDimVec.dim hmx_def.symm)) i) := by
    cases hmx_def; rfl
  have hy_i :
      vy i = (minimalRep y).vec
        (Fin.cast (congrArg PNat.val (congrArg CrossDimVec.dim hmy_def.symm)) i) := by
    cases hmy_def; rfl
  rw [hx_i, hy_i, ← hveq]; congr 1

/-! ### 5. Quotient real Hilbert space `CrossDimQuotient` and canonical embeddings -/

/-- Quotient space `CrossDimQuotient := Quotient crossDimSetoid` identifying variable-dimension
real vectors up to right Kronecker products with constant-one vectors. -/
@[expose] def CrossDimQuotient : Type := Quotient crossDimSetoid

/-- Canonical projection from `CrossDimVec` to `CrossDimQuotient`. -/
@[expose] def CrossDimQuotient.mk (x : CrossDimVec) : CrossDimQuotient :=
  Quotient.mk crossDimSetoid x

/-- Definitional expansion of `CrossDimensional.CrossDimQuotient.mk`. -/
theorem CrossDimQuotient.mk_def (x : CrossDimVec) :
    CrossDimQuotient.mk x = Quotient.mk crossDimSetoid x := by rfl

/-- Equality of two elements in `CrossDimQuotient` characterizes `CrossDimEquiv` on
representatives. -/
@[simp, grind =]
theorem CrossDimQuotient.mk_eq_mk {x y : CrossDimVec} :
    CrossDimQuotient.mk x = CrossDimQuotient.mk y ↔ CrossDimEquiv x y := Quotient.eq'

/-- Induction principle for `CrossDimQuotient` along `CrossDimQuotient.mk`. -/
@[elab_as_elim]
theorem CrossDimQuotient.ind {motive : CrossDimQuotient → Prop}
    (h : ∀ x, motive (CrossDimQuotient.mk x)) (q : CrossDimQuotient) : motive q :=
  Quotient.ind h q

section QuotientAlgebra

private lemma crossDimInner_eq_of_equiv_left {x₁ x₂ y : CrossDimVec} (h : CrossDimEquiv x₁ x₂) :
    crossDimInner x₁ y = crossDimInner x₂ y := by
  have hsub : crossDimInner x₁ y - crossDimInner x₂ y = crossDimInner (crossDimSub x₁ x₂) y := by
    rw [crossDimSub_def, crossDimInner_add_left, crossDimInner_neg_left]; ring
  have habs : |crossDimInner (crossDimSub x₁ x₂) y| ≤ 0 := by
    have hcs := abs_crossDimInner_le (crossDimSub x₁ x₂) y
    have hd : crossDimNorm (crossDimSub x₁ x₂) = 0 := h
    rw [hd, zero_mul] at hcs; exact hcs
  linarith [abs_nonpos_iff.mp habs]

/-- Congruence of `CrossDimensional.crossDimInner` under `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimInner_congr {x₁ x₂ y₁ y₂ : CrossDimVec}
    (hx : CrossDimEquiv x₁ x₂) (hy : CrossDimEquiv y₁ y₂) :
    crossDimInner x₁ y₁ = crossDimInner x₂ y₂ :=
  (crossDimInner_eq_of_equiv_left hx).trans ((crossDimInner_symm x₂ y₁).trans
    ((crossDimInner_eq_of_equiv_left hy).trans (crossDimInner_symm y₂ x₂)))

/-- Congruence of `CrossDimensional.crossDimAdd` under `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimAdd_congr {x₁ x₂ y₁ y₂ : CrossDimVec}
    (hx : CrossDimEquiv x₁ x₂) (hy : CrossDimEquiv y₁ y₂) :
    CrossDimEquiv (crossDimAdd x₁ y₁) (crossDimAdd x₂ y₂) := by
  rw [crossDimEquiv_def, crossDimDist_def]
  have heq : crossDimNorm (crossDimSub (crossDimAdd x₁ y₁) (crossDimAdd x₂ y₂)) =
      crossDimNorm (crossDimAdd (crossDimSub x₁ x₂) (crossDimSub y₁ y₂)) := by
    rw [crossDimNorm_def, crossDimNorm_def]; congr 1
    simp only [crossDimSub_def, crossDimInner_add_left, crossDimInner_add_right,
      crossDimInner_neg_left, crossDimInner_neg_right]; ring
  rw [heq]
  have hle := crossDimNorm_add_le (crossDimSub x₁ x₂) (crossDimSub y₁ y₂)
  have hx0 : crossDimNorm (crossDimSub x₁ x₂) = 0 := hx
  have hy0 : crossDimNorm (crossDimSub y₁ y₂) = 0 := hy
  linarith [crossDimNorm_nonneg (crossDimAdd (crossDimSub x₁ x₂) (crossDimSub y₁ y₂))]

/-- Congruence of `CrossDimensional.crossDimNeg` under `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimNeg_congr {x y : CrossDimVec} (h : CrossDimEquiv x y) :
    CrossDimEquiv (crossDimNeg x) (crossDimNeg y) := by
  rw [crossDimEquiv_def, crossDimDist_def] at h ⊢
  have heq : crossDimNorm (crossDimSub (crossDimNeg x) (crossDimNeg y)) =
      crossDimNorm (crossDimSub x y) := by
    rw [crossDimNorm_def, crossDimNorm_def]; congr 1
    simp only [crossDimSub_def, crossDimInner_add_left, crossDimInner_add_right,
      crossDimInner_neg_left, crossDimInner_neg_right]; ring
  rw [heq, h]

/-- Congruence of `CrossDimensional.crossDimSmul` under `CrossDimensional.CrossDimEquiv`. -/
theorem crossDimSmul_congr (c : ℝ) {x y : CrossDimVec} (h : CrossDimEquiv x y) :
    CrossDimEquiv (crossDimSmul c x) (crossDimSmul c y) := by
  rw [crossDimEquiv_def, crossDimDist_def] at h ⊢
  have heq : crossDimNorm (crossDimSub (crossDimSmul c x) (crossDimSmul c y)) =
      |c| * crossDimNorm (crossDimSub x y) := by
    rw [← crossDimNorm_smul c (crossDimSub x y), crossDimNorm_def, crossDimNorm_def]; congr 1
    simp only [crossDimSub_def, crossDimInner_add_left, crossDimInner_add_right,
      crossDimInner_neg_left, crossDimInner_neg_right, crossDimInner_smul_left,
      crossDimInner_smul_right]; ring
  rw [heq, h, mul_zero]

/-- Zero element of `CrossDimQuotient` represented by `0 ∈ ℝ¹`. -/
noncomputable instance instZeroCrossDimQuotient : Zero CrossDimQuotient where
  zero := CrossDimQuotient.mk ⟨1, 0⟩

/-- Addition on `CrossDimQuotient` induced by `CrossDimensional.crossDimAdd`. -/
noncomputable instance instAddCrossDimQuotient : Add CrossDimQuotient where
  add := Quotient.lift₂ (fun x y ↦ CrossDimQuotient.mk (crossDimAdd x y))
    fun _ _ _ _ hx hy ↦ CrossDimQuotient.mk_eq_mk.mpr (crossDimAdd_congr hx hy)

/-- Negation on `CrossDimQuotient` induced by `CrossDimensional.crossDimNeg`. -/
noncomputable instance instNegCrossDimQuotient : Neg CrossDimQuotient where
  neg := Quotient.lift (fun x ↦ CrossDimQuotient.mk (crossDimNeg x))
    fun _ _ h ↦ CrossDimQuotient.mk_eq_mk.mpr (crossDimNeg_congr h)

/-- Subtraction on `CrossDimQuotient` induced by `CrossDimensional.crossDimSub`. -/
noncomputable instance instSubCrossDimQuotient : Sub CrossDimQuotient where
  sub := Quotient.lift₂ (fun x y ↦ CrossDimQuotient.mk (crossDimSub x y))
    fun _ _ _ _ hx hy ↦ by
      rw [crossDimSub_def, crossDimSub_def]
      exact CrossDimQuotient.mk_eq_mk.mpr (crossDimAdd_congr hx (crossDimNeg_congr hy))

/-- Real scalar multiplication on `CrossDimQuotient` induced by
`CrossDimensional.crossDimSmul`. -/
noncomputable instance instSMulRealCrossDimQuotient : SMul ℝ CrossDimQuotient where
  smul c := Quotient.lift (fun x ↦ CrossDimQuotient.mk (crossDimSmul c x))
    fun _ _ h ↦ CrossDimQuotient.mk_eq_mk.mpr (crossDimSmul_congr c h)

/-- Left orthogonality of the canonical zero representative `⟨1, 0⟩`. -/
theorem crossDimInner_zero_left (w : CrossDimVec) : crossDimInner ⟨1, 0⟩ w = 0 := by
  have h00 : crossDimInner ⟨1, 0⟩ ⟨1, 0⟩ = 0 := by
    rw [crossDimInner_self_eq_norm_sq]
    have hs : ∑ i : Fin (1 : ℕ+), (0 : Fin (1 : ℕ+) → ℝ) i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hs, mul_zero]
  have hcs := abs_crossDimInner_le ⟨1, 0⟩ w
  rw [crossDimNorm_def, h00, Real.sqrt_zero, zero_mul] at hcs
  exact abs_eq_zero.mp (le_antisymm hcs (abs_nonneg _))

/-- Commutative additive group structure on `CrossDimQuotient`. -/
noncomputable instance instAddCommGroupCrossDimQuotient :
    AddCommGroup CrossDimQuotient where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      simp only [crossDimInner_add_left, add_assoc]
  zero_add a := Quotient.inductionOn a fun _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      rw [crossDimInner_add_left, crossDimInner_zero_left, zero_add]
  add_zero a := Quotient.inductionOn a fun _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      rw [crossDimInner_add_left, crossDimInner_zero_left, add_zero]
  neg_add_cancel a := Quotient.inductionOn a fun x ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      rw [crossDimInner_add_left, crossDimInner_neg_left, crossDimInner_zero_left]; ring
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      simp only [crossDimInner_add_left, add_comm]
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b fun x y ↦
    congrArg CrossDimQuotient.mk (crossDimSub_def x y)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real module structure on `CrossDimQuotient`. -/
noncomputable instance instModuleRealCrossDimQuotient : Module ℝ CrossDimQuotient where
  one_smul a := Quotient.inductionOn a fun _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      rw [crossDimInner_smul_left, one_mul]
  mul_smul r s a := Quotient.inductionOn a fun _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      simp only [crossDimInner_smul_left, mul_assoc]
  smul_zero r := CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
    rw [crossDimInner_smul_left, crossDimInner_zero_left, mul_zero]
  smul_add r a b := Quotient.inductionOn₂ a b fun _ _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      simp only [crossDimInner_smul_left, crossDimInner_add_left, mul_add]
  add_smul r s a := Quotient.inductionOn a fun _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      simp only [crossDimInner_smul_left, crossDimInner_add_left, add_mul]
  zero_smul a := Quotient.inductionOn a fun _ ↦
    CrossDimQuotient.mk_eq_mk.mpr <| crossDimEquiv_of_inner_eq _ _ fun _ ↦ by
      rw [crossDimInner_smul_left, zero_mul, crossDimInner_zero_left]

/-- Inner product space core on `CrossDimQuotient` induced by `CrossDimensional.crossDimInner`. -/
@[instance_reducible]
noncomputable def crossDimQuotientCore : InnerProductSpace.Core ℝ CrossDimQuotient where
  inner := Quotient.lift₂ crossDimInner fun _ _ _ _ hx hy ↦ crossDimInner_congr hx hy
  conj_inner_symm x y := Quotient.inductionOn₂ x y fun a b ↦ by
    simp only [RCLike.conj_to_real]; exact crossDimInner_symm b a
  re_inner_nonneg x := Quotient.inductionOn x fun a ↦ crossDimInner_nonneg a
  add_left x y z := Quotient.inductionOn₃ x y z fun a b c ↦ by
    change crossDimInner (crossDimAdd a b) c = crossDimInner a c + crossDimInner b c
    exact crossDimInner_add_left a b c
  smul_left x y r := Quotient.inductionOn₂ x y fun a b ↦ by
    simp only [RCLike.conj_to_real]
    change crossDimInner (crossDimSmul r a) b = r * crossDimInner a b
    exact crossDimInner_smul_left r a b
  definite x hx := by
    refine Quotient.inductionOn x (fun a ha ↦ ?_) hx
    change CrossDimQuotient.mk a = CrossDimQuotient.mk ⟨1, 0⟩
    rw [CrossDimQuotient.mk_eq_mk]
    refine crossDimEquiv_of_inner_eq a ⟨1, 0⟩ fun w ↦ ?_
    rw [crossDimInner_zero_left]
    have h00 : crossDimInner a a = 0 := ha
    have hcs := abs_crossDimInner_le a w
    rw [crossDimNorm_def, h00, Real.sqrt_zero, zero_mul] at hcs
    exact abs_eq_zero.mp (le_antisymm hcs (abs_nonneg _))

/-- Canonical normed commutative additive group structure on `CrossDimQuotient`. -/
noncomputable instance instNormedAddCommGroupCrossDimQuotient :
    NormedAddCommGroup CrossDimQuotient :=
  crossDimQuotientCore.toNormedAddCommGroup

/-- Canonical real inner product space structure on `CrossDimQuotient`. -/
noncomputable instance instInnerProductSpaceCrossDimQuotient :
    InnerProductSpace ℝ CrossDimQuotient :=
  InnerProductSpace.ofCore crossDimQuotientCore.toCore

private lemma continuous_line_segment (x y : CrossDimQuotient) :
    Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y) := by
  refine Metric.continuous_iff.mpr fun t ε hε ↦ ?_
  let C : ℝ := ‖y - x‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun s hs ↦ ?_⟩
  have hdiff :
      ((1 - (s : ℝ)) • x + (s : ℝ) • y) - ((1 - (t : ℝ)) • x + (t : ℝ) • y) =
        ((s : ℝ) - (t : ℝ)) • (y - x) := by
    rw [sub_smul, sub_smul, one_smul, smul_sub, sub_smul, sub_smul]; abel
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
  have hst : |(s : ℝ) - (t : ℝ)| < ε / C := by simpa [Subtype.dist_eq, Real.dist_eq] using hs
  calc |(s : ℝ) - (t : ℝ)| * ‖y - x‖
      ≤ |(s : ℝ) - (t : ℝ)| * C := by
        gcongr; linarith [norm_nonneg (y - x)]
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hst hC
    _ = ε := div_mul_cancel₀ ε hC.ne'

/-- `CrossDimQuotient` is path-connected as a real normed vector space. -/
instance instPathConnectedSpaceCrossDimQuotient :
    PathConnectedSpace CrossDimQuotient where
  nonempty := ⟨0⟩
  joined x y := ⟨{
    toFun := fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y
    continuous_toFun := continuous_line_segment x y
    source' := by simp
    target' := by simp }⟩

/-- Explicit straight-line path between any two points in `CrossDimQuotient`. -/
theorem exists_line_path (x y : CrossDimQuotient) :
    ∃ γ : Path x y, ∀ t : unitInterval, γ t = (1 - (t : ℝ)) • x + (t : ℝ) • y :=
  ⟨{ toFun := fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y
     continuous_toFun := continuous_line_segment x y
     source' := by simp
     target' := by simp }, fun _ ↦ by simp⟩

end QuotientAlgebra

/-- Canonical embedding of `Fin n → ℝ` into `CrossDimQuotient`. -/
def embed (n : ℕ+) (x : Fin n → ℝ) : CrossDimQuotient := CrossDimQuotient.mk ⟨n, x⟩

/-- Definitional expansion of `CrossDimensional.embed`. -/
theorem embed_def (n : ℕ+) (x : Fin n → ℝ) : embed n x = CrossDimQuotient.mk ⟨n, x⟩ := by rfl

/-- Inner product of two embedded vectors in `Fin n → ℝ` equals `(1 / n) * dotProduct x y`. -/
theorem inner_embed_eq (n : ℕ+) (x y : Fin n → ℝ) :
    ⟪embed n x, embed n y⟫_ℝ = (1 / (n : ℝ)) * dotProduct x y :=
  crossDimInner_same_dim n x y

/-- Norm of `embed n x` in `CrossDimQuotient` equals `(1 / Real.sqrt n)` times the Euclidean norm
of `x`. -/
theorem norm_embed_eq (n : ℕ+) (x : Fin n → ℝ) :
    ‖embed n x‖ = (1 / Real.sqrt n) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖ := by
  have h1 :
      ‖embed n x‖ ^ 2 = ((1 / Real.sqrt n) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_embed_eq, mul_pow, div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq, div_eq_mul_inv]
  have h2 : 0 ≤ (1 / Real.sqrt n) * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖ := by positivity
  nlinarith [norm_nonneg (embed n x)]

/-- Distance between `embed n x` and `embed n y` in `CrossDimQuotient` equals
`(1 / Real.sqrt n)` times their Euclidean distance on `Fin n → ℝ`. -/
theorem dist_embed_eq (n : ℕ+) (x y : Fin n → ℝ) :
    dist (embed n x) (embed n y) =
      (1 / Real.sqrt n) *
        dist ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
          ((EuclideanSpace.equiv (Fin n) ℝ).symm y) := by
  have hsub : embed n x - embed n y = embed n (x - y) :=
    Quotient.sound (crossDimEquiv_sub_same_dim n x y)
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_embed_eq, ← map_sub]

/-- Injectivity of the canonical embedding `CrossDimensional.embed n` for every `n : ℕ+`. -/
theorem embed_injective (n : ℕ+) : Function.Injective (embed n) := by
  intro x y hxy
  have hd : dist (embed n x) (embed n y) = 0 := by rw [hxy, dist_self]
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.pos)
  rw [dist_embed_eq, mul_eq_zero, one_div, inv_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg _),
    or_iff_right hn0, dist_eq_zero] at hd
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.injective hd

/-- Embedded `n`-dimensional subspace `Ω_n = Set.range (embed n)` inside `CrossDimQuotient`. -/
abbrev subspaceOmega (n : ℕ+) : Set CrossDimQuotient := Set.range (embed n)

/-- Canonical homeomorphism between `Fin n → ℝ` and `subspaceOmega n ⊆ CrossDimQuotient`. -/
@[expose]
noncomputable def homeomorphSubspaceOmega (n : ℕ+) : (Fin n → ℝ) ≃ₜ subspaceOmega n where
  toEquiv := Equiv.ofInjective (embed n) (embed_injective n)
  continuous_toFun := by
    rw [continuous_induced_rng]
    let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
    have hcomp :
        (Subtype.val ∘ (Equiv.ofInjective (embed n) (embed_injective n)).toFun) =
          (fun u : EuclideanSpace ℝ (Fin n) ↦ embed n (e.symm u)) ∘ e := by
      ext x; rfl
    rw [hcomp]
    refine Continuous.comp ?_ (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
    refine (Metric.continuous_iff (α := EuclideanSpace ℝ (Fin n)) (β := CrossDimQuotient)).mpr
      fun u ε hε ↦ ?_
    have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.pos)
    refine ⟨ε * Real.sqrt n, mul_pos hε hsqpos, fun v hv ↦ ?_⟩
    rw [dist_embed_eq]
    change (1 / Real.sqrt n) * dist v u < ε
    calc (1 / Real.sqrt n) * dist v u
        < (1 / Real.sqrt n) * (ε * Real.sqrt n) :=
          mul_lt_mul_of_pos_left hv (one_div_pos.mpr hsqpos)
      _ = ε := by field_simp [hsqpos.ne']
  continuous_invFun := by
    let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
    have hcomp :
        (Equiv.ofInjective (embed n) (embed_injective n)).invFun =
          e.symm ∘ (fun z : subspaceOmega n ↦
            e ((Equiv.ofInjective (embed n) (embed_injective n)).symm z)) := by
      ext z; rfl
    rw [hcomp]
    have hesymm_cont : Continuous e.symm := (EuclideanSpace.equiv (Fin n) ℝ).continuous
    refine hesymm_cont.comp
      ((Metric.continuous_iff (α := subspaceOmega n) (β := EuclideanSpace ℝ (Fin n))).mpr
        fun z ε hε ↦ ?_)
    have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.pos)
    refine ⟨ε / Real.sqrt n, div_pos hε hsqpos, fun w hw ↦ ?_⟩
    have hzw :
        dist (embed n ((Equiv.ofInjective (embed n) (embed_injective n)).symm w))
          (embed n ((Equiv.ofInjective (embed n) (embed_injective n)).symm z)) <
            ε / Real.sqrt n := by
      have hw' : dist (w : CrossDimQuotient) (z : CrossDimQuotient) < ε / Real.sqrt n := hw
      have hw_eq :
          (w : CrossDimQuotient) =
            embed n ((Equiv.ofInjective (embed n) (embed_injective n)).symm w) :=
        (congrArg Subtype.val
          ((Equiv.ofInjective (embed n) (embed_injective n)).apply_symm_apply w)).symm
      have hz_eq :
          (z : CrossDimQuotient) =
            embed n ((Equiv.ofInjective (embed n) (embed_injective n)).symm z) :=
        (congrArg Subtype.val
          ((Equiv.ofInjective (embed n) (embed_injective n)).apply_symm_apply z)).symm
      rwa [← hw_eq, ← hz_eq]
    rw [dist_embed_eq] at hzw
    calc dist (e ((Equiv.ofInjective (embed n) (embed_injective n)).symm w))
          (e ((Equiv.ofInjective (embed n) (embed_injective n)).symm z))
        = Real.sqrt n * ((1 / Real.sqrt n) *
            dist (e ((Equiv.ofInjective (embed n) (embed_injective n)).symm w))
              (e ((Equiv.ofInjective (embed n) (embed_injective n)).symm z))) := by
          field_simp [hsqpos.ne']
      _ < Real.sqrt n * (ε / Real.sqrt n) := mul_lt_mul_of_pos_left hzw hsqpos
      _ = ε := by field_simp [hsqpos.ne']

/-! ### 6. Cross-dimensional projection and low-dimensional witnesses -/

/-- Orthogonal projection of a variable-dimension vector `ξ : CrossDimVec` onto `Fin m → ℝ`
computed by averaging blocks of length `Nat.lcm m ξ.dim / m` in the lifted vector of dimension
`Nat.lcm m ξ.dim`. -/
noncomputable def crossDimProjVec (m : ℕ+) (ξ : CrossDimVec) : Fin m → ℝ :=
  fun i : Fin m ↦
    ((m : ℝ) / (Nat.lcm m ξ.dim : ℝ)) *
      ∑ r : Fin (Nat.lcm m ξ.dim / m),
        Matrix.vecKronecker ξ.vec
          (fun _ : Fin (Nat.lcm m ξ.dim / ξ.dim) ↦ (1 : ℝ))
          (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right m ξ.dim)).symm
            ⟨(i : ℕ) * (Nat.lcm m ξ.dim / m) + (r : ℕ), by
              have hmul : (m : ℕ) * (Nat.lcm m ξ.dim / m) = Nat.lcm m ξ.dim :=
                Nat.mul_div_cancel' (Nat.dvd_lcm_left m ξ.dim)
              nlinarith [i.isLt, r.isLt]⟩)

/-- Definitional expansion of `CrossDimensional.crossDimProjVec`. -/
theorem crossDimProjVec_def (m : ℕ+) (ξ : CrossDimVec) :
    crossDimProjVec m ξ =
      fun i : Fin m ↦
        ((m : ℝ) / (Nat.lcm m ξ.dim : ℝ)) *
          ∑ r : Fin (Nat.lcm m ξ.dim / m),
            Matrix.vecKronecker ξ.vec
              (fun _ : Fin (Nat.lcm m ξ.dim / ξ.dim) ↦ (1 : ℝ))
              (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right m ξ.dim)).symm
                ⟨(i : ℕ) * (Nat.lcm m ξ.dim / m) + (r : ℕ), by
                  have hmul : (m : ℕ) * (Nat.lcm m ξ.dim / m) = Nat.lcm m ξ.dim :=
                    Nat.mul_div_cancel' (Nat.dvd_lcm_left m ξ.dim)
                  nlinarith [i.isLt, r.isLt]⟩) := by rfl

/-- Orthogonality of the residual `ξ - ⟨m, crossDimProjVec m ξ⟩` to every vector `⟨m, x₀⟩` of
dimension `m`. -/
theorem crossDimInner_sub_projVec_eq_zero (m : ℕ+) (ξ : CrossDimVec) (x₀ : Fin m → ℝ) :
    crossDimInner (crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩) ⟨m, x₀⟩ = 0 := by
  let T : ℕ+ := ⟨Nat.lcm ξ.dim m, Nat.lcm_pos ξ.dim.pos m.pos⟩
  have hT_eq : (T : ℕ) = Nat.lcm m ξ.dim := Nat.lcm_comm ξ.dim m
  have hxT : (ξ.dim : ℕ) ∣ T := Nat.dvd_lcm_left ξ.dim m
  have hmT : (m : ℕ) ∣ T := Nat.dvd_lcm_right ξ.dim m
  have hsubT : ((crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩).dim : ℕ) ∣ T := Nat.lcm_dvd hxT hmT
  rw [crossDimInner_eq_liftAt (crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩) ⟨m, x₀⟩ T hsubT hmT]
  set k : ℕ := (T : ℕ) / m
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd T.pos hmT) m.pos
  have hmk : (m : ℕ) * k = T := Nat.mul_div_cancel' hmT
  let e : Fin m × Fin k ≃ Fin T := finProdFinEquiv.trans (finCongr hmk)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hzero_sum :
      ∑ i : Fin m, ∑ r : Fin k,
        liftAt (crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩) T hsubT (e (i, r)) *
          liftAt ⟨m, x₀⟩ T hmT (e (i, r)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have he_val (r : Fin k) : ((e (i, r) : Fin T) : ℕ) = (i : ℕ) * k + (r : ℕ) := by
      dsimp [e, finProdFinEquiv]; ring
    have hdiv_k (r : Fin k) : ((e (i, r) : Fin T) : ℕ) / k = (i : ℕ) := by
      rw [he_val, mul_comm (i : ℕ) k, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
    have hterm (r : Fin k) :
        liftAt (crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩) T hsubT (e (i, r)) *
          liftAt ⟨m, x₀⟩ T hmT (e (i, r)) =
        (liftAt ξ T hxT (e (i, r)) - crossDimProjVec m ξ i) * x₀ i := by
      rw [liftAt_crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩ T hxT hmT hsubT (e (i, r))]
      have hidx : (⟨((e (i, r) : Fin T) : ℕ) / ((T : ℕ) / m),
          div_lt_of_dvd m.pos T.pos hmT (e (i, r))⟩ : Fin m) = i := Fin.ext (hdiv_k r)
      dsimp [liftAt]; rw [hidx]
    simp only [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hproj_k :
        (k : ℝ) * crossDimProjVec m ξ i = ∑ r : Fin k, liftAt ξ T hxT (e (i, r)) := by
      have hk_eq : k = Nat.lcm m ξ.dim / m := by dsimp [k]; rw [hT_eq]
      have hTreal : (Nat.lcm m ξ.dim : ℝ) = (m : ℝ) * (k : ℝ) := by
        have hmk' : (m : ℕ) * k = Nat.lcm m ξ.dim := hmk.trans hT_eq
        exact_mod_cast hmk'.symm
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.pos.ne'
      have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      dsimp [crossDimProjVec]
      have hsum_cast :
          ∑ r : Fin (Nat.lcm m ξ.dim / m),
            Matrix.vecKronecker ξ.vec
              (fun _ : Fin (Nat.lcm m ξ.dim / ξ.dim) ↦ (1 : ℝ))
              ⟨(i : ℕ) * (Nat.lcm m ξ.dim / m) + (r : ℕ), by
                rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right m ξ.dim)]
                have hmul : (m : ℕ) * (Nat.lcm m ξ.dim / m) = Nat.lcm m ξ.dim :=
                  Nat.mul_div_cancel' (Nat.dvd_lcm_left m ξ.dim)
                have hi : (i : ℕ) < m := i.isLt
                have hr : (r : ℕ) < Nat.lcm m ξ.dim / m := r.isLt
                nlinarith⟩ =
          ∑ r : Fin k, liftAt ξ T hxT (e (i, r)) := by
        refine Finset.sum_bij
          (fun r _ ↦ (⟨(r : ℕ), Nat.lt_of_lt_of_eq r.isLt hk_eq.symm⟩ : Fin k))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b _ ↦ ⟨⟨(b : ℕ), Nat.lt_of_lt_of_eq b.isLt hk_eq⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun r _ ↦ ?_)
        rw [vecKronecker_ones_apply ξ.dim.pos
          (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos m.pos ξ.dim.pos) (Nat.dvd_lcm_right m ξ.dim))
            ξ.dim.pos) ξ.vec]
        dsimp [liftAt]; congr 1; ext; simp only [he_val]
        have hdiv_eq : (Nat.lcm m ξ.dim / ξ.dim) = ((T : ℕ) / ξ.dim) := by rw [hT_eq]
        rw [hdiv_eq, hk_eq]
      rw [hsum_cast, hTreal]; field_simp [hmne, hkne]
    rw [hproj_k, sub_self, zero_mul]
  rw [hzero_sum, mul_zero]

/-- Cross-dimensional Pythagorean identity for `CrossDimensional.crossDimProjVec`:
`‖ξ‖_V^2 = ‖ξ - ⟨m, crossDimProjVec m ξ⟩‖_V^2 + ‖⟨m, crossDimProjVec m ξ⟩‖_V^2`. -/
theorem crossDimNorm_sq_eq_add_projVec (m : ℕ+) (ξ : CrossDimVec) :
    crossDimNorm ξ ^ 2 =
      crossDimNorm (crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩) ^ 2 +
        crossDimNorm ⟨m, crossDimProjVec m ξ⟩ ^ 2 := by
  let p : CrossDimVec := ⟨m, crossDimProjVec m ξ⟩
  rw [crossDimNorm_sq, crossDimNorm_sq, crossDimNorm_sq]
  have h1 : crossDimInner (crossDimSub ξ p) (crossDimSub ξ p) =
      crossDimInner ξ ξ - 2 * crossDimInner (crossDimSub ξ p) p - crossDimInner p p := by
    simp only [crossDimSub_def, crossDimInner_add_left, crossDimInner_add_right,
      crossDimInner_neg_left, crossDimInner_neg_right, crossDimInner_symm ξ p]; ring
  have horth := crossDimInner_sub_projVec_eq_zero m ξ (crossDimProjVec m ξ); linarith

/-- Best-approximation optimality of `CrossDimensional.crossDimProjVec m ξ` over all vectors
`x : Fin m → ℝ`. -/
theorem crossDimProjVec_isMinOn (m : ℕ+) (ξ : CrossDimVec) (x : Fin m → ℝ) :
    crossDimNorm (crossDimSub ξ ⟨m, crossDimProjVec m ξ⟩) ≤
      crossDimNorm (crossDimSub ξ ⟨m, x⟩) := by
  let p : CrossDimVec := ⟨m, crossDimProjVec m ξ⟩; let y : CrossDimVec := ⟨m, x⟩
  let d : CrossDimVec := ⟨m, crossDimProjVec m ξ - x⟩
  have hd_eq (w : CrossDimVec) : crossDimInner d w = crossDimInner p w - crossDimInner y w := by
    have hsub := crossDimInner_eq_of_equiv_left (y := w) (crossDimEquiv_sub_same_dim m p.vec y.vec)
    rw [crossDimSub_def, crossDimInner_add_left, crossDimInner_neg_left] at hsub; exact hsub.symm
  have hsym (w : CrossDimVec) : crossDimInner w d = crossDimInner w p - crossDimInner w y := by
    rw [crossDimInner_symm, hd_eq, crossDimInner_symm p w, crossDimInner_symm y w]
  have hsq : crossDimNorm (crossDimSub ξ p) ^ 2 ≤ crossDimNorm (crossDimSub ξ y) ^ 2 := by
    rw [crossDimNorm_sq, crossDimNorm_sq]
    have hsplit : crossDimInner (crossDimSub ξ y) (crossDimSub ξ y) =
        crossDimInner (crossDimSub ξ p) (crossDimSub ξ p) +
          2 * crossDimInner (crossDimSub ξ p) d + crossDimInner d d := by
      simp only [crossDimSub_def, crossDimInner_add_left, crossDimInner_add_right,
        crossDimInner_neg_left, crossDimInner_neg_right, hd_eq, hsym]
      rw [crossDimInner_symm ξ p, crossDimInner_symm ξ y, crossDimInner_symm p y]; ring
    have horth := crossDimInner_sub_projVec_eq_zero m ξ (crossDimProjVec m ξ - x)
    linarith [crossDimInner_nonneg d]
  nlinarith [crossDimNorm_nonneg (crossDimSub ξ p), crossDimNorm_nonneg (crossDimSub ξ y)]

/-- Concrete coprime-dimension inner product witness between `![1, 3] ∈ ℝ²` and
`![2, 4, 6] ∈ ℝ³` (with `lcm 2 3 = 6`): `⟨![1, 3], ![2, 4, 6]⟩_V = 28 / 3`. -/
private theorem crossDimInner_two_three_witness :
    crossDimInner ⟨2, ![1, 3]⟩ ⟨3, ![2, 4, 6]⟩ = 28 / 3 := by
  rw [crossDimInner_eq_liftAt ⟨2, ![1, 3]⟩ ⟨3, ![2, 4, 6]⟩ 6 ⟨3, rfl⟩ ⟨2, rfl⟩]; dsimp [liftAt]
  change (1 / 6 : ℝ) * ∑ i : Fin 6,
    (![1, 3] : Fin 2 → ℝ) ⟨(i : ℕ) / 3, _⟩ * (![2, 4, 6] : Fin 3 → ℝ) ⟨(i : ℕ) / 2, _⟩ = 28 / 3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]; norm_num

/-- Concrete projection witness: projecting `![1, 3, 5, 7] ∈ ℝ⁴` onto `ℝ²` yields `![2, 6]`. -/
private theorem crossDimProjVec_four_to_two_witness :
    crossDimProjVec 2 ⟨4, ![1, 3, 5, 7]⟩ = ![2, 6] := by
  ext i; fin_cases i <;>
  · dsimp [crossDimProjVec]
    change ((2 : ℝ) / 4) * ∑ r : Fin 2, Matrix.vecKronecker (![1, 3, 5, 7] : Fin 4 → ℝ)
      (fun _ : Fin 1 ↦ (1 : ℝ)) (Fin.cast rfl ⟨_ + (r : ℕ), _⟩) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
      vecKronecker_ones_cast_apply (m := 4) (k := 1) (N := 4) (by decide) (by decide) rfl]
    norm_num

/-- Concrete separation witness in `CrossDimQuotient`: distinct orthonormal basis vectors in `ℝ²`
have distinct images under `CrossDimensional.embed 2`. -/
private theorem embed_fin_two_ne_witness : embed 2 ![1, 0] ≠ embed 2 ![0, 1] := by
  intro h; have h0 := congr_fun (embed_injective 2 h) 0; norm_num at h0

end CrossDimensional
