module

public import PaperLib.Analysis.OperatorAlgebraClassification.BottLoop

/-!
# Higman Linearization and Reduction to Standard Linear Loops

Reduces every element of `K1Group (UnitalLoop R)` (up to integer multiples of the standard
scalar circle-shift unitary and a constant-loop unitary) to the polar unitary of a standard
linear loop $t \mapsto (1 - x) + e^{2\pi i t} x$:
1. `polyLoop`: polynomial loops $t \mapsto \sum_{j=0}^d e^{2\pi i j t} a_j$.
2. `higman_step` and `exists_linearLoop_of_polyLoop`: Higman's elementary triangular-homotopy
   linearization of invertible polynomial loops.
3. `circlePhaseUnitary`: the scalar unitary loop $t \mapsto e^{2\pi i t} \cdot 1$ in
   $\mathrm{M}_n(\mathrm{UnitalLoop}\, R)$.
4. `exists_standardLinearLoop_of_unitary`: Fejér approximation + shift by $z^N$ + Higman
   linearization + factorization $A_0 + z A_1 = (A_0 + A_1)((1 - x) + z x)$.

## Main declarations

* Polynomial and linear loops: `polyLoop`, `polyLoop_apply`, `linearLoop`, `linearLoop_apply`.
* Higman linearization: `higman_step`, `exists_linearLoop_of_polyLoop`.
* Circle-phase unitaries and full reduction: `circlePhaseLoop`, `circlePhaseUnitary`,
  `matrixEquiv_circlePhaseUnitary_pow`, `exists_standardLinearLoop_of_unitary`.
-/

@[expose] public section

open scoped CStarAlgebra Topology NNReal

namespace CStarAlgebra

section PolyAndBlock

/-- Polynomial loop $t \mapsto \sum_{j=0}^d e^{2\pi i j t} a_j$ in `UnitalLoop B`. -/
noncomputable def polyLoop {B : Type*} [CStarAlgebra B] (d : ℕ) (a : Fin (d + 1) → B) :
    UnitalLoop B :=
  UnitalLoop.mk
    ⟨fun t ↦ ∑ j : Fin (d + 1), circlePhase (t : ℝ) ^ j.val • a j,
      continuous_finsetSum _ fun j _ ↦
        ((continuous_circlePhase.comp continuous_subtypeVal).pow j.val).smul continuous_const⟩
    (by
      change (∑ j : Fin (d + 1), circlePhase (0 : ℝ) ^ j.val • a j) =
        ∑ j : Fin (d + 1), circlePhase (1 : ℝ) ^ j.val • a j
      simp)

/-- Pointwise evaluation of the polynomial loop `polyLoop d a`. -/
@[simp] theorem polyLoop_apply {B : Type*} [CStarAlgebra B] (d : ℕ) (a : Fin (d + 1) → B)
    (t : unitInterval) :
    (polyLoop d a).toContinuousMap t =
      ∑ j : Fin (d + 1), circlePhase (t : ℝ) ^ j.val • a j := rfl

/-- Standard linear loop $t \mapsto (1 - x) + e^{2\pi i t} x$ in `UnitalLoop B`. -/
noncomputable def linearLoop {B : Type*} [CStarAlgebra B] (x : B) : UnitalLoop B :=
  UnitalLoop.mk
    ⟨fun t ↦ (1 - x) + circlePhase (t : ℝ) • x,
      continuous_const.add
        ((continuous_circlePhase.comp continuous_subtypeVal).smul continuous_const)⟩
    (by
      change (1 - x) + circlePhase (0 : ℝ) • x = (1 - x) + circlePhase (1 : ℝ) • x
      simp)

/-- Pointwise evaluation of the standard linear loop `linearLoop x`. -/
@[simp] theorem linearLoop_apply {B : Type*} [CStarAlgebra B] (x : B) (t : unitInterval) :
    (linearLoop x).toContinuousMap t = (1 - x) + circlePhase (t : ℝ) • x := rfl

private noncomputable def invSqrt {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (s : A) : A := s ^ (-(1 / 2 : ℝ))

private lemma invSqrt_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (s : A) : 0 ≤ invSqrt s := CFC.rpow_nonneg

private lemma invSqrt_sq_mul {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {s : A} (hs_nn : 0 ≤ s) (hs_unit : IsUnit s) :
    invSqrt s * invSqrt s * s = 1 := by
  dsimp only [invSqrt]
  rw [← CFC.rpow_add hs_unit]
  have hs1 : s = s ^ (1 : ℝ) := (CFC.rpow_one s hs_nn).symm
  nth_rw 2 [hs1]
  rw [← CFC.rpow_add hs_unit]
  norm_num
  exact CFC.rpow_zero s hs_nn

private lemma invSqrt_eq_of_sq_mul {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {s q : A} (hs_nn : 0 ≤ s) (hs_unit : IsUnit s)
    (hq_nn : 0 ≤ q) (hq_sq : q * q * s = 1) :
    invSqrt s = q := by
  have h1 : invSqrt s * invSqrt s * s = 1 := invSqrt_sq_mul hs_nn hs_unit
  have hsq : invSqrt s * invSqrt s = q * q := hs_unit.mul_right_cancel (h1.trans hq_sq.symm)
  exact (CFC.mul_self_eq_mul_self_iff _ _ (invSqrt_nonneg s) hq_nn).mp hsq

private lemma coe_polarUnitaryOfUnit_eq_invSqrt {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {g : A} (hg : IsUnit g) :
    (polarUnitaryOfUnit hg : A) = g * invSqrt (star g * g) :=
  coe_polarUnitaryOfUnit hg

private lemma polarUnitaryOfUnit_congr {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {g h : A} (hg : IsUnit g) (hh : IsUnit h) (heq : g = h) :
    polarUnitaryOfUnit hg = polarUnitaryOfUnit hh := by
  subst heq; rfl

private lemma norm_one_le_one_cstar {A : Type*} [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  have h1sq : ‖(1 : A)‖ ^ 2 = ‖(1 : A)‖ := by
    have h := CStarRing.norm_star_mul_self (x := (1 : A))
    simpa [sq] using h.symm
  nlinarith [norm_nonneg (1 : A)]

private lemma reindex_mul {B : Type*} [CStarAlgebra B] {n : ℕ}
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) B) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv M *
      Matrix.reindex finSumFinEquiv finSumFinEquiv N =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact finSumFinEquiv.symm.sum_comp
    (fun k ↦ M (finSumFinEquiv.symm i) k * N k (finSumFinEquiv.symm j))

private lemma reindex_one {B : Type*} [CStarAlgebra B] {n : ℕ} :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) B) =
      (1 : Matrix (Fin (n + n)) (Fin (n + n)) B) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma nonneg_of_eq_star_mul_self_block {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) B) (hX : 0 ≤ X) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
        (1 : Matrix (Fin n) (Fin n) B))) := by
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  let Rmat : CStarMatrix (Fin (n + n)) (Fin (n + n)) B :=
    CStarMatrix.ofMatrix (Matrix.reindex e e
      (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm r) 0 0 (1 : Matrix (Fin n) (Fin n) B)))
  have hst : star Rmat = CStarMatrix.ofMatrix (Matrix.reindex e e
      (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star r)) 0 0
        (1 : Matrix (Fin n) (Fin n) B))) := CStarMatrix.ext fun i j ↦ by
    change star (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm r) 0 0
        (1 : Matrix (Fin n) (Fin n) B) (e.symm j) (e.symm i)) =
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star r)) 0 0
        (1 : Matrix (Fin n) (Fin n) B) (e.symm i) (e.symm j)
    cases e.symm i <;> cases e.symm j
    · simp
    · simp
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs with h1 h2 <;> simp_all
  have hmul : star Rmat * Rmat = CStarMatrix.ofMatrix (Matrix.reindex e e
      (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0 (1 : Matrix (Fin n) (Fin n) B))) := by
    rw [hst, hr]
    change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star r)) 0 0
          (1 : Matrix (Fin n) (Fin n) B)) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm r) 0 0
          (1 : Matrix (Fin n) (Fin n) B))) = _
    rw [reindex_mul, Matrix.fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, ← CStarMatrix.ofMatrix_symm_mul]
    rfl
  rw [← hmul]
  exact star_mul_self_nonneg Rmat

end PolyAndBlock

section HigmanLinearization

variable {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

private noncomputable def blockTopLeftHom (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) R →⋆ₙₐ[ℂ] CStarMatrix (Fin (n + n)) (Fin (n + n)) R where
  toFun X := CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0 0))
  map_smul' r X := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (r • X)) 0 0 0
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      r • Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0 0
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  map_zero' := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) 0 0 0
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = 0
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl
  map_add' X Y := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (X + Y)) 0 0 0
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0 0
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) +
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm Y) 0 0 0
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  map_mul' X Y := by
    change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (X * Y)) 0 0 0)) =
      CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0 0) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm Y) 0 0 0))
    rw [reindex_mul, Matrix.fromBlocks_multiply]
    simp [CStarMatrix.ofMatrix_symm_mul]
  map_star' X := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star X)) 0 0 0
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      star (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0 0
        (finSumFinEquiv.symm j) (finSumFinEquiv.symm i))
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private noncomputable def blockBotRightHom (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) R →⋆ₙₐ[ℂ] CStarMatrix (Fin (n + n)) (Fin (n + n)) R where
  toFun W := CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm W)))
  map_smul' r W := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm (r • W))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      r • Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm W)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  map_zero' := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks 0 0 0 (0 : Matrix (Fin n) (Fin n) R)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = 0
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl
  map_add' X Y := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm (X + Y))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm X)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) +
      Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm Y)
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  map_mul' X Y := by
    change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm (X * Y)))) =
      CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm X)) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm Y)))
    rw [reindex_mul, Matrix.fromBlocks_multiply]
    simp [CStarMatrix.ofMatrix_symm_mul]
  map_star' X := CStarMatrix.ext fun i j ↦ by
    change Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm (star X))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
      star (Matrix.fromBlocks 0 0 0 (CStarMatrix.ofMatrix.symm X)
        (finSumFinEquiv.symm j) (finSumFinEquiv.symm i))
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Single-step Higman linearization: an invertible polynomial loop of degree $d + 1$ ($d \ge 1$)
in $\mathrm{M}_n(R)$ has the same $K_1$-class (via `polarUnitaryOfUnit`) as an invertible
polynomial loop of degree $d$ in $\mathrm{M}_{n + n}(R)$. -/
theorem higman_step {n d : ℕ} (hd : 1 ≤ d)
    (a : Fin (d + 2) → CStarMatrix (Fin n) (Fin n) R)
    (ha : IsUnit (polyLoop (d + 1) a)) :
    ∃ (b : Fin (d + 1) → CStarMatrix (Fin (n + n)) (Fin (n + n)) R)
      (hb : IsUnit (polyLoop d b)),
      k1OfUnitary (polarUnitaryOfUnit
        (((UnitalLoop.matrixEquiv n R).symm.toRingHom.isUnit_map ha))) =
      k1OfUnitary (polarUnitaryOfUnit
        (((UnitalLoop.matrixEquiv (n + n) R).symm.toRingHom.isUnit_map hb))) := by
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let block : CStarMatrix (Fin n) (Fin n) R → CStarMatrix (Fin n) (Fin n) R →
      CStarMatrix (Fin n) (Fin n) R → CStarMatrix (Fin n) (Fin n) R →
      CStarMatrix (Fin (n + n)) (Fin (n + n)) R := fun X Y Z W ↦
    CStarMatrix.ofMatrix (Matrix.reindex e e (Matrix.fromBlocks
      (CStarMatrix.ofMatrix.symm X) (CStarMatrix.ofMatrix.symm Y)
      (CStarMatrix.ofMatrix.symm Z) (CStarMatrix.ofMatrix.symm W)))
  have hblock_mul : ∀ X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂,
      block X₁ Y₁ Z₁ W₁ * block X₂ Y₂ Z₂ W₂ =
      block (X₁ * X₂ + Y₁ * Z₂) (X₁ * Y₂ + Y₁ * W₂)
            (Z₁ * X₂ + W₁ * Z₂) (Z₁ * Y₂ + W₁ * W₂) := by
    intro X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂
    change CStarMatrix.ofMatrix (Matrix.reindex e e (Matrix.fromBlocks
        (CStarMatrix.ofMatrix.symm X₁) (CStarMatrix.ofMatrix.symm Y₁)
        (CStarMatrix.ofMatrix.symm Z₁) (CStarMatrix.ofMatrix.symm W₁)) *
      Matrix.reindex e e (Matrix.fromBlocks
        (CStarMatrix.ofMatrix.symm X₂) (CStarMatrix.ofMatrix.symm Y₂)
        (CStarMatrix.ofMatrix.symm Z₂) (CStarMatrix.ofMatrix.symm W₂))) = _
    rw [reindex_mul, Matrix.fromBlocks_multiply]
    rfl
  have hblock_one : block 1 0 0 1 = (1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) R) := by
    change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 1)) =
      CStarMatrix.ofMatrix 1
    rw [Matrix.fromBlocks_one, reindex_one]
  let Q : UnitalLoop (CStarMatrix (Fin n) (Fin n) R) :=
    polyLoop d (fun j ↦ a (Fin.castSucc j))
  let c : CStarMatrix (Fin n) (Fin n) R := a (Fin.last (d + 1))
  have hP_eq : ∀ t : unitInterval, (polyLoop (d + 1) a).toContinuousMap t =
      Q.toContinuousMap t + circlePhase (t : ℝ) ^ (d + 1) • c := fun t ↦ by
    simp only [polyLoop_apply, Q, c, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  let b : Fin (d + 1) → CStarMatrix (Fin (n + n)) (Fin (n + n)) R := fun j ↦
    block (a (Fin.castSucc j))
      (if j.val = d then c else 0)
      (if j.val = 1 then -1 else 0)
      (if j.val = 0 then 1 else 0)
  have hb_eval : ∀ t : unitInterval, (polyLoop d b).toContinuousMap t =
      block (Q.toContinuousMap t) (circlePhase (t : ℝ) ^ d • c)
        (-(circlePhase (t : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) R))) 1 := fun t ↦ by
    have hsum_block : ∀ (s : Finset (Fin (d + 1)))
        (X Y Z W : Fin (d + 1) → CStarMatrix (Fin n) (Fin n) R),
        ∑ k ∈ s, block (X k) (Y k) (Z k) (W k) =
          block (∑ k ∈ s, X k) (∑ k ∈ s, Y k) (∑ k ∈ s, Z k) (∑ k ∈ s, W k) := by
      intro s X Y Z W
      classical
      induction s using Finset.induction_on with
      | empty =>
        refine CStarMatrix.ext fun p q ↦ ?_
        simp only [Finset.sum_empty, CStarMatrix.zero_apply]
        change (0 : R) =
          Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) 0 0 0 (e.symm p) (e.symm q)
        cases e.symm p <;> cases e.symm q <;> rfl
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk,
          Finset.sum_insert hk, Finset.sum_insert hk, ih]
        refine CStarMatrix.ext fun p q ↦ ?_
        simp only [CStarMatrix.add_apply]
        change Matrix.fromBlocks _ _ _ _ (e.symm p) (e.symm q) +
            Matrix.fromBlocks _ _ _ _ (e.symm p) (e.symm q) =
          Matrix.fromBlocks _ _ _ _ (e.symm p) (e.symm q)
        cases e.symm p <;> cases e.symm q <;> rfl
    have hsmul_block : ∀ (α : ℂ) (X Y Z W : CStarMatrix (Fin n) (Fin n) R),
        α • block X Y Z W = block (α • X) (α • Y) (α • Z) (α • W) := by
      intro α X Y Z W
      refine CStarMatrix.ext fun p q ↦ ?_
      change α • Matrix.fromBlocks X Y Z W (e.symm p) (e.symm q) =
        Matrix.fromBlocks (α • X) (α • Y) (α • Z) (α • W) (e.symm p) (e.symm q)
      cases e.symm p <;> cases e.symm q <;> rfl
    have heq : (polyLoop d b).toContinuousMap t =
        block (∑ k : Fin (d + 1), circlePhase (t : ℝ) ^ k.val • a (Fin.castSucc k))
          (∑ k : Fin (d + 1), circlePhase (t : ℝ) ^ k.val • (if k.val = d then c else 0))
          (∑ k : Fin (d + 1), circlePhase (t : ℝ) ^ k.val • (if k.val = 1 then -1 else 0))
          (∑ k : Fin (d + 1), circlePhase (t : ℝ) ^ k.val • (if k.val = 0 then 1 else 0)) := by
      rw [polyLoop_apply]
      simp_rw [b, hsmul_block]
      exact hsum_block Finset.univ _ _ _ _
    have hY : ∑ k : Fin (d + 1), circlePhase (t : ℝ) ^ k.val • (if k.val = d then c else 0) =
        circlePhase (t : ℝ) ^ d • c := by
      rw [Finset.sum_eq_single (Fin.last d)]
      · simp
      · intro k _ hk; simp [show k.val ≠ d from fun h ↦ hk (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hZ : ∑ k : Fin (d + 1), circlePhase (t : ℝ) ^ k.val •
        (if k.val = 1 then (-1 : CStarMatrix (Fin n) (Fin n) R) else 0) =
        -(circlePhase (t : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) R)) := by
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (d + 1))]
      · simp
      · intro k _ hk; simp [show k.val ≠ 1 from fun h ↦ hk (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hW : ∑ k : Fin (d + 1), circlePhase (t : ℝ) ^ k.val •
        (if k.val = 0 then (1 : CStarMatrix (Fin n) (Fin n) R) else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp
      · intro k _ hk; simp [show k.val ≠ 0 from fun h ↦ hk (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq, hY, hZ, hW]
    rfl
  let L : unitInterval → unitInterval → CStarMatrix (Fin (n + n)) (Fin (n + n)) R := fun s t ↦
    block 1 (((s : ℝ) : ℂ) • (circlePhase (t : ℝ) ^ d • c)) 0 1
  let U : unitInterval → unitInterval → CStarMatrix (Fin (n + n)) (Fin (n + n)) R := fun s t ↦
    block 1 0
      (-(((s : ℝ) : ℂ) • (circlePhase (t : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) R)))) 1
  let D : unitInterval → CStarMatrix (Fin (n + n)) (Fin (n + n)) R := fun t ↦
    block ((polyLoop (d + 1) a).toContinuousMap t) 0 0 1
  have hL_unit : ∀ s t, IsUnit (L s t) := fun s t ↦ by
    refine ⟨⟨L s t,
      block 1 (-(((s : ℝ) : ℂ) • (circlePhase (t : ℝ) ^ d • c))) 0 1, ?_, ?_⟩, rfl⟩
    · rw [hblock_mul]; simp [hblock_one]
    · rw [hblock_mul]; simp [hblock_one]
  have hU_unit : ∀ s t, IsUnit (U s t) := fun s t ↦ by
    refine ⟨⟨U s t,
      block 1 0 (((s : ℝ) : ℂ) • (circlePhase (t : ℝ) • 1)) 1, ?_, ?_⟩, rfl⟩
    · rw [hblock_mul]; simp [hblock_one]
    · rw [hblock_mul]; simp [hblock_one]
  have hD_unit : ∀ t, IsUnit (D t) := fun t ↦ by
    obtain ⟨u, hu⟩ := (UnitalLoop.isUnit_iff _).mp ha t
    refine ⟨⟨D t, block (u⁻¹ : _) 0 0 1, ?_, ?_⟩, rfl⟩
    · rw [hblock_mul, ← hu]; simp [hblock_one]
    · rw [hblock_mul, ← hu]; simp [hblock_one]
  have hblock_cont : ∀ {f₁ f₂ f₃ f₄ : unitInterval → CStarMatrix (Fin n) (Fin n) R},
      Continuous f₁ → Continuous f₂ → Continuous f₃ → Continuous f₄ →
      Continuous (fun t ↦ block (f₁ t) (f₂ t) (f₃ t) (f₄ t)) := by
    intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄
    refine CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    change Continuous (fun t ↦ Matrix.fromBlocks
      (CStarMatrix.ofMatrix.symm (f₁ t)) (CStarMatrix.ofMatrix.symm (f₂ t))
      (CStarMatrix.ofMatrix.symm (f₃ t)) (CStarMatrix.ofMatrix.symm (f₄ t))
      (e.symm i) (e.symm j))
    cases hi : e.symm i with
    | inl a =>
      cases hj : e.symm j with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₁₁]
        exact ((continuous_apply b).comp ((continuous_apply a).comp
          (CStarMatrix.ofMatrixL.symm.continuous.comp h₁)))
      | inr b =>
        simp only [Matrix.fromBlocks_apply₁₂]
        exact ((continuous_apply b).comp ((continuous_apply a).comp
          (CStarMatrix.ofMatrixL.symm.continuous.comp h₂)))
    | inr a =>
      cases hj : e.symm j with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₂₁]
        exact ((continuous_apply b).comp ((continuous_apply a).comp
          (CStarMatrix.ofMatrixL.symm.continuous.comp h₃)))
      | inr b =>
        simp only [Matrix.fromBlocks_apply₂₂]
        exact ((continuous_apply b).comp ((continuous_apply a).comp
          (CStarMatrix.ofMatrixL.symm.continuous.comp h₄)))
  have hblock_add : ∀ X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂,
      block X₁ Y₁ Z₁ W₁ + block X₂ Y₂ Z₂ W₂ =
      block (X₁ + X₂) (Y₁ + Y₂) (Z₁ + Z₂) (W₁ + W₂) := by
    intro X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂
    refine CStarMatrix.ext fun i j ↦ ?_
    change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X₁) (CStarMatrix.ofMatrix.symm Y₁)
        (CStarMatrix.ofMatrix.symm Z₁) (CStarMatrix.ofMatrix.symm W₁) (e.symm i) (e.symm j) +
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X₂) (CStarMatrix.ofMatrix.symm Y₂)
        (CStarMatrix.ofMatrix.symm Z₂) (CStarMatrix.ofMatrix.symm W₂) (e.symm i) (e.symm j) =
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (X₁ + X₂))
        (CStarMatrix.ofMatrix.symm (Y₁ + Y₂)) (CStarMatrix.ofMatrix.symm (Z₁ + Z₂))
        (CStarMatrix.ofMatrix.symm (W₁ + W₂)) (e.symm i) (e.symm j)
    cases e.symm i <;> cases e.symm j <;> rfl
  have hblock_sub : ∀ X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂,
      block X₁ Y₁ Z₁ W₁ - block X₂ Y₂ Z₂ W₂ =
      block (X₁ - X₂) (Y₁ - Y₂) (Z₁ - Z₂) (W₁ - W₂) := by
    intro X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂
    refine CStarMatrix.ext fun i j ↦ ?_
    change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X₁) (CStarMatrix.ofMatrix.symm Y₁)
        (CStarMatrix.ofMatrix.symm Z₁) (CStarMatrix.ofMatrix.symm W₁) (e.symm i) (e.symm j) -
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X₂) (CStarMatrix.ofMatrix.symm Y₂)
        (CStarMatrix.ofMatrix.symm Z₂) (CStarMatrix.ofMatrix.symm W₂) (e.symm i) (e.symm j) =
      Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (X₁ - X₂))
        (CStarMatrix.ofMatrix.symm (Y₁ - Y₂)) (CStarMatrix.ofMatrix.symm (Z₁ - Z₂))
        (CStarMatrix.ofMatrix.symm (W₁ - W₂)) (e.symm i) (e.symm j)
    cases e.symm i <;> cases e.symm j <;> rfl
  let Hloop : unitInterval → UnitalLoop (CStarMatrix (Fin (n + n)) (Fin (n + n)) R) := fun s ↦
    UnitalLoop.mk ⟨fun t ↦ L s t * D t * U s t, by
      have hL : Continuous (L s) := hblock_cont continuous_const
        ((continuous_const (y := ((s : ℝ) : ℂ))).smul
          (((continuous_circlePhase.comp continuous_subtypeVal).pow d).smul continuous_const))
        continuous_const continuous_const
      have hD : Continuous D := hblock_cont (polyLoop (d + 1) a).toContinuousMap.continuous
        continuous_const continuous_const continuous_const
      have hU : Continuous (U s) := hblock_cont continuous_const continuous_const
        ((continuous_const (y := ((s : ℝ) : ℂ))).smul
          ((continuous_circlePhase.comp continuous_subtypeVal).smul continuous_const)).neg
        continuous_const
      exact (hL.mul hD).mul hU⟩
      (by
        change L s 0 * D 0 * U s 0 = L s 1 * D 1 * U s 1
        simp only [L, D, U, Set.Icc.coe_zero, Set.Icc.coe_one, circlePhase_zero, circlePhase_one,
          (polyLoop (d + 1) a).apply_zero_eq_one])
  have hH_unit : ∀ s, IsUnit (Hloop s) := fun s ↦
    (UnitalLoop.isUnit_iff _).mpr fun t ↦ ((hL_unit s t).mul (hD_unit t)).mul (hU_unit s t)
  have hH1 : Hloop 1 = polyLoop d b := by
    refine UnitalLoop.ext fun t ↦ ?_
    change L 1 t * D t * U 1 t = (polyLoop d b).toContinuousMap t
    rw [hb_eval t]
    dsimp only [L, D, U]
    rw [hblock_mul, hblock_mul]
    simp only [Set.Icc.coe_one, Complex.ofReal_one, one_smul, one_mul, mul_one, mul_zero,
      zero_mul, add_zero, zero_add, mul_neg, mul_smul_comm, hP_eq t]
    congr 1
    rw [pow_succ, mul_comm (circlePhase (t : ℝ) ^ d), smul_smul]
    abel
  have hb : IsUnit (polyLoop d b) := hH1 ▸ hH_unit 1
  refine ⟨b, hb, ?_⟩
  let Φ := (UnitalLoop.matrixEquiv (n + n) R).symm
  let Hmat : unitInterval → CStarMatrix (Fin (n + n)) (Fin (n + n)) (UnitalLoop R) :=
    fun s ↦ Φ (Hloop s)
  have hH_cont : Continuous Hloop := by
    rw [Metric.continuous_iff]
    intro s₀ ε hε
    set M_D : ℝ := ‖polyLoop (d + 1) a‖ + 1
    set M_c : ℝ := ‖c‖ + 1
    have hD_le : ∀ t, ‖D t‖ ≤ M_D + 1 := fun t ↦ by
      have hdecomp : D t = blockTopLeftHom (R := R) n ((polyLoop (d + 1) a).toContinuousMap t) +
          blockBotRightHom (R := R) n 1 := by
        change block ((polyLoop (d + 1) a).toContinuousMap t) 0 0 1 =
          block ((polyLoop (d + 1) a).toContinuousMap t) 0 0 0 + block 0 0 0 1
        rw [hblock_add]; simp
      have h1 : ‖D t‖ ≤ ‖(polyLoop (d + 1) a).toContinuousMap t‖ + 1 := by
        rw [hdecomp]
        exact (norm_add_le _ _).trans (add_le_add
          (NonUnitalStarAlgHom.norm_apply_le (blockTopLeftHom (R := R) n) _)
          ((NonUnitalStarAlgHom.norm_apply_le (blockBotRightHom (R := R) n) 1).trans
            norm_one_le_one_cstar))
      linarith [(polyLoop (d + 1) a).norm_apply_le t]
    have h_off : ∀ (X : CStarMatrix (Fin n) (Fin n) R), ‖block 0 X 0 0‖ ≤ ‖X‖ :=
      fun X ↦ by
        have hsq : ‖block 0 X 0 0‖ ^ 2 = ‖star (block 0 X 0 0) * block 0 X 0 0‖ := by
          rw [sq, CStarRing.norm_star_mul_self]
        have hst : star (block 0 X 0 0) = block 0 0 (star X) 0 := CStarMatrix.ext fun i j ↦ by
          change star (Matrix.fromBlocks 0 (CStarMatrix.ofMatrix.symm X) 0 0
              (e.symm j) (e.symm i)) =
            Matrix.fromBlocks 0 0 (CStarMatrix.ofMatrix.symm (star X)) 0 (e.symm i) (e.symm j)
          cases e.symm i <;> cases e.symm j <;> simp
        rw [hst, hblock_mul] at hsq
        simp only [zero_mul, mul_zero, add_zero] at hsq
        have hle2 : ‖block 0 0 0 (star X * X)‖ ≤ ‖star X * X‖ :=
          NonUnitalStarAlgHom.norm_apply_le (blockBotRightHom (R := R) n) _
        rw [CStarRing.norm_star_mul_self, ← sq] at hle2
        nlinarith [norm_nonneg (block 0 X 0 0), norm_nonneg X]
    have h_offL : ∀ (Z : CStarMatrix (Fin n) (Fin n) R), ‖block 0 0 Z 0‖ ≤ ‖Z‖ :=
      fun Z ↦ by
        have hst : star (block 0 0 Z 0) = block 0 (star Z) 0 0 := CStarMatrix.ext fun i j ↦ by
          change star (Matrix.fromBlocks 0 0 (CStarMatrix.ofMatrix.symm Z) 0
              (e.symm j) (e.symm i)) =
            Matrix.fromBlocks 0 (CStarMatrix.ofMatrix.symm (star Z)) 0 0 (e.symm i) (e.symm j)
          cases e.symm i <;> cases e.symm j <;> simp
        rw [← norm_star, hst]
        exact (h_off (star Z)).trans (by rw [norm_star])
    set K : ℝ := (M_c + 2) * (M_D + 1) * (M_c + 2) + 1
    refine ⟨ε / (4 * K), by positivity, fun s hs ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((UnitalLoop.norm_le_iff _ (by positivity)).mpr fun t ↦ ?_) (by
      have hK : 0 < K := by positivity
      have : (ε / (4 * K)) * (2 * K) = ε / 2 := by field_simp; ring
      linarith : (ε / (4 * K)) * (2 * K) < ε)
    change ‖L s t * D t * U s t - L s₀ t * D t * U s₀ t‖ ≤ (ε / (4 * K)) * (2 * K)
    have hsplit : L s t * D t * U s t - L s₀ t * D t * U s₀ t =
        (L s t - L s₀ t) * (D t * U s t) + (L s₀ t * D t) * (U s t - U s₀ t) := by
      noncomm_ring
    rw [hsplit]
    have hL_diff : ‖L s t - L s₀ t‖ ≤ dist s s₀ * M_c := by
      have heq : L s t - L s₀ t =
          block 0 ((((s : ℝ) - (s₀ : ℝ) : ℝ) : ℂ) •
            (circlePhase (t : ℝ) ^ d • c)) 0 0 := by
        dsimp only [L]
        rw [hblock_sub, sub_self, sub_self, Complex.ofReal_sub, sub_smul]
      rw [heq]
      refine (h_off _).trans ?_
      rw [norm_smul, norm_smul, norm_pow, norm_circlePhase, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    have hU_diff : ‖U s t - U s₀ t‖ ≤ dist s s₀ := by
      have heq : U s t - U s₀ t =
          block 0 0 (-((((s : ℝ) - (s₀ : ℝ) : ℝ) : ℂ) •
            (circlePhase (t : ℝ) • 1))) 0 := by
        dsimp only [U]
        rw [hblock_sub, sub_self, sub_self, Complex.ofReal_sub, sub_smul, neg_sub_neg]
        congr 1; abel
      rw [heq]
      refine (h_offL _).trans ?_
      rw [norm_neg, norm_smul, norm_smul, norm_circlePhase, one_mul, Complex.norm_real,
        Real.norm_eq_abs, ← Real.dist_eq]
      calc dist (s : ℝ) (s₀ : ℝ) * ‖(1 : CStarMatrix (Fin n) (Fin n) R)‖
          ≤ dist (s : ℝ) (s₀ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left norm_one_le_one_cstar dist_nonneg
        _ = dist s s₀ := mul_one _
    have hL_le : ∀ r, ‖L r t‖ ≤ M_c + 1 := fun r ↦ by
      have heq : L r t =
          1 + block 0 (((r : ℝ) : ℂ) • (circlePhase (t : ℝ) ^ d • c)) 0 0 := by
        dsimp only [L]; rw [← hblock_one, hblock_add]; simp
      rw [heq]
      have h1 := norm_add_le (1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) R)
        (block 0 (((r : ℝ) : ℂ) • (circlePhase (t : ℝ) ^ d • c)) 0 0)
      have h2 : ‖(1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) R)‖ ≤ 1 := norm_one_le_one_cstar
      have h3 : ‖block 0 (((r : ℝ) : ℂ) •
          (circlePhase (t : ℝ) ^ d • c)) 0 0‖ ≤ M_c := by
        refine (h_off _).trans ?_
        rw [norm_smul, norm_smul, norm_pow, norm_circlePhase, one_pow, one_mul,
          Complex.norm_real, Real.norm_of_nonneg r.property.1]
        nlinarith [r.property.2, norm_nonneg c]
      linarith
    have hU_le : ∀ r, ‖U r t‖ ≤ 2 := fun r ↦ by
      have heq : U r t =
          1 + block 0 0 (-(((r : ℝ) : ℂ) • (circlePhase (t : ℝ) • 1))) 0 := by
        dsimp only [U]; rw [← hblock_one, hblock_add]; simp
      rw [heq]
      have h1 := norm_add_le (1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) R)
        (block 0 0 (-(((r : ℝ) : ℂ) • (circlePhase (t : ℝ) • 1))) 0)
      have h2 : ‖(1 : CStarMatrix (Fin (n + n)) (Fin (n + n)) R)‖ ≤ 1 := norm_one_le_one_cstar
      have h3 : ‖block 0 0 (-(((r : ℝ) : ℂ) •
          (circlePhase (t : ℝ) • 1))) 0‖ ≤ 1 := by
        refine (h_offL _).trans ?_
        rw [norm_neg, norm_smul, norm_smul, norm_circlePhase, one_mul,
          Complex.norm_real, Real.norm_of_nonneg r.property.1]
        have h1le : ‖(1 : CStarMatrix (Fin n) (Fin n) R)‖ ≤ 1 := norm_one_le_one_cstar
        nlinarith [r.property.2, norm_nonneg (1 : CStarMatrix (Fin n) (Fin n) R)]
      linarith
    have h1 := (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hL_diff
        ((norm_mul_le _ _).trans
          (mul_le_mul (hD_le t) (hU_le s) (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans
          (mul_le_mul (hL_le s₀) (hD_le t) (norm_nonneg _) (by positivity)))
        hU_diff (norm_nonneg _) (by positivity))))
    have hd_le : dist s s₀ ≤ ε / (4 * K) := le_of_lt hs
    have hMc_nn : 0 ≤ M_c := by positivity
    have hMD_nn : 0 ≤ M_D := by positivity
    have hK_ge1 : M_c * ((M_D + 1) * 2) ≤ K := by
      calc M_c * ((M_D + 1) * 2) = M_c * (M_D + 1) * 2 := by ring
        _ ≤ (M_c + 2) * (M_D + 1) * (M_c + 2) := by gcongr <;> linarith
        _ ≤ K := by dsimp only [K]; linarith
    have hK_ge2 : (M_c + 1) * (M_D + 1) ≤ K := by
      calc (M_c + 1) * (M_D + 1) = (M_c + 1) * (M_D + 1) * 1 := by ring
        _ ≤ (M_c + 2) * (M_D + 1) * (M_c + 2) := by gcongr <;> linarith
        _ ≤ K := by dsimp only [K]; linarith
    have hprod1 : dist s s₀ * M_c * ((M_D + 1) * 2) ≤ (ε / (4 * K)) * K := by
      have hstep1 : dist s s₀ * M_c * ((M_D + 1) * 2) =
          dist s s₀ * (M_c * ((M_D + 1) * 2)) := by ring
      rw [hstep1]
      exact mul_le_mul hd_le hK_ge1 (by positivity) (by positivity)
    have hprod2 : (M_c + 1) * (M_D + 1) * dist s s₀ ≤ K * (ε / (4 * K)) :=
      mul_le_mul hK_ge2 hd_le dist_nonneg (by positivity)
    linarith
  have hHmat_cont : Continuous Hmat := (map_continuous Φ).comp hH_cont
  have hHmat_unit : ∀ s, IsUnit (Hmat s) := fun s ↦ Φ.toRingHom.isUnit_map (hH_unit s)
  have hH0_eq : polarUnitaryOfUnit (hHmat_unit 0) =
      padOne (Nat.le_add_right n n)
        (polarUnitaryOfUnit ((UnitalLoop.matrixEquiv n R).symm.toRingHom.isUnit_map ha)) := by
    let X : CStarMatrix (Fin n) (Fin n) (UnitalLoop R) :=
      (UnitalLoop.matrixEquiv n R).symm (polyLoop (d + 1) a)
    have hX_unit : IsUnit X := (UnitalLoop.matrixEquiv n R).symm.toRingHom.isUnit_map ha
    have hH0 : Hmat 0 = CStarMatrix.ofMatrix (Matrix.reindex e e
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
          (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) := by
      refine CStarMatrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_
      change (L 0 t * D t * U 0 t) i j =
        (Matrix.reindex e e (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
          (1 : Matrix (Fin n) (Fin n) (UnitalLoop R))) i j).toContinuousMap t
      have hL0 : L 0 t = 1 := by
        dsimp only [L]; rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, hblock_one]
      have hU0 : U 0 t = 1 := by
        dsimp only [U]; rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_smul, neg_zero, hblock_one]
      rw [hL0, hU0, one_mul, mul_one]
      change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm ((polyLoop (d + 1) a).toContinuousMap t))
          0 0 (1 : Matrix (Fin n) (Fin n) R) (e.symm i) (e.symm j) =
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
          (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)) (e.symm i) (e.symm j)).toContinuousMap t
      cases e.symm i <;> cases e.symm j
      · rfl
      · rfl
      · rfl
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        split_ifs <;> rfl
    have hstH0 : star (Hmat 0) = CStarMatrix.ofMatrix (Matrix.reindex e e
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star X)) 0 0
          (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) := by
      rw [hH0]
      refine CStarMatrix.ext fun p q ↦ ?_
      change star (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
          (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)) (e.symm q) (e.symm p)) =
        Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star X)) 0 0
          (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)) (e.symm p) (e.symm q)
      cases e.symm p <;> cases e.symm q
      · simp
      · simp
      · simp
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        split_ifs with h1 h2 <;> simp_all
    have hpad_star : star (Hmat 0) * Hmat 0 = CStarMatrix.ofMatrix (Matrix.reindex e e
        (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star X * X)) 0 0
          (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) := by
      rw [hstH0, hH0]
      change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star X)) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R))) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) = _
      rw [reindex_mul, Matrix.fromBlocks_multiply]
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, ← CStarMatrix.ofMatrix_symm_mul]
      rfl
    let qX : CStarMatrix (Fin n) (Fin n) (UnitalLoop R) := invSqrt (star X * X)
    let q : CStarMatrix (Fin (n + n)) (Fin (n + n)) (UnitalLoop R) :=
      CStarMatrix.ofMatrix (Matrix.reindex e e (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm qX)
        0 0 (1 : Matrix (Fin n) (Fin n) (UnitalLoop R))))
    have hq_nn : 0 ≤ q := nonneg_of_eq_star_mul_self_block qX (invSqrt_nonneg _)
    have hq_sq : q * q * (star (Hmat 0) * Hmat 0) = 1 := by
      rw [hpad_star]
      have h1 : q * q = CStarMatrix.ofMatrix (Matrix.reindex e e
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (qX * qX)) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) := by
        change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm qX) 0 0
              (1 : Matrix (Fin n) (Fin n) (UnitalLoop R))) *
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm qX) 0 0
              (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) = _
        rw [reindex_mul, Matrix.fromBlocks_multiply]
        simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one,
          ← CStarMatrix.ofMatrix_symm_mul]
        rfl
      rw [h1]
      change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (qX * qX)) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R))) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (star X * X)) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) = CStarMatrix.ofMatrix 1
      rw [reindex_mul, Matrix.fromBlocks_multiply]
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one,
        ← CStarMatrix.ofMatrix_symm_mul]
      have hqX_sq : qX * qX * (star X * X) = 1 :=
        invSqrt_sq_mul (star_mul_self_nonneg X) (hX_unit.star.mul hX_unit)
      rw [hqX_sq]
      change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)) 0 0 1)) =
        CStarMatrix.ofMatrix 1
      rw [Matrix.fromBlocks_one, reindex_one]
    have hrpow_eq : invSqrt (star (Hmat 0) * Hmat 0) = q :=
      invSqrt_eq_of_sq_mul (star_mul_self_nonneg _)
        ((hHmat_unit 0).star.mul (hHmat_unit 0)) hq_nn hq_sq
    refine Subtype.ext ?_
    rw [coe_polarUnitaryOfUnit_eq_invSqrt, hrpow_eq, hH0]
    have hprod : CStarMatrix.ofMatrix (Matrix.reindex e e
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) * q =
        CStarMatrix.ofMatrix (Matrix.reindex e e
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (X * qX)) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) := by
      change CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm X) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R))) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm qX) 0 0
            (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)))) = _
      rw [reindex_mul, Matrix.fromBlocks_multiply]
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, ← CStarMatrix.ofMatrix_symm_mul]
      rfl
    rw [hprod]
    refine CStarMatrix.ext fun i j ↦ ?_
    rw [coe_padOne_apply]
    change Matrix.fromBlocks (CStarMatrix.ofMatrix.symm (X * qX)) 0 0
      (1 : Matrix (Fin n) (Fin n) (UnitalLoop R)) (e.symm i) (e.symm j) = _
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · have hei : e.symm i = Sum.inl ⟨i.val, hi⟩ := by
        apply e.injective; simp [e, finSumFinEquiv_apply_left]
      have hej : e.symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply e.injective; simp [e, finSumFinEquiv_apply_left]
      simp only [hei, hej, Matrix.fromBlocks_apply₁₁, hi, hj]
      exact congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm
        (coe_polarUnitaryOfUnit_eq_invSqrt hX_unit).symm) ⟨i.val, hi⟩) ⟨j.val, hj⟩
    · have hei : e.symm i = Sum.inl ⟨i.val, hi⟩ := by
        apply e.injective; simp [e, finSumFinEquiv_apply_left]
      have hej : e.symm j = Sum.inr ⟨j.val - n, by omega⟩ := by
        apply e.injective
        simp only [Equiv.apply_symm_apply, e, finSumFinEquiv_apply_right, Fin.ext_iff,
          Fin.val_natAdd]
        omega
      simp [hei, hej, hi, hj]
    · have hei : e.symm i = Sum.inr ⟨i.val - n, by omega⟩ := by
        apply e.injective
        simp only [Equiv.apply_symm_apply, e, finSumFinEquiv_apply_right, Fin.ext_iff,
          Fin.val_natAdd]
        omega
      have hej : e.symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply e.injective; simp [e, finSumFinEquiv_apply_left]
      have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp [hei, hej, hi, hne]
    · have hei : e.symm i = Sum.inr ⟨i.val - n, by omega⟩ := by
        apply e.injective
        simp only [Equiv.apply_symm_apply, e, finSumFinEquiv_apply_right, Fin.ext_iff,
          Fin.val_natAdd]
        omega
      have hej : e.symm j = Sum.inr ⟨j.val - n, by omega⟩ := by
        apply e.injective
        simp only [Equiv.apply_symm_apply, e, finSumFinEquiv_apply_right, Fin.ext_iff,
          Fin.val_natAdd]
        omega
      simp only [hei, hej, Matrix.fromBlocks_apply₂₂, hi, hj, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - n, by omega⟩ : Fin n) ≠ ⟨j.val - n, by omega⟩ := by
          intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
        simp [hij, hne]
  have hH1_eq : polarUnitaryOfUnit (hHmat_unit 1) =
      polarUnitaryOfUnit (Φ.toRingHom.isUnit_map hb) :=
    polarUnitaryOfUnit_congr _ _ (congrArg Φ hH1)
  have hpath := k1OfUnitary_eq_of_unitPath
    (fun s ↦ (polarUnitaryOfUnit (hHmat_unit s) :
      CStarMatrix (Fin (n + n)) (Fin (n + n)) (UnitalLoop R)))
    (continuous_subtypeVal.comp (continuous_polarUnitaryOfUnit hHmat_cont hHmat_unit))
    (fun _ ↦ Unitary.isUnit_coe)
    (congrArg Subtype.val hH0_eq) (congrArg Subtype.val hH1_eq)
  rwa [k1OfUnitary_padOne] at hpath

/-- **Higman linearization**: every invertible polynomial loop of arbitrary degree $d$ in
$\mathrm{M}_n(R)$ has the same $K_1$-class as an invertible degree-$1$ loop
$t \mapsto A_0 + e^{2\pi i t} A_1$ in some $\mathrm{M}_M(R)$. -/
theorem exists_linearLoop_of_polyLoop {d : ℕ} :
    ∀ {n : ℕ} (a : Fin (d + 1) → CStarMatrix (Fin n) (Fin n) R)
      (ha : IsUnit (polyLoop d a)),
      ∃ (M : ℕ) (A₀ A₁ : CStarMatrix (Fin M) (Fin M) R)
        (hlin : IsUnit (polyLoop 1 ![A₀, A₁])),
        k1OfUnitary (polarUnitaryOfUnit
          (((UnitalLoop.matrixEquiv n R).symm.toRingHom.isUnit_map ha))) =
        k1OfUnitary (polarUnitaryOfUnit
          (((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hlin))) := by
  induction d with
  | zero =>
    intro n a ha
    have heq : polyLoop 0 a = polyLoop 1 ![a 0, 0] := UnitalLoop.ext fun t ↦ by
      simp [polyLoop_apply, Fin.sum_univ_two]
    have hlin : IsUnit (polyLoop 1 ![a 0, 0]) := heq ▸ ha
    refine ⟨n, a 0, 0, hlin, ?_⟩
    exact congrArg k1OfUnitary (polarUnitaryOfUnit_congr _ _ (congrArg _ heq))
  | succ d ih =>
    intro n a ha
    by_cases hd : d = 0
    · subst hd
      have heq : polyLoop 1 a = polyLoop 1 ![a 0, a 1] := UnitalLoop.ext fun t ↦ by
        simp [polyLoop_apply, Fin.sum_univ_two]
      have hlin : IsUnit (polyLoop 1 ![a 0, a 1]) := heq ▸ ha
      refine ⟨n, a 0, a 1, hlin, ?_⟩
      exact congrArg k1OfUnitary (polarUnitaryOfUnit_congr _ _ (congrArg _ heq))
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      obtain ⟨b, hb, hstep⟩ := higman_step hd1 a ha
      obtain ⟨M, A₀, A₁, hlin, hind⟩ := ih b hb
      exact ⟨M, A₀, A₁, hlin, hstep.trans hind⟩

end HigmanLinearization

section ReductionToStandardLinear

/-- Scalar circle-phase loop $t \mapsto e^{2\pi i t} \cdot 1$ in `UnitalLoop R`. -/
noncomputable def circlePhaseLoop (R : Type*) [CStarAlgebra R] : UnitalLoop R :=
  UnitalLoop.mk ⟨fun t ↦ circlePhase (t : ℝ) • (1 : R),
    (continuous_circlePhase.comp continuous_subtypeVal).smul continuous_const⟩
    (by change circlePhase (0 : ℝ) • (1 : R) = circlePhase (1 : ℝ) • (1 : R); simp)

/-- Scalar circle-phase unitary $t \mapsto e^{2\pi i t} \cdot 1$ in
$\mathrm{M}_n(\mathrm{UnitalLoop}\, R)$. -/
@[nolint unusedArguments]
noncomputable def circlePhaseUnitary (n : ℕ) (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] : unitary (CStarMatrix (Fin n) (Fin n) (UnitalLoop R)) :=
  ⟨CStarMatrix.ofMatrix (Matrix.diagonal fun _ ↦ circlePhaseLoop R), by
    let z : UnitalLoop R := circlePhaseLoop R
    have hz1 : star z * z = 1 := UnitalLoop.ext fun t ↦ by
      change star (circlePhase (t : ℝ) • (1 : R)) * (circlePhase (t : ℝ) • (1 : R)) = 1
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one, star_circlePhase, circlePhase_neg,
        inv_mul_cancel₀ (fun h0 ↦ by
          have := norm_circlePhase (t : ℝ); rw [h0, norm_zero] at this; norm_num at this),
        one_smul]
    have hz2 : z * star z = 1 := UnitalLoop.ext fun t ↦ by
      change (circlePhase (t : ℝ) • (1 : R)) * star (circlePhase (t : ℝ) • (1 : R)) = 1
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one, star_circlePhase, circlePhase_neg,
        mul_inv_cancel₀ (fun h0 ↦ by
          have := norm_circlePhase (t : ℝ); rw [h0, norm_zero] at this; norm_num at this),
        one_smul]
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · refine CStarMatrix.ext fun i j ↦ ?_
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply]
      change ∑ k : Fin n, star (Matrix.diagonal (fun _ ↦ z) k i) *
          Matrix.diagonal (fun _ ↦ z) k j = if i = j then 1 else 0
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [hz1]
        · simp [hij]
      · intro k _ hki; simp [Matrix.diagonal_apply, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine CStarMatrix.ext fun i j ↦ ?_
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply]
      change ∑ k : Fin n, Matrix.diagonal (fun _ ↦ z) i k *
          star (Matrix.diagonal (fun _ ↦ z) j k) = if i = j then 1 else 0
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [hz2]
        · simp [Ne.symm hij, hij]
      · intro k _ hki; simp [Matrix.diagonal_apply, Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Under `UnitalLoop.matrixEquiv`, the $k$-th power of `circlePhaseUnitary n R` evaluates
pointwise to $e^{2\pi i k t} \cdot I_n$. -/
theorem matrixEquiv_circlePhaseUnitary_pow {n : ℕ} {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] (k : ℕ) (t : unitInterval) :
    (UnitalLoop.matrixEquiv n R ((circlePhaseUnitary n R ^ k :
        unitary (CStarMatrix (Fin n) (Fin n) (UnitalLoop R))) :
      CStarMatrix (Fin n) (Fin n) (UnitalLoop R))).toContinuousMap t =
      circlePhase (t : ℝ) ^ k • (1 : CStarMatrix (Fin n) (Fin n) R) := by
  induction k with
  | zero =>
    simp only [pow_zero, OneMemClass.coe_one, map_one, one_smul]
    rfl
  | succ k ih =>
    rw [pow_succ, Submonoid.coe_mul, map_mul]
    change (UnitalLoop.matrixEquiv n R _).toContinuousMap t *
      (UnitalLoop.matrixEquiv n R _).toContinuousMap t = _
    rw [ih]
    have h1 : (UnitalLoop.matrixEquiv n R (circlePhaseUnitary n R :
        CStarMatrix (Fin n) (Fin n) (UnitalLoop R))).toContinuousMap t =
        circlePhase (t : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) R) := by
      refine CStarMatrix.ext fun i j ↦ ?_
      change (Matrix.diagonal (fun _ : Fin n ↦ circlePhaseLoop R) i j).toContinuousMap t =
        (circlePhase (t : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) R)) i j
      by_cases hij : i = j
      · subst hij; simp [circlePhaseLoop]
      · simp [hij]
    rw [h1, smul_mul_smul_comm, mul_one, pow_succ]

/-- **Full reduction to a standard linear loop**: every unitary loop
$u \in \mathcal{U}(\mathrm{M}_n(\mathrm{UnitalLoop}\, R))$ satisfies
$[u] + N \cdot [z \cdot I_n] = [\mathrm{const}(g_0)] + [\mathrm{polar}((1 - x) + z x)]$
in `K1Group (UnitalLoop R)` for some $N, M \in \mathbb{N}$, unitary
$g_0 \in \mathcal{U}(\mathrm{M}_M(R))$, and $x \in \mathrm{M}_M(R)$ with $(1 - x) + z x$
invertible. -/
theorem exists_standardLinearLoop_of_unitary {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) (UnitalLoop R))) :
    ∃ (N M : ℕ) (g₀ : unitary (CStarMatrix (Fin M) (Fin M) R))
      (x : CStarMatrix (Fin M) (Fin M) R) (hx : IsUnit (linearLoop x)),
      k1OfUnitary u + (N : ℤ) • k1OfUnitary (circlePhaseUnitary n R) =
        K1Group.map (UnitalLoop.const R) (k1OfUnitary g₀) +
          k1OfUnitary (polarUnitaryOfUnit
            ((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hx)) := by
  let f : UnitalLoop (CStarMatrix (Fin n) (Fin n) R) := UnitalLoop.matrixEquiv n R u
  obtain ⟨N, c, hc⟩ := exists_laurentPoly_norm_sub_lt f (by norm_num : (0 : ℝ) < 1 / 2)
  let L : UnitalLoop (CStarMatrix (Fin n) (Fin n) R) :=
    UnitalLoop.mk
      ⟨fun t ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • c k,
        continuous_finsetSum _ fun k _ ↦
          ((continuous_circlePhase.comp continuous_subtypeVal).zpow₀ k fun t ↦
            Or.inl fun h0 ↦ by
              dsimp only [Function.comp_apply] at h0
              have := norm_circlePhase (t : ℝ); rw [h0, norm_zero] at this; norm_num at this
            ).smul continuous_const⟩
      (by
        change (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (0 : ℝ) ^ k • c k) =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (1 : ℝ) ^ k • c k
        simp)
  have hnorm_fL : ‖f - L‖ < 1 := by
    refine lt_of_le_of_lt ((UnitalLoop.norm_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
      fun t ↦ le_of_lt (hc t)) (by norm_num)
  let gMat : CStarMatrix (Fin n) (Fin n) (UnitalLoop R) := (UnitalLoop.matrixEquiv n R).symm L
  have hnorm_ug : ‖(u : CStarMatrix (Fin n) (Fin n) (UnitalLoop R)) - gMat‖ < 1 := by
    have hmap : UnitalLoop.matrixEquiv n R ((u : _) - gMat) = f - L := by
      rw [map_sub]; simp [f, gMat]
    have hiso : ‖(u : CStarMatrix (Fin n) (Fin n) (UnitalLoop R)) - gMat‖ = ‖f - L‖ := by
      rw [← hmap]
      exact (StarAlgEquiv.norm_map (UnitalLoop.matrixEquiv n R) _).symm
    rw [hiso]; exact hnorm_fL
  obtain ⟨hg_unit, hu_eq_g⟩ := k1OfUnitary_eq_polar_of_norm_sub_lt_one u hnorm_ug
  let a : Fin (2 * N + 1) → CStarMatrix (Fin n) (Fin n) R :=
    fun j ↦ c ((j.val : ℤ) - (N : ℤ))
  let P : UnitalLoop (CStarMatrix (Fin n) (Fin n) R) := polyLoop (2 * N) a
  have hP_eq : (UnitalLoop.matrixEquiv n R).symm P =
      ((circlePhaseUnitary n R ^ N :
          unitary (CStarMatrix (Fin n) (Fin n) (UnitalLoop R))) : _) * gMat := by
    apply (UnitalLoop.matrixEquiv n R).injective
    change UnitalLoop.matrixEquiv n R ((UnitalLoop.matrixEquiv n R).symm P) =
      UnitalLoop.matrixEquiv n R (_ * gMat)
    rw [StarAlgEquiv.apply_symm_apply, map_mul]
    refine UnitalLoop.ext fun t ↦ ?_
    change (polyLoop (2 * N) a).toContinuousMap t =
      (UnitalLoop.matrixEquiv n R _).toContinuousMap t *
        (UnitalLoop.matrixEquiv n R gMat).toContinuousMap t
    rw [matrixEquiv_circlePhaseUnitary_pow N t, StarAlgEquiv.apply_symm_apply]
    change ∑ j : Fin (2 * N + 1), circlePhase (t : ℝ) ^ j.val • c ((j.val : ℤ) - (N : ℤ)) =
      (circlePhase (t : ℝ) ^ N • (1 : CStarMatrix (Fin n) (Fin n) R)) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • c k
    rw [smul_mul_assoc, one_mul, Finset.smul_sum]
    refine Finset.sum_bij (fun j _ ↦ (j.val : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro j _; simp only [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; apply Fin.ext; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨⟨(k + N).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro j _
      rw [smul_smul]
      congr 1
      have hne : circlePhase (t : ℝ) ≠ 0 := fun h0 ↦ by
        have := norm_circlePhase (t : ℝ); rw [h0, norm_zero] at this; norm_num at this
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hne]
      congr 1; omega
  have hP_unit : IsUnit P := by
    have h1 : IsUnit ((UnitalLoop.matrixEquiv n R).symm P) := by
      rw [hP_eq]
      exact (Unitary.isUnit_coe).mul hg_unit
    have h2 := (UnitalLoop.matrixEquiv n R).toRingHom.isUnit_map h1
    simpa using h2
  have hk1_P : k1OfUnitary (polarUnitaryOfUnit
        ((UnitalLoop.matrixEquiv n R).symm.toRingHom.isUnit_map hP_unit)) =
      k1OfUnitary u + (N : ℤ) • k1OfUnitary (circlePhaseUnitary n R) := by
    have hpol : polarUnitaryOfUnit
          ((UnitalLoop.matrixEquiv n R).symm.toRingHom.isUnit_map hP_unit) =
        (circlePhaseUnitary n R ^ N) * polarUnitaryOfUnit hg_unit := by
      rw [← polarUnitaryOfUnit_unitary_mul]
      exact polarUnitaryOfUnit_congr _ _ hP_eq
    rw [hpol, k1OfUnitary_mul, ← hu_eq_g, add_comm]
    congr 1
    clear * -
    induction N with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      exact k1OfUnitary_eq_zero_of_mem_pathComponentOne (Subgroup.one_mem _)
    | succ k ih =>
      rw [pow_succ, k1OfUnitary_mul, ih]
      push_cast; rw [add_smul, one_smul]
  obtain ⟨M, A₀, A₁, hlin, hP_eq_lin⟩ := exists_linearLoop_of_polyLoop a hP_unit
  let g₀Mat : CStarMatrix (Fin M) (Fin M) R := A₀ + A₁
  have hg₀_unit : IsUnit g₀Mat := by
    have h0 := (UnitalLoop.isUnit_iff _).mp hlin 0
    have hev0 : (polyLoop 1 ![A₀, A₁]).toContinuousMap 0 = A₀ + A₁ := by
      simp [polyLoop_apply, Fin.sum_univ_two]
    rwa [hev0] at h0
  obtain ⟨u₀, hu₀⟩ := hg₀_unit
  have hg₀_u : IsUnit g₀Mat := ⟨u₀, hu₀⟩
  let x : CStarMatrix (Fin M) (Fin M) R := (u₀⁻¹).val * A₁
  have hfac_loop : polyLoop 1 ![A₀, A₁] = UnitalLoop.const _ g₀Mat * linearLoop x := by
    refine UnitalLoop.ext fun t ↦ ?_
    change (polyLoop 1 ![A₀, A₁]).toContinuousMap t =
      g₀Mat * ((1 - x) + circlePhase (t : ℝ) • x)
    have hpoly : (polyLoop 1 ![A₀, A₁]).toContinuousMap t =
        A₀ + circlePhase (t : ℝ) • A₁ := by
      simp [polyLoop_apply, Fin.sum_univ_two]
    rw [hpoly]
    have hgx : g₀Mat * x = A₁ := by
      dsimp only [x]; rw [← hu₀, ← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_add, mul_sub, mul_one, mul_smul_comm, hgx]
    dsimp only [g₀Mat]
    abel
  have hx_unit : IsUnit (linearLoop x) := by
    have h1 : linearLoop x =
        UnitalLoop.const _ (u₀⁻¹).val * polyLoop 1 ![A₀, A₁] := by
      rw [hfac_loop, ← mul_assoc, ← map_mul, ← hu₀, Units.inv_mul, map_one, one_mul]
    rw [h1]
    exact ((UnitalLoop.const _).toRingHom.isUnit_map (u₀⁻¹).isUnit).mul hlin
  let g₀Const : CStarMatrix (Fin M) (Fin M) (UnitalLoop R) :=
    matrixMapStarAlgHom M (UnitalLoop.const R) g₀Mat
  have hg₀Const_eq : (UnitalLoop.matrixEquiv M R).symm (UnitalLoop.const _ g₀Mat) = g₀Const :=
    CStarMatrix.ext fun _ _ ↦ UnitalLoop.ext fun _ ↦ rfl
  have hg₀Const_unit : IsUnit g₀Const :=
    (matrixMapStarAlgHom M (UnitalLoop.const R)).toRingHom.isUnit_map hg₀_u
  have hfac_mat : (UnitalLoop.matrixEquiv M R).symm (polyLoop 1 ![A₀, A₁]) =
      g₀Const * (UnitalLoop.matrixEquiv M R).symm (linearLoop x) := by
    rw [hfac_loop, map_mul, hg₀Const_eq]
  have hpol_fac :
      k1OfUnitary (polarUnitaryOfUnit
        ((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hlin)) =
      k1OfUnitary (polarUnitaryOfUnit hg₀Const_unit) +
        k1OfUnitary (polarUnitaryOfUnit
          ((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hx_unit)) := by
    have hpol_eq : polarUnitaryOfUnit
          ((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hlin) =
        polarUnitaryOfUnit (hg₀Const_unit.mul
          ((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hx_unit)) :=
      polarUnitaryOfUnit_congr _ _ hfac_mat
    rw [hpol_eq]
    exact k1OfUnitary_polar_mul hg₀Const_unit
      ((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hx_unit)
  let g₀ : unitary (CStarMatrix (Fin M) (Fin M) R) := polarUnitaryOfUnit hg₀_u
  have hconst_pol : K1Group.map (UnitalLoop.const R) (k1OfUnitary g₀) =
      k1OfUnitary (polarUnitaryOfUnit hg₀Const_unit) := by
    rw [K1Group.map_k1OfUnitary]
    congr 1
    let φ := matrixMapStarAlgHom M (UnitalLoop.const R)
    have hrpow : invSqrt (star g₀Const * g₀Const) = φ (invSqrt (star g₀Mat * g₀Mat)) := by
      have hq_nn : 0 ≤ φ (invSqrt (star g₀Mat * g₀Mat)) := by
        obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
          (invSqrt_nonneg (star g₀Mat * g₀Mat))
        rw [hr, map_mul, map_star]
        exact star_mul_self_nonneg _
      have hq_sq : φ (invSqrt (star g₀Mat * g₀Mat)) *
          φ (invSqrt (star g₀Mat * g₀Mat)) * (star g₀Const * g₀Const) = 1 := by
        have hst : star g₀Const * g₀Const = φ (star g₀Mat * g₀Mat) := by
          simp only [g₀Const, φ, map_mul, map_star]
        rw [hst, ← map_mul, ← map_mul,
          invSqrt_sq_mul (star_mul_self_nonneg g₀Mat) (hg₀_u.star.mul hg₀_u),
          map_one]
      exact invSqrt_eq_of_sq_mul (star_mul_self_nonneg _)
        (hg₀Const_unit.star.mul hg₀Const_unit) hq_nn hq_sq
    refine Subtype.ext ?_
    change φ (g₀ : CStarMatrix (Fin M) (Fin M) R) = _
    rw [coe_polarUnitaryOfUnit_eq_invSqrt, coe_polarUnitaryOfUnit_eq_invSqrt, hrpow, map_mul]
  refine ⟨N, M, g₀, x, hx_unit, ?_⟩
  rw [← hk1_P, hP_eq_lin, hpol_fac, hconst_pol]

end ReductionToStandardLinear

end CStarAlgebra
