/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Biquadratic Moment Relaxation, Separable Matrices, and Choi's Counterexample

This module develops the conic and algebraic theory of biquadratic moment matrices, sum-of-squares
biquadratic cones, and separable matrices on symmetric Kronecker spaces:

1. **Biquadratic index set, Kronecker rank-one vectors, and symmetric matrix map**:
   the product upper-triangular index set `Matrix.BiquadTriIdx n₁ n₂`, canonical symmetric
   Kronecker basis `Matrix.symmKronBasis`, Kronecker vector outer product `Matrix.kronOuterVec`,
   biquadratic moment vector `Matrix.biquadMomentVec`, linear matrix map `Matrix.biquadGramLM`,
   its injectivity `Matrix.biquadGramLM_injective`, and coefficient recovery
   `Matrix.eq_zero_of_forall_biquadFormEval_eq_zero`.
2. **Biquadratic SOS cone and strong semidefinite duality**:
   coefficient-matrix adjoint `Matrix.biquadMomentCoeffMat`, the cone `Matrix.biquadSosCone` of
   sum-of-squares biquadratic forms with both PSD Gram and bilinear-SOS characterizations, the
   moment–SOS relaxation pair (`Matrix.biquadMomentFeasible`, `Matrix.biquadMomentOptVal`,
   `Matrix.biquadSosFeasible`, `Matrix.biquadSosOptVal`), and zero-gap primal–dual attainment
   `Matrix.exists_isBiquadMomentOptimal_and_isBiquadSosOptimal` via `ProperCone.Duality`.
3. **Separable matrices and exactness**:
   unit separable atoms `Matrix.biquadSepAtomSet`, finite positive separable decompositions
   `Matrix.IsBiquadSeparable`, closedness of the normalized separable convex hull via Carathéodory
   (`Matrix.isCompact_convexHull_biquadSepAtomSet`), and exact extraction of unit minimizers when
   an optimal moment matrix is separable (`Matrix.forall_isMin_of_isBiquadSeparable`).
4. **Choi's biquadratic form and strict relaxation gap**:
   the `3 × 3` Choi biquadratic form `Matrix.choiBiquadForm` and coefficients
   `Matrix.choiBiquadCoeff`, elementary proof of global nonnegativity
   `Matrix.choiBiquadForm_nonneg`, non-SOS proof `Matrix.choiBiquadCoeff_not_mem_biquadSosCone`,
   and strict relaxation gap `Matrix.biquadSosOptVal_lt_of_not_mem_biquadSosCone`.

## Main declarations

- `Matrix.kronOuterVec`, `Matrix.BiquadTriIdx`, `Matrix.card_biquadTriIdx`, `Matrix.biquadSymmIdx`,
  `Matrix.symmKronBasis`, `Matrix.biquadGramLM`, `Matrix.biquadMomentVec`,
  `Matrix.biquadPolyEval`, `Matrix.biquadFormEval`, `Matrix.biquadTraceVec`,
  `Matrix.biquadGramLM_injective`, `Matrix.eq_zero_of_forall_biquadFormEval_eq_zero`.
- `Matrix.biquadMomentCoeffMat`, `Matrix.biquadFormOfSymm`, `Matrix.biquadSosCone`,
  `Matrix.mem_biquadSosCone_iff_exists_sum_sq_bilinear`, `Matrix.biquadMomentFeasible`,
  `Matrix.biquadMomentOptVal`, `Matrix.IsBiquadMomentOptimal`, `Matrix.biquadSosFeasible`,
  `Matrix.biquadSosOptVal`, `Matrix.IsBiquadSosOptimal`,
  `Matrix.biquadSosOptVal_le_biquadMomentOptVal`,
  `Matrix.exists_isBiquadMomentOptimal_and_isBiquadSosOptimal`.
- `Matrix.biquadSepAtomSet`, `Matrix.IsBiquadSeparable`,
  `Matrix.isCompact_convexHull_biquadSepAtomSet`, `Matrix.forall_isMin_of_isBiquadSeparable`,
  `Matrix.choiBiquadForm`, `Matrix.choiBiquadCoeff`, `Matrix.choiBiquadForm_nonneg`,
  `Matrix.choiBiquadCoeff_not_mem_biquadSosCone`,
  `Matrix.biquadSosOptVal_lt_of_not_mem_biquadSosCone`.

## References

* Jiawang Nie, Xindong Tang, Jinling Zhou, *Robust Completion for Rank-1 Tensors with Noises*,
  arXiv:2504.00398 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Kronecker

namespace Matrix

/-! ### 1. Kronecker Vector Products and Symmetric Biquadratic Gram Maps -/

section KronOuterVec
variable {ι₁ ι₂ : Type*} (a a' : EuclideanSpace ℝ ι₁) (b b' : EuclideanSpace ℝ ι₂)

/-- Kronecker outer-product vector `a ⊗ b` in `EuclideanSpace ℝ (ι₁ × ι₂)`. -/
noncomputable def kronOuterVec : EuclideanSpace ℝ (ι₁ × ι₂) :=
  WithLp.toLp 2 (fun p ↦ a.ofLp p.1 * b.ofLp p.2)

/-- Definitional formula for `Matrix.kronOuterVec`. -/
lemma kronOuterVec_def :
    kronOuterVec a b = WithLp.toLp 2 (fun p ↦ a.ofLp p.1 * b.ofLp p.2) := rfl

@[simp, grind =] lemma kronOuterVec_apply (p : ι₁ × ι₂) :
    (kronOuterVec a b).ofLp p = a.ofLp p.1 * b.ofLp p.2 := rfl

@[simp] lemma kronOuterVec_zero_left : kronOuterVec (0 : EuclideanSpace ℝ ι₁) b = 0 := by
  ext p; simp

@[simp] lemma kronOuterVec_zero_right : kronOuterVec a (0 : EuclideanSpace ℝ ι₂) = 0 := by
  ext p; simp

@[simp] lemma kronOuterVec_neg_left : kronOuterVec (-a) b = -kronOuterVec a b := by
  ext p; simp

@[simp] lemma kronOuterVec_neg_right : kronOuterVec a (-b) = -kronOuterVec a b := by
  ext p; simp

/-- Continuity of `(a, b) ↦ kronOuterVec a b`. -/
@[fun_prop] theorem continuous_kronOuterVec :
    Continuous fun x : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦ kronOuterVec x.1 x.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ Continuous.mul
    ((PiLp.continuous_apply 2 _ p.1).comp continuous_fst)
    ((PiLp.continuous_apply 2 _ p.2).comp continuous_snd))

/-- Inner product of two Kronecker outer-product vectors factors multiplicatively. -/
theorem inner_kronOuterVec [Fintype ι₁] [Fintype ι₂] :
    inner ℝ (kronOuterVec a b) (kronOuterVec a' b') = inner ℝ a a' * inner ℝ b b' := by
  simp only [PiLp.inner_apply, kronOuterVec_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Norm of `kronOuterVec a b` equals `‖a‖ * ‖b‖`. -/
@[simp] theorem norm_kronOuterVec [Fintype ι₁] [Fintype ι₂] :
    ‖kronOuterVec a b‖ = ‖a‖ * ‖b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_kronOuterVec]

end KronOuterVec

section GramMap
variable {n₁ n₂ : ℕ}

/-- Upper-triangular index set `Γ` of quadruples `(i, j, k, l)` with `i ≤ j` and `k ≤ l`. -/
abbrev BiquadTriIdx (n₁ n₂ : ℕ) : Type := UpperTriIdx n₁ × UpperTriIdx n₂

/-- Cardinality of `Matrix.BiquadTriIdx n₁ n₂` is `(n₁ * (n₁ + 1) / 2) * (n₂ * (n₂ + 1) / 2)`. -/
theorem card_biquadTriIdx (n₁ n₂ : ℕ) :
    Fintype.card (BiquadTriIdx n₁ n₂) = (n₁ * (n₁ + 1) / 2) * (n₂ * (n₂ + 1) / 2) := by
  rw [Fintype.card_prod, card_upperTriIdx, card_upperTriIdx]

/-- Canonical upper-triangular pair `(min i j, max i j)` associated with `(i, j)`. -/
def biquadSymmIdx {n : ℕ} (i j : Fin n) : UpperTriIdx n := ⟨(min i j, max i j), min_le_max⟩

/-- Definitional formula for `Matrix.biquadSymmIdx`. -/
lemma biquadSymmIdx_def {n : ℕ} (i j : Fin n) :
    biquadSymmIdx i j = ⟨(min i j, max i j), min_le_max⟩ := rfl

@[simp, grind =] lemma biquadSymmIdx_self {n : ℕ} (i : Fin n) :
    biquadSymmIdx i i = ⟨(i, i), le_rfl⟩ := by
  simp [biquadSymmIdx_def]

lemma biquadSymmIdx_comm {n : ℕ} (i j : Fin n) : biquadSymmIdx i j = biquadSymmIdx j i := by
  simp [biquadSymmIdx_def, min_comm, max_comm]

lemma biquadSymmIdx_of_le {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    biquadSymmIdx i j = ⟨(i, j), hij⟩ := by
  simp [biquadSymmIdx_def, min_eq_left hij, max_eq_right hij]

private lemma toMatrix_symmSingle_eq_ite {n : ℕ} (p : UpperTriIdx n) (r c : Fin n) :
    (SymmFrobenius.symmSingle p.val.1 p.val.2).toMatrix r c =
      if p = biquadSymmIdx r c then 1 else 0 := by
  classical
  rw [SymmFrobenius.toMatrix_symmSingle_apply]
  refine ite_congr (propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (biquadSymmIdx_of_le p.property).symm
    · rw [biquadSymmIdx_comm]; exact (biquadSymmIdx_of_le p.property).symm
  · subst h
    rcases le_total r c with hrc | hcr
    · exact .inl ⟨(min_eq_left hrc).symm, (max_eq_right hrc).symm⟩
    · exact .inr ⟨(max_eq_left hcr).symm, (min_eq_right hcr).symm⟩

/-- Identity matrix bundled as an element of `Matrix.SymmFrobenius n`. -/
def oneSymm (n : Type*) [DecidableEq n] : SymmFrobenius n :=
  SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one

@[simp] lemma toMatrix_oneSymm (n : Type*) [DecidableEq n] :
    (oneSymm n).toMatrix = (1 : Matrix n n ℝ) :=
  SymmFrobenius.toMatrix_ofIsSymm _ _

lemma posDef_toMatrix_oneSymm (n : Type*) [DecidableEq n] :
    (oneSymm n).toMatrix.PosDef := by
  rw [toMatrix_oneSymm]
  exact Matrix.PosDef.one

@[simp] lemma inner_oneSymm_left {n : Type*} [Fintype n] [DecidableEq n] (X : SymmFrobenius n) :
    inner ℝ (oneSymm n) X = X.toMatrix.trace := by
  rw [SymmFrobenius.inner_eq_trace_mul, toMatrix_oneSymm, Matrix.one_mul]

@[simp] lemma inner_oneSymm_right {n : Type*} [Fintype n] [DecidableEq n] (X : SymmFrobenius n) :
    inner ℝ X (oneSymm n) = X.toMatrix.trace := by
  rw [real_inner_comm, inner_oneSymm_left]

/-- Symmetric Kronecker basis element `E_{ij} ⊗ E_{kl}` indexed by `BiquadTriIdx n₁ n₂`. -/
noncomputable def symmKronBasis (u : BiquadTriIdx n₁ n₂) : SymmFrobenius (Fin n₁ × Fin n₂) :=
  SymmFrobenius.ofIsSymm
    ((SymmFrobenius.symmSingle u.1.val.1 u.1.val.2).toMatrix ⊗ₖ
      (SymmFrobenius.symmSingle u.2.val.1 u.2.val.2).toMatrix) <| by
    rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose,
      (SymmFrobenius.symmSingle u.1.val.1 u.1.val.2).transpose_toMatrix,
      (SymmFrobenius.symmSingle u.2.val.1 u.2.val.2).transpose_toMatrix]

/-- Entry formula for `Matrix.symmKronBasis u`. -/
@[simp, grind =] lemma toMatrix_symmKronBasis_apply (u : BiquadTriIdx n₁ n₂)
    (r c : Fin n₁ × Fin n₂) :
    (symmKronBasis u).toMatrix r c =
      if u = (biquadSymmIdx r.1 c.1, biquadSymmIdx r.2 c.2) then 1 else 0 := by
  classical
  rw [symmKronBasis, SymmFrobenius.toMatrix_ofIsSymm, Matrix.kronecker_apply,
    toMatrix_symmSingle_eq_ite, toMatrix_symmSingle_eq_ite]
  simp_rw [Prod.ext_iff]
  by_cases h₁ : u.1 = biquadSymmIdx r.1 c.1 <;> by_cases h₂ : u.2 = biquadSymmIdx r.2 c.2 <;>
    simp [h₁, h₂]

/-- Distinct symmetric Kronecker basis elements are Frobenius orthogonal. -/
theorem inner_symmKronBasis_ne {u v : BiquadTriIdx n₁ n₂} (huv : u ≠ v) :
    inner ℝ (symmKronBasis u) (symmKronBasis v) = 0 := by
  rw [SymmFrobenius.inner_eq_sum]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  rw [toMatrix_symmKronBasis_apply, toMatrix_symmKronBasis_apply]
  split_ifs with h₁ h₂
  · exact absurd (h₁.trans h₂.symm) huv
  all_goals simp

/-- Combinatorial Frobenius weight `‖symmKronBasis u‖ ^ 2 ∈ {1, 2, 4}`. -/
def biquadIdxWeight (u : BiquadTriIdx n₁ n₂) : ℝ :=
  (if u.1.val.1 = u.1.val.2 then (1 : ℝ) else 2) * (if u.2.val.1 = u.2.val.2 then (1 : ℝ) else 2)

lemma biquadIdxWeight_pos (u : BiquadTriIdx n₁ n₂) : 0 < biquadIdxWeight u := by
  dsimp [biquadIdxWeight]; split_ifs <;> norm_num

private lemma symmSingle_sum_sq_eq {n : ℕ} (p : UpperTriIdx n) :
    ∑ r : Fin n, ∑ c : Fin n, (SymmFrobenius.symmSingle p.val.1 p.val.2).toMatrix r c ^ 2 =
      if p.val.1 = p.val.2 then (1 : ℝ) else 2 := by
  rw [← SymmFrobenius.norm_sq_eq_sum_sq, ← real_inner_self_eq_norm_sq]
  by_cases hp : p.val.1 = p.val.2
  · rw [hp, SymmFrobenius.inner_symmSingle_self_left, SymmFrobenius.toMatrix_symmSingle_apply_left]
    simp
  · rw [SymmFrobenius.inner_symmSingle_left_of_ne hp]; simp [hp]

/-- Squared Frobenius norm of `symmKronBasis u` equals `biquadIdxWeight u`. -/
theorem inner_symmKronBasis_self (u : BiquadTriIdx n₁ n₂) :
    inner ℝ (symmKronBasis u) (symmKronBasis u) = biquadIdxWeight u := by
  rw [SymmFrobenius.inner_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, symmKronBasis, SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.kronecker_apply]
  have hterm (r₁ c₁ : Fin n₁) (r₂ c₂ : Fin n₂) :
      ((SymmFrobenius.symmSingle u.1.val.1 u.1.val.2).toMatrix r₁ c₁ *
        (SymmFrobenius.symmSingle u.2.val.1 u.2.val.2).toMatrix r₂ c₂) *
      ((SymmFrobenius.symmSingle u.1.val.1 u.1.val.2).toMatrix r₁ c₁ *
        (SymmFrobenius.symmSingle u.2.val.1 u.2.val.2).toMatrix r₂ c₂) =
      (SymmFrobenius.symmSingle u.1.val.1 u.1.val.2).toMatrix r₁ c₁ ^ 2 *
        (SymmFrobenius.symmSingle u.2.val.1 u.2.val.2).toMatrix r₂ c₂ ^ 2 := by ring
  simp_rw [hterm]
  conv_lhs => enter [2, r₁]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [symmSingle_sum_sq_eq u.1, symmSingle_sum_sq_eq u.2, biquadIdxWeight]

/-- Linear biquadratic moment matrix map `G[y] = ∑ u, y u • symmKronBasis u`. -/
noncomputable def biquadGramLM (n₁ n₂ : ℕ) :
    (BiquadTriIdx n₁ n₂ → ℝ) →ₗ[ℝ] SymmFrobenius (Fin n₁ × Fin n₂) where
  toFun y := ∑ u : BiquadTriIdx n₁ n₂, y u • symmKronBasis u
  map_add' y₁ y₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r y := by simp [Finset.smul_sum, smul_smul]

/-- Definitional formula for `Matrix.biquadGramLM`. -/
lemma biquadGramLM_def (y : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadGramLM n₁ n₂ y = ∑ u : BiquadTriIdx n₁ n₂, y u • symmKronBasis u := rfl

/-- Entry formula `(G[y])_{(r₁, r₂), (c₁, c₂)} = y (biquadSymmIdx r₁ c₁, biquadSymmIdx r₂ c₂)`. -/
@[simp, grind =] theorem toMatrix_biquadGramLM_apply (y : BiquadTriIdx n₁ n₂ → ℝ)
    (r₁ c₁ : Fin n₁) (r₂ c₂ : Fin n₂) :
    (biquadGramLM n₁ n₂ y).toMatrix (r₁, r₂) (c₁, c₂) =
      y (biquadSymmIdx r₁ c₁, biquadSymmIdx r₂ c₂) := by
  classical
  rw [biquadGramLM_def, map_sum, Matrix.sum_apply]
  trans ∑ u : BiquadTriIdx n₁ n₂,
      if u = (biquadSymmIdx r₁ c₁, biquadSymmIdx r₂ c₂) then y u else 0
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, toMatrix_symmKronBasis_apply]
    split_ifs <;> simp
  · simp

/-- `Matrix.biquadGramLM n₁ n₂` is injective. -/
theorem biquadGramLM_injective : Function.Injective (biquadGramLM n₁ n₂) := by
  intro y₁ y₂ h
  ext ⟨p, q⟩
  have he := congrArg (fun M : SymmFrobenius (Fin n₁ × Fin n₂) ↦
    M.toMatrix (p.val.1, q.val.1) (p.val.2, q.val.2)) h
  simpa only [toMatrix_biquadGramLM_apply, biquadSymmIdx_of_le p.property,
    biquadSymmIdx_of_le q.property] using he

/-- Moment vector `y_{ijkl} = a_i a_j b_k b_l` indexed by `BiquadTriIdx n₁ n₂`. -/
noncomputable def biquadMomentVec (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) : BiquadTriIdx n₁ n₂ → ℝ :=
  fun u ↦ a.ofLp u.1.val.1 * a.ofLp u.1.val.2 * (b.ofLp u.2.val.1 * b.ofLp u.2.val.2)

/-- Definitional formula for `Matrix.biquadMomentVec`. -/
lemma biquadMomentVec_def (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadMomentVec a b =
      fun u ↦ a.ofLp u.1.val.1 * a.ofLp u.1.val.2 * (b.ofLp u.2.val.1 * b.ofLp u.2.val.2) := rfl

@[simp, grind =] lemma biquadMomentVec_apply (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) (u : BiquadTriIdx n₁ n₂) :
    biquadMomentVec a b u =
        a.ofLp u.1.val.1 * a.ofLp u.1.val.2 * (b.ofLp u.2.val.1 * b.ofLp u.2.val.2) :=
  rfl

private lemma apply_biquadSymmIdx_mul {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (r c : Fin n) :
    v.ofLp (biquadSymmIdx r c).val.1 * v.ofLp (biquadSymmIdx r c).val.2 = v.ofLp r * v.ofLp c := by
  rcases le_total r c with h | h
  · simp [biquadSymmIdx_def, min_eq_left h, max_eq_right h]
  · simp [biquadSymmIdx_def, min_eq_right h, max_eq_left h, mul_comm]

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- `G[biquadMomentVec a b]` equals the rank-one outer product `(a ⊗ b)(a ⊗ b)ᵀ`. -/
@[simp] theorem biquadGramLM_biquadMomentVec (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadGramLM n₁ n₂ (biquadMomentVec a b) = SymmFrobenius.outerSelf (kronOuterVec a b) := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  rw [toMatrix_biquadGramLM_apply, biquadMomentVec_apply,
    SymmFrobenius.toMatrix_outerSelf_apply, kronOuterVec_apply, kronOuterVec_apply,
    apply_biquadSymmIdx_mul a r₁ c₁, apply_biquadSymmIdx_mul b r₂ c₂]
  ring

/-- Linear pairing `⟨f, y⟩ = ∑ u, f u * y u` on `BiquadTriIdx n₁ n₂ → ℝ`. -/
def biquadPolyEval (f y : BiquadTriIdx n₁ n₂ → ℝ) : ℝ := ∑ u : BiquadTriIdx n₁ n₂, f u * y u

/-- Definitional formula for `Matrix.biquadPolyEval`. -/
lemma biquadPolyEval_def (f y : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadPolyEval f y = ∑ u : BiquadTriIdx n₁ n₂, f u * y u := rfl

lemma biquadPolyEval_add_left (f₁ f₂ y : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadPolyEval (f₁ + f₂) y = biquadPolyEval f₁ y + biquadPolyEval f₂ y := by
  simp [biquadPolyEval_def, add_mul, Finset.sum_add_distrib]

lemma biquadPolyEval_sub_left (f₁ f₂ y : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadPolyEval (f₁ - f₂) y = biquadPolyEval f₁ y - biquadPolyEval f₂ y := by
  simp [biquadPolyEval_def, sub_mul, Finset.sum_sub_distrib]

lemma biquadPolyEval_smul_left (r : ℝ) (f y : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadPolyEval (r • f) y = r * biquadPolyEval f y := by
  simp [biquadPolyEval_def, Finset.mul_sum, mul_assoc]

/-- Evaluation `f(a, b) = ∑ u, f u * a_{u₁} a_{u₂} b_{u₃} b_{u₄}` of a biquadratic form. -/
noncomputable def biquadFormEval (f : BiquadTriIdx n₁ n₂ → ℝ) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) : ℝ :=
  biquadPolyEval f (biquadMomentVec a b)

/-- Definitional formula for `Matrix.biquadFormEval`. -/
lemma biquadFormEval_def (f : BiquadTriIdx n₁ n₂ → ℝ) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadFormEval f a b = biquadPolyEval f (biquadMomentVec a b) := rfl

lemma biquadFormEval_sub_left (f₁ f₂ : BiquadTriIdx n₁ n₂ → ℝ) (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadFormEval (f₁ - f₂) a b = biquadFormEval f₁ a b - biquadFormEval f₂ a b :=
  biquadPolyEval_sub_left f₁ f₂ (biquadMomentVec a b)

lemma biquadFormEval_smul_left (r : ℝ) (f : BiquadTriIdx n₁ n₂ → ℝ)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadFormEval (r • f) a b = r * biquadFormEval f a b :=
  biquadPolyEval_smul_left r f (biquadMomentVec a b)

/-- Indicator vector selecting diagonal entries `(i, i, k, k)` in `BiquadTriIdx n₁ n₂`. -/
def biquadTraceVec (n₁ n₂ : ℕ) : BiquadTriIdx n₁ n₂ → ℝ :=
  fun u ↦ if u.1.val.1 = u.1.val.2 ∧ u.2.val.1 = u.2.val.2 then 1 else 0

/-- Definitional formula for `Matrix.biquadTraceVec`. -/
lemma biquadTraceVec_def (n₁ n₂ : ℕ) :
    biquadTraceVec n₁ n₂ =
      fun u ↦ if u.1.val.1 = u.1.val.2 ∧ u.2.val.1 = u.2.val.2 then 1 else 0 := rfl

@[simp, grind =] lemma biquadTraceVec_apply (u : BiquadTriIdx n₁ n₂) :
    biquadTraceVec n₁ n₂ u = if u.1.val.1 = u.1.val.2 ∧ u.2.val.1 = u.2.val.2 then 1 else 0 := rfl

/-- `trace G[y]` equals `⟨biquadTraceVec n₁ n₂, y⟩`. -/
@[simp] theorem trace_biquadGramLM (y : BiquadTriIdx n₁ n₂ → ℝ) :
    (biquadGramLM n₁ n₂ y).toMatrix.trace = biquadPolyEval (biquadTraceVec n₁ n₂) y := by
  classical
  rw [biquadPolyEval_def, Matrix.trace]
  have htr : ∑ p : Fin n₁ × Fin n₂, (biquadGramLM n₁ n₂ y).toMatrix.diag p =
      ∑ p : Fin n₁ × Fin n₂, y (biquadSymmIdx p.1 p.1, biquadSymmIdx p.2 p.2) :=
    Finset.sum_congr rfl fun ⟨r₁, r₂⟩ _ ↦ by rw [Matrix.diag_apply, toMatrix_biquadGramLM_apply]
  rw [htr]
  have h1 : ∀ u : BiquadTriIdx n₁ n₂,
      biquadTraceVec n₁ n₂ u * y u =
        if u.1.val.1 = u.1.val.2 ∧ u.2.val.1 = u.2.val.2 then y u else 0 := fun u ↦ by
    rw [biquadTraceVec_apply]; split_ifs <;> simp
  simp_rw [h1]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ ↦ (u.1.val.1, u.2.val.1))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨⟨⟨i₁, j₁⟩, _⟩, ⟨⟨k₁, l₁⟩, _⟩⟩ hu₁ ⟨⟨⟨i₂, j₂⟩, _⟩, ⟨⟨k₂, l₂⟩, _⟩⟩ hu₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hfst : i₁ = i₂ := congrArg Prod.fst h
      have hsnd : k₁ = k₂ := congrArg Prod.snd h
      rcases hu₁ with ⟨rfl, rfl⟩; rcases hu₂ with ⟨rfl, rfl⟩; subst hfst; subst hsnd; rfl)
    (fun p _ ↦ ⟨(biquadSymmIdx p.1 p.1, biquadSymmIdx p.2 p.2), by simp, by simp⟩)
    (fun ⟨⟨⟨i, j⟩, _⟩, ⟨⟨k, l⟩, _⟩⟩ hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨rfl, rfl⟩; simp)

/-- `biquadFormEval (biquadTraceVec n₁ n₂) a b` equals `‖kronOuterVec a b‖ ^ 2`. -/
@[simp] theorem biquadFormEval_biquadTraceVec (a : EuclideanSpace ℝ (Fin n₁))
    (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadFormEval (biquadTraceVec n₁ n₂) a b = ‖kronOuterVec a b‖ ^ 2 := by
  rw [biquadFormEval_def, ← trace_biquadGramLM, biquadGramLM_biquadMomentVec,
    ← inner_oneSymm_left, real_inner_comm, SymmFrobenius.inner_outerSelf_left, toMatrix_oneSymm,
    Matrix.one_mulVec, dotProduct_self_eq_norm_sq]

private lemma sum_upperTriIdx_eq_zero_of_forall {n : ℕ} {g : UpperTriIdx n → ℝ}
    (hg : ∀ a : EuclideanSpace ℝ (Fin n),
      ∑ p : UpperTriIdx n, g p * (a.ofLp p.val.1 * a.ofLp p.val.2) = 0) :
    g = 0 := by
  classical
  have hdiag (i : Fin n) : g (biquadSymmIdx i i) = 0 := by
    have h0 := hg (EuclideanSpace.single i 1)
    have hterm (p : UpperTriIdx n) :
        g p * ((EuclideanSpace.single i (1 : ℝ)).ofLp p.val.1 *
          (EuclideanSpace.single i (1 : ℝ)).ofLp p.val.2) =
          if p = biquadSymmIdx i i then g p else 0 := by
      rcases p with ⟨⟨r, s⟩, hrs⟩
      simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Subtype.ext_iff,
        biquadSymmIdx_def, Prod.ext_iff]
      by_cases hr : r = i <;> by_cases hs : s = i <;> simp [hr, hs]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    exact h0
  ext ⟨⟨i, j⟩, hij⟩
  simp only [Pi.zero_apply]
  change i ≤ j at hij
  rcases eq_or_lt_of_le hij with rfl | hijlt
  · rw [show (⟨(i, i), hij⟩ : UpperTriIdx n) = biquadSymmIdx i i from
      (biquadSymmIdx_self i).symm]
    exact hdiag i
  · let ep := EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1
    let em := EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j 1
    have hdiff : ∑ p : UpperTriIdx n,
        g p * (ep.ofLp p.val.1 * ep.ofLp p.val.2 - em.ofLp p.val.1 * em.ofLp p.val.2) =
        2 * g ⟨(i, j), hij⟩ := by
      have hterm (p : UpperTriIdx n) :
          g p * (ep.ofLp p.val.1 * ep.ofLp p.val.2 - em.ofLp p.val.1 * em.ofLp p.val.2) =
            if p = ⟨(i, j), hij⟩ then 2 * g p else 0 := by
        rcases p with ⟨⟨r, s⟩, hrs⟩
        change r ≤ s at hrs
        have halg : ep.ofLp r * ep.ofLp s - em.ofLp r * em.ofLp s =
            2 * ((if r = i then (1 : ℝ) else 0) * (if s = j then 1 else 0) +
              (if r = j then (1 : ℝ) else 0) * (if s = i then 1 else 0)) := by
          simp only [ep, em, PiLp.add_apply, PiLp.sub_apply, EuclideanSpace.single,
            PiLp.ofLp_single, Pi.single_apply]
          ring
        have hji : (if r = j then (1 : ℝ) else 0) * (if s = i then 1 else 0) = 0 := by
          by_cases h : r = j ∧ s = i
          · exact absurd (h.1 ▸ h.2 ▸ hrs) (not_le.mpr hijlt)
          · by_cases hr : r = j
            · have hs : s ≠ i := fun hs ↦ h ⟨hr, hs⟩
              simp [hs]
            · simp [hr]
        have hij' : (if r = i then (1 : ℝ) else 0) * (if s = j then 1 else 0) =
            if (⟨(r, s), hrs⟩ : UpperTriIdx n) = ⟨(i, j), hij⟩ then 1 else 0 := by
          by_cases hr : r = i
          · by_cases hs : s = j <;> simp [hr, hs]
          · simp [hr]
        rw [halg, hji, add_zero, hij']
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hzero : ∑ p : UpperTriIdx n,
        g p * (ep.ofLp p.val.1 * ep.ofLp p.val.2 - em.ofLp p.val.1 * em.ofLp p.val.2) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hg ep, hg em, sub_zero]
    linarith

/-- A biquadratic form vanishing identically on `ℝ^{n₁} × ℝ^{n₂}` has zero coefficients. -/
theorem eq_zero_of_forall_biquadFormEval_eq_zero {f : BiquadTriIdx n₁ n₂ → ℝ}
    (hf : ∀ a b, biquadFormEval f a b = 0) : f = 0 := by
  have hf₁ (b : EuclideanSpace ℝ (Fin n₂)) (p₁ : UpperTriIdx n₁) :
      (∑ p₂ : UpperTriIdx n₂, f (p₁, p₂) * (b.ofLp p₂.val.1 * b.ofLp p₂.val.2)) = 0 := by
    have hfun : (fun p₁ : UpperTriIdx n₁ ↦
        ∑ p₂ : UpperTriIdx n₂, f (p₁, p₂) * (b.ofLp p₂.val.1 * b.ofLp p₂.val.2)) = 0 := by
      refine sum_upperTriIdx_eq_zero_of_forall fun a ↦ ?_
      have ha := hf a b
      rw [biquadFormEval_def, biquadPolyEval_def, Fintype.sum_prod_type] at ha
      rw [← ha]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [biquadMomentVec_apply]; ring
    exact congrFun hfun p₁
  ext ⟨p₁, p₂⟩
  exact congrFun (sum_upperTriIdx_eq_zero_of_forall fun b ↦ hf₁ b p₁) p₂

end GramMap

/-! ### 2. Biquadratic SOS Cone, Coefficient Adjoint, and Strong Semidefinite Duality -/

section RelaxationAndDuality
variable {n₁ n₂ : ℕ}

/-- Symmetric Kronecker coefficient matrix `C_f` representing `biquadPolyEval f y` via
Frobenius pairing `⟨C_f, G[y]⟩ = ⟨f, y⟩`. -/
noncomputable def biquadMomentCoeffMat (f : BiquadTriIdx n₁ n₂ → ℝ) :
    SymmFrobenius (Fin n₁ × Fin n₂) :=
  ∑ u : BiquadTriIdx n₁ n₂, (f u / biquadIdxWeight u) • symmKronBasis u

/-- Dual coefficient map extracting the biquadratic form `(a ⊗ b)ᵀ M (a ⊗ b)` of any
`M : SymmFrobenius (Fin n₁ × Fin n₂)`. -/
noncomputable def biquadFormOfSymm (M : SymmFrobenius (Fin n₁ × Fin n₂)) :
    BiquadTriIdx n₁ n₂ → ℝ :=
  fun u ↦ inner ℝ (symmKronBasis u) M

/-- Frobenius pairing with `biquadMomentCoeffMat f` recovers `biquadPolyEval f y`. -/
@[simp] theorem inner_biquadMomentCoeffMat_biquadGramLM (f y : BiquadTriIdx n₁ n₂ → ℝ) :
    inner ℝ (biquadMomentCoeffMat f) (biquadGramLM n₁ n₂ y) = biquadPolyEval f y := by
  rw [biquadMomentCoeffMat, biquadGramLM_def, sum_inner]
  have hterm (u : BiquadTriIdx n₁ n₂) :
      inner ℝ ((f u / biquadIdxWeight u) • symmKronBasis u)
          (∑ v : BiquadTriIdx n₁ n₂, y v • symmKronBasis v) = f u * y u := by
    rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
    have hsub (v : BiquadTriIdx n₁ n₂) :
        inner ℝ (symmKronBasis u) (y v • symmKronBasis v) =
          if v = u then y u * biquadIdxWeight u else 0 := by
      rw [inner_smul_right]
      split_ifs with hvu
      · subst hvu; rw [inner_symmKronBasis_self]
      · rw [inner_symmKronBasis_ne (Ne.symm hvu), mul_zero]
    simp_rw [hsub]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hw := (biquadIdxWeight_pos u).ne'
    field_simp
  simp_rw [hterm, biquadPolyEval_def]

/-- Pairing `G[y]` with `M` equals `⟨biquadFormOfSymm M, y⟩`. -/
theorem inner_biquadGramLM_eq_biquadPolyEval (y : BiquadTriIdx n₁ n₂ → ℝ)
    (M : SymmFrobenius (Fin n₁ × Fin n₂)) :
    inner ℝ (biquadGramLM n₁ n₂ y) M = biquadPolyEval (biquadFormOfSymm M) y := by
  rw [biquadGramLM_def, sum_inner, biquadPolyEval_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, biquadFormOfSymm, mul_comm]

/-- For every `M : SymmFrobenius (Fin n₁ × Fin n₂)`, `(a ⊗ b)ᵀ M (a ⊗ b)` equals
`biquadFormEval (biquadFormOfSymm M) a b`. -/
@[simp] theorem biquadFormEval_biquadFormOfSymm (M : SymmFrobenius (Fin n₁ × Fin n₂))
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    biquadFormEval (biquadFormOfSymm M) a b =
      inner ℝ (SymmFrobenius.outerSelf (kronOuterVec a b)) M := by
  rw [biquadFormEval_def, ← inner_biquadGramLM_eq_biquadPolyEval, biquadGramLM_biquadMomentVec]

/-- Left inverse property `biquadFormOfSymm (biquadMomentCoeffMat f) = f`. -/
@[simp] theorem biquadFormOfSymm_biquadMomentCoeffMat (f : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadFormOfSymm (biquadMomentCoeffMat f) = f := by
  refine sub_eq_zero.mp (eq_zero_of_forall_biquadFormEval_eq_zero fun a b ↦ ?_)
  rw [biquadFormEval_sub_left, biquadFormEval_biquadFormOfSymm, ← biquadGramLM_biquadMomentVec,
    real_inner_comm, inner_biquadMomentCoeffMat_biquadGramLM, biquadFormEval_def, sub_self]

private lemma biquadSymmIdx_fst_eq_snd_iff {n : ℕ} (r c : Fin n) :
    (biquadSymmIdx r c).val.1 = (biquadSymmIdx r c).val.2 ↔ r = c := by
  rcases le_total r c with h | h
  · simp [biquadSymmIdx_def, min_eq_left h, max_eq_right h]
  · simp [biquadSymmIdx_def, min_eq_right h, max_eq_left h, eq_comm]

/-- `biquadMomentCoeffMat (biquadTraceVec n₁ n₂) = oneSymm (Fin n₁ × Fin n₂)`. -/
@[simp] theorem biquadMomentCoeffMat_biquadTraceVec :
    biquadMomentCoeffMat (biquadTraceVec n₁ n₂) = oneSymm (Fin n₁ × Fin n₂) := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  rw [biquadMomentCoeffMat, map_sum, Matrix.sum_apply, toMatrix_oneSymm]
  have hterm (u : BiquadTriIdx n₁ n₂) :
      ((biquadTraceVec n₁ n₂ u / biquadIdxWeight u) • symmKronBasis u).toMatrix (r₁, r₂) (c₁, c₂) =
        if u = (biquadSymmIdx r₁ c₁, biquadSymmIdx r₂ c₂) then
          (if r₁ = c₁ ∧ r₂ = c₂ then (1 : ℝ) else 0)
        else 0 := by
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, toMatrix_symmKronBasis_apply, mul_ite, mul_one,
      mul_zero]
    refine ite_congr rfl (fun hu ↦ ?_) (fun _ ↦ rfl)
    subst hu
    by_cases hrc : r₁ = c₁ ∧ r₂ = c₂
    · simp [hrc.1, hrc.2, biquadIdxWeight]
    · simp [biquadTraceVec_apply, biquadSymmIdx_fst_eq_snd_iff, hrc]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply, Prod.ext_iff]

/-- The cone `Q` of sum-of-squares biquadratic forms
`{f | ∃ Y ⪰ 0, ∀ a b, f(a, b) = (a ⊗ b)ᵀ Y (a ⊗ b)}`. -/
def biquadSosCone (n₁ n₂ : ℕ) : Set (BiquadTriIdx n₁ n₂ → ℝ) :=
  {q | ∃ Y ∈ ProperCone.psdCone (Fin n₁ × Fin n₂),
    ∀ a b, biquadFormEval q a b = inner ℝ (SymmFrobenius.outerSelf (kronOuterVec a b)) Y}

/-- Definitional set equality for `Matrix.biquadSosCone`. -/
lemma biquadSosCone_def (n₁ n₂ : ℕ) : biquadSosCone n₁ n₂ =
    {q | ∃ Y ∈ ProperCone.psdCone (Fin n₁ × Fin n₂),
      ∀ a b, biquadFormEval q a b = inner ℝ (SymmFrobenius.outerSelf (kronOuterVec a b)) Y} :=
  rfl

/-- Characterization of `q ∈ Matrix.biquadSosCone n₁ n₂` via `biquadFormOfSymm`. -/
theorem mem_biquadSosCone_iff {q : BiquadTriIdx n₁ n₂ → ℝ} :
    q ∈ biquadSosCone n₁ n₂ ↔
      ∃ Y ∈ ProperCone.psdCone (Fin n₁ × Fin n₂), q = biquadFormOfSymm Y := by
  refine ⟨fun ⟨Y, hY, heval⟩ ↦ ⟨Y, hY, sub_eq_zero.mp (eq_zero_of_forall_biquadFormEval_eq_zero
      fun a b ↦ ?_)⟩,
    fun ⟨Y, hY, hq⟩ ↦ ⟨Y, hY, fun a b ↦ by rw [hq, biquadFormEval_biquadFormOfSymm]⟩⟩
  rw [biquadFormEval_sub_left, heval a b, biquadFormEval_biquadFormOfSymm, sub_self]

/-- Matrix-level PSD Gram characterization of `Matrix.biquadSosCone`. -/
theorem mem_biquadSosCone_iff_exists_posSemidef {q : BiquadTriIdx n₁ n₂ → ℝ} :
    q ∈ biquadSosCone n₁ n₂ ↔
      ∃ Y : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ, Y.PosSemidef ∧
        ∀ a b, biquadFormEval q a b =
          (kronOuterVec a b).ofLp ⬝ᵥ (Y *ᵥ (kronOuterVec a b).ofLp) := by
  refine ⟨fun ⟨Y, hY, heval⟩ ↦ ⟨Y.toMatrix, ProperCone.mem_psdCone_iff.mp hY, fun a b ↦ ?_⟩,
    fun ⟨Y, hY, heval⟩ ↦ ⟨SymmFrobenius.ofIsSymm Y
        (Matrix.isHermitian_iff_isSymm.mp hY.isHermitian),
      ProperCone.mem_psdCone_iff.mpr (by simpa using hY), fun a b ↦ ?_⟩⟩
  · simpa only [SymmFrobenius.inner_outerSelf_left] using heval a b
  · simpa only [SymmFrobenius.inner_outerSelf_left, SymmFrobenius.toMatrix_ofIsSymm] using heval a b

private lemma dotProduct_kronOuterVec_eq_bilin {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} (u : Fin n₁ × Fin n₂ → ℝ) :
    (kronOuterVec a b).ofLp ⬝ᵥ u =
      a.ofLp ⬝ᵥ (Matrix.of (fun i k ↦ u (i, k)) *ᵥ b.ofLp) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, kronOuterVec_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

section
open scoped MatrixOrder

/-- Exact finite sum-of-squares of bilinear forms characterization of `Matrix.biquadSosCone`. -/
theorem mem_biquadSosCone_iff_exists_sum_sq_bilinear {q : BiquadTriIdx n₁ n₂ → ℝ} :
    q ∈ biquadSosCone n₁ n₂ ↔
      ∃ (m : ℕ) (B : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ),
        ∀ a b, biquadFormEval q a b = ∑ r : Fin m, (a.ofLp ⬝ᵥ (B r *ᵥ b.ofLp)) ^ 2 := by
  rw [mem_biquadSosCone_iff_exists_posSemidef]
  refine ⟨fun ⟨Y, hY, heval⟩ ↦ ?_, fun ⟨m, B, heval⟩ ↦ ?_⟩
  · classical
    let R := CFC.sqrt Y
    have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Y)).isHermitian
    have hRR : R * R = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
    refine ⟨n₁ * n₂, fun r ↦ Matrix.of (fun i k ↦ R (finProdFinEquiv.symm r) (i, k)),
      fun a b ↦ ?_⟩
    rw [heval a b, ← hRR, ← Matrix.mulVec_mulVec]
    have hdot : (kronOuterVec a b).ofLp ⬝ᵥ (R *ᵥ (R *ᵥ (kronOuterVec a b).ofLp)) =
        ∑ p : Fin n₁ × Fin n₂, ((kronOuterVec a b).ofLp ⬝ᵥ R p) ^ 2 := by
      have hsym : ∀ p q, R p q = R q p := fun p q ↦ by
        simpa only [Matrix.conjTranspose_apply, star_trivial] using
          congrFun (congrFun hR q) p
      simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun q' _ ↦ by rw [hsym q p]; ring
    rw [hdot, ← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← dotProduct_kronOuterVec_eq_bilin (R (finProdFinEquiv.symm r))]
  · refine ⟨∑ r : Fin m, Matrix.vecMulVec (fun p : Fin n₁ × Fin n₂ ↦ B r p.1 p.2)
        (fun p : Fin n₁ × Fin n₂ ↦ B r p.1 p.2),
      Matrix.posSemidef_sum _ fun r _ ↦ by
        simpa only [star_trivial] using
          Matrix.posSemidef_vecMulVec_self_star (fun p : Fin n₁ × Fin n₂ ↦ B r p.1 p.2),
      fun a b ↦ ?_⟩
    rw [heval a b, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hu : a.ofLp ⬝ᵥ (B r *ᵥ b.ofLp) =
        (kronOuterVec a b).ofLp ⬝ᵥ (fun p : Fin n₁ × Fin n₂ ↦ B r p.1 p.2) :=
      (dotProduct_kronOuterVec_eq_bilin (fun p : Fin n₁ × Fin n₂ ↦ B r p.1 p.2)).symm
    rw [hu]
    simp [Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_comm, sq]

end

/-- Primal feasible set `{y | trace G[y] = 1 ∧ G[y] ⪰ 0}` of the biquadratic moment SDP. -/
def biquadMomentFeasible (n₁ n₂ : ℕ) : Set (BiquadTriIdx n₁ n₂ → ℝ) :=
  {y | (biquadGramLM n₁ n₂ y).toMatrix.trace = 1 ∧ (biquadGramLM n₁ n₂ y).toMatrix.PosSemidef}

/-- Definitional set equality for `Matrix.biquadMomentFeasible`. -/
lemma biquadMomentFeasible_def (n₁ n₂ : ℕ) : biquadMomentFeasible n₁ n₂ =
    {y | (biquadGramLM n₁ n₂ y).toMatrix.trace = 1 ∧ (biquadGramLM n₁ n₂ y).toMatrix.PosSemidef} :=
  rfl

@[simp, grind =] lemma mem_biquadMomentFeasible_iff {y : BiquadTriIdx n₁ n₂ → ℝ} :
    y ∈ biquadMomentFeasible n₁ n₂ ↔
      (biquadGramLM n₁ n₂ y).toMatrix.trace = 1 ∧ (biquadGramLM n₁ n₂ y).toMatrix.PosSemidef :=
  Iff.rfl

private lemma trace_toMatrix_outerSelf {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    (SymmFrobenius.outerSelf v).toMatrix.trace = ‖v‖ ^ 2 := by
  classical
  rw [← inner_oneSymm_left, real_inner_comm, SymmFrobenius.inner_outerSelf_left, toMatrix_oneSymm,
    Matrix.one_mulVec, dotProduct_self_eq_norm_sq]

/-- Every unit pair `(a, b)` yields a primal feasible moment vector `biquadMomentVec a b`. -/
theorem biquadMomentVec_mem_biquadMomentFeasible {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    biquadMomentVec a b ∈ biquadMomentFeasible n₁ n₂ := by
  rw [mem_biquadMomentFeasible_iff, biquadGramLM_biquadMomentVec]
  refine ⟨?_, SymmFrobenius.posSemidef_toMatrix_outerSelf _⟩
  rw [trace_toMatrix_outerSelf, norm_kronOuterVec, ha, hb, one_mul, one_pow]

/-- Optimal value `p*` of the primal biquadratic moment SDP in `EReal`. -/
noncomputable def biquadMomentOptVal (f : BiquadTriIdx n₁ n₂ → ℝ) : EReal :=
  sInf ((fun y ↦ (biquadPolyEval f y : EReal)) '' biquadMomentFeasible n₁ n₂)

/-- Definitional `sInf` formula for `Matrix.biquadMomentOptVal`. -/
lemma biquadMomentOptVal_def (f : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadMomentOptVal f =
      sInf ((fun y ↦ (biquadPolyEval f y : EReal)) '' biquadMomentFeasible n₁ n₂) := rfl

/-- Primal optimality predicate for the biquadratic moment SDP. -/
def IsBiquadMomentOptimal (f y : BiquadTriIdx n₁ n₂ → ℝ) : Prop :=
  y ∈ biquadMomentFeasible n₁ n₂ ∧
    ∀ y' ∈ biquadMomentFeasible n₁ n₂, biquadPolyEval f y ≤ biquadPolyEval f y'

/-- Definitional formula for `Matrix.IsBiquadMomentOptimal`. -/
lemma isBiquadMomentOptimal_def (f y : BiquadTriIdx n₁ n₂ → ℝ) :
    IsBiquadMomentOptimal f y = (y ∈ biquadMomentFeasible n₁ n₂ ∧
      ∀ y' ∈ biquadMomentFeasible n₁ n₂, biquadPolyEval f y ≤ biquadPolyEval f y') := rfl

@[simp, grind =] lemma isBiquadMomentOptimal_iff {f y : BiquadTriIdx n₁ n₂ → ℝ} :
    IsBiquadMomentOptimal f y ↔ y ∈ biquadMomentFeasible n₁ n₂ ∧
      ∀ y' ∈ biquadMomentFeasible n₁ n₂, biquadPolyEval f y ≤ biquadPolyEval f y' := Iff.rfl

/-- Dual feasible set `{γ : ℝ | f - γ • biquadTraceVec n₁ n₂ ∈ biquadSosCone n₁ n₂}` of the
biquadratic SOS SDP. -/
def biquadSosFeasible (f : BiquadTriIdx n₁ n₂ → ℝ) : Set ℝ :=
  {γ | f - γ • biquadTraceVec n₁ n₂ ∈ biquadSosCone n₁ n₂}

/-- Definitional set equality for `Matrix.biquadSosFeasible`. -/
lemma biquadSosFeasible_def (f : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadSosFeasible f = {γ | f - γ • biquadTraceVec n₁ n₂ ∈ biquadSosCone n₁ n₂} := rfl

@[simp, grind =] lemma mem_biquadSosFeasible_iff {f : BiquadTriIdx n₁ n₂ → ℝ} {γ : ℝ} :
    γ ∈ biquadSosFeasible f ↔ f - γ • biquadTraceVec n₁ n₂ ∈ biquadSosCone n₁ n₂ := Iff.rfl

/-- Optimal value `d*` of the dual biquadratic SOS SDP in `EReal`. -/
noncomputable def biquadSosOptVal (f : BiquadTriIdx n₁ n₂ → ℝ) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' biquadSosFeasible f)

/-- Definitional `sSup` formula for `Matrix.biquadSosOptVal`. -/
lemma biquadSosOptVal_def (f : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadSosOptVal f = sSup ((fun γ : ℝ ↦ (γ : EReal)) '' biquadSosFeasible f) := rfl

/-- Dual optimality predicate for the biquadratic SOS SDP. -/
def IsBiquadSosOptimal (f : BiquadTriIdx n₁ n₂ → ℝ) (γ : ℝ) : Prop :=
  γ ∈ biquadSosFeasible f ∧ ∀ γ' ∈ biquadSosFeasible f, γ' ≤ γ

/-- Definitional formula for `Matrix.IsBiquadSosOptimal`. -/
lemma isBiquadSosOptimal_def (f : BiquadTriIdx n₁ n₂ → ℝ) (γ : ℝ) :
    IsBiquadSosOptimal f γ = (γ ∈ biquadSosFeasible f ∧ ∀ γ' ∈ biquadSosFeasible f, γ' ≤ γ) :=
  rfl

@[simp, grind =] lemma isBiquadSosOptimal_iff {f : BiquadTriIdx n₁ n₂ → ℝ} {γ : ℝ} :
    IsBiquadSosOptimal f γ ↔ γ ∈ biquadSosFeasible f ∧ ∀ γ' ∈ biquadSosFeasible f, γ' ≤ γ :=
  Iff.rfl

private noncomputable def biquadGramRange (n₁ n₂ : ℕ) :
    Submodule ℝ (SymmFrobenius (Fin n₁ × Fin n₂)) :=
  LinearMap.range (biquadGramLM n₁ n₂)

private noncomputable def biquadRelaxMap (n₁ n₂ : ℕ) :
    SymmFrobenius (Fin n₁ × Fin n₂) →L[ℝ] WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂)) :=
  let L : SymmFrobenius (Fin n₁ × Fin n₂) →ₗ[ℝ]
      WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂)) :=
    { toFun X := WithLp.toLp 2 (inner ℝ (oneSymm (Fin n₁ × Fin n₂)) X,
        (biquadGramRange n₁ n₂)ᗮ.starProjection X)
      map_add' X₁ X₂ := congrArg (WithLp.toLp 2) (Prod.ext (inner_add_right _ _ _)
        (map_add ((biquadGramRange n₁ n₂)ᗮ.starProjection) X₁ X₂))
      map_smul' r X := congrArg (WithLp.toLp 2) (Prod.ext (by simp [inner_smul_right])
        (map_smul ((biquadGramRange n₁ n₂)ᗮ.starProjection) r X)) }
  { toLinearMap := L
    cont := L.continuous_of_finiteDimensional }

private lemma biquadRelaxMap_apply (X : SymmFrobenius (Fin n₁ × Fin n₂)) :
    biquadRelaxMap n₁ n₂ X = WithLp.toLp 2 (inner ℝ (oneSymm (Fin n₁ × Fin n₂)) X,
      (biquadGramRange n₁ n₂)ᗮ.starProjection X) := rfl

private noncomputable def biquadRelaxRhs (n₁ n₂ : ℕ) :
    WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂)) :=
  WithLp.toLp 2 ((1 : ℝ), (0 : SymmFrobenius (Fin n₁ × Fin n₂)))

private lemma biquadRelaxMap_adjoint (z : WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂))) :
    (biquadRelaxMap n₁ n₂).adjoint z =
      z.ofLp.fst • oneSymm (Fin n₁ × Fin n₂) +
        (biquadGramRange n₁ n₂)ᗮ.starProjection z.ofLp.snd := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, biquadRelaxMap_apply,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial,
    Submodule.inner_starProjection_left_eq_right, inner_add_right, inner_smul_right,
    real_inner_comm (oneSymm (Fin n₁ × Fin n₂)) X]

private lemma starProjection_orth_eq_zero_iff_mem (X : SymmFrobenius (Fin n₁ × Fin n₂)) :
    (biquadGramRange n₁ n₂)ᗮ.starProjection X = 0 ↔ X ∈ biquadGramRange n₁ n₂ := by
  rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

private lemma mem_primalFeasible_biquadRelax_iff (X : SymmFrobenius (Fin n₁ × Fin n₂)) :
    X ∈ (ProperCone.psdCone (Fin n₁ × Fin n₂)).primalFeasible (biquadRelaxMap n₁ n₂)
        (biquadRelaxRhs n₁ n₂) ↔
      ∃ y ∈ biquadMomentFeasible n₁ n₂, biquadGramLM n₁ n₂ y = X := by
  rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff]
  refine ⟨fun ⟨hX, hAx⟩ ↦ ?_, ?_⟩
  · have htr := congrArg (fun z : WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂)) ↦ z.ofLp.fst) hAx
    have hproj :=
      congrArg (fun z : WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂)) ↦ z.ofLp.snd) hAx
    rw [biquadRelaxMap_apply, biquadRelaxRhs, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at htr hproj
    obtain ⟨y, rfl⟩ := (starProjection_orth_eq_zero_iff_mem X).mp hproj
    rw [inner_oneSymm_left] at htr
    exact ⟨y, ⟨htr, hX⟩, rfl⟩
  · rintro ⟨y, ⟨htr, hpsd⟩, rfl⟩
    refine ⟨hpsd, ?_⟩
    rw [biquadRelaxMap_apply, biquadRelaxRhs]
    refine congrArg (WithLp.toLp 2)
      (Prod.ext ?_ ((starProjection_orth_eq_zero_iff_mem _).mpr ⟨y, rfl⟩))
    rwa [inner_oneSymm_left]

private lemma biquadMomentOptVal_eq_primalOptVal (f : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadMomentOptVal f =
      (ProperCone.psdCone (Fin n₁ × Fin n₂)).primalOptVal (biquadRelaxMap n₁ n₂)
        (biquadRelaxRhs n₁ n₂) (biquadMomentCoeffMat f) := by
  rw [biquadMomentOptVal_def, ProperCone.primalOptVal_def]
  congr 1; ext t; refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨biquadGramLM n₁ n₂ y, (mem_primalFeasible_biquadRelax_iff _).mpr ⟨y, hy, rfl⟩, ?_⟩
    dsimp only
    rw [inner_biquadMomentCoeffMat_biquadGramLM]
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (mem_primalFeasible_biquadRelax_iff X).mp hX
    dsimp only
    rw [inner_biquadMomentCoeffMat_biquadGramLM]
    exact ⟨y, hy, rfl⟩

private lemma fst_mem_biquadSosFeasible_of_dualFeasible {f : BiquadTriIdx n₁ n₂ → ℝ}
    {z : WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂))}
    (hz : z ∈ (ProperCone.psdCone (Fin n₁ × Fin n₂)).dualFeasible (biquadRelaxMap n₁ n₂)
      (biquadMomentCoeffMat f)) :
    z.ofLp.fst ∈ biquadSosFeasible f := by
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
    biquadRelaxMap_adjoint] at hz
  rw [mem_biquadSosFeasible_iff, mem_biquadSosCone_iff]
  refine ⟨biquadMomentCoeffMat f - (z.ofLp.fst • oneSymm (Fin n₁ × Fin n₂) +
      (biquadGramRange n₁ n₂)ᗮ.starProjection z.ofLp.snd), hz,
    sub_eq_zero.mp (eq_zero_of_forall_biquadFormEval_eq_zero fun a b ↦ ?_)⟩
  rw [biquadFormEval_sub_left, biquadFormEval_sub_left, biquadFormEval_smul_left,
    biquadFormEval_biquadFormOfSymm, ← biquadGramLM_biquadMomentVec, real_inner_comm,
    inner_sub_left, inner_add_left, inner_biquadMomentCoeffMat_biquadGramLM,
    inner_smul_left, RCLike.conj_to_real, inner_oneSymm_left, trace_biquadGramLM,
    biquadFormEval_def, biquadFormEval_def]
  have hW0 : inner ℝ ((biquadGramRange n₁ n₂)ᗮ.starProjection z.ofLp.snd)
      (biquadGramLM n₁ n₂ (biquadMomentVec a b)) = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_apply_mem _ _) _
      ⟨biquadMomentVec a b, rfl⟩
  rw [hW0, add_zero]
  ring

private lemma biquadSosOptVal_eq_dualOptVal (f : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadSosOptVal f =
      (ProperCone.psdCone (Fin n₁ × Fin n₂)).dualOptVal (biquadRelaxMap n₁ n₂)
        (biquadRelaxRhs n₁ n₂) (biquadMomentCoeffMat f) := by
  rw [biquadSosOptVal_def, ProperCone.dualOptVal_def]
  congr 1; ext t; refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    rw [mem_biquadSosFeasible_iff, mem_biquadSosCone_iff] at hγ
    obtain ⟨Y, hY, hq⟩ := hγ
    have hWmem : biquadMomentCoeffMat f - γ • oneSymm (Fin n₁ × Fin n₂) - Y ∈
        (biquadGramRange n₁ n₂)ᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨y, rfl⟩
      rw [inner_sub_left, inner_sub_left, inner_biquadMomentCoeffMat_biquadGramLM,
        inner_smul_left, RCLike.conj_to_real, inner_oneSymm_left, trace_biquadGramLM,
        real_inner_comm, inner_biquadGramLM_eq_biquadPolyEval, ← hq,
        biquadPolyEval_sub_left, biquadPolyEval_smul_left, sub_self]
    let W := biquadMomentCoeffMat f - γ • oneSymm (Fin n₁ × Fin n₂) - Y
    let z : WithLp 2 (ℝ × SymmFrobenius (Fin n₁ × Fin n₂)) := WithLp.toLp 2 (γ, W)
    refine ⟨z, ?_, ?_⟩
    · rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
        biquadRelaxMap_adjoint]
      have hproj : (biquadGramRange n₁ n₂)ᗮ.starProjection z.ofLp.snd = W :=
        Submodule.starProjection_eq_self_iff.mpr hWmem
      have heq : biquadMomentCoeffMat f - (z.ofLp.fst • oneSymm (Fin n₁ × Fin n₂) +
          (biquadGramRange n₁ n₂)ᗮ.starProjection z.ofLp.snd) = Y := by
        rw [hproj]
        change biquadMomentCoeffMat f - (γ • oneSymm (Fin n₁ × Fin n₂) +
          (biquadMomentCoeffMat f - γ • oneSymm (Fin n₁ × Fin n₂) - Y)) = Y
        abel
      rwa [heq]
    · dsimp only
      have hinner : inner ℝ (biquadRelaxRhs n₁ n₂) z = γ := by
        rw [biquadRelaxRhs, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
        simp [z, RCLike.inner_apply, mul_one]
      rw [hinner]
  · rintro ⟨z, hz, rfl⟩
    dsimp only
    have hinner : inner ℝ (biquadRelaxRhs n₁ n₂) z = z.ofLp.fst := by
      rw [biquadRelaxRhs, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
      simp [RCLike.inner_apply, mul_one]
    rw [hinner]
    exact ⟨z.ofLp.fst, fst_mem_biquadSosFeasible_of_dualFeasible hz, rfl⟩

/-- Weak conic duality `d* ≤ p*` between the biquadratic SOS and moment SDPs. -/
theorem biquadSosOptVal_le_biquadMomentOptVal (f : BiquadTriIdx n₁ n₂ → ℝ) :
    biquadSosOptVal f ≤ biquadMomentOptVal f := by
  rw [biquadSosOptVal_eq_dualOptVal, biquadMomentOptVal_eq_primalOptVal]
  exact (ProperCone.psdCone (Fin n₁ × Fin n₂)).dualOptVal_le_primalOptVal _ _ _

/-- Pointwise weak duality `γ ≤ ⟨f, y⟩` for every primal feasible `y` and dual feasible `γ`. -/
theorem le_biquadPolyEval_of_mem_biquadSosFeasible {f y : BiquadTriIdx n₁ n₂ → ℝ} {γ : ℝ}
    (hy : y ∈ biquadMomentFeasible n₁ n₂) (hγ : γ ∈ biquadSosFeasible f) :
    γ ≤ biquadPolyEval f y := by
  have h1 : (γ : EReal) ≤ biquadSosOptVal f := by
    rw [biquadSosOptVal_def]; exact le_sSup ⟨γ, hγ, rfl⟩
  have h2 : biquadMomentOptVal f ≤ (biquadPolyEval f y : EReal) := by
    rw [biquadMomentOptVal_def]; exact sInf_le ⟨y, hy, rfl⟩
  exact EReal.coe_le_coe_iff.mp (h1.trans ((biquadSosOptVal_le_biquadMomentOptVal f).trans h2))

/-- Every unit pair `(a, b)` upper-bounds `p*` (`p* ≤ f(a, b)`). -/
theorem biquadMomentOptVal_le_biquadFormEval {f : BiquadTriIdx n₁ n₂ → ℝ}
    {a : EuclideanSpace ℝ (Fin n₁)} {b : EuclideanSpace ℝ (Fin n₂)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    biquadMomentOptVal f ≤ (biquadFormEval f a b : EReal) := by
  rw [biquadMomentOptVal_def]
  exact sInf_le ⟨biquadMomentVec a b, biquadMomentVec_mem_biquadMomentFeasible ha hb, rfl⟩

/-- Strong SDP duality and primal–dual attainment for the biquadratic moment–SOS pair whenever
`0 < n₁` and `0 < n₂`. -/
theorem exists_isBiquadMomentOptimal_and_isBiquadSosOptimal (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (f : BiquadTriIdx n₁ n₂ → ℝ) :
    ∃ yStar γStar, IsBiquadMomentOptimal f yStar ∧ IsBiquadSosOptimal f γStar ∧
      biquadPolyEval f yStar = γStar ∧ biquadSosOptVal f = biquadMomentOptVal f ∧
      biquadMomentOptVal f = (biquadPolyEval f yStar : EReal) := by
  have hNpos : (0 : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := by positivity
  let y₀ : BiquadTriIdx n₁ n₂ → ℝ := ((n₁ : ℝ) * (n₂ : ℝ))⁻¹ • biquadTraceVec n₁ n₂
  have hX₀_eq : biquadGramLM n₁ n₂ y₀ =
      ((n₁ : ℝ) * (n₂ : ℝ))⁻¹ • oneSymm (Fin n₁ × Fin n₂) := by
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [toMatrix_biquadGramLM_apply, map_smul, Matrix.smul_apply, toMatrix_oneSymm,
      Matrix.one_apply, smul_eq_mul, y₀, biquadTraceVec_apply,
      biquadSymmIdx_fst_eq_snd_iff, Prod.ext_iff]
  have hP : (ProperCone.psdCone (Fin n₁ × Fin n₂)).HasPrimalSlater (biquadRelaxMap n₁ n₂)
      (biquadRelaxRhs n₁ n₂) := by
    refine ⟨biquadGramLM n₁ n₂ y₀, ?_, ?_⟩
    · rw [ProperCone.mem_interior_psdCone_iff, hX₀_eq, map_smul, toMatrix_oneSymm]
      exact Matrix.PosDef.one.smul (inv_pos.mpr hNpos)
    · rw [biquadRelaxMap_apply, biquadRelaxRhs]
      refine congrArg (WithLp.toLp 2)
        (Prod.ext ?_ ((starProjection_orth_eq_zero_iff_mem _).mpr ⟨y₀, rfl⟩))
      rw [hX₀_eq, inner_smul_right, inner_oneSymm_left, toMatrix_oneSymm, Matrix.trace_one,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      exact inv_mul_cancel₀ hNpos.ne'
  let γ₀ : ℝ := -(‖biquadMomentCoeffMat f‖ + 1)
  have hD : (ProperCone.psdCone (Fin n₁ × Fin n₂)).HasDualSlater (biquadRelaxMap n₁ n₂)
      (biquadMomentCoeffMat f) := by
    refine ⟨WithLp.toLp 2 (γ₀, (0 : SymmFrobenius (Fin n₁ × Fin n₂))), ?_⟩
    rw [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff,
      biquadRelaxMap_adjoint, SymmFrobenius.posDef_toMatrix_iff]
    intro v hv
    rw [← SymmFrobenius.inner_outerSelf_eq_inner_toLp]
    dsimp only
    rw [map_zero, add_zero, show biquadMomentCoeffMat f - γ₀ • oneSymm (Fin n₁ × Fin n₂) =
        biquadMomentCoeffMat f + (‖biquadMomentCoeffMat f‖ + 1) • oneSymm (Fin n₁ × Fin n₂) by
        dsimp [γ₀]; module,
      inner_add_right, inner_smul_right]
    simp_rw [SymmFrobenius.inner_outerSelf_left, toMatrix_oneSymm, Matrix.one_mulVec,
      dotProduct_self_eq_norm_sq]
    have hcs : -(‖biquadMomentCoeffMat f‖ * ‖v‖ ^ 2) ≤
        inner ℝ (SymmFrobenius.outerSelf v) (biquadMomentCoeffMat f) := by
      have h := abs_real_inner_le_norm (SymmFrobenius.outerSelf v) (biquadMomentCoeffMat f)
      rw [SymmFrobenius.norm_outerSelf] at h
      linarith [(abs_le.mp h).1]
    rw [SymmFrobenius.inner_outerSelf_left] at hcs
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith
  obtain ⟨_, heq, _, X, z, hxOpt, hyOpt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have hxP := ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt
  have hyD := ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt
  obtain ⟨yStar, hyStar, rfl⟩ := (mem_primalFeasible_biquadRelax_iff X).mp hxP.1
  have hz_eq : inner ℝ (biquadRelaxRhs n₁ n₂) z = z.ofLp.fst := by
    rw [biquadRelaxRhs, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
    simp [RCLike.inner_apply, mul_one]
  have hyStar_val : (biquadPolyEval f yStar : EReal) = biquadMomentOptVal f := by
    rw [← inner_biquadMomentCoeffMat_biquadGramLM, ← hxP.2, ← biquadMomentOptVal_eq_primalOptVal]
  have hz_feas : z.ofLp.fst ∈ biquadSosFeasible f :=
    fst_mem_biquadSosFeasible_of_dualFeasible hyD.1
  have hgap : biquadSosOptVal f = biquadMomentOptVal f := by
    rw [biquadSosOptVal_eq_dualOptVal, biquadMomentOptVal_eq_primalOptVal, heq]
  have hval_eq : biquadPolyEval f yStar = z.ofLp.fst := by
    apply EReal.coe_injective
    calc (biquadPolyEval f yStar : EReal) = biquadMomentOptVal f := hyStar_val
      _ = biquadSosOptVal f := hgap.symm
      _ = (ProperCone.psdCone (Fin n₁ × Fin n₂)).dualOptVal (biquadRelaxMap n₁ n₂)
            (biquadRelaxRhs n₁ n₂) (biquadMomentCoeffMat f) := biquadSosOptVal_eq_dualOptVal f
      _ = (inner ℝ (biquadRelaxRhs n₁ n₂) z : EReal) := hyD.2
      _ = (z.ofLp.fst : EReal) := congrArg (fun r : ℝ ↦ (r : EReal)) hz_eq
  refine ⟨yStar, z.ofLp.fst, ⟨hyStar, fun y' hy' ↦ ?_⟩, ⟨hz_feas, fun γ' hγ' ↦ ?_⟩,
    hval_eq, hgap, hyStar_val.symm⟩
  · have hle : biquadMomentOptVal f ≤ (biquadPolyEval f y' : EReal) := by
      rw [biquadMomentOptVal_def]; exact sInf_le ⟨y', hy', rfl⟩
    exact EReal.coe_le_coe_iff.mp (hyStar_val.trans_le hle)
  · rw [hval_eq.symm]
    exact le_biquadPolyEval_of_mem_biquadSosFeasible hyStar hγ'

/-- Strong conic duality `d* = p*` for `0 < n₁, 0 < n₂`. -/
theorem biquadSosOptVal_eq_biquadMomentOptVal (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (f : BiquadTriIdx n₁ n₂ → ℝ) : biquadSosOptVal f = biquadMomentOptVal f :=
  (exists_isBiquadMomentOptimal_and_isBiquadSosOptimal hn₁ hn₂ f).choose_spec.choose_spec.2.2.2.1

end RelaxationAndDuality

/-! ### 3. Separable Matrices, Compactness of the Separable Hull, and Exactness -/

section SeparableMatrices
variable {n₁ n₂ : ℕ}

/-- Set of rank-one normalized separable Kronecker matrices `(a aᵀ) ⊗ (b bᵀ)` with
`‖a‖ = ‖b‖ = 1`. -/
def biquadSepAtomSet (n₁ n₂ : ℕ) : Set (SymmFrobenius (Fin n₁ × Fin n₂)) :=
  {X | ∃ (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)),
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ X = SymmFrobenius.outerSelf (kronOuterVec a b)}

@[simp, grind =] lemma mem_biquadSepAtomSet_iff {X : SymmFrobenius (Fin n₁ × Fin n₂)} :
    X ∈ biquadSepAtomSet n₁ n₂ ↔
      ∃ (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)),
        ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ X = SymmFrobenius.outerSelf (kronOuterVec a b) := Iff.rfl

/-- Continuity of `(a, b) ↦ SymmFrobenius.outerSelf (kronOuterVec a b)`. -/
@[fun_prop] theorem continuous_outerSelf_kronOuterVec (n₁ n₂ : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      SymmFrobenius.outerSelf (kronOuterVec p.1 p.2) := by
  have hm : ∀ u : BiquadTriIdx n₁ n₂,
      Continuous fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        biquadMomentVec p.1 p.2 u := fun u ↦ by
    simp_rw [biquadMomentVec_def]
    exact (((PiLp.continuous_apply 2 _ u.1.val.1).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ u.1.val.2).comp continuous_fst)).mul
      (((PiLp.continuous_apply 2 _ u.2.val.1).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 _ u.2.val.2).comp continuous_snd))
  simp_rw [← biquadGramLM_biquadMomentVec, biquadGramLM_def]
  exact continuous_finsetSum _ fun u _ ↦ (hm u).smul continuous_const

/-- Compactness of `Matrix.biquadSepAtomSet n₁ n₂`. -/
theorem isCompact_biquadSepAtomSet (n₁ n₂ : ℕ) : IsCompact (biquadSepAtomSet n₁ n₂) := by
  have himg : biquadSepAtomSet n₁ n₂ =
      (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        SymmFrobenius.outerSelf (kronOuterVec p.1 p.2)) ''
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin n₁)) 1 ×ˢ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1) := by
    ext X
    simp only [biquadSepAtomSet, Set.mem_image, Set.mem_prod, Metric.mem_sphere,
      dist_zero_right, Prod.exists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h.symm⟩,
      fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, b, ha, hb, h.symm⟩⟩
  rw [himg]
  exact ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).image
    (continuous_outerSelf_kronOuterVec n₁ n₂)

/-- Compactness of the convex hull of normalized separable Kronecker rank-one matrices. -/
theorem isCompact_convexHull_biquadSepAtomSet (n₁ n₂ : ℕ) :
    IsCompact (convexHull ℝ (biquadSepAtomSet n₁ n₂)) :=
  (isCompact_biquadSepAtomSet n₁ n₂).convexHull

/-- Closedness of the convex hull of normalized separable Kronecker rank-one matrices. -/
theorem isClosed_convexHull_biquadSepAtomSet (n₁ n₂ : ℕ) :
    IsClosed (convexHull ℝ (biquadSepAtomSet n₁ n₂)) :=
  (isCompact_convexHull_biquadSepAtomSet n₁ n₂).isClosed

/-- Predicate that a symmetric matrix `X` is separable in the Kronecker factorization
`\eqref{decomp:G[y]}`: a finite strictly positive combination of rank-one Kronecker matrices
`(a_s a_sᵀ) ⊗ (b_s b_sᵀ)` with unit factors. -/
def IsBiquadSeparable (X : SymmFrobenius (Fin n₁ × Fin n₂)) : Prop :=
  ∃ (r : ℕ) (lam : Fin r → ℝ)
    (a : Fin r → EuclideanSpace ℝ (Fin n₁)) (b : Fin r → EuclideanSpace ℝ (Fin n₂)),
    (∀ s, 0 < lam s) ∧ (∀ s, ‖a s‖ = 1) ∧ (∀ s, ‖b s‖ = 1) ∧
      X = ∑ s : Fin r, lam s • SymmFrobenius.outerSelf (kronOuterVec (a s) (b s))

lemma isBiquadSeparable_def (X : SymmFrobenius (Fin n₁ × Fin n₂)) : IsBiquadSeparable X =
    (∃ (r : ℕ) (lam : Fin r → ℝ) (a : Fin r → EuclideanSpace ℝ (Fin n₁))
      (b : Fin r → EuclideanSpace ℝ (Fin n₂)), (∀ s, 0 < lam s) ∧ (∀ s, ‖a s‖ = 1) ∧
        (∀ s, ‖b s‖ = 1) ∧
        X = ∑ s : Fin r, lam s • SymmFrobenius.outerSelf (kronOuterVec (a s) (b s))) := rfl

@[simp, grind =] theorem isBiquadSeparable_iff {X : SymmFrobenius (Fin n₁ × Fin n₂)} :
    IsBiquadSeparable X ↔ ∃ (r : ℕ) (lam : Fin r → ℝ)
      (a : Fin r → EuclideanSpace ℝ (Fin n₁)) (b : Fin r → EuclideanSpace ℝ (Fin n₂)),
      (∀ s, 0 < lam s) ∧ (∀ s, ‖a s‖ = 1) ∧ (∀ s, ‖b s‖ = 1) ∧
        X = ∑ s : Fin r, lam s • SymmFrobenius.outerSelf (kronOuterVec (a s) (b s)) := Iff.rfl

/-- Every normalized rank-one Kronecker matrix `outerSelf (kronOuterVec a b)` is separable. -/
theorem isBiquadSeparable_outerSelf {a : EuclideanSpace ℝ (Fin n₁)}
    {b : EuclideanSpace ℝ (Fin n₂)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    IsBiquadSeparable (SymmFrobenius.outerSelf (kronOuterVec a b)) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ zero_lt_one, fun _ ↦ ha, fun _ ↦ hb, by simp⟩

/-- Every separable matrix is positive semidefinite. -/
theorem posSemidef_toMatrix_of_isBiquadSeparable {X : SymmFrobenius (Fin n₁ × Fin n₂)}
    (hX : IsBiquadSeparable X) : X.toMatrix.PosSemidef := by
  rcases hX with ⟨r, lam, a, b, hlam, _, _, rfl⟩
  rw [map_sum]
  refine Matrix.posSemidef_sum _ fun s _ ↦ ?_
  rw [map_smul]
  exact (SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul (hlam s).le

/-- Unit-trace separable matrices coincide with `convexHull ℝ (biquadSepAtomSet n₁ n₂)`. -/
theorem isBiquadSeparable_and_trace_eq_one_iff_mem_convexHull
    {X : SymmFrobenius (Fin n₁ × Fin n₂)} :
    IsBiquadSeparable X ∧ X.toMatrix.trace = 1 ↔ X ∈ convexHull ℝ (biquadSepAtomSet n₁ n₂) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨r, lam, a, b, hlam, ha, hb, rfl⟩, htr⟩
    have hsum : ∑ s : Fin r, lam s = 1 := by
      rw [← htr, map_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, Matrix.trace_smul, smul_eq_mul, trace_toMatrix_outerSelf, norm_kronOuterVec,
        ha s, hb s, one_mul, one_pow, mul_one]
    rw [mem_convexHull_iff_exists_fintype]
    exact ⟨Fin r, inferInstance, lam, fun s ↦ SymmFrobenius.outerSelf (kronOuterVec (a s) (b s)),
      fun s ↦ (hlam s).le, hsum, fun s ↦ ⟨a s, b s, ha s, hb s, rfl⟩, rfl⟩
  · intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    rcases hmem with ⟨ι, _, w, p, hw0, hw1, hp, rfl⟩
    let tPos := Finset.univ.filter fun s : ι ↦ 0 < w s
    have hwpos : ∀ s ∈ tPos, 0 < w s := fun s hs ↦ (Finset.mem_filter.mp hs).2
    have hsum_eq : ∑ s : ι, w s • p s = ∑ s ∈ tPos, w s • p s := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : ι ↦ 0 < w s)]
      have hz : ∑ s ∈ Finset.univ.filter (fun s : ι ↦ ¬ 0 < w s), w s • p s = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          rw [le_antisymm (not_lt.mp (Finset.mem_filter.mp hs).2) (hw0 s), zero_smul]
      rw [hz, add_zero]
    let e := tPos.equivFin
    choose a b ha hb hpeq using fun s : tPos ↦ hp s.val
    refine ⟨⟨tPos.card, fun k ↦ w (e.symm k).val, fun k ↦ a (e.symm k), fun k ↦ b (e.symm k),
        fun k ↦ hwpos _ (e.symm k).property, fun k ↦ ha _, fun k ↦ hb _, ?_⟩, ?_⟩
    · rw [hsum_eq, ← tPos.sum_coe_sort, Fintype.sum_equiv e _
          (fun k ↦ w (e.symm k).val • SymmFrobenius.outerSelf
            (kronOuterVec (a (e.symm k)) (b (e.symm k)))) (fun s ↦ by
            simp only [Equiv.symm_apply_apply, hpeq s])]
    · rw [map_sum, Matrix.trace_sum]
      calc ∑ s : ι, (w s • p s).toMatrix.trace
        _ = ∑ s : ι, w s * (p s).toMatrix.trace := by simp [map_smul, smul_eq_mul]
        _ = ∑ s : ι, w s * 1 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            obtain ⟨a₀, b₀, ha₀, hb₀, hps⟩ := hp s
            rw [hps, trace_toMatrix_outerSelf, norm_kronOuterVec, ha₀, hb₀, one_mul, one_pow]
        _ = 1 := by simpa only [mul_one] using hw1

/-- Exactness of the biquadratic moment relaxation when an optimal Gram matrix `G[yStar]`
admits a finite strictly positive separable decomposition `\eqref{eq:sep_decomp}`: every component
pair `(a s, b s)` minimizes `biquadFormEval f` over all unit pairs `(a, b)`, and `p* = f*`. -/
theorem forall_isMin_of_isBiquadSeparable {f yStar : BiquadTriIdx n₁ n₂ → ℝ}
    (hyStar : IsBiquadMomentOptimal f yStar) {r : ℕ} {lam : Fin r → ℝ}
    {a : Fin r → EuclideanSpace ℝ (Fin n₁)} {b : Fin r → EuclideanSpace ℝ (Fin n₂)}
    (hlam : ∀ s, 0 < lam s) (ha : ∀ s, ‖a s‖ = 1) (hb : ∀ s, ‖b s‖ = 1)
    (hsep : biquadGramLM n₁ n₂ yStar =
      ∑ s : Fin r, lam s • SymmFrobenius.outerSelf (kronOuterVec (a s) (b s))) :
    ∑ s : Fin r, lam s = 1 ∧
      ∀ s : Fin r,
        biquadFormEval f (a s) (b s) = biquadPolyEval f yStar ∧
        (biquadFormEval f (a s) (b s) : EReal) = biquadMomentOptVal f ∧
        ∀ a' b', ‖a'‖ = 1 → ‖b'‖ = 1 →
          biquadFormEval f (a s) (b s) ≤ biquadFormEval f a' b' := by
  have hyFeas := hyStar.1
  have htr : (biquadGramLM n₁ n₂ yStar).toMatrix.trace = 1 := hyFeas.1
  have hsum_lam : ∑ s : Fin r, lam s = 1 := by
    rw [hsep, map_sum, Matrix.trace_sum] at htr
    calc ∑ s : Fin r, lam s
      _ = ∑ s : Fin r,
            (lam s • SymmFrobenius.outerSelf (kronOuterVec (a s) (b s))).toMatrix.trace :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [map_smul, Matrix.trace_smul, smul_eq_mul, trace_toMatrix_outerSelf,
              norm_kronOuterVec, ha s, hb s, one_mul, one_pow, mul_one]
      _ = 1 := htr
  have hyEq : yStar = ∑ s : Fin r, lam s • biquadMomentVec (a s) (b s) := by
    apply biquadGramLM_injective; rw [hsep, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, biquadGramLM_biquadMomentVec]
  have hpair : biquadPolyEval f yStar = ∑ s : Fin r, lam s * biquadFormEval f (a s) (b s) := by
    rw [hyEq, biquadPolyEval_def]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [biquadFormEval_def, biquadPolyEval_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hge : ∀ s : Fin r, biquadPolyEval f yStar ≤ biquadFormEval f (a s) (b s) := fun s ↦
    hyStar.2 _ (biquadMomentVec_mem_biquadMomentFeasible (ha s) (hb s))
  have hdiff_sum : ∑ s : Fin r, lam s * (biquadFormEval f (a s) (b s) - biquadPolyEval f yStar) =
      0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hpair, hsum_lam, one_mul,
      sub_self]
  have hzero_term : ∀ s ∈ Finset.univ,
      lam s * (biquadFormEval f (a s) (b s) - biquadPolyEval f yStar) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_nonneg (hlam s).le (sub_nonneg.mpr (hge s))).mp hdiff_sum
  have hopt_val : biquadMomentOptVal f = (biquadPolyEval f yStar : EReal) := by
    rw [biquadMomentOptVal_def]
    exact le_antisymm (sInf_le ⟨yStar, hyFeas, rfl⟩)
      (le_sInf fun t ⟨y', hy', ht⟩ ↦ ht ▸ EReal.coe_le_coe_iff.mpr (hyStar.2 y' hy'))
  refine ⟨hsum_lam, fun s ↦ ?_⟩
  have hsub0 : biquadFormEval f (a s) (b s) - biquadPolyEval f yStar = 0 :=
    (mul_eq_zero.mp (hzero_term s (Finset.mem_univ s))).resolve_left (hlam s).ne'
  have heq : biquadFormEval f (a s) (b s) = biquadPolyEval f yStar := sub_eq_zero.mp hsub0
  refine ⟨heq, by rw [heq, hopt_val], fun a' b' ha' hb' ↦ ?_⟩
  rw [heq]; exact hyStar.2 _ (biquadMomentVec_mem_biquadMomentFeasible ha' hb')

end SeparableMatrices

/-! ### 4. Choi's Biquadratic Form and Strict Relaxation Gap -/

section ChoiCounterexample

/-- Choi's famous globally nonnegative biquadratic form `h(a, b)` on `ℝ^3 × ℝ^3` that is not a
sum of squares of bilinear forms. -/
noncomputable def choiBiquadForm (a b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a.ofLp 0 ^ 2 * b.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 * b.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 * b.ofLp 2 ^ 2 +
    2 * (a.ofLp 0 ^ 2 * b.ofLp 1 ^ 2 + a.ofLp 1 ^ 2 * b.ofLp 2 ^ 2 +
      a.ofLp 2 ^ 2 * b.ofLp 0 ^ 2) -
    2 * a.ofLp 0 * a.ofLp 1 * b.ofLp 0 * b.ofLp 1 -
    2 * a.ofLp 0 * a.ofLp 2 * b.ofLp 0 * b.ofLp 2 -
    2 * a.ofLp 1 * a.ofLp 2 * b.ofLp 1 * b.ofLp 2

lemma choiBiquadForm_def (a b : EuclideanSpace ℝ (Fin 3)) :
    choiBiquadForm a b =
      a.ofLp 0 ^ 2 * b.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 * b.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 * b.ofLp 2 ^ 2 +
        2 * (a.ofLp 0 ^ 2 * b.ofLp 1 ^ 2 + a.ofLp 1 ^ 2 * b.ofLp 2 ^ 2 +
          a.ofLp 2 ^ 2 * b.ofLp 0 ^ 2) -
        2 * a.ofLp 0 * a.ofLp 1 * b.ofLp 0 * b.ofLp 1 -
        2 * a.ofLp 0 * a.ofLp 2 * b.ofLp 0 * b.ofLp 2 -
        2 * a.ofLp 1 * a.ofLp 2 * b.ofLp 1 * b.ofLp 2 := rfl

/-- Coefficients of `Matrix.choiBiquadForm` indexed by `Matrix.BiquadTriIdx 3 3`. -/
def choiBiquadCoeff : BiquadTriIdx 3 3 → ℝ := fun u ↦
  match u.1.val, u.2.val with
  | (0, 0), (0, 0) | (1, 1), (1, 1) | (2, 2), (2, 2) => 1
  | (0, 0), (1, 1) | (1, 1), (2, 2) | (2, 2), (0, 0) => 2
  | (0, 1), (0, 1) | (0, 2), (0, 2) | (1, 2), (1, 2) => -2
  | _, _ => 0

private lemma sum_upperTriIdx_three (g : UpperTriIdx 3 → ℝ) :
    ∑ p : UpperTriIdx 3, g p =
      g ⟨(0, 0), by decide⟩ + g ⟨(0, 1), by decide⟩ + g ⟨(0, 2), by decide⟩ +
        g ⟨(1, 1), by decide⟩ + g ⟨(1, 2), by decide⟩ + g ⟨(2, 2), by decide⟩ := by
  let f : Fin 6 → UpperTriIdx 3 := fun k ↦ match k.val with
    | 0 => ⟨(0, 0), by decide⟩ | 1 => ⟨(0, 1), by decide⟩ | 2 => ⟨(0, 2), by decide⟩
    | 3 => ⟨(1, 1), by decide⟩ | 4 => ⟨(1, 2), by decide⟩ | _ => ⟨(2, 2), by decide⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  have hf_surj : Function.Surjective f := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide) | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Fin.sum_univ_six]
  rfl

/-- Evaluating `Matrix.choiBiquadCoeff` recovers `Matrix.choiBiquadForm`. -/
@[simp] theorem biquadFormEval_choiBiquadCoeff (a b : EuclideanSpace ℝ (Fin 3)) :
    biquadFormEval choiBiquadCoeff a b = choiBiquadForm a b := by
  rw [biquadFormEval_def, biquadPolyEval_def, Fintype.sum_prod_type]
  simp only [sum_upperTriIdx_three, biquadMomentVec_apply, choiBiquadCoeff, choiBiquadForm_def]
  ring

/-- Global nonnegativity of Choi's biquadratic form on `ℝ^3 × ℝ^3`. -/
theorem choiBiquadForm_nonneg (a b : EuclideanSpace ℝ (Fin 3)) : 0 ≤ choiBiquadForm a b := by
  rw [choiBiquadForm_def]
  set x := a.ofLp 0; set y := a.ofLp 1; set z := a.ofLp 2
  set u := b.ofLp 0; set v := b.ofLp 1; set w := b.ofLp 2
  set m₁ := x ^ 2 + 2 * z ^ 2
  rcases (by positivity : 0 ≤ m₁).eq_or_lt with h0 | hm₁pos
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    have hz0 : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg z]
    rw [hx0, hz0]; nlinarith [sq_nonneg (y * v), sq_nonneg (y * w)]
  · set A := x ^ 4 + 2 * x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2
    have hid1 : m₁ * (x ^ 2 * u ^ 2 + y ^ 2 * v ^ 2 + z ^ 2 * w ^ 2 +
        2 * (x ^ 2 * v ^ 2 + y ^ 2 * w ^ 2 + z ^ 2 * u ^ 2) -
        2 * x * y * u * v - 2 * x * z * u * w - 2 * y * z * v * w) =
        (m₁ * u - x * y * v - x * z * w) ^ 2 +
          (2 * A * v ^ 2 - 4 * y * z * (x ^ 2 + z ^ 2) * v * w +
            2 * (z ^ 4 + 2 * y ^ 2 * z ^ 2 + x ^ 2 * y ^ 2) * w ^ 2) := by dsimp [m₁, A]; ring
    have hrem : 0 ≤ 2 * A * v ^ 2 - 4 * y * z * (x ^ 2 + z ^ 2) * v * w +
        2 * (z ^ 4 + 2 * y ^ 2 * z ^ 2 + x ^ 2 * y ^ 2) * w ^ 2 := by
      rcases (by positivity : 0 ≤ A).eq_or_lt with hA0 | hApos
      · have hx2 : x ^ 2 = 0 := sq_eq_zero_iff.mp (by
          dsimp [A] at hA0
          nlinarith [sq_nonneg (x ^ 2), sq_nonneg (x * z), sq_nonneg (y * z)])
        have hx0 : x = 0 := sq_eq_zero_iff.mp hx2
        have hyz0 : y * z = 0 := sq_eq_zero_iff.mp (by
          dsimp [A] at hA0
          nlinarith [sq_nonneg (x ^ 2), sq_nonneg (x * z), sq_nonneg (y * z)])
        have heq : 2 * A * v ^ 2 - 4 * y * z * (x ^ 2 + z ^ 2) * v * w +
            2 * (z ^ 4 + 2 * y ^ 2 * z ^ 2 + x ^ 2 * y ^ 2) * w ^ 2 = 2 * z ^ 4 * w ^ 2 := by
          rw [hA0.symm, hx0]
          linear_combination -(4 * (0 ^ 2 + z ^ 2) * v * w - 4 * (y * z) * w ^ 2) * hyz0
        rw [heq]; positivity
      · have hid2 : A * (2 * A * v ^ 2 - 4 * y * z * (x ^ 2 + z ^ 2) * v * w +
            2 * (z ^ 4 + 2 * y ^ 2 * z ^ 2 + x ^ 2 * y ^ 2) * w ^ 2) =
            2 * (A * v - y * z * (x ^ 2 + z ^ 2) * w) ^ 2 +
              2 * m₁ * (x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 +
                x ^ 2 * y ^ 2 * z ^ 2) * w ^ 2 := by dsimp [m₁, A]; ring
        exact nonneg_of_mul_nonneg_right (by rw [hid2]; positivity) hApos
    exact nonneg_of_mul_nonneg_right
      (by rw [hid1]; exact add_nonneg (sq_nonneg _) hrem) hm₁pos

private lemma single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι ℝ) (p q : ι) :
    Pi.single p (1 : ℝ) ⬝ᵥ (Y *ᵥ Pi.single q 1) = Y p q := by
  rw [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

private lemma posSemidef_offDiag_eq_zero_of_diag_eq_zero {ι : Type*} [Finite ι]
    {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) {p : ι} (hp : Y p p = 0) (q : ι) :
    Y p q = 0 ∧ Y q p = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have hsym : Y q p = Y p q := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hY.isHermitian p) q
  have hquad (t : ℝ) : 0 ≤ Y q q + 2 * t * Y p q := by
    let v : ι → ℝ := Pi.single q (1 : ℝ) + t • Pi.single p 1
    have h0 := hY.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at h0
    simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul, single_dotProduct_mulVec_single, hsym, hp] at h0
    linarith [mul_self_nonneg t]
  have hpq0 : Y p q = 0 := by
    by_contra hne
    have hneg := hquad (-(Y q q + 1) / (2 * Y p q))
    have hmul : 2 * (-(Y q q + 1) / (2 * Y p q)) * Y p q = -(Y q q + 1) := by field_simp
    linarith
  exact ⟨hpq0, hsym.trans hpq0⟩

private lemma choi_pair_eval {Y : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ}
    (hsym : ∀ p q, Y p q = Y q p) (i j : Fin 3) (s₁ s₂ : ℝ) :
    let a := EuclideanSpace.single i (1 : ℝ) + s₁ • EuclideanSpace.single j 1
    let b := EuclideanSpace.single i (1 : ℝ) + s₂ • EuclideanSpace.single j 1
    (kronOuterVec a b).ofLp ⬝ᵥ (Y *ᵥ (kronOuterVec a b).ofLp) =
      Y (i, i) (i, i) + (s₁ * s₂) ^ 2 * Y (j, j) (j, j) +
        s₂ ^ 2 * Y (i, j) (i, j) + s₁ ^ 2 * Y (j, i) (j, i) +
        2 * (s₁ * s₂) * Y (i, i) (j, j) + 2 * s₂ * Y (i, i) (i, j) +
        2 * s₁ * Y (i, i) (j, i) + 2 * s₁ * s₂ ^ 2 * Y (j, j) (i, j) +
        2 * s₁ ^ 2 * s₂ * Y (j, j) (j, i) + 2 * s₁ * s₂ * Y (i, j) (j, i) := by
  intro a b
  have hij_vec : (kronOuterVec a b).ofLp =
      Pi.single (i, i) 1 + (s₁ * s₂) • Pi.single (j, j) 1 +
        s₂ • Pi.single (i, j) 1 + s₁ • Pi.single (j, i) 1 := by
    ext ⟨r, s⟩
    simp only [a, b, kronOuterVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
      Prod.ext_iff]
    by_cases hij : i = j
    · subst hij
      by_cases hri : r = i <;> by_cases hsi : s = i <;> simp [hri, hsi]; ring
    · by_cases hri : r = i <;> by_cases hrj : r = j <;>
        by_cases hsi : s = i <;> by_cases hsj : s = j <;>
        first
        | exact absurd (hri.symm.trans hrj) hij
        | exact absurd (hsi.symm.trans hsj) hij
        | simp [hri, hrj, hsi, hsj, hij, Ne.symm hij]
  rw [hij_vec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, smul_eq_mul, single_dotProduct_mulVec_single]
  rw [hsym (j, j) (i, i), hsym (i, j) (i, i), hsym (j, i) (i, i),
    hsym (i, j) (j, j), hsym (j, i) (j, j), hsym (j, i) (i, j)]
  ring

private lemma choi_pair_form {i j : Fin 3} {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (hcyc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) :
    choiBiquadForm (EuclideanSpace.single i 1 + s₁ • EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1 + s₂ • EuclideanSpace.single j 1) = 4 - 2 * s₁ * s₂ := by
  have ha (p q : Fin 3) (hpq : p ≠ q) (s : ℝ) :
      (EuclideanSpace.single p (1 : ℝ) + s • EuclideanSpace.single q 1).ofLp p = 1 ∧
      (EuclideanSpace.single p (1 : ℝ) + s • EuclideanSpace.single q 1).ofLp q = s :=
    ⟨by simp [EuclideanSpace.single, hpq], by simp [EuclideanSpace.single, hpq.symm]⟩
  have hz (p q r : Fin 3) (hp : r ≠ p) (hq : r ≠ q) (s : ℝ) :
      (EuclideanSpace.single p (1 : ℝ) + s • EuclideanSpace.single q 1).ofLp r = 0 := by
    simp [EuclideanSpace.single, hp, hq]
  rw [choiBiquadForm_def]
  rcases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [(ha 0 1 (by decide) s₁).1, (ha 0 1 (by decide) s₁).2,
      hz 0 1 2 (by decide) (by decide) s₁, (ha 0 1 (by decide) s₂).1,
      (ha 0 1 (by decide) s₂).2, hz 0 1 2 (by decide) (by decide) s₂]
    linear_combination s₂ ^ 2 * hs₁ + 3 * hs₂
  · rw [hz 1 2 0 (by decide) (by decide) s₁, (ha 1 2 (by decide) s₁).1,
      (ha 1 2 (by decide) s₁).2, hz 1 2 0 (by decide) (by decide) s₂,
      (ha 1 2 (by decide) s₂).1, (ha 1 2 (by decide) s₂).2]
    linear_combination s₂ ^ 2 * hs₁ + 3 * hs₂
  · rw [(ha 2 0 (by decide) s₁).2, hz 2 0 1 (by decide) (by decide) s₁,
      (ha 2 0 (by decide) s₁).1, (ha 2 0 (by decide) s₂).2,
      hz 2 0 1 (by decide) (by decide) s₂, (ha 2 0 (by decide) s₂).1]
    linear_combination s₂ ^ 2 * hs₁ + 3 * hs₂

private lemma choi_cross_eq_neg_one {Y : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ}
    (hY : Y.PosSemidef)
    (hform : ∀ a b,
      (kronOuterVec a b).ofLp ⬝ᵥ (Y *ᵥ (kronOuterVec a b).ofLp) = choiBiquadForm a b)
    {i j : Fin 3} (hdiag : Y (j, i) (j, i) = 0)
    (hcyc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) :
    Y (i, i) (j, j) = -1 := by
  have hsym : ∀ p q, Y p q = Y q p := fun p q ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hY.isHermitian q) p
  have heval (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) := by
    have h := hform (EuclideanSpace.single i 1 + s₁ • EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1 + s₂ • EuclideanSpace.single j 1)
    rwa [choi_pair_eval hsym i j s₁ s₂, choi_pair_form hs₁ hs₂ hcyc] at h
  have hp := heval 1 1 (by norm_num) (by norm_num)
  have hm := heval (-1) (-1) (by norm_num) (by norm_num)
  have hpm := heval 1 (-1) (by norm_num) (by norm_num)
  have hmp := heval (-1) 1 (by norm_num) (by norm_num)
  have hn := (posSemidef_offDiag_eq_zero_of_diag_eq_zero hY hdiag (i, j)).2
  linarith

/-- Choi's biquadratic form does not lie in `Matrix.biquadSosCone 3 3`. -/
theorem choiBiquadCoeff_not_mem_biquadSosCone : choiBiquadCoeff ∉ biquadSosCone 3 3 := by
  rw [mem_biquadSosCone_iff_exists_posSemidef]
  rintro ⟨Y, hY, heval⟩
  have hform (a b : EuclideanSpace ℝ (Fin 3)) :
      (kronOuterVec a b).ofLp ⬝ᵥ (Y *ᵥ (kronOuterVec a b).ofLp) = choiBiquadForm a b := by
    rw [← heval a b, biquadFormEval_choiBiquadCoeff]
  have he (i k : Fin 3) :
      Y (i, k) (i, k) =
        choiBiquadForm (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    rw [← hform]
    have hk : (kronOuterVec (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k 1)).ofLp =
        Pi.single (i, k) 1 := by
      ext ⟨r, s⟩
      simp only [kronOuterVec_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
        Prod.ext_iff]
      by_cases hr : r = i <;> by_cases hs : s = k <;> simp [hr, hs]
    rw [hk, single_dotProduct_mulVec_single]
  have hs (i k : Fin 3) :
      Y (i, k) (i, k) = if i = k then (1 : ℝ) else
        if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 0) then 2 else 0 := by
    rw [he, choiBiquadForm_def]; fin_cases i <;> fin_cases k <;> simp [EuclideanSpace.single]
  have hsym : ∀ p q, Y p q = Y q p := fun p q ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hY.isHermitian q) p
  have hcross01 : Y (0, 0) (1, 1) = -1 :=
    choi_cross_eq_neg_one hY hform (by simp [hs]) (Or.inl ⟨rfl, rfl⟩)
  have hcross12 : Y (1, 1) (2, 2) = -1 :=
    choi_cross_eq_neg_one hY hform (by simp [hs]) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hcross20 : Y (2, 2) (0, 0) = -1 :=
    choi_cross_eq_neg_one hY hform (by simp [hs]) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let w : Fin 3 × Fin 3 → ℝ := Pi.single (0, 0) 1 + Pi.single (1, 1) 1 + Pi.single (2, 2) 1
  have hneg := hY.dotProduct_mulVec_nonneg w
  simp only [star_trivial, w, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    single_dotProduct_mulVec_single] at hneg
  rw [hsym (1, 1) (0, 0), hsym (2, 2) (1, 1), hsym (0, 0) (2, 2),
    hs 0 0, hs 1 1, hs 2 2, hcross01, hcross12, hcross20] at hneg
  norm_num at hneg

/-- Whenever an upper bound `c` for a unit pair `(a₀, b₀)` satisfies
`f - c • biquadTraceVec ∉ Q`, the biquadratic moment–SOS relaxation exhibits a strict gap
`d* = p* < c`. -/
theorem biquadSosOptVal_lt_of_not_mem_biquadSosCone {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {f : BiquadTriIdx n₁ n₂ → ℝ} {c : ℝ}
    {a₀ : EuclideanSpace ℝ (Fin n₁)} {b₀ : EuclideanSpace ℝ (Fin n₂)}
    (ha₀ : ‖a₀‖ = 1) (hb₀ : ‖b₀‖ = 1) (hle : biquadFormEval f a₀ b₀ ≤ c)
    (hnot : f - c • biquadTraceVec n₁ n₂ ∉ biquadSosCone n₁ n₂) :
    biquadSosOptVal f = biquadMomentOptVal f ∧ biquadMomentOptVal f < (c : EReal) := by
  obtain ⟨yStar, γStar, _, hγStar, _, hgap, _⟩ :=
    exists_isBiquadMomentOptimal_and_isBiquadSosOptimal hn₁ hn₂ f
  have hle_c : γStar ≤ c :=
    (le_biquadPolyEval_of_mem_biquadSosFeasible
      (biquadMomentVec_mem_biquadMomentFeasible ha₀ hb₀) hγStar.1).trans hle
  have hlt_c : γStar < c := by
    refine lt_of_le_of_ne hle_c fun heq ↦ hnot ?_
    rw [← heq]
    exact hγStar.1
  have hd_eq : biquadSosOptVal f = (γStar : EReal) := by
    rw [biquadSosOptVal_def]
    exact le_antisymm
      (sSup_le fun t ⟨γ', hγ', ht⟩ ↦ ht ▸ EReal.coe_le_coe_iff.mpr (hγStar.2 γ' hγ'))
      (le_sSup ⟨γStar, hγStar.1, rfl⟩)
  exact ⟨hgap, by rw [← hgap, hd_eq]; exact EReal.coe_lt_coe_iff.mpr hlt_c⟩

end ChoiCounterexample

end Matrix
