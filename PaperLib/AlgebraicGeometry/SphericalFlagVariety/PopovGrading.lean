/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovBigCell
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Semi-Invariant Obstructions and Maximal-Parabolic `ℤ`-Gradings

This module provides the foundational differential-algebraic obstruction tools and maximal-parabolic
`ℤ`-grading machinery for Popov's maximal-parabolic classification over characteristic-zero fields.

## Main declarations

- **Directional derivatives & semi-invariant obstruction**: `dirDeriv` (with `dirDeriv_zero`,
  `dirDeriv_one`, `dirDeriv_C`, `dirDeriv_X`, `dirDeriv_add`, `dirDeriv_sub`, `dirDeriv_neg`,
  `dirDeriv_mul`, `dirDeriv_C_mul`, `dirDeriv_smul`, `dirDeriv_sum`, `dirDeriv_prod`, and
  rational witness `dirDeriv_mul_witness_rat`), `lineEval`, `false_of_semiInvariant_pair_avoiding`.
- **Equivariant determinant semi-invariants**: `sum_det_updateRow_eq_sum_det_updateCol`,
  `dirDeriv_det`, `det_semiInvariant_of_equivariant`,
  `det_semiInvariant_of_equivariant_submatrix`, `map_dirDeriv_mul_of_equivariant`,
  `map_dirDeriv_add_smul_of_equivariant`.
- **Maximal-parabolic `ℤ`-grading & Levi subalgebra**: `gradePred`, `instDecidablePredGradePred`,
  `GradeIdx`, `gradeSubmodule`, `gradeProj`, `gradeBasis`, `lie_gradeSubmodule_mem`,
  `leviSubalgebra`, `gradeProj_lie_of_mem_levi`, `rootNeg`, `rootCoord_reflectionPerm_self_neg`,
  `gradeIdxNegEquiv`, `mem_parabolicIntersectOpp_iff_of_opp`,
  `parabolicIntersectOpp_eq_leviSubalgebra`.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open scoped TensorProduct

/-! ### Directional Derivatives and Two-Point Semi-Invariant Obstruction -/

section SemiInvariantObstruction

variable {K : Type u}

/-- Directional derivative of a multivariate polynomial at `x` along vector `w`. -/
noncomputable def dirDeriv [CommSemiring K] {σ : Type*} [Fintype σ]
    (w x : σ → K) (P : MvPolynomial σ K) : K :=
  ∑ s : σ, w s * MvPolynomial.eval x (MvPolynomial.pderiv s P)

/-- The directional derivative of the zero polynomial is zero. -/
@[simp]
theorem dirDeriv_zero [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K) :
    dirDeriv w x (0 : MvPolynomial σ K) = 0 := by
  simp [dirDeriv]

/-- The directional derivative of the constant polynomial `1` is zero. -/
@[simp]
theorem dirDeriv_one [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K) :
    dirDeriv w x (1 : MvPolynomial σ K) = 0 := by
  simp [dirDeriv]

/-- The directional derivative of a constant polynomial is zero. -/
@[simp]
theorem dirDeriv_C [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K) (a : K) :
    dirDeriv w x (MvPolynomial.C a) = 0 := by
  simp [dirDeriv]

/-- The directional derivative of the variable `X s` along `w` is `w s`. -/
@[simp]
theorem dirDeriv_X [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K) (s : σ) :
    dirDeriv w x (MvPolynomial.X s) = w s := by
  classical
  simp only [dirDeriv, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (MvPolynomial.eval x),
    map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Directional derivative is additive in the polynomial argument. -/
@[simp]
theorem dirDeriv_add [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K)
    (P Q : MvPolynomial σ K) :
    dirDeriv w x (P + Q) = dirDeriv w x P + dirDeriv w x Q := by
  simp [dirDeriv, mul_add, Finset.sum_add_distrib]

/-- Directional derivative preserves subtraction of polynomials. -/
@[simp]
theorem dirDeriv_sub [CommRing K] {σ : Type*} [Fintype σ] (w x : σ → K)
    (P Q : MvPolynomial σ K) :
    dirDeriv w x (P - Q) = dirDeriv w x P - dirDeriv w x Q := by
  simp [dirDeriv, mul_sub, Finset.sum_sub_distrib]

/-- Directional derivative commutes with negation of polynomials. -/
@[simp]
theorem dirDeriv_neg [CommRing K] {σ : Type*} [Fintype σ] (w x : σ → K)
    (P : MvPolynomial σ K) :
    dirDeriv w x (-P) = -dirDeriv w x P := by
  simp [dirDeriv, Finset.sum_neg_distrib]

/-- Leibniz product rule for the directional derivative `dirDeriv`. -/
theorem dirDeriv_mul [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K)
    (P Q : MvPolynomial σ K) :
    dirDeriv w x (P * Q) =
      dirDeriv w x P * MvPolynomial.eval x Q + MvPolynomial.eval x P * dirDeriv w x Q := by
  simp only [dirDeriv, MvPolynomial.pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Directional derivative pulls constant polynomial factors `C c` outside. -/
theorem dirDeriv_C_mul [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K) (c : K)
    (P : MvPolynomial σ K) :
    dirDeriv w x (MvPolynomial.C c * P) = c * dirDeriv w x P := by
  rw [dirDeriv_mul, dirDeriv_C, zero_mul, zero_add, MvPolynomial.eval_C]

/-- Directional derivative is scalar-linear in the polynomial argument. -/
@[simp]
theorem dirDeriv_smul [CommSemiring K] {σ : Type*} [Fintype σ] (w x : σ → K) (c : K)
    (P : MvPolynomial σ K) :
    dirDeriv w x (c • P) = c * dirDeriv w x P := by
  rw [MvPolynomial.smul_eq_C_mul, dirDeriv_C_mul]

/-- Directional derivative distributes over finite sums of polynomials. -/
theorem dirDeriv_sum [CommSemiring K] {σ ι : Type*} [Fintype σ] (w x : σ → K)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    dirDeriv w x (∑ i ∈ s, f i) = ∑ i ∈ s, dirDeriv w x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, dirDeriv_add, ih, Finset.sum_insert ha]

/-- Leibniz product rule for the directional derivative of a finite product. -/
theorem dirDeriv_prod [CommSemiring K] {σ ι : Type*} [Fintype σ] [DecidableEq ι] (w x : σ → K)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    dirDeriv w x (∏ i ∈ s, f i) =
      ∑ i ∈ s, dirDeriv w x (f i) * ∏ j ∈ s.erase i, MvPolynomial.eval x (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, dirDeriv_mul, ih, map_prod, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

/-- Concrete rational witness evaluating `dirDeriv` of `X 0 * X 1` on `Fin 2 → ℚ`. -/
theorem dirDeriv_mul_witness_rat :
    dirDeriv (fun i : Fin 2 ↦ if i = 0 then (2 : ℚ) else 3)
      (fun i : Fin 2 ↦ if i = 0 then (5 : ℚ) else 7)
      (MvPolynomial.X 0 * MvPolynomial.X 1) = 29 := by
  rw [dirDeriv_mul, dirDeriv_X, dirDeriv_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
  norm_num

private theorem exists_pow_X_mul_eval_zero_ne_zero [Field K] {f : Polynomial K} (hf : f ≠ 0) :
    ∃ (k : ℕ) (g : Polynomial K), f = Polynomial.X ^ k * g ∧ g.eval 0 ≠ 0 := by
  suffices ∀ n (f : Polynomial K), f.natDegree ≤ n → f ≠ 0 →
      ∃ (k : ℕ) (g : Polynomial K), f = Polynomial.X ^ k * g ∧ g.eval 0 ≠ 0 from
    this f.natDegree f le_rfl hf
  intro n
  induction n with
  | zero =>
    intro f hdeg hf0
    refine ⟨0, f, by simp, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hf0 ⊢
    simpa [Polynomial.eval_C] using hf0
  | succ n ih =>
    intro f hdeg hf0
    by_cases h0 : f.eval 0 ≠ 0
    · exact ⟨0, f, by simp, h0⟩
    · push Not at h0
      have hdvd : Polynomial.X ∣ f := by
        simpa [Polynomial.IsRoot] using Polynomial.dvd_iff_isRoot.mpr h0
      obtain ⟨h, hh⟩ := hdvd
      have hh0 : h ≠ 0 := fun hzero ↦ hf0 (by simp [hh, hzero])
      have hdeg_h : h.natDegree ≤ n := by
        have h1 : f.natDegree = 1 + h.natDegree := by
          rw [hh, Polynomial.natDegree_mul Polynomial.X_ne_zero hh0, Polynomial.natDegree_X]
        omega
      obtain ⟨k, g, hhg, hg0⟩ := ih h hdeg_h hh0
      refine ⟨k + 1, g, ?_, hg0⟩
      rw [hh, hhg, pow_succ']
      ring

private theorem wronskian_zero_same_order [Field K] [CharZero K]
    {p q p₁ q₁ : Polynomial K} {k l : ℕ}
    (hp : p = Polynomial.X ^ k * p₁) (hq : q = Polynomial.X ^ l * q₁)
    (hp₁ : p₁.eval 0 ≠ 0) (hq₁ : q₁.eval 0 ≠ 0)
    (hW : q * Polynomial.derivative p - p * Polynomial.derivative q = 0) :
    k = l ∧ q₁ * Polynomial.derivative p₁ - p₁ * Polynomial.derivative q₁ = 0 := by
  have hXmul : ∀ (n : ℕ) (f : Polynomial K),
      Polynomial.X * Polynomial.derivative (Polynomial.X ^ n * f) =
        Polynomial.X ^ n * (Polynomial.C (n : K) * f + Polynomial.X * Polynomial.derivative f) := by
    intro n f
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have h0 : Polynomial.X * (q * Polynomial.derivative p - p * Polynomial.derivative q) = 0 := by
    rw [hW, mul_zero]
  have hfact : Polynomial.X * (q * Polynomial.derivative p - p * Polynomial.derivative q) =
      Polynomial.X ^ (k + l) *
        (Polynomial.C ((k : K) - (l : K)) * (p₁ * q₁) +
          Polynomial.X * (q₁ * Polynomial.derivative p₁ - p₁ * Polynomial.derivative q₁)) := by
    rw [mul_sub, show Polynomial.X * (q * Polynomial.derivative p) =
          q * (Polynomial.X * Polynomial.derivative p) by ring,
      show Polynomial.X * (p * Polynomial.derivative q) =
          p * (Polynomial.X * Polynomial.derivative q) by ring,
      hp, hq, hXmul k p₁, hXmul l q₁, map_sub, pow_add]
    ring
  rw [hfact] at h0
  have hcore : Polynomial.C ((k : K) - (l : K)) * (p₁ * q₁) +
      Polynomial.X * (q₁ * Polynomial.derivative p₁ - p₁ * Polynomial.derivative q₁) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  have hev0 := congrArg (Polynomial.eval 0) hcore
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    zero_mul, add_zero, Polynomial.eval_zero] at hev0
  have hkl_K : (k : K) - (l : K) = 0 :=
    (mul_eq_zero.mp hev0).resolve_right (mul_ne_zero hp₁ hq₁)
  have hkl : k = l := Nat.cast_injective (sub_eq_zero.mp hkl_K)
  rw [hkl_K, map_zero, zero_mul, zero_add] at hcore
  exact ⟨hkl, (mul_eq_zero.mp hcore).resolve_left Polynomial.X_ne_zero⟩

private theorem poly_cross_eq_of_wronskian_zero [Field K] [CharZero K]
    {p q : Polynomial K}
    (hW : q * Polynomial.derivative p - p * Polynomial.derivative q = 0) :
    p.eval 0 * q.eval 1 = p.eval 1 * q.eval 0 := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨k, p₁, hp_eq, hp₁⟩ := exists_pow_X_mul_eval_zero_ne_zero hp
  obtain ⟨l, q₁, hq_eq, hq₁⟩ := exists_pow_X_mul_eval_zero_ne_zero hq
  obtain ⟨hkl, hW₁⟩ := wronskian_zero_same_order hp_eq hq_eq hp₁ hq₁ hW
  let r : Polynomial K := Polynomial.C (q₁.eval 0) * p₁ - Polynomial.C (p₁.eval 0) * q₁
  have hr0 : r = 0 := by
    by_contra hr_ne
    obtain ⟨m, r₁, hr_eq, hr₁⟩ := exists_pow_X_mul_eval_zero_ne_zero hr_ne
    have hWr : q₁ * Polynomial.derivative r - r * Polynomial.derivative q₁ = 0 := by
      simp only [r, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add]
      calc q₁ * (Polynomial.C (q₁.eval 0) * Polynomial.derivative p₁ -
              Polynomial.C (p₁.eval 0) * Polynomial.derivative q₁) -
            (Polynomial.C (q₁.eval 0) * p₁ - Polynomial.C (p₁.eval 0) * q₁) *
              Polynomial.derivative q₁
          = Polynomial.C (q₁.eval 0) *
              (q₁ * Polynomial.derivative p₁ - p₁ * Polynomial.derivative q₁) := by ring
        _ = 0 := by rw [hW₁, mul_zero]
    have hq₁_eq : q₁ = Polynomial.X ^ 0 * q₁ := by simp
    obtain ⟨hm0, _⟩ := wronskian_zero_same_order hr_eq hq₁_eq hr₁ hq₁ hWr
    have hrev : r.eval 0 = 0 := by simp [r, mul_comm]
    rw [hr_eq, hm0, pow_zero, one_mul] at hrev
    exact hr₁ hrev
  have hrel : Polynomial.C (q₁.eval 0) * p₁ = Polynomial.C (p₁.eval 0) * q₁ :=
    sub_eq_zero.mp hr0
  cases k with
  | zero =>
    rw [← hkl, pow_zero, one_mul] at hq_eq
    rw [pow_zero, one_mul] at hp_eq
    rw [hp_eq, hq_eq]
    have h1 := congrArg (Polynomial.eval 1) hrel
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at h1
    rw [mul_comm (q₁.eval 0)] at h1
    exact h1.symm
  | succ k' =>
    rw [hp_eq, hq_eq, ← hkl]
    simp [zero_pow (Nat.succ_ne_zero k')]

/-- Pullback of a multivariate polynomial along the affine line `t ↦ (1 - t) a + t b`. -/
noncomputable def lineEval [CommRing K] {σ : Type*} (a b : σ → K) :
    MvPolynomial σ K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval fun s ↦ Polynomial.C (a s) + Polynomial.C (b s - a s) * Polynomial.X

private theorem lineEval_eval_zero [CommRing K] {σ : Type*} (a b : σ → K)
    (P : MvPolynomial σ K) :
    (lineEval a b P).eval 0 = MvPolynomial.eval a P := by
  have hcomp : (Polynomial.evalRingHom (0 : K)).comp (lineEval a b).toRingHom =
      MvPolynomial.eval a := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineEval]
    · intro s; simp [lineEval]
  exact RingHom.congr_fun hcomp P

private theorem lineEval_eval_one [CommRing K] {σ : Type*} (a b : σ → K)
    (P : MvPolynomial σ K) :
    (lineEval a b P).eval 1 = MvPolynomial.eval b P := by
  have hcomp : (Polynomial.evalRingHom (1 : K)).comp (lineEval a b).toRingHom =
      MvPolynomial.eval b := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineEval]
    · intro s; simp [lineEval]
  exact RingHom.congr_fun hcomp P

private theorem derivative_lineEval [CommRing K] {σ : Type*} [Fintype σ] (a b : σ → K)
    (P : MvPolynomial σ K) :
    Polynomial.derivative (lineEval a b P) =
      ∑ s : σ, Polynomial.C (b s - a s) * lineEval a b (MvPolynomial.pderiv s P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [lineEval]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p s ih =>
    rw [map_mul, Polynomial.derivative_mul, ih]
    simp_rw [MvPolynomial.pderiv_mul]
    have hX : Polynomial.derivative (lineEval a b (MvPolynomial.X s)) =
        Polynomial.C (b s - a s) := by
      simp [lineEval, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
        Polynomial.derivative_X]
    rw [hX, Finset.sum_mul]
    simp only [map_add, map_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      apply_ite (lineEval a b), map_zero, mul_ite, mul_one, mul_zero, mul_add,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
    · ring

/-- **Two-Point Semi-Invariant Obstruction**: if a family `v : 𝔩 → (σ → K) → (σ → K)` of vector
fields avoids every nonzero polynomial hypersurface while having surjective evaluation, then no
pair of polynomials `P, Q` transforming by the same (possibly `x`-dependent) character `χ` can have
non-proportional values at two points `a, b`. -/
theorem false_of_semiInvariant_pair_avoiding [Field K] [CharZero K]
    {σ : Type*} [Fintype σ] {𝔩 : Type*}
    (v : 𝔩 → (σ → K) → (σ → K))
    (havoid : ∀ W : MvPolynomial σ K, W ≠ 0 →
      ∃ x : σ → K, MvPolynomial.eval x W ≠ 0 ∧
        Function.Surjective (fun h : 𝔩 ↦ v h x))
    (P Q : MvPolynomial σ K)
    (χ : 𝔩 → (σ → K) → K)
    (hP : ∀ h x, dirDeriv (v h x) x P = χ h x * MvPolynomial.eval x P)
    (hQ : ∀ h x, dirDeriv (v h x) x Q = χ h x * MvPolynomial.eval x Q)
    (a b : σ → K)
    (hne : MvPolynomial.eval a P * MvPolynomial.eval b Q ≠
      MvPolynomial.eval b P * MvPolynomial.eval a Q) :
    False := by
  classical
  have hWzero : ∀ s : σ,
      Q * MvPolynomial.pderiv s P - P * MvPolynomial.pderiv s Q = 0 := by
    intro s
    by_contra hneW
    obtain ⟨x, hxW, hsurj⟩ := havoid _ hneW
    obtain ⟨h, hh⟩ := hsurj (Pi.single s 1)
    have hdir : ∀ R : MvPolynomial σ K,
        dirDeriv (v h x) x R = MvPolynomial.eval x (MvPolynomial.pderiv s R) := by
      intro R
      simp only [dirDeriv, hh, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    apply hxW
    simp only [map_sub, map_mul, ← hdir P, ← hdir Q, hP h x, hQ h x]
    ring
  have hWline : lineEval a b Q * Polynomial.derivative (lineEval a b P) -
      lineEval a b P * Polynomial.derivative (lineEval a b Q) = 0 := by
    rw [derivative_lineEval, derivative_lineEval, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs := congrArg (lineEval a b) (hWzero s)
    simp only [map_sub, map_mul, map_zero] at hs
    calc lineEval a b Q * (Polynomial.C (b s - a s) * lineEval a b (MvPolynomial.pderiv s P)) -
          lineEval a b P * (Polynomial.C (b s - a s) * lineEval a b (MvPolynomial.pderiv s Q))
        = Polynomial.C (b s - a s) *
            (lineEval a b Q * lineEval a b (MvPolynomial.pderiv s P) -
              lineEval a b P * lineEval a b (MvPolynomial.pderiv s Q)) := by ring
      _ = 0 := by rw [hs, mul_zero]
  have hcross := poly_cross_eq_of_wronskian_zero hWline
  rw [lineEval_eval_zero, lineEval_eval_one, lineEval_eval_one, lineEval_eval_zero] at hcross
  exact hne hcross

end SemiInvariantObstruction

/-! ### Equivariant Determinant Semi-Invariants -/

section DeterminantSemiInvariant

variable {K : Type u}

/-- Equality of row-wise and column-wise determinant differentials for any two square matrices. -/
theorem sum_det_updateRow_eq_sum_det_updateCol [CommRing K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι K) :
    ∑ i : ι, (A.updateRow i (B i)).det =
      ∑ j : ι, (A.updateCol j (fun i ↦ B i j)).det := by
  simp only [Matrix.det_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  symm
  refine Fintype.sum_equiv π _ _ fun j ↦ ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Matrix.updateCol_self, Matrix.updateRow_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  rw [Matrix.updateCol_ne hkj, Matrix.updateRow_ne (π.injective.ne hkj)]

/-- Directional derivative of the determinant of a polynomial matrix (row expansion). -/
theorem dirDeriv_det [CommRing K] {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (w x : σ → K) (M : Matrix ι ι (MvPolynomial σ K)) :
    dirDeriv w x M.det =
      ∑ i : ι, (Matrix.updateRow (M.map (MvPolynomial.eval x)) i
        (fun j ↦ dirDeriv w x (M i j))).det := by
  rw [Matrix.det_apply, dirDeriv_sum]
  have hterm (π : Equiv.Perm ι) :
      dirDeriv w x (Equiv.Perm.sign π • ∏ i : ι, M (π i) i) =
        ∑ i : ι, Equiv.Perm.sign π •
          (dirDeriv w x (M (π i) i) *
            ∏ j ∈ Finset.univ.erase i, MvPolynomial.eval x (M (π j) j)) := by
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C (R := K)), dirDeriv_C_mul,
      dirDeriv_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hrew : (∑ π : Equiv.Perm ι, dirDeriv w x (Equiv.Perm.sign π • ∏ i : ι, M (π i) i)) =
      ∑ π : Equiv.Perm ι, ∑ i : ι, Equiv.Perm.sign π •
        (dirDeriv w x (M (π i) i) *
          ∏ j ∈ Finset.univ.erase i, MvPolynomial.eval x (M (π j) j)) :=
    Finset.sum_congr rfl fun π _ ↦ hterm π
  rw [hrew, Finset.sum_comm]
  have hcol (j : ι) :
      (∑ π : Equiv.Perm ι, Equiv.Perm.sign π •
        (dirDeriv w x (M (π j) j) *
          ∏ k ∈ Finset.univ.erase j, MvPolynomial.eval x (M (π k) k))) =
      (Matrix.updateCol (M.map (MvPolynomial.eval x)) j (fun i ↦ dirDeriv w x (M i j))).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk), Matrix.map_apply]
  exact (Finset.sum_congr rfl fun j _ ↦ hcol j).trans
    (sum_det_updateRow_eq_sum_det_updateCol (M.map (MvPolynomial.eval x))
      (M.map (dirDeriv w x))).symm

/-- **Equivariant Determinant Semi-Invariant Lemma**: if `dM = L * M(x) + M(x) * R`, then
`dirDeriv w x (det M) = (tr L + tr R) * eval x (det M)`. -/
theorem det_semiInvariant_of_equivariant [CommRing K]
    {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (w x : σ → K) (M : Matrix ι ι (MvPolynomial σ K)) (L R : Matrix ι ι K)
    (heq : M.map (dirDeriv w x) =
      L * M.map (MvPolynomial.eval x) + M.map (MvPolynomial.eval x) * R) :
    dirDeriv w x M.det = (L.trace + R.trace) * MvPolynomial.eval x M.det := by
  let Mx := M.map (MvPolynomial.eval x)
  have hdet_ev : MvPolynomial.eval x M.det = Mx.det := RingHom.map_det (MvPolynomial.eval x) M
  rw [dirDeriv_det, hdet_ev]
  have hrow (i : ι) :
      (fun j ↦ dirDeriv w x (M i j)) = (L * Mx) i + (Mx * R) i := by
    funext j
    have hij := congrFun (congrFun heq i) j
    simpa [Mx] using hij
  simp_rw [hrow, Matrix.det_updateRow_add]
  rw [Finset.sum_add_distrib]
  have hL : (∑ i : ι, (Mx.updateRow i ((L * Mx) i)).det) = L.trace * Mx.det := by
    have hrowL (i : ι) : (L * Mx) i = ∑ k : ι, L i k • Mx k := by
      funext j
      simp [Matrix.mul_apply]
    simp_rw [hrowL, Matrix.det_updateRow_sum, smul_eq_mul, ← Finset.sum_mul, Matrix.trace,
      Matrix.diag]
  have hR : (∑ i : ι, (Mx.updateRow i ((Mx * R) i)).det) = R.trace * Mx.det := by
    rw [sum_det_updateRow_eq_sum_det_updateCol]
    have hcolR (j : ι) :
        (fun i ↦ (Mx * R) i j) = fun i ↦ ∑ k : ι, R k j • Mx i k := by
      funext i
      simp [Matrix.mul_apply, mul_comm]
    simp_rw [hcolR, Matrix.det_updateCol_sum, smul_eq_mul, ← Finset.sum_mul, Matrix.trace,
      Matrix.diag]
  rw [hL, hR]
  ring

/-- Reindexed equivariant determinant semi-invariant lemma for a rectangular matrix `M : ι₁ × ι₂`
satisfying `dM = L₁ * M(x) - M(x) * L₂` together with an index equivalence `e : ι₂ ≃ ι₁`. -/
theorem det_semiInvariant_of_equivariant_submatrix [CommRing K]
    {σ ι₁ ι₂ : Type*} [Fintype σ] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (w x : σ → K) (M : Matrix ι₁ ι₂ (MvPolynomial σ K))
    (L₁ : Matrix ι₁ ι₁ K) (L₂ : Matrix ι₂ ι₂ K) (e : ι₂ ≃ ι₁)
    (heq : M.map (dirDeriv w x) =
      L₁ * M.map (MvPolynomial.eval x) - M.map (MvPolynomial.eval x) * L₂) :
    dirDeriv w x (M.submatrix e id).det =
      (L₁.trace - L₂.trace) * MvPolynomial.eval x (M.submatrix e id).det := by
  have heq' : (M.submatrix e id).map (dirDeriv w x) =
      L₁.submatrix e e * (M.submatrix e id).map (MvPolynomial.eval x) +
        (M.submatrix e id).map (MvPolynomial.eval x) * (-L₂) := by
    ext p q
    have hpq := congrFun (congrFun heq (e p)) q
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.mul_apply,
      Matrix.neg_apply, mul_neg] at hpq ⊢
    rw [hpq, Matrix.sub_apply, sub_eq_add_neg, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.map_apply]
    congr 1
    exact (Fintype.sum_equiv e
      (fun r ↦ L₁ (e p) (e r) * MvPolynomial.eval x (M (e r) q))
      (fun k ↦ L₁ (e p) k * MvPolynomial.eval x (M k q)) (fun _ ↦ rfl)).symm
  have htr : (L₁.submatrix e e).trace = L₁.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e _ _ fun r ↦ rfl
  have h := det_semiInvariant_of_equivariant w x (M.submatrix e id) (L₁.submatrix e e) (-L₂) heq'
  rw [htr, Matrix.trace_neg, ← sub_eq_add_neg] at h
  exact h

/-- Product rule for equivariant polynomial matrices. -/
theorem map_dirDeriv_mul_of_equivariant [CommRing K]
    {σ ι₁ ι₂ ι₃ : Type*} [Fintype σ] [Fintype ι₂]
    (w x : σ → K)
    (A : Matrix ι₁ ι₂ (MvPolynomial σ K)) (B : Matrix ι₂ ι₃ (MvPolynomial σ K))
    (L₁ : Matrix ι₁ ι₁ K) (L₂ : Matrix ι₂ ι₂ K) (L₃ : Matrix ι₃ ι₃ K)
    [Fintype ι₁] [Fintype ι₃]
    (hA : A.map (dirDeriv w x) =
      L₁ * A.map (MvPolynomial.eval x) - A.map (MvPolynomial.eval x) * L₂)
    (hB : B.map (dirDeriv w x) =
      L₂ * B.map (MvPolynomial.eval x) - B.map (MvPolynomial.eval x) * L₃) :
    (A * B).map (dirDeriv w x) =
      L₁ * (A * B).map (MvPolynomial.eval x) - (A * B).map (MvPolynomial.eval x) * L₃ := by
  have hAB_ev : (A * B).map (MvPolynomial.eval x) =
      A.map (MvPolynomial.eval x) * B.map (MvPolynomial.eval x) := by
    ext i j
    simp [Matrix.mul_apply]
  have hderiv : (A * B).map (dirDeriv w x) =
      A.map (dirDeriv w x) * B.map (MvPolynomial.eval x) +
        A.map (MvPolynomial.eval x) * B.map (dirDeriv w x) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, dirDeriv_sum, dirDeriv_mul,
      Finset.sum_add_distrib]
  rw [hderiv, hAB_ev, hA, hB, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]
  abel

/-- Linear-combination rule for equivariant polynomial matrices. -/
theorem map_dirDeriv_add_smul_of_equivariant [CommRing K]
    {σ ι₁ ι₂ : Type*} [Fintype σ] [Fintype ι₁] [Fintype ι₂]
    (w x : σ → K) (c : K)
    (A B : Matrix ι₁ ι₂ (MvPolynomial σ K))
    (L₁ : Matrix ι₁ ι₁ K) (L₂ : Matrix ι₂ ι₂ K)
    (hA : A.map (dirDeriv w x) =
      L₁ * A.map (MvPolynomial.eval x) - A.map (MvPolynomial.eval x) * L₂)
    (hB : B.map (dirDeriv w x) =
      L₁ * B.map (MvPolynomial.eval x) - B.map (MvPolynomial.eval x) * L₂) :
    (A + (MvPolynomial.C (σ := σ) c) • B).map (dirDeriv w x) =
      L₁ * (A + (MvPolynomial.C (σ := σ) c) • B).map (MvPolynomial.eval x) -
        (A + (MvPolynomial.C (σ := σ) c) • B).map (MvPolynomial.eval x) * L₂ := by
  have h1 : (A + (MvPolynomial.C (σ := σ) c) • B).map (dirDeriv w x) =
      A.map (dirDeriv w x) + c • B.map (dirDeriv w x) := by
    ext i j
    simp [Matrix.map_apply, dirDeriv_add, smul_eq_mul, dirDeriv_C_mul]
  have h2 : (A + (MvPolynomial.C (σ := σ) c) • B).map (MvPolynomial.eval x) =
      A.map (MvPolynomial.eval x) + c • B.map (MvPolynomial.eval x) := by
    ext i j
    simp [Matrix.map_apply]
  rw [h1, h2, hA, hB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

end DeterminantSemiInvariant

/-! ### Maximal-Parabolic `ℤ`-Grading, Levi Subalgebra, and Graded Bases -/

section ParabolicGrading

/-- Predicate cutting out the Chevalley basis indices of grade `k` for simple root `i`. -/
def gradePred (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) (k : ℤ) :
    Fin t.rank ⊕ Fin t.numRoots → Prop
  | .inl _ => k = 0
  | .inr γ => rootCoord t ht γ i = k

/-- A Cartan basis index `.inl j` has grade `k` iff `k = 0`. -/
@[simp]
theorem gradePred_inl (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) (k : ℤ)
    (j : Fin t.rank) : gradePred t ht i k (.inl j) ↔ k = 0 := by
  rfl

/-- A root basis index `.inr γ` has grade `k` iff `rootCoord t ht γ i = k`. -/
@[simp]
theorem gradePred_inr (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) (k : ℤ)
    (γ : Fin t.numRoots) : gradePred t ht i k (.inr γ) ↔ rootCoord t ht γ i = k := by
  rfl

/-- Decidability of membership in the `k`-th grade predicate `gradePred`. -/
noncomputable instance instDecidablePredGradePred (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (k : ℤ) : DecidablePred (gradePred t ht i k) := fun idx ↦
  match idx with
  | .inl _ => inferInstanceAs (Decidable (k = 0))
  | .inr γ => inferInstanceAs (Decidable (rootCoord t ht γ i = k))

/-- Index set of the canonical Chevalley basis elements of `gradeSubmodule t ht i k K`
(works uniformly for all `k : ℤ`, including `k = 0`). -/
abbrev GradeIdx (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) (k : ℤ) :=
  {idx : Fin t.rank ⊕ Fin t.numRoots // gradePred t ht i k idx}

/-- The `k`-th graded piece `𝔤_k` of `K ⊗[ℚ] t.lieAlgebra ht` for the maximal parabolic
omitting Bourbaki node `i`. -/
noncomputable def gradeSubmodule (t : DynkinType) (ht : t.Valid) (i : Fin t.rank)
    (k : ℤ) (K : Type u) [Field K] [CharZero K] :
    Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
  Submodule.span K (((chevalleyLieBasis t ht).baseChange K) ''
    {idx | gradePred t ht i k idx})

/-- Canonical projection `𝔤_K →ₗ[K] 𝔤_k` onto the `k`-th graded piece. -/
noncomputable def gradeProj (t : DynkinType) (ht : t.Valid) (i : Fin t.rank)
    (k : ℤ) (K : Type u) [Field K] [CharZero K] :
    (K ⊗[ℚ] t.lieAlgebra ht) →ₗ[K] gradeSubmodule t ht i k K :=
  let b := (chevalleyLieBasis t ht).baseChange K
  { toFun := fun x ↦
      ⟨∑ idx ∈ Finset.univ.filter (gradePred t ht i k), b.repr x idx • b idx,
        Submodule.sum_mem _ fun idx hidx ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨idx, (Finset.mem_filter.mp hidx).2, rfl⟩)⟩
    map_add' := fun x y ↦ Subtype.ext (by simp [map_add, add_smul, Finset.sum_add_distrib])
    map_smul' := fun c x ↦ Subtype.ext (by simp [map_smul, smul_smul, Finset.smul_sum]) }

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [CharZero K]

/-- Every Cartan basis vector `1 ⊗ₜ h_j` lies in the grade-`0` submodule `𝔤_0`. -/
theorem one_tmul_h_mem_gradeSubmodule_zero (i j : Fin t.rank) :
    ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j) ∈ gradeSubmodule t ht i 0 K := by
  refine Submodule.subset_span ⟨.inl j, rfl, ?_⟩
  simp [Module.Basis.baseChange_apply]

/-- A root vector `1 ⊗ₜ e_γ` lies in `𝔤_k` whenever `rootCoord t ht γ i = k`. -/
theorem one_tmul_chevalleySystem_mem_gradeSubmodule {i : Fin t.rank} {k : ℤ}
    {γ : Fin t.numRoots} (hγ : rootCoord t ht γ i = k) :
    ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈ gradeSubmodule t ht i k K := by
  refine Submodule.subset_span ⟨.inr γ, hγ, ?_⟩
  simp [Module.Basis.baseChange_apply]

/-- Coordinate characterization of `gradeSubmodule t ht i k K` in the Chevalley basis. -/
theorem mem_gradeSubmodule_iff (i : Fin t.rank) (k : ℤ) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ gradeSubmodule t ht i k K ↔
      (k ≠ 0 → ∀ j : Fin t.rank, ((chevalleyLieBasis t ht).baseChange K).repr x (.inl j) = 0) ∧
        ∀ γ : Fin t.numRoots, rootCoord t ht γ i ≠ k →
          ((chevalleyLieBasis t ht).baseChange K).repr x (.inr γ) = 0 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  constructor
  · intro hx
    refine Submodule.span_induction
      (p := fun a _ ↦ (k ≠ 0 → ∀ j, b.repr a (.inl j) = 0) ∧
        ∀ γ, rootCoord t ht γ i ≠ k → b.repr a (.inr γ) = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j | δ, hidx, rfl⟩
      · refine ⟨fun hk _ ↦ absurd hidx hk, fun γ _ ↦ ?_⟩
        rw [b.repr_self, Finsupp.single_eq_of_ne]
        exact Sum.inr_ne_inl
      · refine ⟨fun _ j ↦ ?_, fun γ hγ ↦ ?_⟩
        · rw [b.repr_self, Finsupp.single_eq_of_ne]
          exact Sum.inl_ne_inr
        · rw [b.repr_self, Finsupp.single_eq_of_ne]
          intro h
          exact hγ ((Sum.inr.inj h) ▸ hidx)
    · simp
    · intro a d _ _ ha hd
      exact ⟨fun hk j ↦ by simp [ha.1 hk, hd.1 hk],
        fun γ hγ ↦ by simp [ha.2 γ hγ, hd.2 γ hγ]⟩
    · intro r a _ ha
      exact ⟨fun hk j ↦ by simp [ha.1 hk], fun γ hγ ↦ by simp [ha.2 γ hγ]⟩
  · rintro ⟨hinl, hinr⟩
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    cases idx with
    | inl j =>
      by_cases hk : k = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl j, hk, rfl⟩)
      · rw [hinl hk j, zero_smul]; exact Submodule.zero_mem _
    | inr γ =>
      by_cases hγ : rootCoord t ht γ i = k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr γ, hγ, rfl⟩)
      · rw [hinr γ hγ, zero_smul]; exact Submodule.zero_mem _

/-- Canonical basis of `gradeSubmodule t ht i k K` indexed by `GradeIdx t ht i k`
(valid for every `k : ℤ`, including `k = 0`). -/
noncomputable def gradeBasis (i : Fin t.rank) (k : ℤ) :
    Module.Basis (GradeIdx t ht i k) K (gradeSubmodule t ht i k K) :=
  let b := (chevalleyLieBasis t ht).baseChange K
  Module.Basis.mk
    (v := fun idx : GradeIdx t ht i k ↦
      ⟨b idx.val, Submodule.subset_span ⟨idx.val, idx.property, rfl⟩⟩)
    (by
      have hind := b.linearIndependent.comp (fun idx : GradeIdx t ht i k ↦ idx.val)
        Subtype.val_injective
      exact LinearIndependent.of_comp (gradeSubmodule t ht i k K).subtype hind)
    (by
      intro ⟨x, hx⟩ _
      obtain ⟨hinl, hinr⟩ := (mem_gradeSubmodule_iff K i k x).mp hx
      have hxsum : (⟨x, hx⟩ : gradeSubmodule t ht i k K) =
          ∑ idx : GradeIdx t ht i k, b.repr x idx.val •
            (⟨b idx.val, Submodule.subset_span ⟨idx.val, idx.property, rfl⟩⟩ :
              gradeSubmodule t ht i k K) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        change x = _
        conv_lhs => rw [← b.sum_repr x]
        have hflt : (∑ idx : Fin t.rank ⊕ Fin t.numRoots, b.repr x idx • b idx) =
            ∑ idx ∈ Finset.univ.filter (gradePred t ht i k), b.repr x idx • b idx :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hidx ↦ by
            have hnot : ¬ gradePred t ht i k idx := by simpa using hidx
            cases idx with
            | inl j => rw [hinl hnot j, zero_smul]
            | inr γ => rw [hinr γ hnot, zero_smul]).symm
        rw [hflt, ← Finset.sum_coe_sort]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun idx ↦ by simp) _ _ fun _ ↦ rfl
      rw [hxsum]
      exact Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩))

/-- The underlying Lie algebra element of `gradeBasis K i k idx` is the Chevalley basis vector. -/
@[simp]
theorem gradeBasis_apply_val (i : Fin t.rank) (k : ℤ) (idx : GradeIdx t ht i k) :
    (gradeBasis K i k idx).val = ((chevalleyLieBasis t ht).baseChange K) idx.val := by
  simp [gradeBasis]

/-- Coordinates of `z ∈ 𝔤_k` in `gradeBasis` agree with its ambient Chevalley coordinates. -/
@[simp]
theorem gradeBasis_repr_apply (i : Fin t.rank) (k : ℤ)
    (z : gradeSubmodule t ht i k K) (idx : GradeIdx t ht i k) :
    (gradeBasis K i k).repr z idx =
      ((chevalleyLieBasis t ht).baseChange K).repr z.val idx.val := by
  let b := (chevalleyLieBasis t ht).baseChange K
  have hsum := congrArg Subtype.val ((gradeBasis K i k).sum_repr z)
  rw [Submodule.coe_sum] at hsum
  have hc := congrArg (fun v ↦ b.repr v idx.val) hsum
  simp only [Submodule.coe_smul_of_tower, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, smul_eq_mul] at hc
  rw [Finset.sum_eq_single idx] at hc
  · rw [gradeBasis_apply_val, b.repr_self, Finsupp.single_eq_same, mul_one] at hc
    exact hc
  · intro idx' _ hne
    rw [gradeBasis_apply_val, b.repr_self, Finsupp.single_eq_of_ne, mul_zero]
    exact fun h ↦ hne (Subtype.ext h.symm)
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

/-- For `k ≠ 0`, `𝔤_k = ⊥` when no root has `i`-th coordinate equal to `k`. -/
theorem gradeSubmodule_eq_bot_of_forall_ne {i : Fin t.rank} {k : ℤ}
    (hk : k ≠ 0) (hall : ∀ γ : Fin t.numRoots, rootCoord t ht γ i ≠ k) :
    gradeSubmodule t ht i k K = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hinl, hinr⟩ := (mem_gradeSubmodule_iff K i k x).mp hx
  apply ((chevalleyLieBasis t ht).baseChange K).repr.injective
  ext idx
  rw [map_zero, zero_apply]
  cases idx with
  | inl j => exact hinl hk j
  | inr γ => exact hinr γ (hall γ)

/-- Every non-negative graded piece `𝔤_k` (`0 ≤ k`) lies inside the parabolic `𝔭_i`. -/
theorem gradeSubmodule_le_parabolic {i : Fin t.rank} {k : ℤ} (hk : 0 ≤ k) :
    gradeSubmodule t ht i k K ≤ (parabolicLieSubalgebra t ht ({i}ᶜ) K).toSubmodule := by
  intro x hx
  change x ∈ parabolicLieSubalgebra t ht ({i}ᶜ) K
  rw [mem_parabolicLieSubalgebra_iff]
  intro γ hγ
  have hneg : rootCoord t ht γ i < 0 := by
    by_contra hge
    push Not at hge
    apply hγ
    rw [mem_parabolicRoots]
    intro j hj
    have hji : j = i := by simpa using hj
    rwa [hji]
  exact ((mem_gradeSubmodule_iff K i k x).mp hx).2 γ (by omega)

/-- Every negative graded piece `𝔤_k` (`k < 0`) lies inside `𝔲_i^-`. -/
theorem gradeSubmodule_le_negUnipotent {i : Fin t.rank} {k : ℤ} (hk : k < 0) :
    gradeSubmodule t ht i k K ≤ negUnipotentSubmodule t ht ({i}ᶜ) K := by
  intro x hx
  obtain ⟨hinl, hinr⟩ := (mem_gradeSubmodule_iff K i k x).mp hx
  rw [mem_negUnipotentSubmodule_iff]
  refine ⟨hinl (by omega), fun γ hγ ↦ hinr γ ?_⟩
  have hge : 0 ≤ rootCoord t ht γ i := (mem_parabolicRoots t ht).mp hγ i (by simp)
  omega

/-- The `ℤ`-grading respects the Lie bracket: `[𝔤_a, 𝔤_b] ⊆ 𝔤_{a+b}`. -/
theorem lie_gradeSubmodule_mem (i : Fin t.rank) {a b : ℤ}
    {x y : K ⊗[ℚ] t.lieAlgebra ht}
    (hx : x ∈ gradeSubmodule t ht i a K) (hy : y ∈ gradeSubmodule t ht i b K) :
    ⁅x, y⁆ ∈ gradeSubmodule t ht i (a + b) K := by
  let _ : LieAlgebra ℚ (K ⊗[ℚ] t.lieAlgebra ht) := TauCeti.ratLieAlgebra K _
  let bs := (chevalleyLieBasis t ht).baseChange K
  have hgen :
      ∀ p ∈ bs '' {idx | gradePred t ht i a idx},
      ∀ q ∈ bs '' {idx | gradePred t ht i b idx},
        ⁅p, q⁆ ∈ gradeSubmodule t ht i (a + b) K := by
    rintro _ ⟨j₁ | γ, h₁, rfl⟩ _ ⟨j₂ | δ, h₂, rfl⟩
    · change a = 0 at h₁; change b = 0 at h₂
      subst h₁ h₂
      simp only [bs, Module.Basis.baseChange_apply, chevalleyLieBasis_inl,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      have h0 : ⁅(t.lieBasis ht).h j₁, (t.lieBasis ht).h j₂⁆ = 0 := by
        rw [← coe_cartanBasis, ← coe_cartanBasis, ← LieSubalgebra.coe_bracket,
          trivial_lie_zero, ZeroMemClass.coe_zero]
      rw [h0, TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · change a = 0 at h₁; change rootCoord t ht δ i = b at h₂
      subst h₁
      simp only [bs, Module.Basis.baseChange_apply, chevalleyLieBasis_inl, chevalleyLieBasis_inr,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one, t.lie_lieBasis_h_chevalleySystem ht δ j₁,
        zero_add]
      rw [show (1 : K) ⊗ₜ[ℚ] ((((t.simplyConnectedRootDatum ht).root δ j₁ : ℤ) : ℚ) •
          t.chevalleySystem ht δ) =
          ((((t.simplyConnectedRootDatum ht).root δ j₁ : ℤ) : K) •
            ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ)) by
          simp [TensorProduct.smul_tmul', Algebra.smul_def]]
      exact Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K h₂)
    · change rootCoord t ht γ i = a at h₁; change b = 0 at h₂
      subst h₂
      simp only [bs, Module.Basis.baseChange_apply, chevalleyLieBasis_inl, chevalleyLieBasis_inr,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one, add_zero]
      rw [← lie_skew, t.lie_lieBasis_h_chevalleySystem ht γ j₂, TensorProduct.tmul_neg,
        show (1 : K) ⊗ₜ[ℚ] ((((t.simplyConnectedRootDatum ht).root γ j₂ : ℤ) : ℚ) •
          t.chevalleySystem ht γ) =
          ((((t.simplyConnectedRootDatum ht).root γ j₂ : ℤ) : K) •
            ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ)) by
          simp [TensorProduct.smul_tmul', Algebra.smul_def]]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _
        (one_tmul_chevalleySystem_mem_gradeSubmodule K h₁))
    · change rootCoord t ht γ i = a at h₁; change rootCoord t ht δ i = b at h₂
      simp only [bs, Module.Basis.baseChange_apply, chevalleyLieBasis_inr,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      let α : (t.cartanSubalgebra ht) → ℚ :=
        (t.rootEquiv ht γ : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
      let β : (t.cartanSubalgebra ht) → ℚ :=
        (t.rootEquiv ht δ : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
      have hmem : ⁅t.chevalleySystem ht γ, t.chevalleySystem ht δ⁆ ∈
          LieModule.genWeightSpace (t.lieAlgebra ht) (α + β) :=
        LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace
          (t.chevalleySystem_mem_rootSpace ht γ) (t.chevalleySystem_mem_rootSpace ht δ)
      by_cases hsum0 : α + β = 0
      · have hab0 : a + b = 0 := by
          have hroot0 :
              (t.rationalRootSystem ht).root γ + (t.rationalRootSystem ht).root δ = 0 := by
            ext m
            have hval := congrFun hsum0 (t.cartanBasis ht m)
            simpa [α, β, rootEquiv_apply_cartanBasis, Pi.add_apply] using hval
          have hδeq : δ = (t.simplyConnectedRootDatum ht).reflectionPerm γ γ := by
            apply (t.rationalRootSystem ht).root.injective
            rw [← reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
              RootPairing.reflection_apply_self]
            exact eq_neg_of_add_eq_zero_right hroot0
          have hci : rootCoord t ht δ i = -rootCoord t ht γ i := by
            rw [hδeq, rootCoord_reflectionPerm_self]
          omega
        rw [hab0]
        rw [hsum0, ← LieAlgebra.rootSpace, LieAlgebra.rootSpace_zero_eq,
          LieSubalgebra.mem_toLieSubmodule] at hmem
        have hsum : ∑ j, ((t.cartanBasis ht).repr ⟨_, hmem⟩) j •
            (t.cartanBasis ht j : t.lieAlgebra ht) =
            ⁅t.chevalleySystem ht γ, t.chevalleySystem ht δ⁆ := by
          simpa only [map_sum, map_smul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl] using
            congrArg (t.cartanSubalgebra ht).incl.toLinearMap
              ((t.cartanBasis ht).sum_repr ⟨_, hmem⟩)
        rw [← hsum, TensorProduct.tmul_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [coe_cartanBasis,
          show (1 : K) ⊗ₜ[ℚ] (((t.cartanBasis ht).repr ⟨_, hmem⟩ j) • (t.lieBasis ht).h j) =
            (algebraMap ℚ K ((t.cartanBasis ht).repr ⟨_, hmem⟩ j)) •
              ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j) by
            simp [TensorProduct.smul_tmul', Algebra.smul_def]]
        exact Submodule.smul_mem _ _ (one_tmul_h_mem_gradeSubmodule_zero K i j)
      · by_cases hbot : LieModule.genWeightSpace (t.lieAlgebra ht) (α + β) = ⊥
        · rw [hbot, LieSubmodule.mem_bot] at hmem
          rw [hmem, TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        · let w : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht) := ⟨α + β, hbot⟩
          let η : Fin t.numRoots := (t.rootEquiv ht).symm
            ⟨w, by
              rw [LieSubalgebra.root, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, fun h ↦ hsum0 h.eq⟩⟩
          have hηw : (t.rootEquiv ht η :
              LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) = w := by simp [η]
          have hrootη : (t.rationalRootSystem ht).root η =
              (t.rationalRootSystem ht).root γ + (t.rationalRootSystem ht).root δ := by
            ext m
            have hval := congrFun (congrArg DFunLike.coe hηw) (t.cartanBasis ht m)
            simpa [w, α, β, rootEquiv_apply_cartanBasis, Pi.add_apply] using hval
          have hη : rootCoord t ht η i = a + b := by
            rw [rootCoord_add t ht hrootη i, h₁, h₂]
          have hspan : (LieAlgebra.rootSpace (t.cartanSubalgebra ht)
              (t.rootEquiv ht η :
                LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
                  Submodule ℚ (t.lieAlgebra ht)) =
              Submodule.span ℚ {t.chevalleySystem ht η} :=
            LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span _
              (LieSubalgebra.isNonZero_coe_root _) _
              (t.isSl2Triple_chevalleySystem ht η).e_ne_zero
              (t.chevalleySystem_mem_rootSpace ht η)
          have hmem' : ⁅t.chevalleySystem ht γ, t.chevalleySystem ht δ⁆ ∈
              Submodule.span ℚ {t.chevalleySystem ht η} := by
            rw [← hspan, hηw]; exact hmem
          obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem'
          rw [← hq, show (1 : K) ⊗ₜ[ℚ] (q • t.chevalleySystem ht η) =
              (algebraMap ℚ K q) • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht η) by
            simp [TensorProduct.smul_tmul', Algebra.smul_def]]
          exact Submodule.smul_mem _ _ (one_tmul_chevalleySystem_mem_gradeSubmodule K hη)
  refine Submodule.span_induction
    (p := fun p _ ↦ ⁅p, y⁆ ∈ gradeSubmodule t ht i (a + b) K) ?_ ?_ ?_ ?_ hx
  · intro p hp
    refine Submodule.span_induction
      (p := fun q _ ↦ ⁅p, q⁆ ∈ gradeSubmodule t ht i (a + b) K) ?_ ?_ ?_ ?_ hy
    · exact fun q hq ↦ hgen p hp q hq
    · simp
    · intro q₁ q₂ _ _ hq₁ hq₂; rw [lie_add]; exact Submodule.add_mem _ hq₁ hq₂
    · intro r q _ hq; rw [lie_smul]; exact Submodule.smul_mem _ r hq
  · simp
  · intro p₁ p₂ _ _ hp₁ hp₂; rw [add_lie]; exact Submodule.add_mem _ hp₁ hp₂
  · intro r p _ hp; rw [smul_lie]; exact Submodule.smul_mem _ r hp

end ParabolicGrading

/-- The Levi Lie subalgebra `𝔩_i = 𝔤_0` of the maximal parabolic omitting Bourbaki node `i`. -/
noncomputable def leviSubalgebra (t : DynkinType) (ht : t.Valid) (i : Fin t.rank)
    (K : Type u) [Field K] [CharZero K] :
    LieSubalgebra K (K ⊗[ℚ] t.lieAlgebra ht) where
  __ := gradeSubmodule t ht i 0 K
  lie_mem' hx hy := by
    change ⁅_, _⁆ ∈ gradeSubmodule t ht i 0 K
    simpa only [add_zero] using lie_gradeSubmodule_mem K i hx hy

section ParabolicGrading

variable {t : DynkinType} {ht : t.Valid}
variable (K : Type u) [Field K] [CharZero K]

/-- Membership in `leviSubalgebra t ht i K` coincides with membership in `𝔤_0`. -/
theorem mem_leviSubalgebra_iff_mem_gradeSubmodule_zero (i : Fin t.rank)
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ leviSubalgebra t ht i K ↔ x ∈ gradeSubmodule t ht i 0 K := by
  rfl

/-- Coordinate characterization of `leviSubalgebra`: non-zero `i`-grade root coords vanish. -/
theorem mem_leviSubalgebra_iff (i : Fin t.rank) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ leviSubalgebra t ht i K ↔
      ∀ γ : Fin t.numRoots, rootCoord t ht γ i ≠ 0 →
        ((chevalleyLieBasis t ht).baseChange K).repr x (.inr γ) = 0 := by
  change x ∈ gradeSubmodule t ht i 0 K ↔ _
  rw [mem_gradeSubmodule_iff]
  simp

/-- The projection `gradeProj` acts as the identity on elements of `𝔤_k`. -/
@[simp]
theorem gradeProj_apply_mem (i : Fin t.rank) (k : ℤ) (x : gradeSubmodule t ht i k K) :
    gradeProj t ht i k K x.val = x := by
  let b := (chevalleyLieBasis t ht).baseChange K
  obtain ⟨hinl, hinr⟩ := (mem_gradeSubmodule_iff K i k x.val).mp x.property
  apply Subtype.ext
  change ∑ idx ∈ Finset.univ.filter (gradePred t ht i k), b.repr x.val idx • b idx = x.val
  conv_rhs => rw [← b.sum_repr x.val]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hidx ↦ ?_
  have hnot : ¬ gradePred t ht i k idx := by simpa using hidx
  cases idx with
  | inl j => rw [hinl hnot j, zero_smul]
  | inr γ => rw [hinr γ hnot, zero_smul]

/-- The projection `gradeProj` vanishes on elements of any distinct grade `a ≠ k`. -/
theorem gradeProj_apply_mem_ne (i : Fin t.rank) {a k : ℤ} (hne : a ≠ k)
    {x : K ⊗[ℚ] t.lieAlgebra ht} (hx : x ∈ gradeSubmodule t ht i a K) :
    gradeProj t ht i k K x = 0 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  obtain ⟨hinl, hinr⟩ := (mem_gradeSubmodule_iff K i a x).mp hx
  apply Subtype.ext
  change ∑ idx ∈ Finset.univ.filter (gradePred t ht i k), b.repr x idx • b idx = 0
  refine Finset.sum_eq_zero fun idx hidx ↦ ?_
  have hpred : gradePred t ht i k idx := (Finset.mem_filter.mp hidx).2
  cases idx with
  | inl j =>
    change k = 0 at hpred
    rw [hinl (hpred ▸ hne) j, zero_smul]
  | inr γ =>
    change rootCoord t ht γ i = k at hpred
    rw [hinr γ (hpred.symm ▸ hne.symm), zero_smul]

/-- Ambient Chevalley coordinates of `gradeProj t ht i k K x`. -/
theorem gradeProj_repr_apply (i : Fin t.rank) (k : ℤ) (x : K ⊗[ℚ] t.lieAlgebra ht)
    (idx : Fin t.rank ⊕ Fin t.numRoots) :
    ((chevalleyLieBasis t ht).baseChange K).repr (gradeProj t ht i k K x).val idx =
      if gradePred t ht i k idx then ((chevalleyLieBasis t ht).baseChange K).repr x idx else 0 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  change b.repr (∑ idx' ∈ Finset.univ.filter (gradePred t ht i k), b.repr x idx' • b idx') idx = _
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  by_cases hp : gradePred t ht i k idx
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single idx]
    · simp [b]
    · intro idx' _ hne
      simp [b.repr_self, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hp⟩) hnot
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun idx' hidx' ↦ ?_
    have hne : idx' ≠ idx := fun heq ↦ hp (heq ▸ (Finset.mem_filter.mp hidx').2)
    simp [b.repr_self, Finsupp.single_eq_of_ne hne.symm]

/-- `gradeProj` commutes with `ad(h)` for every Levi element `h ∈ 𝔤_0`. -/
theorem gradeProj_lie_of_mem_levi (i : Fin t.rank) (k : ℤ)
    {h : K ⊗[ℚ] t.lieAlgebra ht} (hh : h ∈ gradeSubmodule t ht i 0 K)
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    (gradeProj t ht i k K ⁅h, x⁆).val = ⁅h, (gradeProj t ht i k K x).val⁆ := by
  let b := (chevalleyLieBasis t ht).baseChange K
  have hgen : ∀ idx : Fin t.rank ⊕ Fin t.numRoots,
      (gradeProj t ht i k K ⁅h, b idx⁆).val = ⁅h, (gradeProj t ht i k K (b idx)).val⁆ := by
    intro idx
    cases idx with
    | inl j =>
      have h0 : b (.inl j) ∈ gradeSubmodule t ht i 0 K := Submodule.subset_span ⟨.inl j, rfl, rfl⟩
      have hbr : ⁅h, b (.inl j)⁆ ∈ gradeSubmodule t ht i 0 K := by
        simpa only [add_zero] using lie_gradeSubmodule_mem K i hh h0
      by_cases hk : k = 0
      · subst hk
        rw [gradeProj_apply_mem K i 0 ⟨_, hbr⟩, gradeProj_apply_mem K i 0 ⟨_, h0⟩]
      · rw [gradeProj_apply_mem_ne K i (Ne.symm hk) hbr,
          gradeProj_apply_mem_ne K i (Ne.symm hk) h0, ZeroMemClass.coe_zero, lie_zero]
    | inr γ =>
      let c := rootCoord t ht γ i
      have hc : b (.inr γ) ∈ gradeSubmodule t ht i c K := Submodule.subset_span ⟨.inr γ, rfl, rfl⟩
      have hbr : ⁅h, b (.inr γ)⁆ ∈ gradeSubmodule t ht i c K := by
        simpa only [zero_add] using lie_gradeSubmodule_mem K i hh hc
      by_cases hck : c = k
      · subst hck
        rw [gradeProj_apply_mem K i c ⟨_, hbr⟩, gradeProj_apply_mem K i c ⟨_, hc⟩]
      · rw [gradeProj_apply_mem_ne K i hck hbr, gradeProj_apply_mem_ne K i hck hc,
          ZeroMemClass.coe_zero, lie_zero]
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  simp only [lie_sum, lie_smul, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [hgen idx]

/-- Opposite-root involution `γ ↦ s_γ(γ)` on `Fin t.numRoots`. -/
noncomputable def rootNeg (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) : Fin t.numRoots :=
  (t.simplyConnectedRootDatum ht).reflectionPerm γ γ

/-- The opposite-root map `rootNeg` is an involution on `Fin t.numRoots`. -/
@[simp]
theorem rootNeg_involutive (γ : Fin t.numRoots) :
    rootNeg t ht (rootNeg t ht γ) = γ := by
  apply (t.rationalRootSystem ht).root.injective
  have hneg (δ : Fin t.numRoots) :
      (t.rationalRootSystem ht).root (rootNeg t ht δ) = -(t.rationalRootSystem ht).root δ := by
    rw [rootNeg, ← reflectionPerm_rationalRootSystem, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  rw [hneg, hneg, neg_neg]

/-- Every root `γ` has opposite root `s_γ(γ)` with negated `rootCoord`. -/
theorem rootCoord_reflectionPerm_self_neg (γ : Fin t.numRoots) (i : Fin t.rank) :
    rootCoord t ht ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) i =
      -rootCoord t ht γ i :=
  rootCoord_reflectionPerm_self t ht γ i

/-- Canonical involution `GradeIdx t ht i k ≃ GradeIdx t ht i (-k)` sending `α ↦ -α`
(and fixing Cartan indices when `k = 0`). -/
noncomputable def gradeIdxNegEquiv (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) (k : ℤ) :
    GradeIdx t ht i k ≃ GradeIdx t ht i (-k) where
  toFun idx :=
    match idx with
    | ⟨.inl j, hj⟩ => ⟨.inl j, by change k = 0 at hj; change -k = 0; omega⟩
    | ⟨.inr γ, hγ⟩ =>
      ⟨.inr (rootNeg t ht γ), by
        change rootCoord t ht γ i = k at hγ
        change rootCoord t ht (rootNeg t ht γ) i = -k
        rw [rootNeg, rootCoord_reflectionPerm_self_neg, hγ]⟩
  invFun idx :=
    match idx with
    | ⟨.inl j, hj⟩ => ⟨.inl j, by change -k = 0 at hj; change k = 0; omega⟩
    | ⟨.inr γ, hγ⟩ =>
      ⟨.inr (rootNeg t ht γ), by
        change rootCoord t ht γ i = -k at hγ
        change rootCoord t ht (rootNeg t ht γ) i = k
        rw [rootNeg, rootCoord_reflectionPerm_self_neg, hγ, neg_neg]⟩
  left_inv idx := by
    rcases idx with ⟨j | γ, h⟩
    · rfl
    · exact Subtype.ext (congrArg Sum.inr (rootNeg_involutive γ))
  right_inv idx := by
    rcases idx with ⟨j | γ, h⟩
    · rfl
    · exact Subtype.ext (congrArg Sum.inr (rootNeg_involutive γ))

private theorem chevalley_bracket_root_neg_repr_inl_eq_zero
    {γ η : Fin t.numRoots} (hη : η ≠ γ) (m : Fin t.rank) :
    ((chevalleyLieBasis t ht).baseChange K).repr
      ⁅((chevalleyLieBasis t ht).baseChange K) (.inr η),
        ((chevalleyLieBasis t ht).baseChange K) (.inr (rootNeg t ht γ))⁆ (.inl m) = 0 := by
  let δ := rootNeg t ht γ
  simp only [Module.Basis.baseChange_apply, chevalleyLieBasis_inr,
    LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  let α : (t.cartanSubalgebra ht) → ℚ :=
    (t.rootEquiv ht η : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
  let β : (t.cartanSubalgebra ht) → ℚ :=
    (t.rootEquiv ht δ : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht))
  have hsum_ne : α + β ≠ 0 := by
    intro h0
    apply hη
    apply (t.rationalRootSystem ht).root.injective
    have hroot0 : (t.rationalRootSystem ht).root η + (t.rationalRootSystem ht).root δ = 0 := by
      ext r
      have hval := congrFun h0 (t.cartanBasis ht r)
      simpa [α, β, rootEquiv_apply_cartanBasis, Pi.add_apply] using hval
    have hδ : (t.rationalRootSystem ht).root δ = -(t.rationalRootSystem ht).root γ := by
      rw [show δ = rootNeg t ht γ from rfl, rootNeg, ← reflectionPerm_rationalRootSystem,
        RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    rw [hδ, ← sub_eq_add_neg, sub_eq_zero] at hroot0
    exact hroot0
  have hmem : ⁅t.chevalleySystem ht η, t.chevalleySystem ht δ⁆ ∈
      LieModule.genWeightSpace (t.lieAlgebra ht) (α + β) :=
    LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace
      (t.chevalleySystem_mem_rootSpace ht η) (t.chevalleySystem_mem_rootSpace ht δ)
  by_cases hbot : LieModule.genWeightSpace (t.lieAlgebra ht) (α + β) = ⊥
  · rw [hbot, LieSubmodule.mem_bot] at hmem
    rw [show rootNeg t ht γ = δ from rfl, hmem, TensorProduct.tmul_zero, map_zero,
      zero_apply]
  · let w : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht) := ⟨α + β, hbot⟩
    let ξ : Fin t.numRoots := (t.rootEquiv ht).symm
      ⟨w, by
        rw [LieSubalgebra.root, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun h ↦ hsum_ne h.eq⟩⟩
    have hξw : (t.rootEquiv ht ξ :
        LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) = w := by simp [ξ]
    have hspan : (LieAlgebra.rootSpace (t.cartanSubalgebra ht)
        (t.rootEquiv ht ξ :
          LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)) :
            Submodule ℚ (t.lieAlgebra ht)) =
        Submodule.span ℚ {t.chevalleySystem ht ξ} :=
      LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span _
        (LieSubalgebra.isNonZero_coe_root _) _
        (t.isSl2Triple_chevalleySystem ht ξ).e_ne_zero
        (t.chevalleySystem_mem_rootSpace ht ξ)
    have hmem' : ⁅t.chevalleySystem ht η, t.chevalleySystem ht δ⁆ ∈
        Submodule.span ℚ {t.chevalleySystem ht ξ} := by rw [← hspan, hξw]; exact hmem
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem'
    rw [show rootNeg t ht γ = δ from rfl, ← hq, show (1 : K) ⊗ₜ[ℚ] (q • t.chevalleySystem ht ξ) =
        (algebraMap ℚ K q) • ((chevalleyLieBasis t ht).baseChange K) (.inr ξ) by
      simp [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', Algebra.smul_def],
      map_smul, smul_apply, ((chevalleyLieBasis t ht).baseChange K).repr_self,
      Finsupp.single_eq_of_ne Sum.inl_ne_inr, smul_zero]

private theorem one_tmul_cartan_repr_inl (h : t.cartanSubalgebra ht) (m : Fin t.rank) :
    ((chevalleyLieBasis t ht).baseChange K).repr ((1 : K) ⊗ₜ[ℚ] (h : t.lieAlgebra ht)) (.inl m) =
      algebraMap ℚ K ((t.cartanBasis ht).repr h m) := by
  let b := (chevalleyLieBasis t ht).baseChange K
  have hsum : (h : t.lieAlgebra ht) =
      ∑ m' : Fin t.rank, ((t.cartanBasis ht).repr h m') • (t.lieBasis ht).h m' := by
    simpa only [map_sum, map_smul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      coe_cartanBasis] using (congrArg (t.cartanSubalgebra ht).incl.toLinearMap
      ((t.cartanBasis ht).sum_repr h)).symm
  have htmul : (1 : K) ⊗ₜ[ℚ] (h : t.lieAlgebra ht) =
      ∑ m' : Fin t.rank, (algebraMap ℚ K ((t.cartanBasis ht).repr h m')) • b (.inl m') := by
    rw [hsum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      show (algebraMap ℚ K ((t.cartanBasis ht).repr h m')) ⊗ₜ[ℚ] (t.lieBasis ht).h m' =
        (algebraMap ℚ K ((t.cartanBasis ht).repr h m')) •
          ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h m') by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    congr 1
    simp only [b, Module.Basis.baseChange_apply, chevalleyLieBasis_inl]
  change b.repr ((1 : K) ⊗ₜ[ℚ] (h : t.lieAlgebra ht)) (.inl m) = _
  rw [htmul, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single m]
  · rw [map_smul, smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro m' _ hne
    rw [map_smul, smul_apply, b.repr_self,
      Finsupp.single_eq_of_ne (fun h ↦ hne (Sum.inl.inj h).symm), smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ m) hnot

/-- Any Lie algebra automorphism of `K ⊗[ℚ] t.lieAlgebra ht` that permutes root lines
preserves the Cartan subalgebra (zero root-vector coordinates on `φ (1 ⊗ₜ h_j)`). -/
private theorem lieEquiv_cartan_repr_inr_eq_zero
    (φ : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ (K ⊗[ℚ] t.lieAlgebra ht))
    (π : Equiv.Perm (Fin t.numRoots))
    (hperm : ∀ γ : Fin t.numRoots, ∃ c : K, c ≠ 0 ∧
      φ ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
        c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (π γ)))
    (j : Fin t.rank) (γ : Fin t.numRoots) :
    ((chevalleyLieBasis t ht).baseChange K).repr
      (φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j)) (.inr γ) = 0 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  let z := φ ((1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h j)
  let δ := rootNeg t ht γ
  obtain ⟨c, hc0, hc⟩ := hperm (π.symm δ)
  rw [Equiv.apply_symm_apply] at hc
  have hbr_eig : ⁅z, b (.inr δ)⁆ =
      (((t.simplyConnectedRootDatum ht).root (π.symm δ) j : ℤ) : K) • b (.inr δ) := by
    have h1 : c • ⁅z, (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ⁆ =
        c • ((((t.simplyConnectedRootDatum ht).root (π.symm δ) j : ℤ) : K) •
          ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ)) := by
      rw [← lie_smul, ← hc, ← LieEquiv.map_lie]
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
        t.lie_lieBasis_h_chevalleySystem ht (π.symm δ) j]
      rw [show (1 : K) ⊗ₜ[ℚ] ((((t.simplyConnectedRootDatum ht).root (π.symm δ) j : ℤ) : ℚ) •
          t.chevalleySystem ht (π.symm δ)) =
          ((((t.simplyConnectedRootDatum ht).root (π.symm δ) j : ℤ) : K) •
            ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (π.symm δ))) by
          simp [TensorProduct.smul_tmul', Algebra.smul_def],
        map_smul, hc, smul_comm]
    have h2 := smul_right_injective _ hc0 h1
    simpa [b, Module.Basis.baseChange_apply] using h2
  have hbr_cartan_zero (m : Fin t.rank) : b.repr ⁅z, b (.inr δ)⁆ (.inl m) = 0 := by
    rw [hbr_eig, map_smul, smul_apply, b.repr_self,
      Finsupp.single_eq_of_ne Sum.inl_ne_inr, smul_zero]
  have hbr_inl_zero (m' m : Fin t.rank) : b.repr ⁅b (.inl m'), b (.inr δ)⁆ (.inl m) = 0 := by
    simp only [b, Module.Basis.baseChange_apply, chevalleyLieBasis_inl, chevalleyLieBasis_inr,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one, t.lie_lieBasis_h_chevalleySystem ht δ m']
    rw [show (1 : K) ⊗ₜ[ℚ] ((((t.simplyConnectedRootDatum ht).root δ m' : ℤ) : ℚ) •
        t.chevalleySystem ht δ) =
        ((((t.simplyConnectedRootDatum ht).root δ m' : ℤ) : K) •
          ((chevalleyLieBasis t ht).baseChange K) (.inr δ)) by
        simp [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', Algebra.smul_def],
      map_smul, smul_apply, ((chevalleyLieBasis t ht).baseChange K).repr_self,
      Finsupp.single_eq_of_ne Sum.inl_ne_inr, smul_zero]
  have hprod_zero (m : Fin t.rank) :
      b.repr z (.inr γ) * b.repr ⁅b (.inr γ), b (.inr δ)⁆ (.inl m) = 0 := by
    have h0 := hbr_cartan_zero m
    conv_lhs at h0 =>
      rw [← b.sum_repr z, sum_lie, map_sum, FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (Sum.inr γ)] at h0
    · simpa only [smul_lie, map_smul, smul_apply, smul_eq_mul] using h0
    · intro idx _ hne
      rw [smul_lie, map_smul, smul_apply, smul_eq_mul]
      cases idx with
      | inl m' => rw [hbr_inl_zero m' m, mul_zero]
      | inr η =>
        rw [chevalley_bracket_root_neg_repr_inl_eq_zero K (fun h ↦ hne (congrArg Sum.inr h)) m,
          mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ (Sum.inr γ)) hnot
  obtain ⟨h_coroot, hcoroot_eq, hcoroot_ne⟩ :
      ∃ h : t.cartanSubalgebra ht,
        ⁅b (.inr γ), b (.inr δ)⁆ = (1 : K) ⊗ₜ[ℚ] (h : t.lieAlgebra ht) ∧ h ≠ 0 := by
    refine ⟨LieAlgebra.IsKilling.coroot
        (t.rootEquiv ht γ : LieModule.Weight ℚ (t.cartanSubalgebra ht) (t.lieAlgebra ht)), ?_,
      fun h0 ↦ (t.isSl2Triple_chevalleySystem ht γ).h_ne_zero (congrArg Subtype.val h0)⟩
    simp only [b, Module.Basis.baseChange_apply, chevalleyLieBasis_inr,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    exact congrArg ((1 : K) ⊗ₜ[ℚ] ·) (t.isSl2Triple_chevalleySystem ht γ).lie_e_f
  have hrepr_ne : (t.cartanBasis ht).repr h_coroot ≠ 0 :=
    fun h0 ↦ hcoroot_ne ((t.cartanBasis ht).repr.injective (by simpa using h0))
  obtain ⟨m, hm⟩ : ∃ m : Fin t.rank, (t.cartanBasis ht).repr h_coroot m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  have hmK : b.repr ⁅b (.inr γ), b (.inr δ)⁆ (.inl m) ≠ 0 := by
    rw [hcoroot_eq, one_tmul_cartan_repr_inl K h_coroot m]
    exact (map_ne_zero (algebraMap ℚ K)).mpr hm
  exact (mul_eq_zero.mp (hprod_zero m)).resolve_right hmK

/-- Characterization of `𝔮_i = 𝔭_i ∩ Ad(w₀)(𝔭_i)` in terms of the opposite simple root `i*`. -/
theorem mem_parabolicIntersectOpp_iff_of_opp [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) {i i' : Fin t.rank}
    (hopp : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i')
    (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ parabolicIntersectOpp D K ({i}ᶜ) ↔
      ∀ γ : Fin t.numRoots,
        (rootCoord t ht γ i < 0 ∨ 0 < rootCoord t ht γ i') →
          ((chevalleyLieBasis t ht).baseChange K).repr x (.inr γ) = 0 := by
  let b := (chevalleyLieBasis t ht).baseChange K
  have hperm_w : ∀ γ : Fin t.numRoots, ∃ c : K, c ≠ 0 ∧
      adjointLieEquiv D K (longestWeylPoint D K) ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
        c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (longestRootPerm t ht γ)) := fun γ ↦ by
    obtain ⟨ε, hε⟩ := adjointLieEquiv_longestWeylPoint_chevalleySystem D K γ
    exact ⟨((ε : ℤ) : K), Int.cast_ne_zero.mpr (Units.ne_zero _), hε⟩
  have hperm_winv : ∀ γ : Fin t.numRoots, ∃ c : K, c ≠ 0 ∧
      adjointLieEquiv D K (longestWeylPoint D K)⁻¹ ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) =
        c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (longestRootPerm t ht γ)) := fun γ ↦ by
    obtain ⟨ε, hε⟩ := adjointLieEquiv_longestWeylPoint_chevalleySystem D K (longestRootPerm t ht γ)
    rw [longestRootPerm_involutive] at hε
    have hε0 : ((ε : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
    refine ⟨((ε : ℤ) : K)⁻¹, inv_ne_zero hε0, ?_⟩
    apply (adjointLieEquiv D K (longestWeylPoint D K)).injective
    change (adjointLieEquiv D K (longestWeylPoint D K)) _ =
      (adjointLieEquiv D K (longestWeylPoint D K)) _
    rw [adjointLieEquiv_apply_inv, map_smul, hε, smul_smul, inv_mul_cancel₀ hε0, one_smul]
  have hopp' : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i' = -rootCoord t ht γ i := by
    intro γ
    have h := hopp (longestRootPerm t ht γ)
    rw [longestRootPerm_involutive] at h
    omega
  have hAd_mem : ∀ y ∈ parabolicLieSubalgebra t ht ({i}ᶜ) K,
      ∀ γ : Fin t.numRoots, 0 < rootCoord t ht γ i' →
        b.repr (adjointLieEquiv D K (longestWeylPoint D K) y) (.inr γ) = 0 := by
    intro y hy
    have hy_span : y ∈ Submodule.span K (b '' {idx | match idx with
        | .inl _ => True
        | .inr δ => 0 ≤ rootCoord t ht δ i}) := by
      rw [← b.sum_repr y]
      refine Submodule.sum_mem _ fun idx _ ↦ ?_
      cases idx with
      | inl j => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl j, trivial, rfl⟩)
      | inr δ =>
        by_cases hδ : 0 ≤ rootCoord t ht δ i
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr δ, hδ, rfl⟩)
        · have hnot : δ ∉ parabolicRoots t ht ({i}ᶜ) := by
            rw [mem_parabolicRoots]
            push Not
            exact ⟨i, by simp, by omega⟩
          rw [(mem_parabolicLieSubalgebra_iff t ht ({i}ᶜ) K y).mp hy δ hnot, zero_smul]
          exact Submodule.zero_mem _
    refine Submodule.span_induction (p := fun z _ ↦
        ∀ γ : Fin t.numRoots, 0 < rootCoord t ht γ i' →
          b.repr (adjointLieEquiv D K (longestWeylPoint D K) z) (.inr γ) = 0) ?_ ?_ ?_ ?_ hy_span
    · rintro _ ⟨j | δ, hidx, rfl⟩ γ hγ
      · simp only [b, Module.Basis.baseChange_apply, chevalleyLieBasis_inl]
        exact lieEquiv_cartan_repr_inr_eq_zero K (adjointLieEquiv D K (longestWeylPoint D K))
          (longestRootPerm t ht) hperm_w j γ
      · change 0 ≤ rootCoord t ht δ i at hidx
        simp only [b, Module.Basis.baseChange_apply, chevalleyLieBasis_inr]
        obtain ⟨ε, hε⟩ := adjointLieEquiv_longestWeylPoint_chevalleySystem D K δ
        rw [hε, map_smul, smul_apply, smul_eq_mul]
        have hne : longestRootPerm t ht δ ≠ γ := by
          intro heq
          have h1 := hopp' δ
          rw [heq] at h1
          omega
        have h0 : b.repr ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (longestRootPerm t ht δ)) (.inr γ) =
            0 := by
          have hbe : ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht (longestRootPerm t ht δ)) =
              b (.inr (longestRootPerm t ht δ)) := by
            simp [b, Module.Basis.baseChange_apply]
          rw [hbe, b.repr_self, Finsupp.single_eq_of_ne]
          intro h; exact hne (Sum.inr.inj h).symm
        rw [h0, mul_zero]
    · intro γ _; simp
    · intro u v _ _ hu hv γ hγ; simp [map_add, hu γ hγ, hv γ hγ]
    · intro r u _ hu γ hγ; simp [map_smul, hu γ hγ]
  rw [mem_parabolicIntersectOpp_iff]
  constructor
  · rintro ⟨hxP, y, hyP, rfl⟩ γ (hneg | hpos)
    · have hnot : γ ∉ parabolicRoots t ht ({i}ᶜ) := by
        rw [mem_parabolicRoots]; push Not; exact ⟨i, by simp, hneg⟩
      exact (mem_parabolicLieSubalgebra_iff t ht ({i}ᶜ) K _).mp hxP γ hnot
    · exact hAd_mem y hyP γ hpos
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [mem_parabolicLieSubalgebra_iff]
      intro γ hγ
      have hneg : rootCoord t ht γ i < 0 := by
        by_contra hge; push Not at hge
        apply hγ; rw [mem_parabolicRoots]; intro j hj
        have hji : j = i := by simpa using hj
        rwa [hji]
      exact hx γ (Or.inl hneg)
    · refine ⟨adjointLieEquiv D K (longestWeylPoint D K)⁻¹ x, ?_,
        adjointLieEquiv_apply_inv D K _ x⟩
      have hx_span : x ∈ Submodule.span K (b '' {idx | match idx with
          | .inl _ => True
          | .inr δ => rootCoord t ht δ i' ≤ 0}) := by
        rw [← b.sum_repr x]
        refine Submodule.sum_mem _ fun idx _ ↦ ?_
        cases idx with
        | inl j => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl j, trivial, rfl⟩)
        | inr δ =>
          by_cases hδ : rootCoord t ht δ i' ≤ 0
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr δ, hδ, rfl⟩)
          · rw [hx δ (Or.inr (by omega)), zero_smul]; exact Submodule.zero_mem _
      refine Submodule.span_induction (p := fun z _ ↦
          adjointLieEquiv D K (longestWeylPoint D K)⁻¹ z ∈ parabolicLieSubalgebra t ht ({i}ᶜ) K)
        ?_ ?_ ?_ ?_ hx_span
      · rintro _ ⟨j | δ, hidx, rfl⟩
        · rw [mem_parabolicLieSubalgebra_iff]
          intro γ _
          simp only [b, Module.Basis.baseChange_apply, chevalleyLieBasis_inl]
          exact lieEquiv_cartan_repr_inr_eq_zero K (adjointLieEquiv D K (longestWeylPoint D K)⁻¹)
            (longestRootPerm t ht) hperm_winv j γ
        · obtain ⟨c, _, hc⟩ := hperm_winv δ
          have hbe : b (.inr δ) = ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht δ) := by
            simp [b, Module.Basis.baseChange_apply]
          rw [hbe, hc]
          change rootCoord t ht δ i' ≤ 0 at hidx
          refine Submodule.smul_mem _ _
            (one_tmul_chevalleySystem_mem_parabolicLieSubalgebra t ht K ?_)
          rw [mem_parabolicRoots]
          intro m hm
          have hmi : m = i := by simpa using hm
          rw [hmi, hopp δ]
          omega
      · simp
      · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu

/-- When `i* = i`, the intersection `𝔮_i = 𝔭_i ∩ Ad(w₀)(𝔭_i)` equals the Levi subalgebra `𝔤_0`. -/
theorem parabolicIntersectOpp_eq_leviSubalgebra [IsAlgClosed K]
    (D : DynkinType.ChevalleyDatum t ht) {i : Fin t.rank}
    (hself : ∀ γ : Fin t.numRoots,
      rootCoord t ht (longestRootPerm t ht γ) i = -rootCoord t ht γ i) :
    parabolicIntersectOpp D K ({i}ᶜ) = leviSubalgebra t ht i K := by
  ext x
  rw [mem_parabolicIntersectOpp_iff_of_opp K D hself, mem_leviSubalgebra_iff]
  constructor
  · intro hx γ hne
    exact hx γ (lt_or_gt_of_ne hne)
  · intro hx γ hltgt
    exact hx γ (by rcases hltgt with h | h <;> omega)

end ParabolicGrading

end TauCeti.PopovProof
