/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Jacobian.Birational

import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Jacobian Criterion for Algebraic Independence and the Degree-Bounded Jacobian Conjecture

This module establishes the characteristic-zero Jacobian criterion for algebraic independence of
square polynomial maps over integral domains and develops the degree-bounded formulation
`MvPolynomial.JacobianConjectureBound` of the Jacobian conjecture together with its degree and
dimension stabilization properties, unconditional base cases, and positive-characteristic Frobenius
counterexamples. Every declaration in this file uses only standard Lean axioms.

## Main declarations

* `MvPolynomial.algebraicIndependent_of_det_jacobianMatrix_ne_zero`,
  `MvPolynomial.algebraicIndependent_of_isUnit_det_jacobianMatrix`,
  `MvPolynomial.not_algebraicIndependent_of_det_eq_zero_fin_two`: over a characteristic-zero
  integral domain `R`, a square polynomial family `P : σ → MvPolynomial σ R` with nonzero (or unit)
  formal Jacobian determinant is algebraically independent over `R`, with a planar sharpness
  witness `![X 0, X 0]` over `ℚ` when the Jacobian determinant vanishes.
* `MvPolynomial.JacobianConjectureBound`, `MvPolynomial.jacobianConjectureBound_def`,
  `MvPolynomial.jacobianConjectureBound_iff`,
  `MvPolynomial.jacobianConjectureFor_fin_iff_forall_jacobianConjectureBound`,
  `MvPolynomial.jacobianConjecture_iff_forall_jacobianConjectureBound`,
  `MvPolynomial.jacobianConjectureBound_iff_det_eq_one`: the degree-bounded Jacobian conjecture
  predicate in dimension `n` and degree bound `d`, equivalence in fixed dimension `Fin n` and
  globally across all `(n, d)`, and reduction over fields to maps with Jacobian determinant `1`.
* `MvPolynomial.jacobianConjectureBound_anti_degree`,
  `MvPolynomial.jacobianConjectureBound_anti_dim`,
  `MvPolynomial.not_jacobianConjectureBound_mono`: antitonicity in the degree bound `d`,
  antitonicity in the dimension `n` for `1 ≤ d` via identity stabilization of extra coordinates,
  and upward monotonicity of counterexamples.
* `MvPolynomial.jacobianConjectureBound_zero_left`,
  `MvPolynomial.jacobianConjectureBound_one_left`,
  `MvPolynomial.jacobianConjectureBound_of_le_one`,
  `MvPolynomial.not_jacobianConjectureBound_zmod_prime`: unconditional base cases (`n = 0`, `n = 1`
  in characteristic zero, and `d ≤ 1` over fields) and refutation of
  `JacobianConjectureBound (ZMod p) n d` for every prime `p`, `1 ≤ n`, and `p ≤ d`.

## References

* Zbigniew Jelonek, *On mappings with Jacobian one*, arXiv:2607.20597 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Matrix

namespace MvPolynomial

/-! ### 1. Algebraic independence from nonzero Jacobian determinant in characteristic zero -/

section AlgebraicIndependence

private lemma totalDegree_pderiv_lt_of_ne_zero {R σ : Type*} [CommSemiring R] {i : σ}
    {f : MvPolynomial σ R} (hp : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  have hle := totalDegree_pderiv_le i f
  have hpos : 1 ≤ f.totalDegree := by
    obtain ⟨m, hm⟩ : (pderiv i f).support.Nonempty := support_nonempty.mpr hp
    rw [mem_support_iff, coeff_pderiv] at hm
    have hsup : m + Finsupp.single i 1 ∈ f.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hdeg := le_totalDegree hsup
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl] at hdeg
    omega
  omega

/-- **Jacobian criterion for algebraic independence**: over a characteristic-zero integral domain
`R` and finite decidable index type `σ`, any square polynomial family `P : σ → MvPolynomial σ R`
whose formal Jacobian determinant `(jacobianMatrix P).det` is nonzero is algebraically independent
over `R`. -/
theorem algebraicIndependent_of_det_jacobianMatrix_ne_zero
    {R σ : Type*} [CommRing R] [IsDomain R] [CharZero R] [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ R} (hJ : (PaperLib.MvPolynomial.jacobianMatrix P).det ≠ 0) :
    AlgebraicIndependent R P := by
  have hzero : ∀ d : ℕ, ∀ Q : MvPolynomial σ R, Q.totalDegree = d → aeval P Q = 0 → Q = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Q hd hQ0
      by_contra hQ_ne
      have hv_ne : Q.vars.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hv
        have hC := vars_eq_empty_iff_eq_C.mp hv
        have hc0 : C (Q.coeff 0) = (0 : MvPolynomial σ R) := by
          calc C (Q.coeff 0)
              = aeval P (C (Q.coeff 0)) := by simp
            _ = aeval P Q := by rw [← hC]
            _ = 0 := hQ0
        exact hQ_ne (hC.trans hc0)
      obtain ⟨i₀, hi₀⟩ := hv_ne
      have hp_ne : pderiv i₀ Q ≠ 0 := fun hp0 ↦
        pderiv_eq_zero_iff_notMem_vars.mp hp0 hi₀
      have hdeg_lt : (pderiv i₀ Q).totalDegree < d :=
        hd ▸ totalDegree_pderiv_lt_of_ne_zero hp_ne
      let v : σ → MvPolynomial σ R := fun i ↦ aeval P (pderiv i Q)
      have hvi₀ : v i₀ ≠ 0 := fun hv0 ↦
        hp_ne (ih (pderiv i₀ Q).totalDegree hdeg_lt (pderiv i₀ Q) rfl hv0)
      have hvJ : (PaperLib.MvPolynomial.jacobianMatrix P)ᵀ *ᵥ v = 0 := by
        refine _root_.funext fun j ↦ ?_
        have hchain := congrArg (pderiv j) hQ0
        rw [map_zero, pderiv_aeval] at hchain
        simpa [Matrix.mulVec, dotProduct, jacobianMatrix_apply, v, mul_comm] using hchain
      have hadj := congrArg ((PaperLib.MvPolynomial.jacobianMatrix P)ᵀ.adjugate *ᵥ ·) hvJ
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
      have hmul0 : (PaperLib.MvPolynomial.jacobianMatrix P).det * v i₀ = 0 := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun hadj i₀
      exact (mul_eq_zero.mp hmul0).elim hJ hvi₀
  exact algebraicIndependent_iff.mpr fun Q hQ ↦ hzero Q.totalDegree Q rfl hQ

/-- Over a characteristic-zero integral domain `R` and finite decidable index type `σ`, any square
polynomial family `P : σ → MvPolynomial σ R` with unit formal Jacobian determinant is algebraically
independent over `R`. -/
theorem algebraicIndependent_of_isUnit_det_jacobianMatrix
    {R σ : Type*} [CommRing R] [IsDomain R] [CharZero R] [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ R} (hJ : IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det) :
    AlgebraicIndependent R P :=
  algebraicIndependent_of_det_jacobianMatrix_ne_zero hJ.ne_zero

/-- **Sharpness when `(jacobianMatrix P).det = 0`**: the planar polynomial map
`![X 0, X 0] : Fin 2 → MvPolynomial (Fin 2) ℚ` has vanishing formal Jacobian determinant and is
not algebraically independent over `ℚ`. -/
theorem not_algebraicIndependent_of_det_eq_zero_fin_two :
    (PaperLib.MvPolynomial.jacobianMatrix (![X 0, X 0] : Fin 2 → MvPolynomial (Fin 2) ℚ)).det = 0 ∧
      ¬ AlgebraicIndependent ℚ (![X 0, X 0] : Fin 2 → MvPolynomial (Fin 2) ℚ) := by
  refine ⟨?_, fun halg ↦ ?_⟩
  · rw [Matrix.det_fin_two]
    simp [jacobianMatrix_apply]
  · have hrel : aeval (![X 0, X 0] : Fin 2 → MvPolynomial (Fin 2) ℚ)
        (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      simp
    have hzero : (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      algebraicIndependent_iff.mp halg _ hrel
    have hev := congrArg (eval (![1, 0] : Fin 2 → ℚ)) hzero
    simp at hev

end AlgebraicIndependence

/-! ### 2. The degree-bounded Jacobian conjecture and equivalent reductions -/

section BoundedConjecture

/-- **The Degree-Bounded Jacobian Conjecture** in dimension `n` and degree bound `d` over a
commutative ring `R`: every polynomial map `P : Fin n → MvPolynomial (Fin n) R` satisfying
`(P i).totalDegree ≤ d` for all `i : Fin n` and `IsUnit (jacobianMatrix P).det` admits a two-sided
polynomial inverse `HasPolyInverse P`. -/
def JacobianConjectureBound (R : Type*) [CommRing R] (n d : ℕ) : Prop :=
  ∀ P : Fin n → MvPolynomial (Fin n) R,
    (∀ i,
      (P i).totalDegree ≤ d) → IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det
      → HasPolyInverse P

/-- Definitional equality for `MvPolynomial.JacobianConjectureBound`. -/
theorem jacobianConjectureBound_def (R : Type*) [CommRing R] (n d : ℕ) :
    JacobianConjectureBound R n d =
      ∀ P : Fin n → MvPolynomial (Fin n) R,
        (∀ i,
          (P i).totalDegree ≤ d) → IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det
          → HasPolyInverse P := by
  rfl

@[simp, grind =]
theorem jacobianConjectureBound_iff (R : Type*) [CommRing R] (n d : ℕ) :
    JacobianConjectureBound R n d ↔
      ∀ P : Fin n → MvPolynomial (Fin n) R,
        (∀ i,
          (P i).totalDegree ≤ d) → IsUnit (PaperLib.MvPolynomial.jacobianMatrix P).det
          → HasPolyInverse P := by
  rfl

/-- In fixed dimension `n`, `JacobianConjectureFor R (Fin n)` holds if and only if
`JacobianConjectureBound R n d` holds for every degree bound `d : ℕ`. -/
theorem jacobianConjectureFor_fin_iff_forall_jacobianConjectureBound
    (R : Type*) [CommRing R] (n : ℕ) :
    JacobianConjectureFor R (Fin n) ↔ ∀ d : ℕ, JacobianConjectureBound R n d := by
  rw [jacobianConjectureFor_def]
  refine ⟨fun h d P _ hJ ↦ h P hJ, fun h P hJ ↦ ?_⟩
  exact h (Finset.univ.sup fun i : Fin n ↦ (P i).totalDegree) P
    (fun i ↦ Finset.le_sup (f := fun j : Fin n ↦ (P j).totalDegree) (Finset.mem_univ i)) hJ

/-- The global `JacobianConjecture R` holds if and only if `JacobianConjectureBound R n d` holds
for all dimensions `n : ℕ` and degree bounds `d : ℕ`. -/
theorem jacobianConjecture_iff_forall_jacobianConjectureBound (R : Type*) [CommRing R] :
    JacobianConjecture R ↔ ∀ n d : ℕ, JacobianConjectureBound R n d := by
  rw [jacobianConjecture_def]
  exact forall_congr' fun n ↦ jacobianConjectureFor_fin_iff_forall_jacobianConjectureBound R n

/-- Over a field `k`, `JacobianConjectureBound k n d` is equivalent to polynomial invertibility of
all maps `P : Fin n → MvPolynomial (Fin n) k` of total degree at most `d` whose formal Jacobian
determinant equals `1`. -/
theorem jacobianConjectureBound_iff_det_eq_one {k : Type*} [Field k] (n d : ℕ) :
    JacobianConjectureBound k n d ↔
      ∀ P : Fin n → MvPolynomial (Fin n) k,
        (∀ i,
          (P i).totalDegree ≤ d) → (PaperLib.MvPolynomial.jacobianMatrix P).det = 1
          → HasPolyInverse P := by
  rw [jacobianConjectureBound_iff]
  refine ⟨fun h P hdeg h1 ↦ h P hdeg (h1 ▸ isUnit_one), fun h P hdeg hJ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h P hdeg Matrix.det_isEmpty
  · let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨hC, hc_unit⟩ := eq_C_of_isUnit hJ
    set c : k := eval 0 (PaperLib.MvPolynomial.jacobianMatrix P).det
    have hc_ne : c ≠ 0 := hc_unit.ne_zero
    let D : Fin n → MvPolynomial (Fin n) k := fun i ↦ C (if i = i₀ then c⁻¹ else 1) * X i
    let D_inv : Fin n → MvPolynomial (Fin n) k := fun i ↦ C (if i = i₀ then c else 1) * X i
    have hD_inv : IsPolyInverse D_inv D := by
      refine (isPolyInverse_def D_inv D).mpr ⟨_root_.funext fun i ↦ ?_, _root_.funext fun i ↦ ?_⟩
      · rw [compPoly_apply]
        simp only [D, D_inv, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← C_mul]
        by_cases hi : i = i₀ <;> simp [hi, inv_mul_cancel₀ hc_ne]
      · rw [compPoly_apply]
        simp only [D, D_inv, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← C_mul]
        by_cases hi : i = i₀ <;> simp [hi, mul_inv_cancel₀ hc_ne]
    have hdet_D : (PaperLib.MvPolynomial.jacobianMatrix D).det = C c⁻¹ := by
      rw [jacobianMatrix_C_mul_X, Matrix.det_diagonal, Finset.prod_eq_single i₀]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi₀
        exact (hi₀ (Finset.mem_univ i₀)).elim
    have hdeg_DP : ∀ i : Fin n, (compPoly D P i).totalDegree ≤ d := fun i ↦ by
      rw [compPoly_apply]
      simp only [D, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hdeg i)
    have hdet_DP : (PaperLib.MvPolynomial.jacobianMatrix (compPoly D P)).det = 1 := by
      rw [det_jacobianMatrix_compPoly, hdet_D, hC, aeval_C, MvPolynomial.algebraMap_eq,
        ← C_mul, inv_mul_cancel₀ hc_ne, map_one]
    have hP_eq : P = compPoly D_inv (compPoly D P) := by
      rw [compPoly_assoc, ((isPolyInverse_def D_inv D).mp hD_inv).2, X_compPoly]
    exact hP_eq ▸ HasPolyInverse.comp ((hasPolyInverse_def D_inv).mpr ⟨D, hD_inv⟩)
      (h (compPoly D P) hdeg_DP hdet_DP)

/-- Antitonicity of `JacobianConjectureBound` in the degree bound: if `d₁ ≤ d₂`, then
`JacobianConjectureBound R n d₂` implies `JacobianConjectureBound R n d₁`. -/
theorem jacobianConjectureBound_anti_degree {R : Type*} [CommRing R] {n d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : JacobianConjectureBound R n d₂) :
    JacobianConjectureBound R n d₁ :=
  fun P hdeg hJ ↦ h P (fun i ↦ (hdeg i).trans hd) hJ

end BoundedConjecture

/-! ### 3. Dimension stabilization of the degree-bounded Jacobian conjecture -/

section Stabilization

private lemma totalDegree_X_le_one {R σ : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  simpa [X] using totalDegree_monomial_le (Finsupp.single i 1) (1 : R)

private noncomputable def stabilizeSuccPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) R) : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
  Fin.snoc (fun i : Fin n ↦ rename Fin.castSucc (P i)) (X (Fin.last n))

private lemma totalDegree_stabilizeSuccPoly_le {R : Type*} [CommRing R] {n d : ℕ}
    {P : Fin n → MvPolynomial (Fin n) R} (hd : 1 ≤ d) (hdeg : ∀ i, (P i).totalDegree ≤ d)
    (i : Fin (n + 1)) :
    (stabilizeSuccPoly P i).totalDegree ≤ d := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [stabilizeSuccPoly, Fin.snoc_last]
    exact (totalDegree_X_le_one (Fin.last n)).trans hd
  · simp only [stabilizeSuccPoly, Fin.snoc_castSucc]
    exact (totalDegree_rename_le Fin.castSucc (P j)).trans (hdeg j)

private lemma det_jacobianMatrix_stabilizeSuccPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) R) :
    (PaperLib.MvPolynomial.jacobianMatrix (stabilizeSuccPoly P)).det =
      rename Fin.castSucc (PaperLib.MvPolynomial.jacobianMatrix P).det := by
  rw [Matrix.det_succ_row (PaperLib.MvPolynomial.jacobianMatrix (stabilizeSuccPoly P)) (Fin.last n),
    Finset.sum_eq_single (Fin.last n)]
  · have heven : ((-1 : MvPolynomial (Fin (n + 1)) R) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ))) =
        1 :=
      Even.neg_one_pow ⟨n, rfl⟩
    have hlast : PaperLib.MvPolynomial.jacobianMatrix (stabilizeSuccPoly P) (Fin.last n)
      (Fin.last n) = 1 := by
      simp [jacobianMatrix_apply, stabilizeSuccPoly]
    have hsub : (PaperLib.MvPolynomial.jacobianMatrix (stabilizeSuccPoly P)).submatrix
        (Fin.last n).succAbove (Fin.last n).succAbove =
        (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom.mapMatrix
          (PaperLib.MvPolynomial.jacobianMatrix P) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, jacobianMatrix_apply,
        stabilizeSuccPoly, Fin.snoc_castSucc, RingHom.mapMatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact pderiv_rename (Fin.castSucc_injective n) j (P i)
    rw [heven, hlast, one_mul, one_mul, hsub, ← RingHom.map_det]
    rfl
  · intro j _ hj
    have h0 : PaperLib.MvPolynomial.jacobianMatrix (stabilizeSuccPoly P) (Fin.last n) j = 0 := by
      rw [jacobianMatrix_apply, stabilizeSuccPoly, Fin.snoc_last, pderiv_X_of_ne hj.symm]
    rw [h0, mul_zero, zero_mul]
  · intro hlast
    exact (hlast (Finset.mem_univ (Fin.last n))).elim

private lemma hasPolyInverse_of_stabilizeSuccPoly {R : Type*} [CommRing R] {n : ℕ}
    {P : Fin n → MvPolynomial (Fin n) R} (hP' : HasPolyInverse (stabilizeSuccPoly P)) :
    HasPolyInverse P := by
  obtain ⟨Q', hQ'⟩ := (hasPolyInverse_def _).mp hP'
  obtain ⟨hQ'P', hP'Q'⟩ := (isPolyInverse_def _ _).mp hQ'
  let π : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0)
  let Q : Fin n → MvPolynomial (Fin n) R := fun i ↦ π (Q' (Fin.castSucc i))
  have hπ_rename : π.comp (rename Fin.castSucc) = AlgHom.id R (MvPolynomial (Fin n) R) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp [π]
  refine (hasPolyInverse_def P).mpr ⟨Q, (isPolyInverse_def P Q).mpr ⟨?_, ?_⟩⟩
  · have hcomm : (aeval P).comp π = π.comp (aeval (stabilizeSuccPoly P)) := by
      refine MvPolynomial.algHom_ext fun k ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [π, stabilizeSuccPoly]
      · simp only [AlgHom.comp_apply, π, aeval_X, Fin.snoc_castSucc, stabilizeSuccPoly]
        exact (DFunLike.congr_fun hπ_rename (P j)).symm
    refine _root_.funext fun i ↦ ?_
    calc compPoly Q P i
        = ((aeval P).comp π) (Q' (Fin.castSucc i)) := rfl
      _ = π (compPoly Q' (stabilizeSuccPoly P) (Fin.castSucc i)) :=
          DFunLike.congr_fun hcomm (Q' (Fin.castSucc i))
      _ = π (X (Fin.castSucc i)) := congrArg π (congrFun hQ'P' (Fin.castSucc i))
      _ = X i := by simp [π]
  · have hcomm : (π.comp (aeval Q')).comp (rename Fin.castSucc) = aeval Q := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp [Q]
    refine _root_.funext fun i ↦ ?_
    calc compPoly P Q i
        = ((π.comp (aeval Q')).comp (rename Fin.castSucc)) (P i) :=
          (DFunLike.congr_fun hcomm (P i)).symm
      _ = π (compPoly (stabilizeSuccPoly P) Q' (Fin.castSucc i)) := by
          simp [compPoly_apply, stabilizeSuccPoly]
      _ = π (X (Fin.castSucc i)) := congrArg π (congrFun hP'Q' (Fin.castSucc i))
      _ = X i := by simp [π]

private lemma jacobianConjectureBound_of_succ {R : Type*} [CommRing R] {n d : ℕ}
    (hd : 1 ≤ d) (h : JacobianConjectureBound R (n + 1) d) :
    JacobianConjectureBound R n d := by
  intro P hdeg hJ
  have hJ' : IsUnit (PaperLib.MvPolynomial.jacobianMatrix (stabilizeSuccPoly P)).det := by
    rw [det_jacobianMatrix_stabilizeSuccPoly]
    exact (rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom.isUnit_map hJ
  exact hasPolyInverse_of_stabilizeSuccPoly
    (h (stabilizeSuccPoly P) (totalDegree_stabilizeSuccPoly_le hd hdeg) hJ')

/-- **Dimension stabilization**: for `1 ≤ d` and `n₁ ≤ n₂`, extending an `n₁`-variable polynomial
map by the identity on the remaining `n₂ - n₁` variables preserves total degree `≤ d` and unit
Jacobian determinant, so `JacobianConjectureBound R n₂ d` implies
`JacobianConjectureBound R n₁ d`. -/
theorem jacobianConjectureBound_anti_dim {R : Type*} [CommRing R] {n₁ n₂ d : ℕ}
    (hn : n₁ ≤ n₂) (hd : 1 ≤ d) (h : JacobianConjectureBound R n₂ d) :
    JacobianConjectureBound R n₁ d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  subst hk
  clear hn
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (jacobianConjectureBound_of_succ hd h)

/-- Upward monotonicity of counterexamples to `JacobianConjectureBound`: if `n₁ ≤ n₂`, `1 ≤ d₁`,
and `d₁ ≤ d₂`, then a failure of `JacobianConjectureBound R n₁ d₁` implies a failure of
`JacobianConjectureBound R n₂ d₂`. -/
theorem not_jacobianConjectureBound_mono {R : Type*} [CommRing R] {n₁ n₂ d₁ d₂ : ℕ}
    (hn : n₁ ≤ n₂) (hd₁ : 1 ≤ d₁) (hd : d₁ ≤ d₂)
    (h : ¬ JacobianConjectureBound R n₁ d₁) :
    ¬ JacobianConjectureBound R n₂ d₂ :=
  fun h₂ ↦ h (jacobianConjectureBound_anti_dim hn hd₁ (jacobianConjectureBound_anti_degree hd h₂))

end Stabilization

/-! ### 4. Unconditional base cases and positive-characteristic Frobenius sharpness -/

section BaseCasesAndCharP

/-- Unconditional dimension-`0` base case: `JacobianConjectureBound R 0 d` holds over every
commutative ring `R` and for every degree bound `d : ℕ`. -/
theorem jacobianConjectureBound_zero_left (R : Type*) [CommRing R] (d : ℕ) :
    JacobianConjectureBound R 0 d :=
  (jacobianConjectureFor_fin_iff_forall_jacobianConjectureBound R 0).mp
    jacobianConjectureFor_of_isEmpty d

/-- Unconditional dimension-`1` base case: over any characteristic-zero field `k`,
`JacobianConjectureBound k 1 d` holds for every degree bound `d : ℕ`. -/
theorem jacobianConjectureBound_one_left (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    JacobianConjectureBound k 1 d :=
  (jacobianConjectureFor_fin_iff_forall_jacobianConjectureBound k 1).mp
    jacobianConjectureFor_of_subsingleton d

/-- Unconditional affine (`d ≤ 1`) base case: over any field `k`, `JacobianConjectureBound k n d`
holds in every dimension `n : ℕ` whenever `d ≤ 1`. -/
theorem jacobianConjectureBound_of_le_one {k : Type*} [Field k] (n : ℕ) {d : ℕ} (hd : d ≤ 1) :
    JacobianConjectureBound k n d :=
  fun _ hdeg hJ ↦ hasPolyInverse_of_totalDegree_le_one (fun i ↦ (hdeg i).trans hd) hJ

private lemma not_jacobianConjectureBound_zmod_prime_one_self (p : ℕ) [Fact p.Prime] :
    ¬ JacobianConjectureBound (ZMod p) 1 p := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : p ≠ 0 := hp_prime.ne_zero
  have hp_ge_one : 1 ≤ p := hp_prime.one_lt.le
  intro hJC
  let P : Fin 1 → MvPolynomial (Fin 1) (ZMod p) := fun _ ↦ X 0 - X 0 ^ p
  have hdeg : ∀ i : Fin 1, (P i).totalDegree ≤ p := fun _ ↦ by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_X_le_one 0).trans hp_ge_one) ?_)
    exact (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left p (totalDegree_X_le_one (0 : Fin 1))).trans (Nat.mul_one p).le)
  have hdet : (PaperLib.MvPolynomial.jacobianMatrix P).det = 1 := by
    rw [Matrix.det_fin_one, jacobianMatrix_apply]
    simp [P, Derivation.leibniz_pow]
  obtain ⟨Q, hQ⟩ := (hasPolyInverse_def P).mp (hJC P hdeg (hdet ▸ isUnit_one))
  have hQP : compPoly Q P = X := ((isPolyInverse_def P Q).mp hQ).1
  have hev0 := congrArg (eval (0 : Fin 1 → ZMod p)) (congrFun hQP 0)
  have hev1 := congrArg (eval (fun _ : Fin 1 ↦ (1 : ZMod p))) (congrFun hQP 0)
  rw [eval_compPoly, eval_X] at hev0 hev1
  have hP0 : (fun i : Fin 1 ↦ eval (0 : Fin 1 → ZMod p) (P i)) = 0 := by
    ext i
    simp [P, zero_pow hp_pos]
  have hP1 : (fun i : Fin 1 ↦ eval (fun _ : Fin 1 ↦ (1 : ZMod p)) (P i)) = 0 := by
    ext i
    simp [P]
  rw [hP0] at hev0
  rw [hP1] at hev1
  exact zero_ne_one (hev0.symm.trans hev1 : (0 : ZMod p) = 1)

/-- **Positive-characteristic Frobenius counterexample**: for every prime `p`, dimension `n ≥ 1`,
and degree bound `d ≥ p`, `JacobianConjectureBound (ZMod p) n d` is false, witnessed by stabilizing
the degree-`p` univariate map `X 0 - X 0 ^ p`. -/
theorem not_jacobianConjectureBound_zmod_prime (p : ℕ) [Fact p.Prime] {n d : ℕ}
    (hn : 1 ≤ n) (hd : p ≤ d) :
    ¬ JacobianConjectureBound (ZMod p) n d :=
  not_jacobianConjectureBound_mono hn (Fact.out : p.Prime).one_lt.le hd
    (not_jacobianConjectureBound_zmod_prime_one_self p)

end BaseCasesAndCharP

end MvPolynomial
