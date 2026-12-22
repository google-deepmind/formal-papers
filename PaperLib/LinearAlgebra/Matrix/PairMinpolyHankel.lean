module

public import PaperLib.NumericalAnalysis.Interpolation.Prony.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Matrix-Pair Minimal Polynomials, Reduced Recurrences, and Generic Hankel Recovery

Given a square matrix $P \in M_{V \times V}(K)$ over a field $K$ and a row functional $c \in K^V$,
this module develops the annihilator ideal $I(P, c) = \{q \in K[X] \mid c^{\mathsf{T}} q(P) = 0\}$,
the unique monic minimal polynomial `Matrix.pairMinpoly`, the $(X - 1)$-reduced polynomial
`Matrix.pairReducedPoly` for unit-root matrices, its constant telescoping invariant along matrix
orbits `Matrix.vecApply` / `Matrix.rowLinearEval` (both scalar and module-valued), finite-time
orbit-limit recovery when $(X - 1)$ is a simple root of `Matrix.pairMinpoly`, Hankel annihilation
and full-rank witness construction for `PaperLib.NumericalAnalysis.hankelMatrix`, kernel uniqueness
for the first defective Hankel matrix, and generic Lebesgue almost-everywhere invertibility over
$\mathbb{R}$ via `MvPolynomial.volume_setOfPred_eval_eq_zero`.

## Main declarations

* Module-valued matrix action and evaluation (`Matrix`): `Matrix.vecApply`, `Matrix.rowLinearEval`,
  `Matrix.vecApply_mul`, `Matrix.vecApply_one`, `Matrix.rowLinearEval_vecApply`.
* Matrix-pair annihilator and minimal polynomial (`Matrix`): `Matrix.pairAnnihilator`,
  `Matrix.pairMinpoly`, `Matrix.monic_pairMinpoly`, `Matrix.mem_pairAnnihilator_iff`,
  `Matrix.pairMinpoly_dvd_minpoly`, `Matrix.pairMinpoly_dvd_charpoly`,
  `Matrix.natDegree_pairMinpoly_pos`, `Matrix.natDegree_pairMinpoly_le_card`,
  `Matrix.linearIndependent_vecMul_pow_pairMinpoly`,
  `Matrix.sum_pairMinpoly_coeff_smul_rowLinearEval`.
* Reduced polynomial and final-value telescoping (`Matrix`): `Matrix.pairReducedPoly`,
  `Matrix.pairReducedPoly_mul_X_sub_one`, `Matrix.monic_pairReducedPoly`,
  `Matrix.natDegree_pairReducedPoly`, `Matrix.pairReducedPoly_eq_pairMinpoly_sub`,
  `Matrix.sum_pairReducedPoly_coeff_smul_eq`, `Matrix.isRoot_one_pairMinpoly_of_mulVec_eq`,
  `Matrix.eval_one_pairReducedPoly_ne_zero_of_bdd`,
  `Matrix.sum_pairReducedPoly_coeff_smul_eq_eval_one_smul_lim`.
* Hankel orbits, witness invertibility, kernel uniqueness, and Lebesgue a.e. nonvanishing:
  `Matrix.pairOrbit`, `Matrix.pairDiffSeq`, `Matrix.hankelDetPoly`,
  `Matrix.hankelMatrix_pairOrbit_mulVec_coeff`,
  `Matrix.hankelMatrix_succ_pairOrbit_mulVec_eq_zero`,
  `Matrix.exists_isUnit_hankelMatrix_pairOrbit`,
  `Matrix.eq_pairMinpoly_coeff_of_hankel_mulVec_eq_zero`,
  `Matrix.volume_setOf_not_isUnit_hankelMatrix_pairOrbit_eq_zero`.
* Low-dimensional benchmarks (`Matrix`): `Matrix.pairMinpoly_finTwoDiag_witness`,
  `Matrix.hankelMatrix_pairOrbit_finTwoDiag_isUnit_witness`,
  `Matrix.hankelMatrix_pairOrbit_finTwoDiag_rank_loss_witness`.

## References

* Xiaomeng Chen, Wei Jiang, Themistoklis Charalambous, Ling Shi, *A Privacy-Preserving
  Finite-Time Push-Sum based Gradient Method for Distributed Optimization over Digraphs*,
  arXiv:2305.15202 (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Filter MeasureTheory
open scoped Topology

namespace Matrix

/-! ### 1. Matrix actions and linear evaluations on module-valued vectors -/

section ModuleActions

variable {K V E : Type*} [Fintype V]

/-- Action of a matrix `P : Matrix V V K` on a module-valued vector `x : V → E`. -/
def vecApply [Semiring K] [AddCommMonoid E] [Module K E]
    (P : Matrix V V K) (x : V → E) : V → E :=
  fun i ↦ ∑ j, P i j • x j

theorem vecApply_def [Semiring K] [AddCommMonoid E] [Module K E]
    (P : Matrix V V K) (x : V → E) :
    vecApply P x = fun i ↦ ∑ j, P i j • x j := by rfl

@[simp, grind =]
theorem vecApply_apply [Semiring K] [AddCommMonoid E] [Module K E]
    (P : Matrix V V K) (x : V → E) (i : V) :
    vecApply P x i = ∑ j, P i j • x j := by rfl

/-- Pairing of a functional `c : V → K` with a module-valued vector `x : V → E`. -/
def rowLinearEval [Semiring K] [AddCommMonoid E] [Module K E]
    (c : V → K) (x : V → E) : E :=
  ∑ i, c i • x i

theorem rowLinearEval_def [Semiring K] [AddCommMonoid E] [Module K E]
    (c : V → K) (x : V → E) :
    rowLinearEval c x = ∑ i, c i • x i := by rfl

@[simp]
theorem vecApply_mul [CommSemiring K] [AddCommMonoid E] [Module K E]
    (P Q : Matrix V V K) (x : V → E) :
    vecApply (P * Q) x = vecApply P (vecApply Q x) := by
  ext i
  simp only [vecApply_apply, Matrix.mul_apply, Finset.sum_smul, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

@[simp]
theorem vecApply_one [DecidableEq V] [Semiring K] [AddCommMonoid E] [Module K E]
    (x : V → E) :
    vecApply (1 : Matrix V V K) x = x := by
  ext i
  simp [vecApply_apply, Matrix.one_apply]

@[simp]
theorem vecApply_zero [Semiring K] [AddCommMonoid E] [Module K E]
    (x : V → E) :
    vecApply (0 : Matrix V V K) x = 0 := by
  ext i
  simp [vecApply_apply]

@[simp]
theorem vecApply_add [Semiring K] [AddCommMonoid E] [Module K E]
    (P Q : Matrix V V K) (x : V → E) :
    vecApply (P + Q) x = vecApply P x + vecApply Q x := by
  ext i
  simp [vecApply_apply, add_smul, Finset.sum_add_distrib]

@[simp]
theorem vecApply_smul [CommSemiring K] [AddCommMonoid E] [Module K E]
    (a : K) (P : Matrix V V K) (x : V → E) :
    vecApply (a • P) x = a • vecApply P x := by
  ext i
  simp [vecApply_apply, smul_smul, Finset.smul_sum]

@[simp]
theorem rowLinearEval_vecApply [CommSemiring K] [AddCommMonoid E] [Module K E]
    (c : V → K) (P : Matrix V V K) (x : V → E) :
    rowLinearEval c (vecApply P x) = rowLinearEval (c ᵥ* P) x := by
  simp only [rowLinearEval_def, vecApply_apply, vecMul_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrhs : (∑ i : V, c i • P i) j = ∑ i : V, c i * P i j := by
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hrhs, Finset.sum_smul]

@[simp]
theorem vecApply_self_eq_mulVec [CommSemiring K] (P : Matrix V V K) (x : V → K) :
    vecApply P x = P *ᵥ x := by rfl

@[simp]
theorem rowLinearEval_self_eq_dotProduct [CommSemiring K] (c x : V → K) :
    rowLinearEval c x = c ⬝ᵥ x := by rfl

end ModuleActions

/-! ### 2. Annihilator ideal and minimal polynomial of a matrix pair -/

section PairMinpoly

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- The ideal of polynomials `q ∈ K[X]` annihilating the pair `(P, c)` via `c ᵥ* aeval P q = 0`. -/
def pairAnnihilator (P : Matrix V V K) (c : V → K) : Ideal K[X] where
  carrier := {q : K[X] | c ᵥ* aeval P q = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, map_add, vecMul_add] at hp hq ⊢; simp [hp, hq]
  smul_mem' r {q} hq := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_comm r q, map_mul] at hq ⊢
    rw [← vecMul_vecMul, hq, zero_vecMul]

theorem pairAnnihilator_def (P : Matrix V V K) (c : V → K) :
    (pairAnnihilator P c : Set K[X]) = {q : K[X] | c ᵥ* aeval P q = 0} := by rfl

@[simp]
theorem mem_pairAnnihilator {P : Matrix V V K} {c : V → K} {q : K[X]} :
    q ∈ pairAnnihilator P c ↔ c ᵥ* aeval P q = 0 := by rfl

theorem charpoly_mem_pairAnnihilator (P : Matrix V V K) (c : V → K) :
    P.charpoly ∈ pairAnnihilator P c := by
  simp [mem_pairAnnihilator, Matrix.aeval_self_charpoly]

theorem minpoly_mem_pairAnnihilator (P : Matrix V V K) (c : V → K) :
    minpoly K P ∈ pairAnnihilator P c := by
  simp [mem_pairAnnihilator, minpoly.aeval]

theorem pairAnnihilator_ne_bot (P : Matrix V V K) (c : V → K) :
    pairAnnihilator P c ≠ ⊥ := by
  intro hbot
  have hmem := charpoly_mem_pairAnnihilator P c
  rw [hbot, Ideal.mem_bot] at hmem
  exact P.charpoly_monic.ne_zero hmem

/-- The unique monic minimal polynomial annihilating the matrix pair `(P, c)`. -/
noncomputable def pairMinpoly (P : Matrix V V K) (c : V → K) : K[X] :=
  C (Submodule.IsPrincipal.generator (pairAnnihilator P c)).leadingCoeff⁻¹ *
    Submodule.IsPrincipal.generator (pairAnnihilator P c)

theorem pairMinpoly_def (P : Matrix V V K) (c : V → K) :
    pairMinpoly P c =
      C (Submodule.IsPrincipal.generator (pairAnnihilator P c)).leadingCoeff⁻¹ *
        Submodule.IsPrincipal.generator (pairAnnihilator P c) := by rfl

private lemma generator_pairAnnihilator_ne_zero (P : Matrix V V K) (c : V → K) :
    Submodule.IsPrincipal.generator (pairAnnihilator P c) ≠ 0 := by
  intro h0
  exact pairAnnihilator_ne_bot P c
    ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero (pairAnnihilator P c)).mpr h0)

theorem pairMinpoly_mem_pairAnnihilator (P : Matrix V V K) (c : V → K) :
    pairMinpoly P c ∈ pairAnnihilator P c := by
  rw [pairMinpoly_def]
  exact Ideal.mul_mem_left _ _ (Submodule.IsPrincipal.generator_mem (pairAnnihilator P c))

theorem vecMul_aeval_pairMinpoly (P : Matrix V V K) (c : V → K) :
    c ᵥ* aeval P (pairMinpoly P c) = 0 :=
  mem_pairAnnihilator.mp (pairMinpoly_mem_pairAnnihilator P c)

theorem monic_pairMinpoly (P : Matrix V V K) (c : V → K) :
    (pairMinpoly P c).Monic := by
  let g := Submodule.IsPrincipal.generator (pairAnnihilator P c)
  have hg : g ≠ 0 := generator_pairAnnihilator_ne_zero P c
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  rw [pairMinpoly_def, Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C]
  exact inv_mul_cancel₀ hlc

theorem pairMinpoly_ne_zero (P : Matrix V V K) (c : V → K) :
    pairMinpoly P c ≠ 0 :=
  (monic_pairMinpoly P c).ne_zero

theorem pairMinpoly_dvd_iff {P : Matrix V V K} {c : V → K} {q : K[X]} :
    pairMinpoly P c ∣ q ↔ c ᵥ* aeval P q = 0 := by
  let g := Submodule.IsPrincipal.generator (pairAnnihilator P c)
  have hlc : g.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (generator_pairAnnihilator_ne_zero P c)
  constructor
  · rintro ⟨r, rfl⟩
    exact mem_pairAnnihilator.mp
      ((pairAnnihilator P c).mul_mem_right r (pairMinpoly_mem_pairAnnihilator P c))
  · intro hq
    obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator
      (pairAnnihilator P c)).mp (mem_pairAnnihilator.mpr hq)
    refine ⟨s * C g.leadingCoeff, ?_⟩
    rw [hs, smul_eq_mul, pairMinpoly_def]
    calc
      s * g = s * ((C g.leadingCoeff * C g.leadingCoeff⁻¹) * g) := by
        rw [← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
      _ = C g.leadingCoeff⁻¹ * g * (s * C g.leadingCoeff) := by ring

theorem mem_pairAnnihilator_iff {P : Matrix V V K} {c : V → K} {q : K[X]} :
    q ∈ pairAnnihilator P c ↔ pairMinpoly P c ∣ q := by
  rw [mem_pairAnnihilator, pairMinpoly_dvd_iff]

theorem eq_pairMinpoly_of_monic {P : Matrix V V K} {c : V → K} {q : K[X]}
    (hm : q.Monic) (hq : c ᵥ* aeval P q = 0)
    (hmin : ∀ r : K[X], r ≠ 0 → c ᵥ* aeval P r = 0 → q.natDegree ≤ r.natDegree) :
    q = pairMinpoly P c := by
  obtain ⟨s, hs⟩ := pairMinpoly_dvd_iff.mpr hq
  have hs0 : s ≠ 0 := fun h ↦ hm.ne_zero (by simp [hs, h])
  have hdeg1 : q.natDegree ≤ (pairMinpoly P c).natDegree :=
    hmin (pairMinpoly P c) (pairMinpoly_ne_zero P c) (vecMul_aeval_pairMinpoly P c)
  have hdeg2 : (pairMinpoly P c).natDegree ≤ q.natDegree := by
    rw [hs]
    exact natDegree_le_of_dvd (dvd_mul_right _ _) (by rw [← hs]; exact hm.ne_zero)
  have hdeg_mul : q.natDegree = (pairMinpoly P c).natDegree + s.natDegree := by
    rw [hs, natDegree_mul (pairMinpoly_ne_zero P c) hs0]
  have hdeg_s : s.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero hdeg_s] at hs
  have hlc : s.coeff 0 = 1 := by
    have := hm.leadingCoeff
    rw [hs, leadingCoeff_mul, (monic_pairMinpoly P c).leadingCoeff, one_mul,
      leadingCoeff_C] at this
    exact this
  simpa [hlc] using hs

theorem pairMinpoly_dvd_minpoly (P : Matrix V V K) (c : V → K) :
    pairMinpoly P c ∣ minpoly K P :=
  pairMinpoly_dvd_iff.mpr (mem_pairAnnihilator.mp (minpoly_mem_pairAnnihilator P c))

theorem pairMinpoly_dvd_charpoly (P : Matrix V V K) (c : V → K) :
    pairMinpoly P c ∣ P.charpoly :=
  pairMinpoly_dvd_iff.mpr (mem_pairAnnihilator.mp (charpoly_mem_pairAnnihilator P c))

theorem pairMinpoly_eq_one_iff {P : Matrix V V K} {c : V → K} :
    pairMinpoly P c = 1 ↔ c = 0 := by
  constructor
  · intro h1
    have hv := vecMul_aeval_pairMinpoly P c
    simpa [h1] using hv
  · intro hc
    exact (eq_pairMinpoly_of_monic monic_one (by simp [hc]) fun r _ _ ↦ by simp).symm

theorem natDegree_pairMinpoly_pos {P : Matrix V V K} {c : V → K} (hc : c ≠ 0) :
    0 < (pairMinpoly P c).natDegree := by
  by_contra h0
  have hdeg0 : (pairMinpoly P c).natDegree = 0 := Nat.eq_zero_of_not_pos h0
  have h1 : pairMinpoly P c = 1 := by
    have hc0 := eq_C_of_natDegree_eq_zero hdeg0
    have hlc : (pairMinpoly P c).coeff 0 = 1 := by
      have := (monic_pairMinpoly P c).leadingCoeff
      rwa [leadingCoeff, hdeg0] at this
    simpa [hlc] using hc0
  exact hc (pairMinpoly_eq_one_iff.mp h1)

theorem natDegree_pairMinpoly_le_card (P : Matrix V V K) (c : V → K) :
    (pairMinpoly P c).natDegree ≤ Fintype.card V := by
  have hdvd := pairMinpoly_dvd_charpoly P c
  have hle := natDegree_le_of_dvd hdvd P.charpoly_monic.ne_zero
  simpa [Matrix.charpoly_natDegree_eq_dim] using hle

/-- The Krylov row vectors `c ᵥ* P ^ k` for `k < (pairMinpoly P c).natDegree` are linearly
independent over `K`. -/
theorem linearIndependent_vecMul_pow_pairMinpoly (P : Matrix V V K) (c : V → K) :
    LinearIndependent K (fun k : Fin (pairMinpoly P c).natDegree ↦ c ᵥ* P ^ k.val) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha k ↦ ?_
  let d := (pairMinpoly P c).natDegree
  let q : K[X] := ∑ i : Fin d, C (a i) * X ^ i.val
  have hq_ann : c ᵥ* aeval P q = 0 := by
    have hcalc : c ᵥ* aeval P q = ∑ i : Fin d, a i • (c ᵥ* P ^ i.val) := by
      simp only [q, map_sum, map_mul, map_pow, aeval_C, aeval_X, vecMul_sum,
        ← Algebra.smul_def, vecMul_smul]
    rw [hcalc, ha]
  have hdvd : pairMinpoly P c ∣ q := pairMinpoly_dvd_iff.mpr hq_ann
  have hq0 : q = 0 := by
    by_contra hne
    have hdeg_le : d ≤ q.natDegree := natDegree_le_of_dvd hdvd hne
    have hdeg_lt : q.natDegree < d := by
      refine (natDegree_sum_le_of_forall_le (s := Finset.univ)
        (f := fun i : Fin d ↦ C (a i) * X ^ i.val)
        (n := d - 1) fun i _ ↦ ?_).trans_lt ?_
      · exact (natDegree_C_mul_X_pow_le (a i) i.val).trans (Nat.le_sub_one_of_lt i.isLt)
      · have hpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
        omega
    omega
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff k.val) hq0
  have heval : q.coeff k.val = a k := by
    simp [q, Fin.val_inj]
  rwa [heval, coeff_zero] at hcoeff

/-- Linear recurrence satisfied by `c`-projected trajectories of `P` in any `K`-module `E`. -/
theorem sum_pairMinpoly_coeff_smul_rowLinearEval {E : Type*} [AddCommGroup E] [Module K E]
    (P : Matrix V V K) (c : V → K) (x₀ : V → E) (m : ℕ) :
    ∑ i ∈ Finset.range ((pairMinpoly P c).natDegree + 1),
      (pairMinpoly P c).coeff i • rowLinearEval c (vecApply (P ^ (m + i)) x₀) = 0 := by
  have h0 : rowLinearEval (c ᵥ* aeval P (pairMinpoly P c)) (vecApply (P ^ m) x₀) = 0 := by
    rw [vecMul_aeval_pairMinpoly, rowLinearEval_def]
    simp
  have hsum :
      aeval P (pairMinpoly P c) =
        ∑ i ∈ Finset.range ((pairMinpoly P c).natDegree + 1),
          (pairMinpoly P c).coeff i • P ^ i := by
    conv_lhs => rw [(pairMinpoly P c).as_sum_range]
    simp only [map_sum, aeval_monomial, Algebra.smul_def]
  rw [hsum, vecMul_sum, rowLinearEval_def] at h0
  have hexpand :
      (∑ j : V, (∑ i ∈ Finset.range ((pairMinpoly P c).natDegree + 1),
          (c ᵥ* ((pairMinpoly P c).coeff i • P ^ i)) j) •
        (vecApply (P ^ m) x₀) j) =
      ∑ i ∈ Finset.range ((pairMinpoly P c).natDegree + 1),
        (pairMinpoly P c).coeff i • rowLinearEval (c ᵥ* P ^ i) (vecApply (P ^ m) x₀) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      rowLinearEval_def]
  have h0' :
      ∑ j : V, (∑ i ∈ Finset.range ((pairMinpoly P c).natDegree + 1),
          (c ᵥ* ((pairMinpoly P c).coeff i • P ^ i)) j) •
        (vecApply (P ^ m) x₀) j = 0 := by
    simpa [Finset.sum_apply] using h0
  rw [hexpand] at h0'
  rw [← h0']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← rowLinearEval_vecApply, ← vecApply_mul, ← pow_add, add_comm m i]

end PairMinpoly

/-! ### 3. Reduced polynomial `(X - 1)` quotient and telescoping limit identity -/

section ReducedPoly

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- The `(X - 1)`-reduced minimal polynomial of the matrix pair `(P, c)`. -/
noncomputable def pairReducedPoly (P : Matrix V V K) (c : V → K) : K[X] :=
  pairMinpoly P c /ₘ (X - 1)

theorem pairReducedPoly_def (P : Matrix V V K) (c : V → K) :
    pairReducedPoly P c = pairMinpoly P c /ₘ (X - 1) := by rfl

theorem pairReducedPoly_mul_X_sub_one {P : Matrix V V K} {c : V → K}
    (h1 : (pairMinpoly P c).IsRoot 1) :
    pairReducedPoly P c * (X - 1) = pairMinpoly P c := by
  have hdiv := modByMonic_add_div (pairMinpoly P c) (X - C (1 : K))
  have hmod : pairMinpoly P c %ₘ (X - C (1 : K)) = 0 := by
    rw [modByMonic_X_sub_C_eq_C_eval, h1.eq_zero, C_0]
  rw [hmod, zero_add, mul_comm, C_1] at hdiv
  simpa [pairReducedPoly_def] using hdiv

theorem monic_pairReducedPoly {P : Matrix V V K} {c : V → K}
    (h1 : (pairMinpoly P c).IsRoot 1) :
    (pairReducedPoly P c).Monic := by
  have hm := monic_pairMinpoly P c
  rw [← pairReducedPoly_mul_X_sub_one h1, ← C_1] at hm
  exact (monic_X_sub_C (1 : K)).of_mul_monic_right hm

theorem natDegree_pairReducedPoly {P : Matrix V V K} {c : V → K}
    (h1 : (pairMinpoly P c).IsRoot 1) :
    (pairReducedPoly P c).natDegree + 1 = (pairMinpoly P c).natDegree := by
  have hmul := pairReducedPoly_mul_X_sub_one h1
  have hne : pairReducedPoly P c ≠ 0 := (monic_pairReducedPoly h1).ne_zero
  have hne1 : (X - (1 : K[X])) ≠ 0 := by simpa [C_1] using (monic_X_sub_C (1 : K)).ne_zero
  rw [← hmul, natDegree_mul hne hne1, ← C_1, natDegree_X_sub_C]

theorem pairReducedPoly_eq_pairMinpoly_sub {P : Matrix V V K} {c : V → K}
    (h1 : (pairMinpoly P c).IsRoot 1) :
    pairReducedPoly P c = pairMinpoly P (c ᵥ* (P - 1)) := by
  refine eq_pairMinpoly_of_monic (monic_pairReducedPoly h1) ?_ ?_
  · have hmul : c ᵥ* aeval P ((X - 1) * pairReducedPoly P c) = 0 := by
      rw [mul_comm, pairReducedPoly_mul_X_sub_one h1]
      exact vecMul_aeval_pairMinpoly P c
    simpa [map_mul, map_sub, aeval_X, aeval_one, vecMul_vecMul] using hmul
  · intro r hr0 hr
    have hmul_mem : c ᵥ* aeval P (r * (X - 1)) = 0 := by
      rw [mul_comm r (X - 1), map_mul, map_sub, aeval_X, aeval_one, ← vecMul_vecMul]
      exact hr
    have hdvd := pairMinpoly_dvd_iff.mpr hmul_mem
    have hne1 : (X - (1 : K[X])) ≠ 0 := by simpa [C_1] using (monic_X_sub_C (1 : K)).ne_zero
    have hne : r * (X - 1) ≠ 0 := mul_ne_zero hr0 hne1
    have hdeg := natDegree_le_of_dvd hdvd hne
    rw [natDegree_mul hr0 hne1, ← C_1, natDegree_X_sub_C, ← natDegree_pairReducedPoly h1] at hdeg
    omega

/-- Constant telescoping invariant of `pairReducedPoly` for module-valued trajectories. -/
theorem sum_pairReducedPoly_coeff_smul_eq {E : Type*} [AddCommGroup E] [Module K E]
    {P : Matrix V V K} {c : V → K} (h1 : (pairMinpoly P c).IsRoot 1)
    (x₀ : V → E) (k : ℕ) :
    ∑ i ∈ Finset.range ((pairReducedPoly P c).natDegree + 1),
      (pairReducedPoly P c).coeff i • rowLinearEval c (vecApply (P ^ (k + i)) x₀) =
    ∑ i ∈ Finset.range ((pairReducedPoly P c).natDegree + 1),
      (pairReducedPoly P c).coeff i • rowLinearEval c (vecApply (P ^ i) x₀) := by
  let p := pairReducedPoly P c
  let d := p.natDegree
  let s : ℕ → E := fun m ↦ rowLinearEval c (vecApply (P ^ m) x₀)
  have hstep : ∀ m : ℕ,
      ∑ i ∈ Finset.range (d + 1), p.coeff i • s ((m + 1) + i) =
        ∑ i ∈ Finset.range (d + 1), p.coeff i • s (m + i) := by
    intro m
    have hrec := sum_pairMinpoly_coeff_smul_rowLinearEval P c x₀ m
    rw [← natDegree_pairReducedPoly h1] at hrec
    have hmul : pairMinpoly P c = p * X - p := by
      rw [← pairReducedPoly_mul_X_sub_one h1]; ring
    have h1sum :
        ∑ i ∈ Finset.range (d + 1), p.coeff i • s ((m + 1) + i) =
          ∑ j ∈ Finset.range (d + 2), (p * X).coeff j • s (m + j) := by
      have hsplit := Finset.sum_range_succ' (fun j ↦ (p * X).coeff j • s (m + j)) (d + 1)
      change ∑ j ∈ Finset.range (d + 2), (p * X).coeff j • s (m + j) = _ at hsplit
      rw [hsplit, coeff_mul_X_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_mul_X, show m + (i + 1) = m + 1 + i by omega]
    have h2sum :
        ∑ i ∈ Finset.range (d + 1), p.coeff i • s (m + i) =
          ∑ j ∈ Finset.range (d + 2), p.coeff j • s (m + j) := by
      rw [show d + 2 = (d + 1) + 1 by rfl,
        Finset.sum_range_succ (fun j ↦ p.coeff j • s (m + j)) (d + 1)]
      have hp0 : p.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d)
      simp [hp0]
    have hsub :
        ∑ i ∈ Finset.range (d + 1), p.coeff i • s ((m + 1) + i) -
          ∑ i ∈ Finset.range (d + 1), p.coeff i • s (m + i) = 0 := by
      rw [h1sum, h2sum, ← Finset.sum_sub_distrib]
      calc
        ∑ j ∈ Finset.range (d + 2), ((p * X).coeff j • s (m + j) - p.coeff j • s (m + j)) =
            ∑ j ∈ Finset.range (d + 2), (pairMinpoly P c).coeff j • s (m + j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hmul, coeff_sub, sub_smul]
        _ = 0 := hrec
    exact sub_eq_zero.mp hsub
  induction k with
  | zero => simp
  | succ k ih => exact (hstep k).trans ih

end ReducedPoly

section RealReducedPoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `P` has a fixed vector `v` with `c ⬝ᵥ v ≠ 0`, then `1` is a root of `pairMinpoly P c`. -/
theorem isRoot_one_pairMinpoly_of_mulVec_eq {P : Matrix V V ℝ} {c v : V → ℝ}
    (hPv : P *ᵥ v = v) (hcv : c ⬝ᵥ v ≠ 0) :
    (pairMinpoly P c).IsRoot 1 := by
  have haeval : aeval P (pairMinpoly P c) *ᵥ v = eval 1 (pairMinpoly P c) • v := by
    have hpow : ∀ k : ℕ, (P ^ k) *ᵥ v = v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, hPv]
    have hsum :
        aeval P (pairMinpoly P c) =
          ∑ i ∈ Finset.range ((pairMinpoly P c).natDegree + 1),
            (pairMinpoly P c).coeff i • P ^ i := by
      conv_lhs => rw [(pairMinpoly P c).as_sum_range]
      simp only [map_sum, aeval_monomial, Algebra.smul_def]
    rw [hsum, sum_mulVec, eval_eq_sum_range]
    have hterm :
        ∀ i ∈ Finset.range ((pairMinpoly P c).natDegree + 1),
          ((pairMinpoly P c).coeff i • P ^ i) *ᵥ v = (pairMinpoly P c).coeff i • v := by
      intro i _
      rw [smul_mulVec, hpow i]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    simp only [one_pow, mul_one]
  have h0 : eval 1 (pairMinpoly P c) * (c ⬝ᵥ v) = 0 := by
    calc
      eval 1 (pairMinpoly P c) * (c ⬝ᵥ v) = c ⬝ᵥ (eval 1 (pairMinpoly P c) • v) := by
        rw [dotProduct_smul, smul_eq_mul]
      _ = c ⬝ᵥ (aeval P (pairMinpoly P c) *ᵥ v) := by rw [haeval]
      _ = (c ᵥ* aeval P (pairMinpoly P c)) ⬝ᵥ v := by rw [dotProduct_mulVec]
      _ = 0 := by rw [vecMul_aeval_pairMinpoly, zero_dotProduct]
  exact (mul_eq_zero.mp h0).resolve_right hcv

/-- If powers of `P` remain entrywise bounded, `1` cannot be a root of `pairReducedPoly P c`
(i.e. `1` is a simple root of `pairMinpoly P c` and `(pairReducedPoly P c).eval 1 ≠ 0`). -/
theorem eval_one_pairReducedPoly_ne_zero_of_bdd {P : Matrix V V ℝ} {c : V → ℝ}
    (h1 : (pairMinpoly P c).IsRoot 1)
    (hbdd : ∃ B : ℝ, ∀ (k : ℕ) (i j : V), |(P ^ k) i j| ≤ B) :
    (pairReducedPoly P c).eval 1 ≠ 0 := by
  intro heval
  let p := pairReducedPoly P c
  have hdvd_p : (X - C (1 : ℝ)) ∣ p := dvd_iff_isRoot.mpr heval
  obtain ⟨r, hr⟩ := hdvd_p
  rw [C_1] at hr
  let w : V → ℝ := c ᵥ* aeval P r
  let u : V → ℝ := c ᵥ* aeval P p
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hdvd_q := pairMinpoly_dvd_iff.mpr hu0
    have hdeg_le := natDegree_le_of_dvd hdvd_q (monic_pairReducedPoly h1).ne_zero
    have hdeg_eq := natDegree_pairReducedPoly h1
    change (pairMinpoly P c).natDegree ≤ p.natDegree at hdeg_le
    change p.natDegree + 1 = (pairMinpoly P c).natDegree at hdeg_eq
    omega
  have hu_eq : u = w ᵥ* (P - 1) := by
    have hpr : p = r * (X - 1) := by rw [hr, mul_comm]
    rw [show u = c ᵥ* aeval P p from rfl, hpr, map_mul, map_sub, aeval_X, aeval_one,
      ← vecMul_vecMul]
  have huP : u ᵥ* P = u := by
    have hsub : u ᵥ* (P - 1) = 0 := by
      have hq : pairMinpoly P c = p * (X - 1) := (pairReducedPoly_mul_X_sub_one h1).symm
      have h0 := vecMul_aeval_pairMinpoly P c
      rw [hq, map_mul, map_sub, aeval_X, aeval_one, ← vecMul_vecMul] at h0
      exact h0
    rw [vecMul_sub, vecMul_one, sub_eq_zero] at hsub
    exact hsub
  have hwP : w ᵥ* P = w + u := by
    rw [hu_eq, vecMul_sub, vecMul_one]
    abel
  have hpow : ∀ k : ℕ, w ᵥ* P ^ k = w + (k : ℝ) • u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← vecMul_vecMul, ih, add_vecMul, smul_vecMul, hwP, huP]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  obtain ⟨B, hB⟩ := hbdd
  have hu_exists : ∃ j : V, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu_ne (funext h)
  obtain ⟨j, hj⟩ := hu_exists
  let M : ℝ := (∑ i : V, |w i|) * max B 0
  have hbound : ∀ k : ℕ, |w j + (k : ℝ) * u j| ≤ M := by
    intro k
    have hk := congrFun (hpow k) j
    have hle : |(w ᵥ* P ^ k) j| ≤ M := by
      rw [vecMul_eq_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        |∑ i : V, w i * (P ^ k) i j| ≤ ∑ i : V, |w i * (P ^ k) i j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : V, |w i| * |(P ^ k) i j| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : V, |w i| * max B 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hB k i j).trans (le_max_left B 0)) (abs_nonneg _)
        _ = M := by rw [← Finset.sum_mul]
    simpa [hk] using hle
  obtain ⟨k, hk⟩ := exists_nat_gt ((M + |w j|) / |u j|)
  have hk_mul : M + |w j| < (k : ℝ) * |u j| :=
    (div_lt_iff₀ (abs_pos.mpr hj)).mp hk
  have htri : (k : ℝ) * |u j| ≤ |w j + (k : ℝ) * u j| + |w j| := by
    have h3 : (k : ℝ) * |u j| = |(k : ℝ) * u j| := by
      rw [abs_mul, Nat.abs_cast]
    have h4 : (k : ℝ) * u j = (w j + (k : ℝ) * u j) - w j := by ring
    calc
      (k : ℝ) * |u j| = |(w j + (k : ℝ) * u j) - w j| := by rw [h3, ← h4]
      _ ≤ |w j + (k : ℝ) * u j| + |w j| := abs_sub _ _
  linarith [hbound k]

private lemma tendsto_finset_sum_of_forall {α β : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {l : Filter α} (s : Finset ℕ) (f : ℕ → α → β)
    (L : ℕ → β) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite-time recovery of a convergent trajectory's limit via `pairReducedPoly` coefficients. -/
theorem sum_pairReducedPoly_coeff_smul_eq_eval_one_smul_lim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Matrix V V ℝ} {c : V → ℝ} (h1 : (pairMinpoly P c).IsRoot 1)
    (x₀ : V → E) {L : E}
    (hlim : Tendsto (fun k : ℕ ↦ rowLinearEval c (vecApply (P ^ k) x₀)) atTop (𝓝 L)) :
    ∑ i ∈ Finset.range ((pairReducedPoly P c).natDegree + 1),
      (pairReducedPoly P c).coeff i • rowLinearEval c (vecApply (P ^ i) x₀) =
        (pairReducedPoly P c).eval 1 • L := by
  let p := pairReducedPoly P c
  let d := p.natDegree
  let F : ℕ → E := fun k ↦
    ∑ i ∈ Finset.range (d + 1), p.coeff i • rowLinearEval c (vecApply (P ^ (k + i)) x₀)
  have hconst : ∀ k : ℕ,
      F k = ∑ i ∈ Finset.range (d + 1), p.coeff i • rowLinearEval c (vecApply (P ^ i) x₀) :=
    fun k ↦ sum_pairReducedPoly_coeff_smul_eq h1 x₀ k
  have htend : Tendsto F atTop (𝓝 (p.eval 1 • L)) := by
    have heval : p.eval 1 = ∑ i ∈ Finset.range (d + 1), p.coeff i := by
      rw [eval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [heval, Finset.sum_smul]
    refine tendsto_finset_sum_of_forall (Finset.range (d + 1)) _ _ fun i _ ↦ ?_
    exact ((hlim.comp (tendsto_add_atTop_nat i)).const_smul (p.coeff i)).congr fun k ↦ by
      simp [add_comm]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst k).symm) htend

end RealReducedPoly

/-! ### 4. Hankel orbits, full-rank witnesses, uniqueness, and Lebesgue a.e. nonvanishing -/

section HankelRecovery

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]

/-- The scalar Krylov orbit sequence `k ↦ q ⬝ᵥ (P ^ k *ᵥ x₀)`. -/
def pairOrbit (P : Matrix V V K) (q x₀ : V → K) (k : ℕ) : K :=
  q ⬝ᵥ (P ^ k *ᵥ x₀)

theorem pairOrbit_def (P : Matrix V V K) (q x₀ : V → K) (k : ℕ) :
    pairOrbit P q x₀ k = q ⬝ᵥ (P ^ k *ᵥ x₀) := by rfl

@[simp, grind =]
theorem pairOrbit_apply (P : Matrix V V K) (q x₀ : V → K) (k : ℕ) :
    pairOrbit P q x₀ k = q ⬝ᵥ (P ^ k *ᵥ x₀) := by rfl

/-- First-difference sequence `k ↦ c ⬝ᵥ (P ^ (k + 1) *ᵥ x₀) - c ⬝ᵥ (P ^ k *ᵥ x₀)`. -/
def pairDiffSeq (P : Matrix V V K) (c x₀ : V → K) (k : ℕ) : K :=
  c ⬝ᵥ (P ^ (k + 1) *ᵥ x₀) - c ⬝ᵥ (P ^ k *ᵥ x₀)

theorem pairDiffSeq_def (P : Matrix V V K) (c x₀ : V → K) (k : ℕ) :
    pairDiffSeq P c x₀ k = c ⬝ᵥ (P ^ (k + 1) *ᵥ x₀) - c ⬝ᵥ (P ^ k *ᵥ x₀) := by rfl

theorem pairDiffSeq_eq_pairOrbit (P : Matrix V V K) (c x₀ : V → K) (k : ℕ) :
    pairDiffSeq P c x₀ k = pairOrbit P (c ᵥ* (P - 1)) x₀ k := by
  rw [pairDiffSeq_def, pairOrbit_apply, vecMul_sub, vecMul_one, sub_dotProduct,
    pow_succ', ← mulVec_mulVec, dotProduct_mulVec]

/-- The `D × D` Hankel matrix of `pairOrbit P q x₀` satisfies the linear system determined by
the degree-`< D` coefficients of `pairMinpoly P q`. -/
theorem hankelMatrix_pairOrbit_mulVec_coeff (P : Matrix V V K) (q x₀ : V → K) :
    PaperLib.NumericalAnalysis.hankelMatrix (pairMinpoly P q).natDegree (pairOrbit P q x₀) *ᵥ
      (fun k : Fin (pairMinpoly P q).natDegree ↦ (pairMinpoly P q).coeff k.val) =
        -PaperLib.NumericalAnalysis.hankelTailVec (pairMinpoly P q).natDegree
          (pairOrbit P q x₀) := by
  let D := (pairMinpoly P q).natDegree
  ext r
  rw [mulVec, dotProduct, Pi.neg_apply, PaperLib.NumericalAnalysis.hankelTailVec_apply]
  have hrec := sum_pairMinpoly_coeff_smul_rowLinearEval P q x₀ r.val
  simp only [rowLinearEval_self_eq_dotProduct, vecApply_self_eq_mulVec, smul_eq_mul] at hrec
  rw [Finset.sum_range_succ, (monic_pairMinpoly P q).coeff_natDegree, one_mul] at hrec
  have hsum :
      ∑ k : Fin D, PaperLib.NumericalAnalysis.hankelMatrix D (pairOrbit P q x₀) r k *
          (pairMinpoly P q).coeff k.val =
        ∑ k ∈ Finset.range D, (pairMinpoly P q).coeff k * (q ⬝ᵥ (P ^ (r.val + k) *ᵥ x₀)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      (pairMinpoly P q).coeff k * (q ⬝ᵥ (P ^ (r.val + k) *ᵥ x₀))) D]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PaperLib.NumericalAnalysis.hankelMatrix_apply, pairOrbit_apply, mul_comm]
  rw [hsum, pairOrbit_apply, add_comm D r.val]
  exact eq_neg_iff_add_eq_zero.mpr hrec

/-- The `(D + 1) × (D + 1)` Hankel matrix of `pairOrbit P q x₀` is annihilated by the full
coefficient vector of `pairMinpoly P q`, hence is never invertible. -/
theorem hankelMatrix_succ_pairOrbit_mulVec_eq_zero (P : Matrix V V K) (q x₀ : V → K) :
    PaperLib.NumericalAnalysis.hankelMatrix ((pairMinpoly P q).natDegree + 1)
        (pairOrbit P q x₀) *ᵥ
      (fun k : Fin ((pairMinpoly P q).natDegree + 1) ↦ (pairMinpoly P q).coeff k.val) = 0 := by
  ext r
  rw [mulVec, dotProduct, Pi.zero_apply]
  have hrec := sum_pairMinpoly_coeff_smul_rowLinearEval P q x₀ r.val
  simp only [rowLinearEval_self_eq_dotProduct, vecApply_self_eq_mulVec, smul_eq_mul] at hrec
  rw [← Fin.sum_univ_eq_sum_range] at hrec
  convert hrec using 2 with k _
  rw [PaperLib.NumericalAnalysis.hankelMatrix_apply, pairOrbit_apply, mul_comm]

theorem not_isUnit_hankelMatrix_succ_pairOrbit (P : Matrix V V K) (q x₀ : V → K) :
    ¬ IsUnit (PaperLib.NumericalAnalysis.hankelMatrix ((pairMinpoly P q).natDegree + 1)
      (pairOrbit P q x₀)) := by
  intro hu
  have hmul := hankelMatrix_succ_pairOrbit_mulVec_eq_zero P q x₀
  have hzero : (fun k : Fin ((pairMinpoly P q).natDegree + 1) ↦
      (pairMinpoly P q).coeff k.val) = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hu) (by simpa using hmul)
  have h1 := congrFun hzero ⟨(pairMinpoly P q).natDegree, Nat.lt_succ_self _⟩
  rw [(monic_pairMinpoly P q).coeff_natDegree] at h1
  exact one_ne_zero h1

private lemma exists_dual_pairOrbit_antiDiag {P : Matrix V V K} {q : V → K} {m : ℕ}
    (hm : m ≤ (pairMinpoly P q).natDegree) (hm0 : 0 < m) :
    ∃ x₀ : V → K, ∀ k : Fin m, (q ᵥ* P ^ k.val) ⬝ᵥ x₀ =
      if k.val = m - 1 then 1 else 0 := by
  have hlin : LinearIndependent K (fun k : Fin m ↦ q ᵥ* P ^ k.val) :=
    (linearIndependent_vecMul_pow_pairMinpoly P q).comp
      (fun k : Fin m ↦ ⟨k.val, k.isLt.trans_le hm⟩)
      (fun k₁ k₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  let f : (Fin m → K) →ₗ[K] (V → K) :=
    Fintype.linearCombination K (fun k : Fin m ↦ q ᵥ* P ^ k.val)
  have hker : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun w hw ↦ funext fun k ↦
      (Fintype.linearIndependent_iff.mp hlin) w
        (by simpa [f, Fintype.linearCombination_apply] using hw) k
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  let target : Fin m := ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩
  let ψ : (V → K) →ₗ[K] K := (LinearMap.proj (R := K) (φ := fun _ ↦ K) target).comp g
  refine ⟨fun v ↦ ψ (Pi.single v 1), fun k ↦ ?_⟩
  have hdot : ∀ y : V → K, y ⬝ᵥ (fun v ↦ ψ (Pi.single v 1)) = ψ y := by
    intro y
    calc
      y ⬝ᵥ (fun v ↦ ψ (Pi.single v 1)) = ∑ v : V, y v * ψ (Pi.single v 1) := rfl
      _ = ψ (∑ v : V, y v • Pi.single v (1 : K)) := by simp [map_sum, map_smul, smul_eq_mul]
      _ = ψ y := by
        congr 1
        ext w
        simp [Finset.sum_apply, Pi.single_apply]
  rw [hdot]
  have hf_k : f (Pi.single k 1) = q ᵥ* P ^ k.val := by
    simp [f, Fintype.linearCombination_apply]
  rw [← hf_k]
  change (LinearMap.proj (R := K) (φ := fun _ ↦ K) target) ((g.comp f) (Pi.single k 1)) = _
  rw [hg, LinearMap.id_apply, LinearMap.proj_apply, Pi.single_apply]
  by_cases hval : k.val = m - 1
  · have hkt : target = k := Fin.ext (by simp [target, hval])
    simp [hkt, hval]
  · have hkt : target ≠ k := fun h ↦ hval (by simpa [target] using (congrArg Fin.val h).symm)
    simp [hkt, hval]

/-- For every `m ≤ (pairMinpoly P q).natDegree`, there exists an initial vector `x₀ : V → K` for
which the `m × m` Hankel matrix of `pairOrbit P q x₀` is invertible. -/
theorem exists_isUnit_hankelMatrix_pairOrbit (P : Matrix V V K) (q : V → K) {m : ℕ}
    (hm : m ≤ (pairMinpoly P q).natDegree) :
    ∃ x₀ : V → K, IsUnit (PaperLib.NumericalAnalysis.hankelMatrix m (pairOrbit P q x₀)) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det]
    simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨x₀, hx₀⟩ := exists_dual_pairOrbit_antiDiag hm hmpos
  refine ⟨x₀, Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  let H := PaperLib.NumericalAnalysis.hankelMatrix m (pairOrbit P q x₀)
  intro w₁ w₂ hw
  have hw_sub : H *ᵥ (w₁ - w₂) = 0 := by rw [mulVec_sub, hw, sub_self]
  suffices hzero : ∀ s : Fin m, (w₁ - w₂) s = 0 from funext fun s ↦ sub_eq_zero.mp (hzero s)
  have hstrong : ∀ r : ℕ, (hr : r < m) → (w₁ - w₂) ⟨m - 1 - r, by omega⟩ = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      have hrow := congrFun hw_sub ⟨r, hr⟩
      rw [mulVec, dotProduct, Pi.zero_apply] at hrow
      let targetIdx : Fin m := ⟨m - 1 - r, by omega⟩
      have hsplit :
          (∑ s : Fin m, H ⟨r, hr⟩ s * (w₁ - w₂) s) =
            H ⟨r, hr⟩ targetIdx * (w₁ - w₂) targetIdx := by
        refine Finset.sum_eq_single_of_mem targetIdx (Finset.mem_univ _) fun s _ hs ↦ ?_
        by_cases hlt : s.val < m - 1 - r
        · have hs_sum : r + s.val < m - 1 := by omega
          have hH0 : H ⟨r, hr⟩ s = 0 := by
            dsimp [H]
            rw [PaperLib.NumericalAnalysis.hankelMatrix_apply, pairOrbit_apply, dotProduct_mulVec]
            have h0 := hx₀ ⟨r + s.val, by omega⟩
            simpa [Nat.ne_of_lt hs_sum] using h0
          simp [hH0]
        · have hne_val : s.val ≠ m - 1 - r := fun h ↦ hs (Fin.ext h)
          have hgt : m - 1 - r < s.val := Nat.lt_of_le_of_ne (not_lt.mp hlt) hne_val.symm
          let r' := m - 1 - s.val
          have hs_lt : s.val < m := s.isLt
          have hr'_lt : r' < r := by dsimp [r']; omega
          have hr'_lt_m : r' < m := by dsimp [r']; omega
          have hrec := ih r' hr'_lt hr'_lt_m
          have hval_eq : m - 1 - r' = s.val := by dsimp [r']; omega
          have hseq : (⟨m - 1 - r', by omega⟩ : Fin m) = s := Fin.ext hval_eq
          rw [hseq] at hrec
          simp [hrec]
      have horbit : H ⟨r, hr⟩ targetIdx = 1 := by
        dsimp [H]
        rw [PaperLib.NumericalAnalysis.hankelMatrix_apply, pairOrbit_apply, dotProduct_mulVec]
        have hsum : r + targetIdx.val = m - 1 := by dsimp [targetIdx]; omega
        simpa [hsum] using hx₀ ⟨m - 1, by omega⟩
      rw [hrow, horbit, one_mul] at hsplit
      exact hsplit.symm
  intro s
  have hs_lt : s.val < m := s.isLt
  have hlt : m - 1 - s.val < m := by omega
  have hback : m - 1 - (m - 1 - s.val) = s.val := by omega
  have heq : (⟨m - 1 - (m - 1 - s.val), by omega⟩ : Fin m) = s := Fin.ext hback
  simpa [heq] using hstrong (m - 1 - s.val) hlt

/-- If the `D × D` Hankel matrix of `pairOrbit P q x₀` is invertible
(`D = (pairMinpoly P q).natDegree`), then the monic kernel of the `(D + 1) × (D + 1)` Hankel
matrix uniquely recovers `pairMinpoly P q`. -/
theorem eq_pairMinpoly_coeff_of_hankel_mulVec_eq_zero {P : Matrix V V K} {q x₀ : V → K}
    (hunit : IsUnit (PaperLib.NumericalAnalysis.hankelMatrix (pairMinpoly P q).natDegree
      (pairOrbit P q x₀)))
    {β : Fin ((pairMinpoly P q).natDegree + 1) → K}
    (hker : PaperLib.NumericalAnalysis.hankelMatrix ((pairMinpoly P q).natDegree + 1)
      (pairOrbit P q x₀) *ᵥ β = 0)
    (hmonic : β ⟨(pairMinpoly P q).natDegree, Nat.lt_succ_self _⟩ = 1)
    (k : Fin ((pairMinpoly P q).natDegree + 1)) :
    β k = (pairMinpoly P q).coeff k.val := by
  let D := (pairMinpoly P q).natDegree
  by_cases hlast : k.val = D
  · have hk : k = ⟨D, Nat.lt_succ_self D⟩ := Fin.ext hlast
    rw [hk, hmonic, (monic_pairMinpoly P q).coeff_natDegree]
  · have hklt : k.val < D := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hlast
    let β_head : Fin D → K := fun j ↦ β j.castSucc
    have hsys :
        PaperLib.NumericalAnalysis.hankelMatrix D (pairOrbit P q x₀) *ᵥ β_head =
          -PaperLib.NumericalAnalysis.hankelTailVec D (pairOrbit P q x₀) := by
      ext r
      have hrow := congrFun hker r.castSucc
      rw [mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply] at hrow
      have hsum :
          ∑ x : Fin D, PaperLib.NumericalAnalysis.hankelMatrix (D + 1) (pairOrbit P q x₀)
              r.castSucc x.castSucc * β x.castSucc =
            (PaperLib.NumericalAnalysis.hankelMatrix D (pairOrbit P q x₀) *ᵥ β_head) r := by
        simp [mulVec, dotProduct, PaperLib.NumericalAnalysis.hankelMatrix_apply, β_head]
      have htail :
          PaperLib.NumericalAnalysis.hankelMatrix (D + 1) (pairOrbit P q x₀) r.castSucc
              (Fin.last D) * β (Fin.last D) =
            PaperLib.NumericalAnalysis.hankelTailVec D (pairOrbit P q x₀) r := by
        have heq_last : (Fin.last D : Fin (D + 1)) = ⟨D, Nat.lt_succ_self D⟩ := rfl
        rw [heq_last, hmonic, mul_one, PaperLib.NumericalAnalysis.hankelMatrix_apply,
          PaperLib.NumericalAnalysis.hankelTailVec_apply, pairOrbit_apply, pairOrbit_apply]
        simp only [Fin.val_castSucc, add_comm]
      rw [hsum, htail] at hrow
      exact eq_neg_iff_add_eq_zero.mpr hrow
    have hsys2 := hankelMatrix_pairOrbit_mulVec_coeff P q x₀
    have heq_head := Matrix.mulVec_injective_iff_isUnit.mpr hunit (hsys.trans hsys2.symm)
    have hval := congrFun heq_head ⟨k.val, hklt⟩
    simpa [β_head] using hval

/-- The determinant of the `m × m` Hankel matrix of `pairOrbit P q x₀`, viewed as a multivariate
polynomial in the initial state `x₀ : V → K`. -/
noncomputable def hankelDetPoly (P : Matrix V V K) (q : V → K) (m : ℕ) : MvPolynomial V K :=
  (Matrix.of fun r s : Fin m ↦
    ∑ v : V, MvPolynomial.C ((q ᵥ* P ^ (r.val + s.val)) v) * MvPolynomial.X v).det

theorem hankelDetPoly_def (P : Matrix V V K) (q : V → K) (m : ℕ) :
    hankelDetPoly P q m =
      (Matrix.of fun r s : Fin m ↦
        ∑ v : V, MvPolynomial.C ((q ᵥ* P ^ (r.val + s.val)) v) * MvPolynomial.X v).det := by rfl

@[simp]
theorem eval_hankelDetPoly (P : Matrix V V K) (q x₀ : V → K) (m : ℕ) :
    MvPolynomial.eval x₀ (hankelDetPoly P q m) =
      (PaperLib.NumericalAnalysis.hankelMatrix m (pairOrbit P q x₀)).det := by
  rw [hankelDetPoly_def, RingHom.map_det]
  congr 1
  ext r s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, PaperLib.NumericalAnalysis.hankelMatrix_apply,
    pairOrbit_apply, dotProduct_mulVec]
  rfl

theorem hankelDetPoly_ne_zero (P : Matrix V V K) (q : V → K) {m : ℕ}
    (hm : m ≤ (pairMinpoly P q).natDegree) :
    hankelDetPoly P q m ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_isUnit_hankelMatrix_pairOrbit P q hm
  intro hzero
  have hev := congrArg (MvPolynomial.eval x₀) hzero
  rw [eval_hankelDetPoly, map_zero] at hev
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hx₀).ne_zero hev

end HankelRecovery

/-- Over `ℝ`, the set of initial states `x₀ : V → ℝ` where any `m × m` Hankel matrix
(`1 ≤ m ≤ (pairMinpoly P q).natDegree`) of `pairOrbit P q x₀` is singular has measure zero. -/
theorem volume_setOf_not_isUnit_hankelMatrix_pairOrbit_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (P : Matrix V V ℝ) (q : V → ℝ) :
    volume {x₀ : V → ℝ | ∃ m : ℕ, 1 ≤ m ∧ m ≤ (pairMinpoly P q).natDegree ∧
      ¬ IsUnit (PaperLib.NumericalAnalysis.hankelMatrix m (pairOrbit P q x₀))} = 0 := by
  let D := (pairMinpoly P q).natDegree
  have hsub :
      {x₀ : V → ℝ | ∃ m : ℕ, 1 ≤ m ∧ m ≤ D ∧
        ¬ IsUnit (PaperLib.NumericalAnalysis.hankelMatrix m (pairOrbit P q x₀))} =
      ⋃ m ∈ (Finset.Icc 1 D : Set ℕ),
        {x₀ : V → ℝ | MvPolynomial.eval x₀ (hankelDetPoly P q m) = 0} := by
    ext x₀
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, exists_prop,
      eval_hankelDetPoly, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    tauto
  rw [hsub]
  refine (MeasureTheory.measure_biUnion_null_iff
    (Finset.finite_toSet (Finset.Icc 1 D)).countable).mpr fun m hm ↦ ?_
  have hm_le : m ≤ D := (Finset.mem_Icc.mp (Finset.mem_coe.mp hm)).2
  exact MvPolynomial.volume_setOfPred_eval_eq_zero (hankelDetPoly P q m)
    (hankelDetPoly_ne_zero P q hm_le)

/-! ### 5. Explicit low-dimensional non-vacuity and rank-loss benchmarks -/

section Benchmarks

private noncomputable def finTwoDiagP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)]

private def finTwoOnesVec : Fin 2 → ℝ := fun _ ↦ 1

private lemma finTwoDiagP_pow (k : ℕ) :
    finTwoDiagP ^ k = Matrix.diagonal ![((1 : ℝ) ^ k), ((1 / 2 : ℝ) ^ k)] := by
  rw [finTwoDiagP, Matrix.diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma aeval_finTwoDiagP (q : ℝ[X]) :
    aeval finTwoDiagP q = Matrix.diagonal ![q.eval 1, q.eval (1 / 2)] := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr =>
    simp only [map_add, ihp, ihr, eval_add]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  | monomial n a =>
    simp only [aeval_monomial, eval_monomial, finTwoDiagP_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]

private lemma vecMul_finTwoOnes_aeval (q : ℝ[X]) :
    finTwoOnesVec ᵥ* aeval finTwoDiagP q =
      fun i : Fin 2 ↦ if i = 0 then q.eval 1 else q.eval (1 / 2) := by
  rw [aeval_finTwoDiagP]
  ext i
  fin_cases i <;> simp [finTwoOnesVec, vecMul, dotProduct, Fin.sum_univ_two]

/-- On `P = diag(1, 1/2)` and `c = (1, 1)`, `pairMinpoly P c = (X - 1) * (X - 1/2)` and
`pairReducedPoly P c = X - 1/2`. -/
theorem pairMinpoly_finTwoDiag_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)]
    let c : Fin 2 → ℝ := fun _ ↦ 1
    pairMinpoly P c = (X - 1) * (X - C (1 / 2 : ℝ)) ∧
      pairReducedPoly P c = X - C (1 / 2 : ℝ) := by
  intro P c
  change pairMinpoly finTwoDiagP finTwoOnesVec = (X - 1) * (X - C (1 / 2 : ℝ)) ∧
      pairReducedPoly finTwoDiagP finTwoOnesVec = X - C (1 / 2 : ℝ)
  let q₀ : ℝ[X] := (X - 1) * (X - C (1 / 2 : ℝ))
  have hmon : q₀.Monic := (monic_X_sub_C (1 : ℝ)).mul (monic_X_sub_C (1 / 2 : ℝ))
  have hq0 : finTwoOnesVec ᵥ* aeval finTwoDiagP q₀ = 0 := by
    rw [vecMul_finTwoOnes_aeval]
    ext i
    fin_cases i <;> simp [q₀]
  have hmin : ∀ r : ℝ[X], r ≠ 0 → finTwoOnesVec ᵥ* aeval finTwoDiagP r = 0 →
      q₀.natDegree ≤ r.natDegree := by
    intro r hr0 hr
    rw [vecMul_finTwoOnes_aeval] at hr
    have hr1 : r.IsRoot 1 := by simpa using congrFun hr 0
    have hr2 : r.IsRoot (1 / 2) := by simpa using congrFun hr 1
    have hd1 : (X - 1) ∣ r := by simpa [C_1] using dvd_iff_isRoot.mpr hr1
    have hd2 : (X - C (1 / 2 : ℝ)) ∣ r := dvd_iff_isRoot.mpr hr2
    have hcop : IsCoprime (X - (1 : ℝ[X])) (X - C (1 / 2 : ℝ)) := by
      refine ⟨C (-2 : ℝ), C (2 : ℝ), ?_⟩
      calc
        C (-2 : ℝ) * (X - 1) + C (2 : ℝ) * (X - C (1 / 2 : ℝ)) =
            C (2 : ℝ) - C ((2 : ℝ) * (1 / 2 : ℝ)) := by
          rw [map_neg, C_mul]; ring
        _ = 1 := by
          rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, C_1, map_ofNat]
          ring
    have hdvd : q₀ ∣ r := hcop.mul_dvd hd1 hd2
    exact natDegree_le_of_dvd hdvd hr0
  have hpair : pairMinpoly finTwoDiagP finTwoOnesVec = q₀ :=
    (eq_pairMinpoly_of_monic hmon hq0 hmin).symm
  have hred : pairReducedPoly finTwoDiagP finTwoOnesVec = X - C (1 / 2 : ℝ) := by
    rw [pairReducedPoly_def, hpair]
    have hdiv := modByMonic_add_div q₀ (X - C (1 : ℝ))
    have hmod : q₀ %ₘ (X - C (1 : ℝ)) = 0 := by
      rw [modByMonic_X_sub_C_eq_C_eval, show q₀.eval 1 = 0 by simp [q₀], C_0]
    rw [hmod, zero_add, C_1] at hdiv
    have hcancel : (X - 1) * (q₀ /ₘ (X - 1)) = (X - 1) * (X - C (1 / 2 : ℝ)) := by
      simpa [q₀] using hdiv
    have hne1 : (X - (1 : ℝ[X])) ≠ 0 := by simpa [C_1] using (monic_X_sub_C (1 : ℝ)).ne_zero
    exact mul_left_cancel₀ hne1 hcancel
  exact ⟨hpair, hred⟩

/-- Invertibility benchmark for `pairOrbit`: on `P = diag(1, 1/2)`, `c = (1, 1)`, and `x₀ = (1, 1)`,
the `2 × 2` Hankel matrix is invertible (`det = 1 / 4 ≠ 0`). -/
theorem hankelMatrix_pairOrbit_finTwoDiag_isUnit_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)]
    let c : Fin 2 → ℝ := fun _ ↦ 1
    IsUnit (PaperLib.NumericalAnalysis.hankelMatrix 2 (pairOrbit P c ![1, 1])) := by
  intro P c
  change IsUnit (PaperLib.NumericalAnalysis.hankelMatrix 2
    (pairOrbit finTwoDiagP finTwoOnesVec ![1, 1]))
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet :
      (PaperLib.NumericalAnalysis.hankelMatrix 2
        (pairOrbit finTwoDiagP finTwoOnesVec ![1, 1])).det = (1 / 4 : ℝ) := by
    simp only [Matrix.det_fin_two, PaperLib.NumericalAnalysis.hankelMatrix_apply, pairOrbit_apply,
      finTwoDiagP_pow, finTwoOnesVec, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  rw [hdet]
  norm_num

/-- Null-vector rank-loss benchmark: on `P = diag(1, 1/2)` and `c = (1, 1)` at the nongeneric
initial vector `x₀ = (1, 0)`, the `1 × 1` Hankel matrix of the difference sequence vanishes
(`det = 0`), illustrating why generic initial conditions are needed for full-rank Hankel recovery
even when `D = (pairReducedPoly P c).natDegree = 1`. -/
theorem hankelMatrix_pairOrbit_finTwoDiag_rank_loss_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (1 / 2 : ℝ)]
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let d := c ᵥ* (P - 1)
    ¬ IsUnit (PaperLib.NumericalAnalysis.hankelMatrix 1 (pairOrbit P d ![1, 0])) := by
  intro P c d hu
  change IsUnit (PaperLib.NumericalAnalysis.hankelMatrix 1
      (pairOrbit finTwoDiagP (finTwoOnesVec ᵥ* (finTwoDiagP - 1)) ![1, 0])) at hu
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hzero :
      (PaperLib.NumericalAnalysis.hankelMatrix 1
        (pairOrbit finTwoDiagP (finTwoOnesVec ᵥ* (finTwoDiagP - 1)) ![1, 0])).det = 0 := by
    simp only [Matrix.det_fin_one, PaperLib.NumericalAnalysis.hankelMatrix_apply, pairOrbit_apply,
      finTwoDiagP, finTwoOnesVec, dotProduct, mulVec, vecMul_eq_sum, Fin.sum_univ_two]
    norm_num
  exact hdet hzero

end Benchmarks

end Matrix
