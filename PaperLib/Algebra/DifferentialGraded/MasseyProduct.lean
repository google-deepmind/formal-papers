module

public import PaperLib.Algebra.DifferentialGraded.BaseChange
public import TauCeti.RingTheory.Nullstellensatz

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Higher Kraines Massey Products on Differential Graded Algebras

This module develops $n$-fold Massey products (following Kraines' sign convention) on internally
$\mathbb{Z}$-graded differential graded $R$-algebras (`TauCeti.IsDGAlgebra`):

1. **Defining systems and $n$-fold Massey products**:
   For cohomology classes $z_0, \dots, z_{n-1} \in H^*(A)$ of degrees $d_0, \dots, d_{n-1} \in
   \mathbb{Z}$ ($n \ge 2$), a defining system assigns to every interval $[i, j] \subsetneq [0, n-1]$
   ($i \le j$) a homogeneous cochain $a_{i,j}$ of degree $\sum_{r=i}^j d_r - (j - i)$ such that
   $a_{i,i}$ is a cycle representing $z_i$ and
   $$d(a_{i,j}) = \sum_{k=i}^{j-1} (-1)^{|a_{i,k}|} a_{i,k} a_{k+1,j}$$
   for $i < j$ (`TauCeti.IsDGAlgebra.IsMasseyDefiningSystem`). The Massey cocycle
   $\sum_{k=0}^{n-2} (-1)^{|a_{0,k}|} a_{0,k} a_{k+1,n-1}$ (`TauCeti.IsDGAlgebra.masseyCocycle`) is
   a cycle whose cohomology class ranges over $\langle z_0, \dots, z_{n-1} \rangle$
   (`TauCeti.IsDGAlgebra.masseyProduct`).
2. **Functoriality, zero differentials, and vanishing entries**:
   DG algebra morphisms preserve defining systems and Massey products
   (`TauCeti.DGAlgHom.map_mem_masseyProduct`); on a zero-differential DG algebra, every well-defined
   Massey product is trivial (`TauCeti.IsDGAlgebra.isMasseyTrivial_of_zero`); and if any input
   class vanishes, every well-defined Massey product is trivial
   (`TauCeti.IsDGAlgebra.isMasseyTrivial_of_zero_entry`).
3. **Scalar base change and persistence over algebraically closed fields**:
   Scalar extension $S \otimes_R A$ preserves Massey triviality forward
   (`TauCeti.IsDGAlgebra.IsMasseyTrivial.baseChange`). When $K$ is an algebraically closed field
   and $A$ is degree-wise finite-dimensional over $K$, Hilbert's Nullstellensatz implies that an
   $n$-fold Massey product is trivial over an extension $F / K$ if and only if it is already
   trivial (and in particular well-defined) over $K$
   (`TauCeti.IsDGAlgebra.isMasseyTrivial_baseChange_iff_of_isAlgClosed`).

## Main declarations

* `TauCeti.IsDGAlgebra.masseyDegree`, `TauCeti.IsDGAlgebra.IsMasseyDefiningSystem`,
  `TauCeti.IsDGAlgebra.masseyCocycle`, `TauCeti.IsDGAlgebra.masseyProduct`,
  `TauCeti.IsDGAlgebra.IsMasseyDefined`, `TauCeti.IsDGAlgebra.IsMasseyTrivial`.
* `TauCeti.DGAlgHom.map_isMasseyDefiningSystem`, `TauCeti.DGAlgHom.map_mem_masseyProduct`,
  `TauCeti.IsDGAlgebra.IsMasseyTrivial.map`, `TauCeti.IsDGAlgebra.isMasseyTrivial_of_zero`,
  `TauCeti.IsDGAlgebra.isMasseyTrivial_of_zero_entry`.
* `TauCeti.IsDGAlgebra.baseChangeCohomologyMap`,
  `TauCeti.IsDGAlgebra.baseChangeCohomologyMap_mem_masseyProduct`,
  `TauCeti.IsDGAlgebra.IsMasseyTrivial.baseChange`,
  `TauCeti.IsDGAlgebra.isMasseyTrivial_baseChange_iff_of_isAlgClosed`.

## References

* Aleksandar Milivojevic, *On the behavior of Massey products under field extension*,
  arXiv:2304.10296 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum TensorProduct

universe uR uS uA uB uK uF

/-! ### Degree arithmetic and Kraines defining systems -/

namespace TauCeti.IsDGAlgebra

/-- The homogeneous degree assigned to the `(i, j)` entry of a Kraines defining system for an
`n`-tuple of cohomology classes of degrees `deg : Fin n → ℤ`:
`masseyDegree deg i j = (∑ r ∈ Finset.Icc i j, deg r) - (j - i)`. -/
def masseyDegree {n : ℕ} (deg : Fin n → ℤ) (i j : Fin n) : ℤ :=
  (∑ r ∈ Finset.Icc i j, deg r) - ((j : ℤ) - (i : ℤ))

/-- Unfolding lemma for `masseyDegree`. -/
theorem masseyDegree_def {n : ℕ} (deg : Fin n → ℤ) (i j : Fin n) :
    masseyDegree deg i j = (∑ r ∈ Finset.Icc i j, deg r) - ((j : ℤ) - (i : ℤ)) :=
  rfl

/-- On the diagonal `(i, i)`, `masseyDegree deg i i` equals `deg i`. -/
@[simp, grind =]
theorem masseyDegree_self {n : ℕ} (deg : Fin n → ℤ) (i : Fin n) :
    masseyDegree deg i i = deg i := by
  simp [masseyDegree]

/-- Degree additivity across a split `i ≤ k < j`: the sum of the degrees of the `(i, k)` and
`(k + 1, j)` entries exceeds `masseyDegree deg i j` by `1`. -/
theorem masseyDegree_add_step {n : ℕ} (deg : Fin n → ℤ) {i k j : Fin n}
    (hik : i ≤ k) (hkj : k < j) :
    masseyDegree deg i k + masseyDegree deg ⟨k.val + 1, by omega⟩ j =
      masseyDegree deg i j + 1 := by
  have hunion :
      Finset.Icc i k ∪ Finset.Icc ⟨k.val + 1, by omega⟩ j = Finset.Icc i j := by
    ext r
    simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def]
    omega
  have hdisj : Disjoint (Finset.Icc i k) (Finset.Icc ⟨k.val + 1, by omega⟩ j) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_Icc, Fin.le_def] at hr1 hr2
    omega
  have hsum :
      (∑ r ∈ Finset.Icc i k, deg r) + (∑ r ∈ Finset.Icc ⟨k.val + 1, by omega⟩ j, deg r) =
        ∑ r ∈ Finset.Icc i j, deg r := by
    rw [← Finset.sum_union hdisj, hunion]
  simp only [masseyDegree]
  omega

/-- Specialization of `masseyDegree` to `(0, 1)` for `n = 3`. -/
@[simp]
theorem masseyDegree_three_zero_one (deg : Fin 3 → ℤ) :
    masseyDegree deg 0 1 = deg 0 + deg 1 - 1 := by
  have hIcc : Finset.Icc (0 : Fin 3) 1 = {0, 1} := by decide
  simp only [masseyDegree, hIcc, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  norm_num

/-- Specialization of `masseyDegree` to `(1, 2)` for `n = 3`. -/
@[simp]
theorem masseyDegree_three_one_two (deg : Fin 3 → ℤ) :
    masseyDegree deg 1 2 = deg 1 + deg 2 - 1 := by
  have hIcc : Finset.Icc (1 : Fin 3) 2 = {1, 2} := by decide
  simp only [masseyDegree, hIcc, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  norm_num

/-- Specialization of `masseyDegree` to `(0, 2)` for `n = 3`. -/
@[simp]
theorem masseyDegree_three_zero_two (deg : Fin 3 → ℤ) :
    masseyDegree deg 0 2 = deg 0 + deg 1 + deg 2 - 2 := by
  have hIcc : Finset.Icc (0 : Fin 3) 2 = {0, 1, 2} := by decide
  simp only [masseyDegree, hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num
  ring

private def signR (R : Type*) [Ring R] (k : ℤ) : R :=
  ((k.negOnePow : ℤ) : R)

private lemma signR_sq (R : Type*) [Ring R] (k : ℤ) :
    signR R k * signR R k = 1 := by
  dsimp [signR]
  have h : k.negOnePow * k.negOnePow = 1 := by simp
  have hc := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h
  rw [Units.val_mul, Units.val_one] at hc
  exact_mod_cast hc

private lemma signR_step (R : Type*) [Ring R] {m : ℕ} (deg : Fin m → ℤ) {i k l : Fin m}
    (hik : i ≤ k) (hkl : k < l) :
    signR R (masseyDegree deg i l) * signR R (masseyDegree deg i k) =
      -signR R (masseyDegree deg ⟨k.val + 1, by omega⟩ l) := by
  have hstep := masseyDegree_add_step deg hik hkl
  have h1 : (masseyDegree deg i l).negOnePow =
      (masseyDegree deg i k).negOnePow *
        (masseyDegree deg ⟨k.val + 1, by omega⟩ l).negOnePow * (-1) := by
    have hpow : (masseyDegree deg i l + 1).negOnePow =
        (masseyDegree deg i l).negOnePow * (-1) := by
      rw [Int.negOnePow_add, Int.negOnePow_one]
    have hmul :
        (masseyDegree deg i l).negOnePow * (-1) * (-1) =
          (masseyDegree deg i l).negOnePow := by
      rw [mul_assoc]
      simp
    rw [← hmul, ← hpow, ← hstep, Int.negOnePow_add]
  have h2 : ((masseyDegree deg i l).negOnePow : R) * ((masseyDegree deg i k).negOnePow : R) =
      -((masseyDegree deg ⟨k.val + 1, by omega⟩ l).negOnePow : R) := by
    have h1z := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h1
    rw [Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one] at h1z
    have hsqz :
        ((masseyDegree deg i k).negOnePow : ℤ) * ((masseyDegree deg i k).negOnePow : ℤ) = 1 := by
      have h : (masseyDegree deg i k).negOnePow * (masseyDegree deg i k).negOnePow = 1 := by simp
      have hc := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h
      simp
    have h2z : ((masseyDegree deg i l).negOnePow : ℤ) * ((masseyDegree deg i k).negOnePow : ℤ) =
        -((masseyDegree deg ⟨k.val + 1, by omega⟩ l).negOnePow : ℤ) := by
      calc
        ((masseyDegree deg i l).negOnePow : ℤ) * ((masseyDegree deg i k).negOnePow : ℤ)
          = (((masseyDegree deg i k).negOnePow : ℤ) *
              ((masseyDegree deg ⟨k.val + 1, by omega⟩ l).negOnePow : ℤ) * (-1)) *
              ((masseyDegree deg i k).negOnePow : ℤ) := by rw [h1z]
        _ = (((masseyDegree deg i k).negOnePow : ℤ) * ((masseyDegree deg i k).negOnePow : ℤ)) *
              (-((masseyDegree deg ⟨k.val + 1, by omega⟩ l).negOnePow : ℤ)) := by ring
        _ = -((masseyDegree deg ⟨k.val + 1, by omega⟩ l).negOnePow : ℤ) := by rw [hsqz, one_mul]
    have hc := congrArg (fun z : ℤ ↦ (z : R)) h2z
    push_cast at hc
    exact hc
  exact h2

section GeneralMassey

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- Predicate asserting that a matrix `a : Fin n → Fin n → A` is a **Kraines defining system** for
the `n`-fold Massey product `⟨z_0, ..., z_{n-1}⟩` (`n ≥ 2`) of cohomology classes
`z : Fin n → h.Cohomology` of degrees `deg : Fin n → ℤ`. -/
def IsMasseyDefiningSystem (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (z : Fin n → h.Cohomology) (a : Fin n → Fin n → A) : Prop :=
  (∀ ⦃i j : Fin n⦄, i ≤ j → ¬(i.val = 0 ∧ j.val + 1 = n) →
    a i j ∈ 𝒜 (masseyDegree deg i j)) ∧
  (∀ i : Fin n, ∃ hi : a i i ∈ h.cycles,
    Ideal.Quotient.mk h.boundaries.asIdeal ⟨a i i, hi⟩ = z i) ∧
  (∀ ⦃i j : Fin n⦄, i < j → ¬(i.val = 0 ∧ j.val + 1 = n) →
    d (a i j) = ∑ k ∈ Finset.Ico i j,
      ((masseyDegree deg i k).negOnePow : R) •
        (a i k * a ⟨min (k.val + 1) (n - 1), by have := hn; omega⟩ j))

/-- Unfolding equivalence for `IsMasseyDefiningSystem`. -/
@[simp, grind =]
theorem isMasseyDefiningSystem_iff (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (z : Fin n → h.Cohomology) (a : Fin n → Fin n → A) :
    h.IsMasseyDefiningSystem hn deg z a ↔
      (∀ ⦃i j : Fin n⦄, i ≤ j → ¬(i.val = 0 ∧ j.val + 1 = n) →
        a i j ∈ 𝒜 (masseyDegree deg i j)) ∧
      (∀ i : Fin n, ∃ hi : a i i ∈ h.cycles,
        Ideal.Quotient.mk h.boundaries.asIdeal ⟨a i i, hi⟩ = z i) ∧
      (∀ ⦃i j : Fin n⦄, i < j → ¬(i.val = 0 ∧ j.val + 1 = n) →
        d (a i j) = ∑ k ∈ Finset.Ico i j,
          ((masseyDegree deg i k).negOnePow : R) •
            (a i k * a ⟨min (k.val + 1) (n - 1), by have := hn; omega⟩ j)) :=
  Iff.rfl

/-- Each proper interval entry `a i j` of a defining system has degree `masseyDegree deg i j`. -/
theorem IsMasseyDefiningSystem.mem_grading {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} {a : Fin n → Fin n → A}
    (hS : h.IsMasseyDefiningSystem hn deg z a) {i j : Fin n} (hij : i ≤ j)
    (hnot : ¬(i.val = 0 ∧ j.val + 1 = n)) :
    a i j ∈ 𝒜 (masseyDegree deg i j) :=
  hS.1 hij hnot

/-- Each diagonal entry `a i i` of a defining system is a cycle. -/
theorem IsMasseyDefiningSystem.diag_mem_cycles {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} {a : Fin n → Fin n → A}
    (hS : h.IsMasseyDefiningSystem hn deg z a) (i : Fin n) :
    a i i ∈ h.cycles :=
  (hS.2.1 i).1

/-- Each diagonal entry `a i i` of a defining system represents `z i` in cohomology. -/
theorem IsMasseyDefiningSystem.diag_class {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} {a : Fin n → Fin n → A}
    (hS : h.IsMasseyDefiningSystem hn deg z a) (i : Fin n) :
    Ideal.Quotient.mk h.boundaries.asIdeal ⟨a i i, hS.diag_mem_cycles i⟩ = z i :=
  (hS.2.1 i).2

/-- The defining differential identity on proper intervals `i < j`. -/
theorem IsMasseyDefiningSystem.d_val {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} {a : Fin n → Fin n → A}
    (hS : h.IsMasseyDefiningSystem hn deg z a) {i j : Fin n} (hij : i < j)
    (hnot : ¬(i.val = 0 ∧ j.val + 1 = n)) :
    d (a i j) = ∑ k ∈ Finset.Ico i j,
      ((masseyDegree deg i k).negOnePow : R) •
        (a i k * a ⟨min (k.val + 1) (n - 1), by have := hn; omega⟩ j) :=
  hS.2.2 hij hnot

/-- The **Massey cocycle** `∑_{k=0}^{n-2} (-1)^{|a_{0,k}|} a_{0,k} a_{k+1,n-1}` associated to a
matrix `a : Fin n → Fin n → A`. -/
def masseyCocycle (_h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (a : Fin n → Fin n → A) : A :=
  ∑ k ∈ Finset.Ico (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩,
    ((masseyDegree deg ⟨0, by omega⟩ k).negOnePow : R) •
      (a ⟨0, by omega⟩ k * a ⟨min (k.val + 1) (n - 1), by omega⟩ ⟨n - 1, by omega⟩)

/-- Unfolding lemma for `masseyCocycle`. -/
theorem masseyCocycle_def (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (a : Fin n → Fin n → A) :
    h.masseyCocycle hn deg a =
      ∑ k ∈ Finset.Ico (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩,
        ((masseyDegree deg ⟨0, by omega⟩ k).negOnePow : R) •
          (a ⟨0, by omega⟩ k * a ⟨min (k.val + 1) (n - 1), by omega⟩ ⟨n - 1, by omega⟩) :=
  rfl

/-- The Massey cocycle of a defining system is homogeneous of degree
`masseyDegree deg 0 (n - 1) + 1`. -/
theorem IsMasseyDefiningSystem.cocycle_mem_grading {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} {a : Fin n → Fin n → A}
    (hS : h.IsMasseyDefiningSystem hn deg z a) :
    h.masseyCocycle hn deg a ∈ 𝒜 (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩ + 1) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let jN : Fin n := ⟨n - 1, by omega⟩
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hk
  dsimp [i0, jN] at hk
  have hmin : (⟨min (k.val + 1) (n - 1), by omega⟩ : Fin n) = ⟨k.val + 1, by omega⟩ := by
    apply Fin.ext; simp; omega
  rw [hmin]
  refine Submodule.smul_mem _ _ ?_
  have h1 : a i0 k ∈ 𝒜 (masseyDegree deg i0 k) :=
    hS.mem_grading (Fin.mk_le_mk.mpr hk.1) (by intro h0; dsimp [i0] at h0; omega)
  have h2 : a ⟨k.val + 1, by omega⟩ jN ∈
      𝒜 (masseyDegree deg ⟨k.val + 1, by omega⟩ jN) :=
    hS.mem_grading (Fin.mk_le_mk.mpr (by omega)) (by intro h0; dsimp [jN] at h0; omega)
  have hdeg :
      masseyDegree deg i0 k + masseyDegree deg ⟨k.val + 1, by omega⟩ jN =
        masseyDegree deg i0 jN + 1 :=
    masseyDegree_add_step deg (Fin.mk_le_mk.mpr hk.1) (Fin.mk_lt_mk.mpr hk.2)
  rw [← hdeg]
  exact SetLike.mul_mem_graded h1 h2

/-- The Massey cocycle of any defining system is a cycle (`d (h.masseyCocycle hn deg a) = 0`). -/
theorem IsMasseyDefiningSystem.cocycle_mem_cycles {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} {a : Fin n → Fin n → A}
    (hS : h.IsMasseyDefiningSystem hn deg z a) :
    h.masseyCocycle hn deg a ∈ h.cycles := by
  have hn' : 2 ≤ n := hn
  rw [h.mem_cycles]
  let i0 : Fin n := ⟨0, by omega⟩
  let jN : Fin n := ⟨n - 1, by omega⟩
  have hsum :
      d (h.masseyCocycle hn deg a) =
        (∑ k ∈ Finset.Ico i0 jN,
          signR R (masseyDegree deg i0 k) •
            (d (a i0 k) * a ⟨min (k.val + 1) (n - 1), by omega⟩ jN)) +
        (∑ k ∈ Finset.Ico i0 jN,
          a i0 k * d (a ⟨min (k.val + 1) (n - 1), by omega⟩ jN)) := by
    rw [masseyCocycle_def, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hk
    have hmem : a i0 k ∈ 𝒜 (masseyDegree deg i0 k) :=
      hS.mem_grading (Fin.mk_le_mk.mpr hk.1) (by intro h0; dsimp [i0] at h0; omega)
    rw [map_smul, h.leibniz hmem]
    dsimp only [signR, i0, jN]
    rw [smul_add, Units.smul_def, ← Int.cast_smul_eq_zsmul R, ← mul_smul]
    have h1 :
        ((masseyDegree deg ⟨0, by omega⟩ k).negOnePow : R) *
          ((masseyDegree deg ⟨0, by omega⟩ k).negOnePow : R) = 1 :=
      signR_sq R _
    rw [h1, one_smul]
  rw [hsum]
  have hleft :
      (∑ l ∈ Finset.Ico i0 jN,
        signR R (masseyDegree deg i0 l) •
          (d (a i0 l) * a ⟨min (l.val + 1) (n - 1), by omega⟩ jN)) =
      ∑ p ∈ (Finset.Ico i0 jN).sigma (fun l ↦ Finset.Ico i0 l),
        (signR R (masseyDegree deg i0 p.1) * signR R (masseyDegree deg i0 p.2)) •
          (a i0 p.2 * a ⟨min (p.2.val + 1) (n - 1), by omega⟩ p.1 *
            a ⟨min (p.1.val + 1) (n - 1), by omega⟩ jN) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hl
    by_cases hil : i0 = l
    · subst hil
      have hd0 : d (a i0 i0) = 0 := h.mem_cycles.mp (hS.diag_mem_cycles i0)
      simp [hd0]
    · have hlt : i0 < l := lt_of_le_of_ne (Fin.mk_le_mk.mpr hl.1) hil
      rw [hS.d_val hlt (by intro h0; dsimp [i0] at h0; omega), Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [signR]
      simp only [smul_mul_assoc, smul_smul]
  have hright :
      (∑ k ∈ Finset.Ico i0 jN,
        a i0 k * d (a ⟨min (k.val + 1) (n - 1), by omega⟩ jN)) =
      ∑ p ∈ (Finset.Ico i0 jN).sigma
          (fun k ↦ Finset.Ico ⟨min (k.val + 1) (n - 1), by omega⟩ jN),
        signR R (masseyDegree deg ⟨min (p.1.val + 1) (n - 1), by omega⟩ p.2) •
          (a i0 p.1 * a ⟨min (p.1.val + 1) (n - 1), by omega⟩ p.2 *
            a ⟨min (p.2.val + 1) (n - 1), by omega⟩ jN) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico, Fin.lt_def] at hk
    let k1 : Fin n := ⟨min (k.val + 1) (n - 1), by omega⟩
    by_cases hk1 : k1 = jN
    · have hd0 : d (a k1 jN) = 0 := by
        rw [hk1]
        exact h.mem_cycles.mp (hS.diag_mem_cycles jN)
      have hemp : Finset.Ico k1 jN = ∅ := by rw [hk1, Finset.Ico_self]
      simp [k1, hd0, hemp]
    · have hlt : k1 < jN := lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [k1]; omega)) hk1
      rw [hS.d_val hlt (by
          intro h0
          change min (k.val + 1) (n - 1) = 0 ∧ jN.val + 1 = n at h0
          omega),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [signR]
      rw [mul_smul_comm, mul_assoc]
  rw [hleft, hright]
  have hbij :
      (∑ p ∈ (Finset.Ico i0 jN).sigma (fun l ↦ Finset.Ico i0 l),
        (signR R (masseyDegree deg i0 p.1) * signR R (masseyDegree deg i0 p.2)) •
          (a i0 p.2 * a ⟨min (p.2.val + 1) (n - 1), by omega⟩ p.1 *
            a ⟨min (p.1.val + 1) (n - 1), by omega⟩ jN)) =
      - ∑ p ∈ (Finset.Ico i0 jN).sigma
            (fun k ↦ Finset.Ico ⟨min (k.val + 1) (n - 1), by omega⟩ jN),
          signR R (masseyDegree deg ⟨min (p.1.val + 1) (n - 1), by omega⟩ p.2) •
            (a i0 p.1 * a ⟨min (p.1.val + 1) (n - 1), by omega⟩ p.2 *
              a ⟨min (p.2.val + 1) (n - 1), by omega⟩ jN) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hp ⊢
      dsimp [i0, jN] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h_eq
      cases p₁; cases p₂
      cases h_eq
      rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hq
      dsimp [i0, jN] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Ico, Fin.le_def, Fin.lt_def]
      dsimp [i0, jN]
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hp
      dsimp [i0, jN] at hp
      have hmin2 : (⟨min (p.2.val + 1) (n - 1), by omega⟩ : Fin n) =
          ⟨p.2.val + 1, by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hmin2, signR_step R deg (Fin.mk_le_mk.mpr hp.2.1) (Fin.mk_lt_mk.mpr hp.2.2), neg_smul]
  rw [hbij, neg_add_cancel]

/-- The **`n`-fold Massey product** `⟨z_0, ..., z_{n-1}⟩ ⊆ H^*(A)`: the set of cohomology classes
of Massey cocycles over all Kraines defining systems. -/
def masseyProduct (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (z : Fin n → h.Cohomology) : Set h.Cohomology :=
  { c | ∃ (a : Fin n → Fin n → A) (hS : h.IsMasseyDefiningSystem hn deg z a),
    Ideal.Quotient.mk h.boundaries.asIdeal ⟨h.masseyCocycle hn deg a, hS.cocycle_mem_cycles⟩ = c }

/-- A Massey product is **well-defined** if it admits at least one defining system. -/
def IsMasseyDefined (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (z : Fin n → h.Cohomology) : Prop :=
  (h.masseyProduct hn deg z).Nonempty

/-- A Massey product is **trivial** (or **vanishes**) if `0 ∈ ⟨z_0, ..., z_{n-1}⟩`. -/
def IsMasseyTrivial (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (z : Fin n → h.Cohomology) : Prop :=
  (0 : h.Cohomology) ∈ h.masseyProduct hn deg z

/-- Characterization of `IsMasseyDefined` as existence of a defining system. -/
@[simp, grind =]
theorem isMasseyDefined_iff (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (z : Fin n → h.Cohomology) :
    h.IsMasseyDefined hn deg z ↔ ∃ a, h.IsMasseyDefiningSystem hn deg z a := by
  simp only [IsMasseyDefined, masseyProduct, Set.Nonempty, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, a, hS, _⟩ ↦ ⟨a, hS⟩, fun ⟨a, hS⟩ ↦ ⟨_, a, hS, rfl⟩⟩

/-- Characterization of `IsMasseyTrivial` as existence of a defining system with exact cocycle. -/
theorem isMasseyTrivial_iff (h : IsDGAlgebra 𝒜 d) {n : ℕ} (hn : 2 ≤ n)
    (deg : Fin n → ℤ) (z : Fin n → h.Cohomology) :
    h.IsMasseyTrivial hn deg z ↔
      ∃ a, h.IsMasseyDefiningSystem hn deg z a ∧ h.masseyCocycle hn deg a ∈ LinearMap.range d := by
  simp only [IsMasseyTrivial, masseyProduct, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, hS, hc⟩
    rw [h.quotientMk_eq_zero_iff, h.mem_boundaries] at hc
    exact ⟨a, hS, hc⟩
  · rintro ⟨a, hS, hc⟩
    refine ⟨a, hS, ?_⟩
    rw [h.quotientMk_eq_zero_iff, h.mem_boundaries]
    exact hc

/-- Any trivial Massey product is automatically well-defined. -/
theorem IsMasseyTrivial.isMasseyDefined {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} (htriv : h.IsMasseyTrivial hn deg z) :
    h.IsMasseyDefined hn deg z :=
  ⟨0, htriv⟩

/-- On a DG algebra with zero differential, every well-defined higher Massey product (`n ≥ 3`) is
trivial. -/
theorem isMasseyTrivial_of_zero {n : ℕ} {hn : 3 ≤ n} {deg : Fin n → ℤ}
    {z : Fin n → (isDGAlgebra_zero 𝒜).Cohomology}
    (hdef : (isDGAlgebra_zero 𝒜).IsMasseyDefined (by omega : 2 ≤ n) deg z) :
    (isDGAlgebra_zero 𝒜).IsMasseyTrivial (by omega : 2 ≤ n) deg z := by
  obtain ⟨a, hS⟩ := (isMasseyDefined_iff _ (by omega : 2 ≤ n) deg z).mp hdef
  let a0 : Fin n → Fin n → A := fun i j ↦ if i = j then a i i else 0
  have hS0 : (isDGAlgebra_zero 𝒜).IsMasseyDefiningSystem (by omega : 2 ≤ n) deg z a0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j _ _
      by_cases hij : i = j
      · subst hij
        have hm := hS.mem_grading (i := i) (j := i) le_rfl (by omega)
        simpa [a0] using hm
      · simp [a0, hij]
    · intro i
      exact ⟨by simp [a0], by simpa [a0] using hS.diag_class i⟩
    · intro i j hij hnot
      have hne : i ≠ j := ne_of_lt hij
      simp only [LinearMap.zero_apply, a0, hne, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico, Fin.lt_def] at hk
      by_cases hik : i = k
      · subst hik
        have hjlt : j.val < n := j.isLt
        by_cases hstep : i.val + 1 = j.val
        · have hmin : (⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩ : Fin n) = j := by
            apply Fin.ext; dsimp; omega
          rw [hmin]
          simp only [↓reduceIte]
          have hd := hS.d_val hij hnot
          have hico : Finset.Ico i j = {i} := by
            ext m
            simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.le_def, Fin.lt_def, Fin.ext_iff]
            omega
          rw [LinearMap.zero_apply, hico, Finset.sum_singleton, hmin] at hd
          have h :
              (masseyDegree deg i i).negOnePow * (masseyDegree deg i i).negOnePow = 1 := by simp
          have hc := congrArg (fun u : ℤˣ ↦ (u : R)) h
          rw [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] at hc
          have h2 := congrArg (((masseyDegree deg i i).negOnePow : R) • ·) hd.symm
          rw [← mul_smul, hc, one_smul, smul_zero] at h2
          rw [h2, smul_zero]
        · have hne2 : (⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩ : Fin n) ≠ j := by
            intro heq; have h1 := congrArg Fin.val heq; dsimp at h1; omega
          simp [hne2]
      · simp [hik]
  rw [isMasseyTrivial_iff]
  refine ⟨a0, hS0, ⟨0, ?_⟩⟩
  rw [LinearMap.zero_apply, masseyCocycle_def]
  symm
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Ico, Fin.lt_def] at hk
  dsimp at hk
  by_cases hk0 : (⟨0, by omega⟩ : Fin n) = k
  · have hne : (⟨min (k.val + 1) (n - 1), by have := k.isLt; omega⟩ : Fin n) ≠
        ⟨n - 1, by omega⟩ := by
      intro heq
      have h1 := congrArg Fin.val heq
      have h2 := congrArg Fin.val hk0
      dsimp at h1 h2
      omega
    simp [a0, hk0, hne]
  · simp [a0, hk0]

/-- If any input cohomology class `z k₀` vanishes, then any well-defined Massey product is trivial.
-/
theorem isMasseyTrivial_of_zero_entry {h : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n}
    {deg : Fin n → ℤ} {z : Fin n → h.Cohomology} (k₀ : Fin n) (hzk : z k₀ = 0)
    (hdef : h.IsMasseyDefined hn deg z) :
    h.IsMasseyTrivial hn deg z := by
  obtain ⟨a, hS⟩ := (isMasseyDefined_iff h hn deg z).mp hdef
  let a0 : Fin n → Fin n → A := fun i j ↦ if i ≤ k₀ ∧ k₀ ≤ j then 0 else a i j
  have hS0 : h.IsMasseyDefiningSystem hn deg z a0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hnot
      dsimp [a0]
      split_ifs with hcond
      · exact zero_mem _
      · exact hS.mem_grading hij hnot
    · intro i
      by_cases hi : i ≤ k₀ ∧ k₀ ≤ i
      · have hik : i = k₀ := le_antisymm hi.1 hi.2
        subst hik
        refine ⟨by simp [a0], ?_⟩
        simp only [a0, le_refl, and_self, ↓reduceIte, hzk]
        rfl
      · exact ⟨by simpa [a0, hi] using hS.diag_mem_cycles i,
          by simpa [a0, hi] using hS.diag_class i⟩
    · intro i j hij hnot
      by_cases hcond : i ≤ k₀ ∧ k₀ ≤ j
      · simp only [a0, hcond, and_self, ↓reduceIte, map_zero]
        symm
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        by_cases hmk : m ≤ k₀ ∧ k₀ ≤ m
        · have : m = k₀ := le_antisymm hmk.1 hmk.2
          subst this
          simp
        · by_cases hk1 :
              (⟨min (m.val + 1) (n - 1), by have := m.isLt; omega⟩ : Fin n) ≤ k₀ ∧ k₀ ≤ j
          · simp [hk1]
          · have hleft : i ≤ k₀ ∧ k₀ ≤ m := by
              refine ⟨hcond.1, ?_⟩
              simp only [Fin.le_def, not_and_or, not_le] at hk1 hcond ⊢
              omega
            simp [hleft]
      · simp only [a0, hcond, ↓reduceIte]
        rw [hS.d_val hij hnot]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        have h1 : ¬(i ≤ k₀ ∧ k₀ ≤ m) := fun h' ↦
          hcond ⟨h'.1, le_trans h'.2 (le_of_lt hm.2)⟩
        have h2 :
            ¬((⟨min (m.val + 1) (n - 1), by have := m.isLt; omega⟩ : Fin n) ≤ k₀ ∧
              k₀ ≤ j) := by
          rintro ⟨hmk1, hkj⟩
          have h1le : (⟨min (m.val + 1) (n - 1), by have := m.isLt; omega⟩ : Fin n).val ≤ k₀.val :=
            hmk1
          have him : i.val ≤ m.val := hm.1
          have hmj : m.val < j.val := hm.2
          have hjlt : j.val < n := j.isLt
          exact hcond ⟨Fin.mk_le_mk.mpr (by dsimp at h1le; omega), hkj⟩
        simp [h1, h2]
  rw [isMasseyTrivial_iff]
  refine ⟨a0, hS0, ⟨0, ?_⟩⟩
  rw [map_zero, masseyCocycle_def]
  symm
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  have h0k : (⟨0, by omega⟩ : Fin n) ≤ k₀ := Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hkj : k₀ ≤ ⟨n - 1, by omega⟩ := Fin.mk_le_mk.mpr (by have := k₀.isLt; omega)
  by_cases hmk : k₀ ≤ m
  · simp [a0, h0k, hmk]
  · have hk1 : (⟨min (m.val + 1) (n - 1), by have := m.isLt; omega⟩ : Fin n) ≤ k₀ := by
      simp only [Fin.le_def, not_le] at hmk ⊢
      omega
    simp [a0, hk1, hkj]

end GeneralMassey

end TauCeti.IsDGAlgebra

/-! ### Functoriality for Massey products -/

namespace TauCeti.DGAlgHom

section Functoriality

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- Pushing a defining system forward along a DG algebra morphism `f : DGAlgHom hA hB`. -/
theorem map_isMasseyDefiningSystem {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) {n : ℕ} {hn : 2 ≤ n} {deg : Fin n → ℤ} {z : Fin n → hA.Cohomology}
    {a : Fin n → Fin n → A} (hS : hA.IsMasseyDefiningSystem hn deg z a) :
    hB.IsMasseyDefiningSystem hn deg (fun i ↦ f.cohomologyMap (z i))
      (fun i j ↦ f (a i j)) := by
  refine ⟨fun _ _ hij hnot ↦ GradedFunLike.map_mem f (hS.mem_grading hij hnot), ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [hB.mem_cycles, f.map_d, hA.mem_cycles.mp (hS.diag_mem_cycles i), map_zero]
    · dsimp only
      rw [← hS.diag_class i, DGAlgHom.cohomologyMap_mk]
      have hcy : (⟨f (a i i), hB.mem_cycles.mpr
          (by rw [f.map_d, hA.mem_cycles.mp (hS.diag_mem_cycles i), map_zero])⟩ : hB.cycles) =
          f.cyclesMap ⟨a i i, hS.diag_mem_cycles i⟩ :=
        Subtype.ext (f.cyclesMap_apply_coe ⟨a i i, hS.diag_mem_cycles i⟩).symm
      rw [hcy]
  · intro _ _ hij hnot
    rw [f.map_d, hS.d_val hij hnot, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_mul]

/-- A DG algebra morphism `f : DGAlgHom hA hB` maps every element of `⟨z_0, ..., z_{n-1}⟩` into
`⟨H(f)(z_0), ..., H(f)(z_{n-1})⟩`. -/
theorem map_mem_masseyProduct {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) {n : ℕ} {hn : 2 ≤ n} {deg : Fin n → ℤ} {z : Fin n → hA.Cohomology}
    {c : hA.Cohomology} (hc : c ∈ hA.masseyProduct hn deg z) :
    f.cohomologyMap c ∈ hB.masseyProduct hn deg (fun i ↦ f.cohomologyMap (z i)) := by
  obtain ⟨a, hS, rfl⟩ := hc
  refine ⟨fun i j ↦ f (a i j), f.map_isMasseyDefiningSystem hS, ?_⟩
  rw [DGAlgHom.cohomologyMap_mk]
  congr 1
  apply Subtype.ext
  simp [IsDGAlgebra.masseyCocycle]

end Functoriality

end TauCeti.DGAlgHom

namespace TauCeti.IsDGAlgebra

/-- Triviality of an `n`-fold Massey product is preserved forward under any DG algebra morphism. -/
theorem IsMasseyTrivial.map {R : Type uR} {A : Type uA} {B : Type uB}
    [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
    {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (f : DGAlgHom hA hB) {n : ℕ} {hn : 2 ≤ n} {deg : Fin n → ℤ} {z : Fin n → hA.Cohomology}
    (htriv : hA.IsMasseyTrivial hn deg z) :
    hB.IsMasseyTrivial hn deg (fun i ↦ f.cohomologyMap (z i)) := by
  simpa [IsMasseyTrivial] using f.map_mem_masseyProduct htriv

/-! ### Base change and algebraically closed Nullstellensatz persistence -/

section BaseChangeCohomology

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

/-- Canonical cohomology map `H*(A) →+* H*(S ⊗[R] A)` induced by `a ↦ 1 ⊗ₜ[R] a`. -/
noncomputable def baseChangeCohomologyMap (S : Type uS) [CommRing S] [Algebra R S]
    (hA : IsDGAlgebra 𝒜 d) :
    hA.Cohomology →+* (hA.baseChange S).Cohomology :=
  Ideal.Quotient.lift hA.boundaries.asIdeal
    ((Ideal.Quotient.mk (hA.baseChange S).boundaries.asIdeal).comp
      { toFun := fun c ↦
          ⟨(1 : S) ⊗ₜ[R] (c : A), (hA.baseChange S).mem_cycles.mpr
            (by rw [LinearMap.baseChange_tmul, hA.mem_cycles.mp c.property,
                TensorProduct.tmul_zero])⟩
        map_one' := Subtype.ext (by simp [Algebra.TensorProduct.one_def])
        map_mul' := fun c₁ c₂ ↦ Subtype.ext (by
          simp [Algebra.TensorProduct.tmul_mul_tmul])
        map_zero' := Subtype.ext (by simp)
        map_add' := fun c₁ c₂ ↦ Subtype.ext (by
          simp [TensorProduct.tmul_add]) })
    (fun c hc ↦ by
      simp only [RingHom.coe_comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Function.comp_apply, (hA.baseChange S).quotientMk_eq_zero_iff,
        (hA.baseChange S).mem_boundaries]
      rw [TwoSidedIdeal.mem_asIdeal, hA.mem_boundaries] at hc
      obtain ⟨b, hb⟩ := hc
      refine ⟨(1 : S) ⊗ₜ[R] b, ?_⟩
      rw [LinearMap.baseChange_tmul, hb])

@[simp, grind =]
theorem baseChangeCohomologyMap_mk (S : Type uS) [CommRing S] [Algebra R S]
    (hA : IsDGAlgebra 𝒜 d) (c : hA.cycles) :
    hA.baseChangeCohomologyMap S (Ideal.Quotient.mk hA.boundaries.asIdeal c) =
      Ideal.Quotient.mk (hA.baseChange S).boundaries.asIdeal
        ⟨(1 : S) ⊗ₜ[R] (c : A), (hA.baseChange S).mem_cycles.mpr
          (by rw [LinearMap.baseChange_tmul, hA.mem_cycles.mp c.property,
              TensorProduct.tmul_zero])⟩ :=
  rfl

/-- Base change of an `n`-fold Massey defining system along `a ↦ 1 ⊗ₜ[R] a`. -/
theorem IsMasseyDefiningSystem.baseChange (S : Type uS) [CommRing S] [Algebra R S]
    {hA : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n} {deg : Fin n → ℤ} {z : Fin n → hA.Cohomology}
    {a : Fin n → Fin n → A} (hS : hA.IsMasseyDefiningSystem hn deg z a) :
    (hA.baseChange S).IsMasseyDefiningSystem hn deg
      (fun i ↦ hA.baseChangeCohomologyMap S (z i))
      (fun i j ↦ (1 : S) ⊗ₜ[R] a i j) := by
  refine ⟨fun _ _ hij hnot ↦
    Submodule.tmul_mem_baseChange_of_mem (1 : S) (hS.mem_grading hij hnot), ?_, ?_⟩
  · intro i
    refine ⟨(hA.baseChange S).mem_cycles.mpr
      (by rw [LinearMap.baseChange_tmul, hA.mem_cycles.mp (hS.diag_mem_cycles i),
        TensorProduct.tmul_zero]), ?_⟩
    dsimp only
    rw [← hS.diag_class i, baseChangeCohomologyMap_mk]
  · intro i _ hij hnot
    dsimp only
    rw [LinearMap.baseChange_tmul, hS.d_val hij hnot, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : ((masseyDegree deg i k).negOnePow : S) =
        algebraMap R S ((masseyDegree deg i k).negOnePow : R) := by simp
    rw [hcast, algebraMap_smul, TensorProduct.tmul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Base change preserves membership in `n`-fold Massey products. -/
theorem baseChangeCohomologyMap_mem_masseyProduct (S : Type uS) [CommRing S] [Algebra R S]
    (hA : IsDGAlgebra 𝒜 d) {n : ℕ} {hn : 2 ≤ n} {deg : Fin n → ℤ} {z : Fin n → hA.Cohomology}
    {c : hA.Cohomology} (hc : c ∈ hA.masseyProduct hn deg z) :
    hA.baseChangeCohomologyMap S c ∈
      (hA.baseChange S).masseyProduct hn deg (fun i ↦ hA.baseChangeCohomologyMap S (z i)) := by
  obtain ⟨a, hS, rfl⟩ := hc
  refine ⟨fun i j ↦ (1 : S) ⊗ₜ[R] a i j, hS.baseChange S, ?_⟩
  rw [baseChangeCohomologyMap_mk]
  dsimp only
  have hcoc :
      (⟨(hA.baseChange S).masseyCocycle hn deg (fun i j ↦ (1 : S) ⊗ₜ[R] a i j),
        (hS.baseChange S).cocycle_mem_cycles⟩ : (hA.baseChange S).cycles) =
        ⟨(1 : S) ⊗ₜ[R] hA.masseyCocycle hn deg a, (hA.baseChange S).mem_cycles.mpr
          (by rw [LinearMap.baseChange_tmul, hA.mem_cycles.mp hS.cocycle_mem_cycles,
            TensorProduct.tmul_zero])⟩ := by
    apply Subtype.ext
    change (hA.baseChange S).masseyCocycle hn deg (fun i j ↦ (1 : S) ⊗ₜ[R] a i j) =
      (1 : S) ⊗ₜ[R] hA.masseyCocycle hn deg a
    rw [masseyCocycle_def, masseyCocycle_def, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : ((masseyDegree deg ⟨0, by omega⟩ k).negOnePow : S) =
        algebraMap R S ((masseyDegree deg ⟨0, by omega⟩ k).negOnePow : R) := by simp
    rw [hcast, algebraMap_smul, TensorProduct.tmul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hcoc]

/-- Triviality of an `n`-fold Massey product is preserved under arbitrary scalar extension
`S ⊗[R] A`. -/
theorem IsMasseyTrivial.baseChange (S : Type uS) [CommRing S] [Algebra R S]
    {hA : IsDGAlgebra 𝒜 d} {n : ℕ} {hn : 2 ≤ n} {deg : Fin n → ℤ} {z : Fin n → hA.Cohomology}
    (htriv : hA.IsMasseyTrivial hn deg z) :
    (hA.baseChange S).IsMasseyTrivial hn deg (fun i ↦ hA.baseChangeCohomologyMap S (z i)) := by
  have h := hA.baseChangeCohomologyMap_mem_masseyProduct S htriv
  rwa [map_zero] at h

end BaseChangeCohomology

section AlgClosedPersistence

variable {K : Type uK} {F : Type uF} {A : Type uA}
  [Field K] [Field F] [Algebra K F] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {d : A →ₗ[K] A}

private theorem exists_field_retraction_k :
    ∃ π : F →ₗ[K] K, π 1 = 1 := by
  let f1 : K →ₗ[K] F := LinearMap.toSpanSingleton K F (1 : F)
  have hinj : Function.Injective f1 := by
    intro a b hab
    have h1 : a • (1 : F) = b • (1 : F) := hab
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
    exact RingHom.injective (algebraMap K F) h1
  let e : K ≃ₗ[K] LinearMap.range f1 := LinearEquiv.ofInjective f1 hinj
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f1)
  refine ⟨e.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range f1) Q hQ), ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hmem : (1 : F) ∈ LinearMap.range f1 := ⟨1, by simp [f1]⟩
  have hproj : Submodule.projectionOnto (LinearMap.range f1) Q hQ (1 : F) = ⟨1, hmem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨1, hmem⟩
  have h1eq : (⟨1, hmem⟩ : LinearMap.range f1) = e 1 := Subtype.ext (by simp [e, f1])
  rw [hproj, h1eq, e.symm_apply_apply]

private lemma proj_range_baseChange (hA : IsDGAlgebra 𝒜 d)
    (p : ℤ) {x : F ⊗[K] A} (hx : x ∈ (𝒜 p).baseChange F)
    (hrange : x ∈ LinearMap.range (d.baseChange F)) :
    ∃ s : F ⊗[K] A, s ∈ (𝒜 (p - 1)).baseChange F ∧ x = d.baseChange F s := by
  obtain ⟨β, hβ⟩ := hrange
  refine ⟨GradedRing.proj (fun q ↦ (𝒜 q).baseChange F) (p - 1) β, ?_, ?_⟩
  · rw [GradedRing.proj_apply]
    exact (DirectSum.decompose (fun q ↦ (𝒜 q).baseChange F) β (p - 1)).property
  · have hcomm :
        GradedRing.proj (fun q ↦ (𝒜 q).baseChange F) p (d.baseChange F β) =
          d.baseChange F (GradedRing.proj (fun q ↦ (𝒜 q).baseChange F) (p - 1) β) := by
      have := (hA.baseChange F).isDGLeftModule.map_decompose (p - 1) β
      have hp : p - 1 + 1 = p := by omega
      rw [hp] at this
      simpa [GradedRing.proj_apply] using this.symm
    rw [← hcomm, hβ, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (fun q ↦ (𝒜 q).baseChange F) hx]

private lemma lift_homogeneous_cycle_baseChange (hA : IsDGAlgebra 𝒜 d)
    (p : ℤ) (z : hA.Cohomology)
    {b' : F ⊗[K] A} (hb'_mem : b' ∈ (𝒜 p).baseChange F) (hdb' : d.baseChange F b' = 0)
    (hcl' : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
      ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩ = hA.baseChangeCohomologyMap F z) :
    ∃ a₀ : A, a₀ ∈ 𝒜 p ∧ ∃ ha₀ : d a₀ = 0,
      Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a₀, hA.mem_cycles.mpr ha₀⟩ = z := by
  obtain ⟨π, hπ⟩ := exists_field_retraction_k (K := K) (F := F)
  let proj : F ⊗[K] A →ₗ[K] A :=
    (TensorProduct.lid K A).toLinearMap.comp (LinearMap.rTensor A π)
  have hproj_one (x : A) : proj ((1 : F) ⊗ₜ[K] x) = x := by simp [proj, hπ]
  have hproj_d (x : F ⊗[K] A) : proj (d.baseChange F x) = d (proj x) := by
    induction x with
    | tmul c y => simp [proj, LinearMap.baseChange_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hproj_mem {q : ℤ} {x : F ⊗[K] A} (hx : x ∈ (𝒜 q).baseChange F) : proj x ∈ 𝒜 q := by
    obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
    clear hx
    induction y with
    | tmul c y =>
      simpa [Submodule.coe_toBaseChange_tmul, proj] using Submodule.smul_mem _ (π c) y.property
    | add x y hx hy =>
      simp only [Submodule.coe_add, map_add]
      exact add_mem hx hy
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective z
  have hdb'_proj : d (proj b') = 0 := by
    rw [← hproj_d, hdb', map_zero]
  refine ⟨proj b', hproj_mem hb'_mem, hdb'_proj, ?_⟩
  rw [← hc, eq_comm, ← sub_eq_zero, ← map_sub, hA.quotientMk_eq_zero_iff, hA.mem_boundaries]
  have hsub' : (1 : F) ⊗ₜ[K] (c : A) - b' ∈ LinearMap.range (d.baseChange F) := by
    have h0 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
        (⟨(1 : F) ⊗ₜ[K] (c : A), (hA.baseChange F).mem_cycles.mpr
          (by rw [LinearMap.baseChange_tmul, hA.mem_cycles.mp c.property,
            TensorProduct.tmul_zero])⟩ -
          ⟨b', (hA.baseChange F).mem_cycles.mpr hdb'⟩) = 0 := by
      rw [map_sub, ← baseChangeCohomologyMap_mk, hc, hcl', sub_self]
    rwa [(hA.baseChange F).quotientMk_eq_zero_iff, (hA.baseChange F).mem_boundaries] at h0
  obtain ⟨β', hβ'⟩ := hsub'
  refine ⟨proj β', ?_⟩
  change d (proj β') = (c : A) - proj b'
  rw [← hproj_d, hβ', map_sub, hproj_one]

private noncomputable def degBasis (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p)) (p : ℤ) :
    Module.Basis (Fin (Module.finrank K (𝒜 p))) K (𝒜 p) :=
  have := hfin p
  Module.finBasis K (𝒜 p)

omit [GradedAlgebra 𝒜] in
private lemma exists_coords_baseChange (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    (R' : Type*) [CommRing R'] [Algebra K R'] (p : ℤ)
    {y : R' ⊗[K] A} (hy : y ∈ (𝒜 p).baseChange R') :
    ∃ c : Fin (Module.finrank K (𝒜 p)) → R',
      y = ∑ m, c m • ((1 : R') ⊗ₜ[K] ((degBasis hfin p m : 𝒜 p) : A)) := by
  obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hy
  clear hy
  induction t with
  | tmul r v =>
    refine ⟨fun m ↦ r * algebraMap K R' ((degBasis hfin p).repr v m), ?_⟩
    simp only [Submodule.coe_toBaseChange_tmul]
    conv_lhs => rw [← (degBasis hfin p).sum_repr v]
    simp only [Submodule.coe_sum, Submodule.coe_smul, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, mul_comm r,
      smul_eq_mul, mul_one]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁⟩ := ih₁
    obtain ⟨c₂, hc₂⟩ := ih₂
    refine ⟨fun m ↦ c₁ m + c₂ m, ?_⟩
    simp only [Submodule.coe_add, map_add, add_smul, Finset.sum_add_distrib, hc₁, hc₂]

private noncomputable def projLinearMapK (p : ℤ) :
    A →ₗ[K] 𝒜 p where
  toFun a := DirectSum.decompose 𝒜 a p
  map_add' a b := by rw [DirectSum.decompose_add, DirectSum.add_apply]
  map_smul' c a := by rw [DirectSum.decompose_smul, DirectSum.smul_apply, RingHom.id_apply]

private lemma projLinearMapK_of_mem {p : ℤ} (v : 𝒜 p) :
    projLinearMapK p (v : A) = v := by
  simp [projLinearMapK]

private noncomputable def coordLinearMapK (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) : A →ₗ[K] K :=
  ((degBasis hfin p).coord m).comp (projLinearMapK p)

private noncomputable def coordLinearMap (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    (R' : Type*) [CommRing R'] [Algebra K R'] (p : ℤ)
    (m : Fin (Module.finrank K (𝒜 p))) :
    R' ⊗[K] A →ₗ[R'] R' :=
  LinearMap.liftBaseChange R' ((Algebra.linearMap K R').comp (coordLinearMapK hfin p m))

@[simp]
private lemma coordLinearMap_tmul (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    (R' : Type*) [CommRing R'] [Algebra K R'] (p : ℤ)
    (m : Fin (Module.finrank K (𝒜 p))) (r : R') (x : A) :
    coordLinearMap hfin R' p m (r ⊗ₜ[K] x) =
      r * algebraMap K R' (coordLinearMapK hfin p m x) := by
  simp [coordLinearMap, LinearMap.liftBaseChange_tmul, smul_eq_mul]

private lemma eq_zero_of_coordLinearMap_eq_zero (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    (R' : Type*) [CommRing R'] [Algebra K R'] (p : ℤ)
    {y : R' ⊗[K] A} (hy : y ∈ (𝒜 p).baseChange R')
    (hcoord : ∀ m, coordLinearMap hfin R' p m y = 0) :
    y = 0 := by
  obtain ⟨c, rfl⟩ := exists_coords_baseChange hfin R' p hy
  suffices hc : c = 0 by simp [hc]
  ext m
  have hm := hcoord m
  simp only [map_sum, map_smul, coordLinearMap_tmul, coordLinearMapK,
    LinearMap.comp_apply, projLinearMapK_of_mem, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, apply_ite (algebraMap K R'),
    map_one, map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hm
  exact hm

private abbrev MasseyPolyVar (𝒜 : ℤ → Submodule K A)
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) : Type _ :=
  (Σ i : Fin n, Fin (Module.finrank K (𝒜 (deg i - 1)))) ⊕
    (Σ p : Fin n × Fin n, Fin (Module.finrank K (𝒜 (masseyDegree deg p.1 p.2)))) ⊕
    Fin (Module.finrank K (𝒜 (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩)))

private noncomputable def decodeU (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R']
    (ξ : MasseyPolyVar 𝒜 hn deg → R') (i : Fin n) : R' ⊗[K] A :=
  ∑ m, ξ (Sum.inl ⟨i, m⟩) • ((1 : R') ⊗ₜ[K] ((degBasis hfin (deg i - 1) m : 𝒜 _) : A))

private noncomputable def decodeA (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R']
    (ξ : MasseyPolyVar 𝒜 hn deg → R') (i j : Fin n) : R' ⊗[K] A :=
  ∑ m, ξ (Sum.inr (Sum.inl ⟨(i, j), m⟩)) •
    ((1 : R') ⊗ₜ[K] ((degBasis hfin (masseyDegree deg i j) m : 𝒜 _) : A))

private noncomputable def decodeW (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R']
    (ξ : MasseyPolyVar 𝒜 hn deg → R') : R' ⊗[K] A :=
  ∑ m, ξ (Sum.inr (Sum.inr m)) •
    ((1 : R') ⊗ₜ[K]
      ((degBasis hfin (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩) m : 𝒜 _) : A))

private noncomputable def polyU (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (d : A →ₗ[K] A)
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i : Fin n) :
    MvPolynomial (MasseyPolyVar 𝒜 hn deg) K :=
  ∑ r, coordLinearMapK hfin p m (d (degBasis hfin (deg i - 1) r : A)) •
    MvPolynomial.X (Sum.inl ⟨i, r⟩)

private noncomputable def polyA (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i j : Fin n) :
    MvPolynomial (MasseyPolyVar 𝒜 hn deg) K :=
  ∑ r, coordLinearMapK hfin p m (degBasis hfin (masseyDegree deg i j) r : A) •
    MvPolynomial.X (Sum.inr (Sum.inl ⟨(i, j), r⟩))

private noncomputable def polydA (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (d : A →ₗ[K] A)
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i j : Fin n) :
    MvPolynomial (MasseyPolyVar 𝒜 hn deg) K :=
  ∑ r, coordLinearMapK hfin p m (d (degBasis hfin (masseyDegree deg i j) r : A)) •
    MvPolynomial.X (Sum.inr (Sum.inl ⟨(i, j), r⟩))

private noncomputable def polydW (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (d : A →ₗ[K] A)
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) :
    MvPolynomial (MasseyPolyVar 𝒜 hn deg) K :=
  ∑ r, coordLinearMapK hfin p m
      (d (degBasis hfin (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩) r : A)) •
    MvPolynomial.X (Sum.inr (Sum.inr r))

private noncomputable def polyMul (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i₁ j₁ i₂ j₂ : Fin n) :
    MvPolynomial (MasseyPolyVar 𝒜 hn deg) K :=
  ∑ r₁, ∑ r₂,
    coordLinearMapK hfin p m
      ((degBasis hfin (masseyDegree deg i₁ j₁) r₁ : A) *
        (degBasis hfin (masseyDegree deg i₂ j₂) r₂ : A)) •
      (MvPolynomial.X (Sum.inr (Sum.inl ⟨(i₁, j₁), r₁⟩)) *
        MvPolynomial.X (Sum.inr (Sum.inl ⟨(i₂, j₂), r₂⟩)))

private lemma aeval_polyU (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (d : A →ₗ[K] A)
    (R' : Type*) [CommRing R'] [Algebra K R'] (ξ : MasseyPolyVar 𝒜 hn deg → R')
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i : Fin n) :
    MvPolynomial.aeval ξ (polyU hfin hn deg d p m i) =
      coordLinearMap hfin R' p m (d.baseChange R' (decodeU hfin hn deg R' ξ i)) := by
  simp only [polyU, decodeU, map_sum, map_smul, MvPolynomial.aeval_X,
    LinearMap.baseChange_tmul, coordLinearMap_tmul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Algebra.smul_def, one_mul, mul_comm]

private lemma aeval_polyA (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R'] (ξ : MasseyPolyVar 𝒜 hn deg → R')
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i j : Fin n) :
    MvPolynomial.aeval ξ (polyA hfin hn deg p m i j) =
      coordLinearMap hfin R' p m (decodeA hfin hn deg R' ξ i j) := by
  simp only [polyA, decodeA, map_sum, map_smul, MvPolynomial.aeval_X,
    coordLinearMap_tmul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Algebra.smul_def, one_mul, mul_comm]

private lemma aeval_polydA (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (d : A →ₗ[K] A)
    (R' : Type*) [CommRing R'] [Algebra K R'] (ξ : MasseyPolyVar 𝒜 hn deg → R')
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i j : Fin n) :
    MvPolynomial.aeval ξ (polydA hfin hn deg d p m i j) =
      coordLinearMap hfin R' p m (d.baseChange R' (decodeA hfin hn deg R' ξ i j)) := by
  simp only [polydA, decodeA, map_sum, map_smul, MvPolynomial.aeval_X,
    LinearMap.baseChange_tmul, coordLinearMap_tmul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Algebra.smul_def, one_mul, mul_comm]

private lemma aeval_polydW (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (d : A →ₗ[K] A)
    (R' : Type*) [CommRing R'] [Algebra K R'] (ξ : MasseyPolyVar 𝒜 hn deg → R')
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) :
    MvPolynomial.aeval ξ (polydW hfin hn deg d p m) =
      coordLinearMap hfin R' p m (d.baseChange R' (decodeW hfin hn deg R' ξ)) := by
  simp only [polydW, decodeW, map_sum, map_smul, MvPolynomial.aeval_X,
    LinearMap.baseChange_tmul, coordLinearMap_tmul, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Algebra.smul_def, one_mul, mul_comm]

private lemma aeval_polyMul (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R'] (ξ : MasseyPolyVar 𝒜 hn deg → R')
    (p : ℤ) (m : Fin (Module.finrank K (𝒜 p))) (i₁ j₁ i₂ j₂ : Fin n) :
    MvPolynomial.aeval ξ (polyMul hfin hn deg p m i₁ j₁ i₂ j₂) =
      coordLinearMap hfin R' p m
        (decodeA hfin hn deg R' ξ i₁ j₁ *
          decodeA hfin hn deg R' ξ i₂ j₂) := by
  dsimp only [polyMul, decodeA]
  simp only [map_sum, map_smul, map_mul, MvPolynomial.aeval_X]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    map_smul, map_smul, coordLinearMap_tmul, smul_eq_mul, smul_eq_mul, Algebra.smul_def]
  ring

omit [GradedAlgebra 𝒜] in
private lemma decodeU_mem (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R']
    (ξ : MasseyPolyVar 𝒜 hn deg → R') (i : Fin n) :
    decodeU hfin hn deg R' ξ i ∈ (𝒜 (deg i - 1)).baseChange R' :=
  Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
    (Submodule.tmul_mem_baseChange_of_mem (1 : R') (degBasis hfin _ m).property)

omit [GradedAlgebra 𝒜] in
private lemma decodeA_mem (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R']
    (ξ : MasseyPolyVar 𝒜 hn deg → R') (i j : Fin n) :
    decodeA hfin hn deg R' ξ i j ∈ (𝒜 (masseyDegree deg i j)).baseChange R' :=
  Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
    (Submodule.tmul_mem_baseChange_of_mem (1 : R') (degBasis hfin _ m).property)

omit [GradedAlgebra 𝒜] in
private lemma decodeW_mem (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ)
    (R' : Type*) [CommRing R'] [Algebra K R']
    (ξ : MasseyPolyVar 𝒜 hn deg → R') :
    decodeW hfin hn deg R' ξ ∈
      (𝒜 (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩)).baseChange R' :=
  Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
    (Submodule.tmul_mem_baseChange_of_mem (1 : R')
      (degBasis hfin (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩) m).property)

private lemma lid_baseChange_d (x : K ⊗[K] A) :
    (TensorProduct.lid K A) (d.baseChange K x) = d ((TensorProduct.lid K A) x) := by
  induction x with
  | tmul c y => simp [LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma lid_baseChange_mul (x y : K ⊗[K] A) :
    (TensorProduct.lid K A) (x * y) = (TensorProduct.lid K A) x * (TensorProduct.lid K A) y := by
  induction x with
  | tmul c₁ a₁ =>
    induction y with
    | tmul c₂ a₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lid_tmul,
        smul_mul_assoc, mul_smul_comm]
      rw [mul_comm c₁ c₂, mul_smul]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]

omit [GradedAlgebra 𝒜] in
private lemma lid_mem_of_baseChange {p : ℤ} {x : K ⊗[K] A} (hx : x ∈ (𝒜 p).baseChange K) :
    (TensorProduct.lid K A) x ∈ 𝒜 p := by
  obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
  clear hx
  induction y with
  | tmul c y =>
    simpa [Submodule.coe_toBaseChange_tmul] using Submodule.smul_mem _ c y.property
  | add x y hx hy =>
    simp only [Submodule.coe_add, map_add]
    exact add_mem hx hy

private lemma baseChange_mul_mem {p q : ℤ} {x y : K ⊗[K] A}
    (hx : x ∈ (𝒜 p).baseChange K) (hy : y ∈ (𝒜 q).baseChange K) :
    x * y ∈ (𝒜 (p + q)).baseChange K := by
  obtain ⟨x', rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
  obtain ⟨y', rfl⟩ := Submodule.toBaseChange_surjective' _ _ hy
  clear hx hy
  induction x' with
  | tmul c₁ a₁ =>
    induction y' with
    | tmul c₂ a₂ =>
      simp only [Submodule.coe_toBaseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _
        (Submodule.tmul_mem_baseChange_of_mem _ (SetLike.mul_mem_graded a₁.property a₂.property))
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, Submodule.coe_add, mul_add]
      exact add_mem hy₁ hy₂
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, Submodule.coe_add, add_mul]
    exact add_mem hx₁ hx₂

/-- **Persistence of non-trivial Massey products over algebraically closed fields**:
if `K` is an algebraically closed field, `F / K` is any field extension, and `A` is a degree-wise
finite-dimensional DG `K`-algebra, then an `n`-fold Massey product `⟨z_0, ..., z_{n-1}⟩` is trivial
on `A` if and only if it is trivial on `F ⊗[K] A`. In particular, any non-trivial Massey product
over `K` remains non-trivial over `F`. -/
theorem isMasseyTrivial_baseChange_iff_of_isAlgClosed [IsAlgClosed K]
    (hA : IsDGAlgebra 𝒜 d) (hfin : ∀ p : ℤ, FiniteDimensional K (𝒜 p))
    {n : ℕ} (hn : 2 ≤ n) (deg : Fin n → ℤ) (z : Fin n → hA.Cohomology) :
    hA.IsMasseyTrivial hn deg z ↔
      (hA.baseChange F).IsMasseyTrivial hn deg (fun i ↦ hA.baseChangeCohomologyMap F (z i)) := by
  constructor
  · exact fun htriv ↦ htriv.baseChange F
  · rw [isMasseyTrivial_iff, isMasseyTrivial_iff]
    rintro ⟨aF, hSF, wF, hwF⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let jN : Fin n := ⟨n - 1, by omega⟩
    let q₀ : ℤ := masseyDegree deg i0 jN
    obtain ⟨wF', hwF'_mem, hwF'_eq⟩ := proj_range_baseChange hA (q₀ + 1)
      hSF.cocycle_mem_grading ⟨wF, hwF⟩
    have hq₀ : q₀ + 1 - 1 = q₀ := by omega
    rw [hq₀] at hwF'_mem
    have hrep : ∀ i : Fin n, ∃ a₀ : A, a₀ ∈ 𝒜 (deg i) ∧ ∃ ha₀ : d a₀ = 0,
        Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a₀, hA.mem_cycles.mpr ha₀⟩ = z i := by
      intro i
      have hmem := hSF.mem_grading (i := i) (j := i) le_rfl (by omega)
      rw [masseyDegree_self] at hmem
      exact lift_homogeneous_cycle_baseChange hA (deg i) (z i) hmem
        ((hA.baseChange F).mem_cycles.mp (hSF.diag_mem_cycles i)) (hSF.diag_class i)
    choose a₀ ha₀_mem ha₀_d ha₀_cl using hrep
    let ι := fun p : ℤ ↦ Fin (Module.finrank K (𝒜 p))
    let S_diag : Set (MvPolynomial (MasseyPolyVar 𝒜 hn deg) K) :=
      { P | ∃ (i : Fin n) (m : ι (deg i)),
        P = polyA hfin hn deg (deg i) m i i - polyU hfin hn deg d (deg i) m i -
          MvPolynomial.C (coordLinearMapK hfin (deg i) m (a₀ i)) }
    let S_int : Set (MvPolynomial (MasseyPolyVar 𝒜 hn deg) K) :=
      { P | ∃ (i j : Fin n) (_ : i < j) (_ : ¬(i.val = 0 ∧ j.val + 1 = n))
          (m : ι (masseyDegree deg i j + 1)),
        P = polydA hfin hn deg d (masseyDegree deg i j + 1) m i j -
          ∑ k ∈ Finset.Ico i j, ((masseyDegree deg i k).negOnePow : K) •
            polyMul hfin hn deg (masseyDegree deg i j + 1) m i k
              ⟨min (k.val + 1) (n - 1), by omega⟩ j }
    let S_top : Set (MvPolynomial (MasseyPolyVar 𝒜 hn deg) K) :=
      { P | ∃ (m : ι (q₀ + 1)),
        P = polydW hfin hn deg d (q₀ + 1) m -
          ∑ k ∈ Finset.Ico i0 jN, ((masseyDegree deg i0 k).negOnePow : K) •
            polyMul hfin hn deg (q₀ + 1) m i0 k ⟨min (k.val + 1) (n - 1), by omega⟩ jN }
    let S : Set (MvPolynomial (MasseyPolyVar 𝒜 hn deg) K) := S_diag ∪ S_int ∪ S_top
    have hdiag_F : ∀ i : Fin n,
        ∃ uF : F ⊗[K] A, uF ∈ (𝒜 (deg i - 1)).baseChange F ∧
          aF i i - (1 : F) ⊗ₜ[K] a₀ i = d.baseChange F uF := by
      intro i
      have hmem := hSF.mem_grading (i := i) (j := i) le_rfl (by omega)
      rw [masseyDegree_self] at hmem
      have hsub : aF i i - (1 : F) ⊗ₜ[K] a₀ i ∈ LinearMap.range (d.baseChange F) := by
        have h0 : Ideal.Quotient.mk (hA.baseChange F).boundaries.asIdeal
            (⟨aF i i, hSF.diag_mem_cycles i⟩ -
              ⟨(1 : F) ⊗ₜ[K] a₀ i, (hA.baseChange F).mem_cycles.mpr
                (by rw [LinearMap.baseChange_tmul, ha₀_d i, TensorProduct.tmul_zero])⟩) = 0 := by
          rw [map_sub, hSF.diag_class i,
            ← baseChangeCohomologyMap_mk F hA ⟨a₀ i, hA.mem_cycles.mpr (ha₀_d i)⟩,
            ha₀_cl i, sub_self]
        rwa [(hA.baseChange F).quotientMk_eq_zero_iff, (hA.baseChange F).mem_boundaries] at h0
      exact proj_range_baseChange (F := F) hA (deg i)
        (sub_mem hmem (Submodule.tmul_mem_baseChange_of_mem (1 : F) (ha₀_mem i))) hsub
    choose uF huF_mem huF_eq using hdiag_F
    choose cU hcU using fun i ↦ exists_coords_baseChange hfin F (deg i - 1) (huF_mem i)
    let cA : (p : Fin n × Fin n) → Fin (Module.finrank K (𝒜 (masseyDegree deg p.1 p.2))) → F :=
      fun p ↦
        if hp : p.1 ≤ p.2 ∧ ¬(p.1.val = 0 ∧ p.2.val + 1 = n) then
          Classical.choose
            (exists_coords_baseChange hfin F (masseyDegree deg p.1 p.2) (hSF.mem_grading hp.1 hp.2))
        else 0
    obtain ⟨cW, hcW⟩ := exists_coords_baseChange hfin F q₀ hwF'_mem
    let ξF : MasseyPolyVar 𝒜 hn deg → F :=
      Sum.elim (fun p ↦ cU p.1 p.2) (Sum.elim (fun p ↦ cA p.1 p.2) cW)
    have hξF_U (i : Fin n) : decodeU hfin hn deg F ξF i = uF i := (hcU i).symm
    have hξF_A {i j : Fin n} (hij : i ≤ j) (hnot : ¬(i.val = 0 ∧ j.val + 1 = n)) :
        decodeA hfin hn deg F ξF i j = aF i j := by
      have hp : (i, j).1 ≤ (i, j).2 ∧ ¬((i, j).1.val = 0 ∧ (i, j).2.val + 1 = n) := ⟨hij, hnot⟩
      have hspec := Classical.choose_spec
        (exists_coords_baseChange hfin F (masseyDegree deg i j) (hSF.mem_grading hij hnot))
      have hcA_eq : cA (i, j) = Classical.choose
          (exists_coords_baseChange hfin F (masseyDegree deg i j) (hSF.mem_grading hij hnot)) := by
        dsimp only [cA]
        split_ifs with hcond
        · rfl
        · exact absurd hp hcond
      change ∑ m, cA (i, j) m •
          ((1 : F) ⊗ₜ[K] ((degBasis hfin (masseyDegree deg i j) m : 𝒜 _) : A)) = aF i j
      rw [hcA_eq, ← hspec]
    have hξF_W : decodeW hfin hn deg F ξF = wF' := hcW.symm
    have hzero_F : ∀ P ∈ S, MvPolynomial.aeval ξF P = 0 := by
      rintro P ((⟨i, m, rfl⟩ | ⟨i, j, hij, hnot, m, rfl⟩) | ⟨m, rfl⟩)
      · simp only [map_sub, aeval_polyA, aeval_polyU, MvPolynomial.aeval_C, hξF_U]
        have hAi : decodeA hfin hn deg F ξF i i = aF i i := hξF_A le_rfl (by omega)
        rw [hAi, ← huF_eq i]
        have hC : algebraMap K F (coordLinearMapK hfin (deg i) m (a₀ i)) =
            coordLinearMap hfin F (deg i) m ((1 : F) ⊗ₜ[K] a₀ i) := by
          simp
        rw [hC, ← map_sub, ← map_sub, sub_sub_self, sub_self, map_zero]
      · simp only [map_sub, aeval_polydA]
        rw [hξF_A (le_of_lt hij) hnot, hSF.d_val hij hnot, sub_eq_zero]
        simp only [map_sum, map_smul, aeval_polyMul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        rw [hξF_A hk.1 (by intro h0; omega),
          hξF_A (Fin.mk_le_mk.mpr (by omega)) (by intro h0; simp at h0; omega)]
        rcases Int.even_or_odd (masseyDegree deg i k) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have h1 : (masseyDegree deg i k).negOnePow = 1 := by
            rw [hr, Int.negOnePow_add]; simp
          simp [h1]
        · have h1 : (masseyDegree deg i k).negOnePow = -1 := by
            rw [hr, show 2 * r + 1 = (r + r) + 1 by omega, Int.negOnePow_add,
              Int.negOnePow_add]; simp
          simp [h1]
      · simp only [map_sub, aeval_polydW]
        rw [hξF_W, ← hwF'_eq, masseyCocycle_def, sub_eq_zero]
        simp only [map_sum, map_smul, aeval_polyMul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        rw [hξF_A hk.1 (by intro h0; omega),
          hξF_A (Fin.mk_le_mk.mpr (by omega)) (by intro h0; simp at h0; omega)]
        dsimp [i0]
        rcases Int.even_or_odd (masseyDegree deg ⟨0, by omega⟩ k) with ⟨r, hr⟩ | ⟨r, hr⟩
        · have h1 : (masseyDegree deg ⟨0, by omega⟩ k).negOnePow = 1 := by
            rw [hr, Int.negOnePow_add]; simp
          simp [h1]
        · have h1 : (masseyDegree deg ⟨0, by omega⟩ k).negOnePow = -1 := by
            rw [hr, show 2 * r + 1 = (r + r) + 1 by omega, Int.negOnePow_add,
              Int.negOnePow_add]; simp
          simp [h1]
    have hnot_top : Ideal.span S ≠ (⊤ : Ideal (MvPolynomial (MasseyPolyVar 𝒜 hn deg) K)) := by
      intro htop
      have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval (R := K) ξF).toRingHom :=
        Ideal.span_le.mpr fun P hP ↦ hzero_F P hP
      rw [htop] at hle
      have h1 :
          (1 : MvPolynomial (MasseyPolyVar 𝒜 hn deg) K) ∈
            RingHom.ker (MvPolynomial.aeval (R := K) ξF).toRingHom :=
        hle Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    have hnull :=
      (MvPolynomial.span_eq_top_iff_forall_exists_aeval_ne_zero (K := K) (S := S)).not.mp
        hnot_top
    push Not at hnull
    obtain ⟨ξK, hzero_K⟩ := hnull
    obtain ⟨aK, haK⟩ : ∃ aK : Fin n → Fin n → A,
        ∀ i j, aK i j = TensorProduct.lid K A (decodeA hfin hn deg K ξK i j) :=
      ⟨_, fun _ _ ↦ rfl⟩
    obtain ⟨uK, huK⟩ : ∃ uK : Fin n → A,
        ∀ i, uK i = TensorProduct.lid K A (decodeU hfin hn deg K ξK i) :=
      ⟨_, fun _ ↦ rfl⟩
    obtain ⟨wK, hwK⟩ : ∃ wK : A,
        wK = TensorProduct.lid K A (decodeW hfin hn deg K ξK) :=
      ⟨_, rfl⟩
    have hdiag_K (i : Fin n) : aK i i - a₀ i = d (uK i) := by
      have hdiff_mem :
          decodeA hfin hn deg K ξK i i - (1 : K) ⊗ₜ[K] a₀ i -
            d.baseChange K (decodeU hfin hn deg K ξK i) ∈ (𝒜 (deg i)).baseChange K := by
        refine sub_mem (sub_mem ?_ (Submodule.tmul_mem_baseChange_of_mem (1 : K) (ha₀_mem i))) ?_
        · have hm := decodeA_mem hfin hn deg K ξK i i
          rwa [masseyDegree_self] at hm
        · have hp : deg i - 1 + 1 = deg i := by omega
          rw [← hp]
          exact (hA.baseChange K).map_mem (decodeU_mem hfin hn deg K ξK i)
      have hzero_elt := eq_zero_of_coordLinearMap_eq_zero hfin K (deg i) hdiff_mem fun m ↦ by
        have hP := hzero_K _ (Or.inl (Or.inl ⟨i, m, rfl⟩))
        simp only [map_sub, aeval_polyA, aeval_polyU, MvPolynomial.aeval_C] at hP
        have h1 : coordLinearMap hfin K (deg i) m ((1 : K) ⊗ₜ[K] a₀ i) =
            coordLinearMapK hfin (deg i) m (a₀ i) := by
          simp
        rw [map_sub, map_sub, h1, sub_right_comm]
        exact hP
      have hlid0 := congrArg (TensorProduct.lid K A) hzero_elt
      rw [map_sub, map_sub, TensorProduct.lid_tmul, one_smul, lid_baseChange_d,
        map_zero, sub_eq_zero, ← haK i i, ← huK i] at hlid0
      exact hlid0
    refine ⟨aK, ⟨?_, ?_, ?_⟩, wK, ?_⟩
    · intro i j _ _
      rw [haK i j]
      exact lid_mem_of_baseChange (decodeA_mem hfin hn deg K ξK i j)
    · intro i
      have hcyc : aK i i ∈ hA.cycles := by
        rw [hA.mem_cycles]
        have h1 := congrArg d (hdiag_K i)
        rw [map_sub, ha₀_d i, sub_zero, hA.sq_zero] at h1
        exact h1
      refine ⟨hcyc, ?_⟩
      rw [← ha₀_cl i, eq_comm, ← sub_eq_zero, ← map_sub, hA.quotientMk_eq_zero_iff,
        hA.mem_boundaries]
      refine ⟨-uK i, ?_⟩
      change d (-uK i) = a₀ i - aK i i
      rw [map_neg, ← hdiag_K i, neg_sub]
    · intro i j hij hnot
      have hdiff_mem :
          d.baseChange K (decodeA hfin hn deg K ξK i j) -
            ∑ k ∈ Finset.Ico i j, ((masseyDegree deg i k).negOnePow : K) •
              (decodeA hfin hn deg K ξK i k *
                decodeA hfin hn deg K ξK ⟨min (k.val + 1) (n - 1), by omega⟩ j) ∈
            (𝒜 (masseyDegree deg i j + 1)).baseChange K := by
        refine sub_mem ((hA.baseChange K).map_mem (decodeA_mem hfin hn deg K ξK i j))
          (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_)
        rw [Finset.mem_Ico] at hk
        have hmin : (⟨min (k.val + 1) (n - 1), by omega⟩ : Fin n) =
            ⟨k.val + 1, by have := k.isLt; omega⟩ := by
          apply Fin.ext; simp; omega
        rw [hmin, ← masseyDegree_add_step deg hk.1 hk.2]
        exact baseChange_mul_mem (decodeA_mem hfin hn deg K ξK i k)
          (decodeA_mem hfin hn deg K ξK ⟨k.val + 1, by have := k.isLt; omega⟩ j)
      have hzero_elt := eq_zero_of_coordLinearMap_eq_zero hfin K (masseyDegree deg i j + 1)
        hdiff_mem fun m ↦ by
          have hP := hzero_K _ (Or.inl (Or.inr ⟨i, j, hij, hnot, m, rfl⟩))
          simp only [map_sub, map_sum, map_smul, aeval_polydA, aeval_polyMul] at hP
          rw [map_sub, map_sum]
          simpa [map_smul] using hP
      have hlid0 := congrArg (TensorProduct.lid K A) hzero_elt
      rw [map_sub, lid_baseChange_d, map_sum, map_zero, sub_eq_zero, ← haK i j] at hlid0
      rw [hlid0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, lid_baseChange_mul, ← haK, ← haK]
    · have hdiff_mem :
          d.baseChange K (decodeW hfin hn deg K ξK) -
            ∑ k ∈ Finset.Ico i0 jN, ((masseyDegree deg i0 k).negOnePow : K) •
              (decodeA hfin hn deg K ξK i0 k *
                decodeA hfin hn deg K ξK ⟨min (k.val + 1) (n - 1), by omega⟩ jN) ∈
            (𝒜 (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩ + 1)).baseChange K := by
        refine sub_mem ((hA.baseChange K).map_mem (decodeW_mem hfin hn deg K ξK))
          (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_)
        rw [Finset.mem_Ico] at hk
        have hmin : (⟨min (k.val + 1) (n - 1), by omega⟩ : Fin n) =
            ⟨k.val + 1, by have := k.isLt; omega⟩ := by
          apply Fin.ext; simp; omega
        rw [hmin, ← masseyDegree_add_step deg hk.1 hk.2]
        exact baseChange_mul_mem (decodeA_mem hfin hn deg K ξK i0 k)
          (decodeA_mem hfin hn deg K ξK ⟨k.val + 1, by have := k.isLt; omega⟩ jN)
      have hzero_elt := eq_zero_of_coordLinearMap_eq_zero hfin K
        (masseyDegree deg ⟨0, by omega⟩ ⟨n - 1, by omega⟩ + 1) hdiff_mem fun m ↦ by
          have hP := hzero_K _ (Or.inr ⟨m, rfl⟩)
          simp only [map_sub, map_sum, map_smul, aeval_polydW, aeval_polyMul] at hP
          rw [map_sub, map_sum]
          simpa [map_smul] using hP
      have hlid0 := congrArg (TensorProduct.lid K A) hzero_elt
      rw [map_sub, lid_baseChange_d, map_sum, map_zero, sub_eq_zero, ← hwK] at hlid0
      rw [masseyCocycle_def, hlid0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, lid_baseChange_mul, ← haK, ← haK]

end AlgClosedPersistence

end TauCeti.IsDGAlgebra
