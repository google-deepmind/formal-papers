/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Generation Criteria and Simplicity of Special Unitary Lie Algebras

Standard real generators of `su(V)`, connected-graph spanning, simplicity of `su(V)`, Altafini's
two-generator criterion via strongly regular spectra and connected symmetric couplings, and
openness, density, and Lebesgue-null complement of generating diagonal parameters.

## Main declarations

* Generators & brackets: `suSymm`, `suSkew`, `suDiag`, `lie_suSymm_suSkew`, `lie_suSkew_suSkew`,
  `lie_suSkew_suSymm`, `lie_I_diagonal_suSymm`, `lie_I_diagonal_suSkew`,
  `lie_I_tracelessProj_diagonal_suSymm`, `lie_I_tracelessProj_diagonal_suSkew`.
* Generation & simplicity: `eq_su_of_connected_generators`, `lieIdeal_su_eq_bot_or_top`.
* Altafini criterion: `IsStronglyRegular`, `supportGraph`, `lieSpan_diag_symm_eq_su`.
* Genericity: `isOpen_setOf_isStronglyRegular`, `volume_compl_setOf_isStronglyRegular_eq_zero`,
  `dense_setOf_isStronglyRegular`, `isOpen_setOf_lieSpan_diag_symm_eq_su`,
  `dense_setOf_lieSpan_diag_symm_eq_su`, `volume_compl_setOf_lieSpan_diag_symm_eq_su_eq_zero`.
* Witnesses: `offDiagOneTwo`, `chainAdjThree`, `lieSpan_diag_symm_eq_su_fin_two`,
  `lieSpan_diag_symm_eq_su_fin_three`, `not_isStronglyRegular_fin_three_id`.

## References

* Gereon Koßmann, Lennart Binkowski, Lauritz van Luijk, Timo Ziegler, René Schwonnek,
  *Deep-Circuit QAOA*, arXiv:2210.12406 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra.Unitary

open Matrix MeasureTheory
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private matrix and commutator helpers -/

private lemma conjTranspose_single_one {V : Type*} [DecidableEq V] (i j : V) :
    (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
  ext a b; simp [Matrix.conjTranspose_apply, Matrix.single, and_comm]

private lemma lie_I_diagonal_apply {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (X : Matrix V V ℂ) (r s : V) :
    ⁅Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)), X⁆ r s =
      Complex.I * ((d r - d s : ℝ) : ℂ) * X r s := by
  change (Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)) * X -
    X * (Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)))) r s = _
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul, smul_eq_mul, Complex.ofReal_sub]; ring

private lemma lie_I_diagonal_single {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (i j : V) :
    ⁅Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)), Matrix.single i j (1 : ℂ)⁆ =
      (Complex.I * ((d i - d j : ℝ) : ℂ)) • Matrix.single i j 1 := by
  ext r s; rw [lie_I_diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = r ∧ j = s <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> simp [Matrix.single, *]

private lemma lie_I_diagonal_twice_apply {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (X : Matrix V V ℂ) (r s : V) :
    ⁅Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)),
      ⁅Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)), X⁆⁆ r s =
      ((-(d r - d s) ^ 2 : ℝ) : ℂ) * X r s := by
  rw [lie_I_diagonal_apply, lie_I_diagonal_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma lie_I_tracelessProj_left {V : Type*} [Fintype V] [DecidableEq V]
    (A X : Matrix V V ℂ) : ⁅Complex.I • tracelessProj A, X⁆ = ⁅Complex.I • A, X⁆ := by
  rw [tracelessProj_def, smul_sub, smul_smul, sub_lie,
    show ⁅(Complex.I * (Matrix.trace A / (Fintype.card V : ℂ))) • (1 : Matrix V V ℂ), X⁆ = 0 from by
      change _ * X - X * _ = 0; rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, sub_self],
    sub_zero]

private lemma I_smul_tracelessProj_diagonal_mem_su {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) : Complex.I • tracelessProj (Matrix.diagonal fun k ↦ (d k : ℂ)) ∈ su V := by
  rw [← tracelessProj_smul]; apply tracelessProj_mem_su; rw [mem_u_iff_entry]; intro i j
  by_cases h : i = j <;> [subst h; skip] <;> simp [Matrix.diagonal, *, Ne.symm]

private lemma I_smul_symm_map_mem_su {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB_symm : Bᵀ = B) (hB_diag : ∀ i, B i i = 0) :
    Complex.I • B.map (algebraMap ℝ ℂ) ∈ su V := by
  rw [mem_su]; refine ⟨?_, by rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace]; simp [hB_diag]⟩
  ext i j; have hji : B j i = B i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hB_symm i) j
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, hji]

/-! ### Standard real basis generators of `su(V)` and bracket identities -/

section Generators
variable {V : Type*} [DecidableEq V]

/-- Symmetric purely imaginary off-diagonal generator `i(E_{ij} + E_{ji})`. -/
def suSymm (i j : V) : Matrix V V ℂ := Complex.I • (Matrix.single i j 1 + Matrix.single j i 1)

theorem suSymm_def (i j : V) :
    suSymm i j = Complex.I • (Matrix.single i j 1 + Matrix.single j i 1) := by rfl

@[simp, grind =] theorem suSymm_apply (i j a b : V) : suSymm i j a b =
    Complex.I * ((if i = a ∧ j = b then 1 else 0) + (if j = a ∧ i = b then 1 else 0)) := by
  simp [suSymm_def, Matrix.single]

/-- `suSymm` is symmetric in its two indices. -/
theorem suSymm_comm (i j : V) : suSymm i j = suSymm j i := by rw [suSymm_def, suSymm_def, add_comm]

/-- Skew-symmetric real generator `E_{ij} - E_{ji}` of `su(V)`. -/
def suSkew (i j : V) : Matrix V V ℂ := Matrix.single i j 1 - Matrix.single j i 1

theorem suSkew_def (i j : V) : suSkew i j = Matrix.single i j 1 - Matrix.single j i 1 := by rfl

@[simp, grind =] theorem suSkew_apply (i j a b : V) :
    suSkew i j a b = (if i = a ∧ j = b then 1 else 0) - (if j = a ∧ i = b then 1 else 0) := by
  simp [suSkew_def, Matrix.single]

@[simp] theorem suSkew_self (i : V) : suSkew i i = 0 := by rw [suSkew_def, sub_self]

/-- `suSkew` is antisymmetric in its two indices. -/
theorem suSkew_skew (i j : V) : suSkew j i = -suSkew i j := by rw [suSkew_def, suSkew_def, neg_sub]

/-- Traceless diagonal purely imaginary generator `i(E_{ii} - E_{jj})` of `su(V)`. -/
def suDiag (i j : V) : Matrix V V ℂ := Complex.I • (Matrix.single i i 1 - Matrix.single j j 1)

theorem suDiag_def (i j : V) :
    suDiag i j = Complex.I • (Matrix.single i i 1 - Matrix.single j j 1) := by rfl

@[simp, grind =] theorem suDiag_apply (i j a b : V) : suDiag i j a b =
    Complex.I * ((if i = a ∧ i = b then 1 else 0) - (if j = a ∧ j = b then 1 else 0)) := by
  simp [suDiag_def, Matrix.single]

@[simp] theorem suDiag_self (i : V) : suDiag i i = 0 := by rw [suDiag_def, sub_self, smul_zero]

/-- `suDiag` is antisymmetric in its two indices. -/
theorem suDiag_skew (i j : V) : suDiag j i = -suDiag i j := by
  rw [suDiag_def, suDiag_def, ← smul_neg, neg_sub]

end Generators

section GeneratorBrackets
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `i ≠ j`, `suSymm i j` lies in `su V`. -/
theorem suSymm_mem_su {i j : V} (hij : i ≠ j) : suSymm i j ∈ su V := by
  rw [mem_su, suSymm_def]; refine ⟨?_, by simp [Matrix.trace_add, hij, hij.symm]⟩
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, conjTranspose_single_one,
    conjTranspose_single_one, add_comm, Complex.star_def, Complex.conj_I, neg_smul]

/-- For all `i, j : V`, `suSkew i j` lies in `su V`. -/
theorem suSkew_mem_su (i j : V) : suSkew i j ∈ su V := by
  rw [mem_su, suSkew_def]
  exact ⟨by rw [Matrix.conjTranspose_sub, conjTranspose_single_one, conjTranspose_single_one,
    neg_sub], by by_cases hij : i = j <;> simp [Matrix.trace_sub, hij, Ne.symm]⟩

/-- For all `i, j : V`, `suDiag i j` lies in `su V`. -/
theorem suDiag_mem_su (i j : V) : suDiag i j ∈ su V := by
  rw [mem_su, suDiag_def]; refine ⟨?_, by simp [Matrix.trace_smul, Matrix.trace_sub]⟩
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, conjTranspose_single_one,
    conjTranspose_single_one, Complex.star_def, Complex.conj_I, neg_smul]

/-- Commutator identity `⁅suSymm i j, suSkew i j⁆ = (-2 : ℝ) • suDiag i j` for `i ≠ j`. -/
theorem lie_suSymm_suSkew {i j : V} (hij : i ≠ j) :
    ⁅suSymm i j, suSkew i j⁆ = (-2 : ℝ) • suDiag i j := by
  change suSymm i j * suSkew i j - suSkew i j * suSymm i j = (-2 : ℝ) • suDiag i j
  rw [suSymm_def, suSkew_def, suDiag_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add]
  simp only [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, mul_one, zero_sub, sub_zero, add_zero,
    zero_add]
  ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    Complex.real_smul, smul_eq_mul]; push_cast; ring

/-- Commutator identity `⁅suSkew i j, suSkew j k⁆ = suSkew i k` for pairwise distinct `i, j, k`. -/
theorem lie_suSkew_suSkew {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅suSkew i j, suSkew j k⁆ = suSkew i k := by
  change suSkew i j * suSkew j k - suSkew j k * suSkew i j = suSkew i k
  rw [suSkew_def, suSkew_def, suSkew_def, sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]
  simp [hij, hjk, hik, hij.symm, hjk.symm, hik.symm]

/-- Commutator identity `⁅suSkew i j, suSymm j k⁆ = suSymm i k` for pairwise distinct `i, j, k`. -/
theorem lie_suSkew_suSymm {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅suSkew i j, suSymm j k⁆ = suSymm i k := by
  change suSkew i j * suSymm j k - suSymm j k * suSkew i j = suSymm i k
  rw [suSkew_def, suSymm_def, suSymm_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub]
  simp [hij, hjk, hik, hij.symm, hjk.symm, hik.symm, sub_neg_eq_add]

/-- Action of a purely imaginary diagonal matrix on `suSymm i j`. -/
theorem lie_I_diagonal_suSymm (d : V → ℝ) (i j : V) :
    ⁅Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)), suSymm i j⁆ = -(d i - d j) • suSkew i j := by
  rw [suSymm_def, suSkew_def, lie_smul, lie_add, lie_I_diagonal_single, lie_I_diagonal_single,
    smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    neg_one_mul, show ((d j - d i : ℝ) : ℂ) = -((d i - d j : ℝ) : ℂ) by push_cast; ring,
    neg_neg, neg_smul]; simp only [Complex.coe_smul]; module

/-- Action of a purely imaginary diagonal matrix on `suSkew i j`. -/
theorem lie_I_diagonal_suSkew (d : V → ℝ) (i j : V) :
    ⁅Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)), suSkew i j⁆ = (d i - d j) • suSymm i j := by
  rw [suSkew_def, suSymm_def, lie_sub, lie_I_diagonal_single, lie_I_diagonal_single,
    show ((d j - d i : ℝ) : ℂ) = -((d i - d j : ℝ) : ℂ) by push_cast; ring, mul_neg, neg_smul,
    sub_neg_eq_add, ← smul_add, mul_comm Complex.I, mul_smul, Complex.coe_smul]

/-- Action of a traceless purely imaginary diagonal matrix on `suSymm i j`. -/
theorem lie_I_tracelessProj_diagonal_suSymm (d : V → ℝ) (i j : V) :
    ⁅Complex.I • tracelessProj (Matrix.diagonal fun k ↦ (d k : ℂ)), suSymm i j⁆ =
      -(d i - d j) • suSkew i j := by rw [lie_I_tracelessProj_left, lie_I_diagonal_suSymm]

/-- Action of a traceless purely imaginary diagonal matrix on `suSkew i j`. -/
theorem lie_I_tracelessProj_diagonal_suSkew (d : V → ℝ) (i j : V) :
    ⁅Complex.I • tracelessProj (Matrix.diagonal fun k ↦ (d k : ℂ)), suSkew i j⁆ =
      (d i - d j) • suSymm i j := by rw [lie_I_tracelessProj_left, lie_I_diagonal_suSkew]

end GeneratorBrackets

/-! ### Connected-graph spanning of `su(V)` -/

section ConnectedGeneration
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma entry_comb_eq_single {A : Matrix V V ℂ} (hA : A ∈ u V) (i j : V) :
    (A i j).re • suSkew i j + (A i j).im • suSymm i j =
      Matrix.single i j (A i j) + Matrix.single j i (A j i) := by
  have hji : A j i = -star (A i j) := by
    simpa [star_neg] using congrArg star (mem_u_iff_entry.mp hA i j)
  ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, suSkew_apply,
    suSymm_apply, Matrix.single, Matrix.of_apply, hji]
  split_ifs <;> apply Complex.ext <;> simp [mul_add, sub_eq_add_neg, add_comm]

private lemma suSymm_and_suSkew_mem_of_walk {L : LieSubalgebra ℝ (Matrix V V ℂ)}
    {G : SimpleGraph V} (hSymm : ∀ i j, G.Adj i j → suSymm i j ∈ L)
    (hSkew : ∀ i j, G.Adj i j → suSkew i j ∈ L) {i j : V} (p : G.Walk i j) (hij : i ≠ j) :
    suSymm i j ∈ L ∧ suSkew i j ∈ L := by
  induction p with
  | nil => exact (hij rfl).elim
  | @cons u v w hadj _ ih =>
    by_cases hvw : v = w
    · subst hvw; exact ⟨hSymm u v hadj, hSkew u v hadj⟩
    · obtain ⟨hs, hk⟩ := ih hvw
      exact ⟨lie_suSkew_suSymm hadj.ne hvw hij ▸ L.lie_mem (hSkew u v hadj) hs,
        lie_suSkew_suSkew hadj.ne hvw hij ▸ L.lie_mem (hSkew u v hadj) hk⟩

private lemma eq_decomp_of_mem_su {A : Matrix V V ℂ} (hA : A ∈ su V) (v₀ : V) :
    A = (1 / 2 : ℝ) • (∑ i : V, ∑ j : V, if i = j then (0 : Matrix V V ℂ)
        else (A i j).re • suSkew i j + (A i j).im • suSymm i j) +
      ∑ i : V, (A i i).im • suDiag i v₀ := by
  have hA_u := su_le_u V hA
  have hsum_im : ∑ i : V, (A i i).im = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply] using congrArg Complex.im (trace_eq_zero_of_mem_su hA)
  have hdiag : ∑ i : V, (A i i).im • suDiag i v₀ = ∑ i : V, Matrix.single i i (A i i) := by
    simp_rw [suDiag_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_im, zero_smul,
      sub_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ext r s
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Matrix.single, Matrix.of_apply]
    split_ifs <;> [exact Complex.ext (by simp [diag_re_eq_zero_of_mem_u hA_u i]) (by simp); simp]
  simp_rw [entry_comb_eq_single hA_u]; rw [hdiag]; ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.sum_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hij
      · rfl
      · simp [Matrix.single, show ¬(i = p ∧ j = p) from fun h ↦ hij (h.1.trans h.2.symm),
          show ¬(j = p ∧ i = p) from fun h ↦ hij (h.2.trans h.1.symm)], mul_zero, zero_add]
    simp [Matrix.single]
  · have hd0 : (∑ i : V, Matrix.single i i (A i i) p q) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [Matrix.single, show ¬(i = p ∧ i = q) from fun h ↦ hpq (h.1.symm.trans h.2)]
    have hterm : ∀ i j : V, (if i = j then (0 : Matrix V V ℂ)
        else Matrix.single i j (A i j) + Matrix.single j i (A j i)) p q =
        (if i = p ∧ j = q then A p q else 0) + (if i = q ∧ j = p then A p q else 0) :=
      fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp [show ¬(i = p ∧ i = q) from fun h ↦ hpq (h.1.symm.trans h.2),
            show ¬(i = q ∧ i = p) from fun h ↦ hpq (h.2.symm.trans h.1)]
        · simp only [hij, ↓reduceIte, Matrix.add_apply, Matrix.single, Matrix.of_apply]
          split_ifs <;> simp_all
    rw [hd0, add_zero]; simp_rw [hterm, Finset.sum_add_distrib]; simp [ite_and]; ring

/-- If a real Lie subalgebra `L ≤ su V` contains `suSymm i j` and `suSkew i j` along every edge of
a connected simple graph `G` on `V`, then `L = su V`. -/
theorem eq_su_of_connected_generators {L : LieSubalgebra ℝ (Matrix V V ℂ)} (hL : L ≤ su V)
    (G : SimpleGraph V) (hG : G.Connected)
    (hSymm : ∀ i j, G.Adj i j → suSymm i j ∈ L)
    (hSkew : ∀ i j, G.Adj i j → suSkew i j ∈ L) : L = su V := by
  have hall : ∀ i j : V, i ≠ j → suSymm i j ∈ L ∧ suSkew i j ∈ L := fun i j hij ↦ by
    obtain ⟨p⟩ := hG i j; exact suSymm_and_suSkew_mem_of_walk hSymm hSkew p hij
  have hdiag : ∀ i j : V, suDiag i j ∈ L := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [suDiag_self]; exact L.zero_mem
    · obtain ⟨hs, hk⟩ := hall i j hij
      have hsc := L.smul_mem (-1 / 2 : ℝ) (lie_suSymm_suSkew hij ▸ L.lie_mem hs hk)
      rwa [smul_smul, show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, one_smul] at hsc
  refine le_antisymm hL fun A hA ↦ ?_
  obtain ⟨v₀⟩ := hG.nonempty; rw [eq_decomp_of_mem_su hA v₀]
  refine L.add_mem (L.smul_mem (1 / 2 : ℝ) (L.toSubmodule.sum_mem fun i _ ↦
    L.toSubmodule.sum_mem fun j _ ↦ ?_)) (L.toSubmodule.sum_mem fun i _ ↦ L.smul_mem _ (hdiag i v₀))
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; exact L.zero_mem
  · simp only [hij, ↓reduceIte]
    exact L.add_mem (L.smul_mem _ (hall i j hij).2) (L.smul_mem _ (hall i j hij).1)

end ConnectedGeneration

/-! ### Simplicity of `su(V)` -/

section Simplicity

private lemma suDiag_eq_I_diagonal {V : Type*} [DecidableEq V] {p q : V} (hpq : p ≠ q) :
    suDiag p q = Complex.I • Matrix.diagonal
      (fun k : V ↦ (((if k = p then (1 : ℝ) else if k = q then -1 else 0) : ℝ) : ℂ)) := by
  rw [suDiag_def]; congr 1; ext r s; by_cases hrs : r = s
  · subst hrs; by_cases hrp : r = p
    · subst hrp; simp [Matrix.single, hpq.symm]
    · by_cases hrq : r = q <;> [subst hrq; skip] <;> simp [Matrix.single, *, Ne.symm]
  · simp [Matrix.single, Matrix.diagonal_apply_ne _ hrs,
      show ¬(p = r ∧ p = s) from fun h ↦ hrs (h.1.symm.trans h.2),
      show ¬(q = r ∧ q = s) from fun h ↦ hrs (h.1.symm.trans h.2)]

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mem_ideal_suSymm_suSkew_of_offDiag {I : LieIdeal ℝ (su V)} {x : su V} (hx : x ∈ I)
    {p q : V} (hpq : p ≠ q) (hApq : (x : Matrix V V ℂ) p q ≠ 0) :
    (⟨suSymm p q, suSymm_mem_su hpq⟩ : su V) ∈ I ∧
      (⟨suSkew p q, suSkew_mem_su p q⟩ : su V) ∈ I := by
  let H : su V := ⟨suDiag p q, suDiag_mem_su p q⟩
  let d : V → ℝ := fun k ↦ if k = p then 1 else if k = q then -1 else 0
  have hHval : H.val = Complex.I • Matrix.diagonal (fun k ↦ (d k : ℂ)) := suDiag_eq_I_diagonal hpq
  let B₁ : su V := ⁅H, ⁅H, x⁆⁆; let Y : su V := (1 / 12 : ℝ) • (⁅H, ⁅H, B₁⁆⁆ + B₁)
  have hY : Y ∈ I := I.smul_mem _ (I.add_mem (I.lie_mem (I.lie_mem (I.lie_mem (I.lie_mem hx))))
    (I.lie_mem (I.lie_mem hx)))
  let a : ℝ := (x.val p q).re; let b : ℝ := (x.val p q).im
  have hYval : Y.val = a • suSkew p q + b • suSymm p q := by
    rw [entry_comb_eq_single (su_le_u V x.property) p q]; ext r s
    have hYrs : Y.val r s =
        (((1 / 12 : ℝ) * (-(d r - d s) ^ 2 + 1) * (-(d r - d s) ^ 2) : ℝ) : ℂ) * x.val r s := by
      change ((1 / 12 : ℝ) • (⁅H.val, ⁅H.val, ⁅H.val, ⁅H.val, x.val⁆⁆⁆⁆ +
          ⁅H.val, ⁅H.val, x.val⁆⁆)) r s = _
      rw [Matrix.smul_apply, Complex.real_smul, Matrix.add_apply, hHval,
        lie_I_diagonal_twice_apply, lie_I_diagonal_twice_apply]; push_cast; ring
    rw [hYrs, Matrix.add_apply, Matrix.single, Matrix.single, Matrix.of_apply, Matrix.of_apply]
    by_cases hrp : r = p <;> by_cases hrq : r = q <;>
      by_cases hsp : s = p <;> by_cases hsq : s = q <;>
      simp_all [d, Ne.symm] <;> norm_num
  let Z : su V := (1 / 2 : ℝ) • ⁅H, Y⁆
  have hZ : Z ∈ I := I.smul_mem (1 / 2 : ℝ) (I.lie_mem hY)
  have hZval : Z.val = (-b) • suSkew p q + a • suSymm p q := by
    change (1 / 2 : ℝ) • ⁅H.val, Y.val⁆ = _
    rw [hHval, hYval, lie_add, lie_smul, lie_smul, lie_I_diagonal_suSkew, lie_I_diagonal_suSymm,
      show d p - d q = 2 by simp [d, hpq.symm]; norm_num]; module
  have hn : a ^ 2 + b ^ 2 ≠ 0 := fun h0 ↦ hApq (Complex.ext
    (by simpa [a] using (show a = 0 by nlinarith [sq_nonneg a, sq_nonneg b]))
    (by simpa [b] using (show b = 0 by nlinarith [sq_nonneg a, sq_nonneg b])))
  have hcomb : ∀ c₁ c₂ : ℝ, (c₁ • Y + c₂ • Z).val =
      (c₁ * a - c₂ * b) • suSkew p q + (c₁ * b + c₂ * a) • suSymm p q := fun c₁ c₂ ↦ by
    change c₁ • Y.val + c₂ • Z.val = _; rw [hYval, hZval]; module
  have hSymm : ((a ^ 2 + b ^ 2)⁻¹ : ℝ) • (b • Y + a • Z) = ⟨suSymm p q, suSymm_mem_su hpq⟩ := by
    apply Subtype.ext; change _ • (b • Y + a • Z).val = _
    rw [hcomb, show b * a - a * b = 0 by ring, show b * b + a * a = a ^ 2 + b ^ 2 by ring,
      zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hSkew : ((a ^ 2 + b ^ 2)⁻¹ : ℝ) • (a • Y + (-b) • Z) = ⟨suSkew p q, suSkew_mem_su p q⟩ := by
    apply Subtype.ext; change _ • (a • Y + (-b) • Z).val = _
    rw [hcomb, show a * a - -b * b = a ^ 2 + b ^ 2 by ring, show a * b + -b * a = 0 by ring,
      zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hn, one_smul]
  exact ⟨hSymm ▸ I.smul_mem _ (I.add_mem (I.smul_mem _ hY) (I.smul_mem _ hZ)),
    hSkew ▸ I.smul_mem _ (I.add_mem (I.smul_mem _ hY) (I.smul_mem _ hZ))⟩

/-- Every real Lie ideal of `su V` is either `⊥` or `⊤`. -/
theorem lieIdeal_su_eq_bot_or_top (I : LieIdeal ℝ (su V)) : I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x, hxI, hx0⟩ : ∃ x : su V, x ∈ I ∧ x ≠ 0 := by
      by_contra h; push Not at h
      exact hI (le_antisymm (fun x hx ↦ (LieSubmodule.mem_bot _).mpr (h x hx)) bot_le)
    have hoff : ∃ y : su V, y ∈ I ∧ ∃ p q : V, p ≠ q ∧ y.val p q ≠ 0 := by
      by_cases h : ∃ p q : V, p ≠ q ∧ x.val p q ≠ 0
      · exact ⟨x, hxI, h⟩
      · push Not at h; have hre := diag_re_eq_zero_of_mem_u (su_le_u V x.property)
        obtain ⟨p, hp⟩ : ∃ p : V, x.val p p ≠ 0 := by
          by_contra h0; push Not at h0; apply hx0; apply Subtype.ext; ext r s
          by_cases hrs : r = s <;> [subst hrs; skip] <;> [exact h0 r; exact h r s hrs]
        obtain ⟨q, hpq_val⟩ : ∃ q : V, x.val p p ≠ x.val q q := by
          by_contra hc; push Not at hc; have htr := trace_eq_zero_of_mem_su x.property
          rw [Matrix.trace, show (∑ q : V, Matrix.diag x.val q) =
              (Fintype.card V : ℂ) * x.val p p by
            simp [Matrix.diag_apply, ← hc]] at htr
          have : Nonempty V := ⟨p⟩
          exact hp ((mul_eq_zero.mp htr).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        have hpq : p ≠ q := fun heq ↦ hpq_val (by rw [heq])
        have hx_diag : x.val = Complex.I • Matrix.diagonal (fun k ↦ ((x.val k k).im : ℂ)) := by
          ext r s; by_cases hrs : r = s
          · subst hrs; rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
            exact Complex.ext (by simp [hre r]) (by simp)
          · rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hrs, mul_zero]
            exact h r s hrs
        refine ⟨⁅x, ⟨suSymm p q, suSymm_mem_su hpq⟩⁆,
          by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hxI), p, q, hpq, ?_⟩
        have hy_val : (⁅x, ⟨suSymm p q, suSymm_mem_su hpq⟩⁆ : su V).val =
            -((x.val p p).im - (x.val q q).im) • suSkew p q := by
          change ⁅x.val, suSymm p q⁆ = _; conv_lhs => rw [hx_diag]
          exact lie_I_diagonal_suSymm (fun k ↦ (x.val k k).im) p q
        rw [hy_val, neg_smul, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, suSkew_apply]
        simp only [hpq, hpq.symm, and_self, ↓reduceIte, sub_zero, mul_one]
        exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr fun h0 ↦
          hpq_val (Complex.ext (by rw [hre p, hre q]) (by linarith)))
    obtain ⟨y, hyI, p, q, hpq, hypq⟩ := hoff
    obtain ⟨hSymm_pq, hSkew_pq⟩ := mem_ideal_suSymm_suSkew_of_offDiag hyI hpq hypq
    let L : LieSubalgebra ℝ (Matrix V V ℂ) := I.toLieSubalgebra.map (su V).incl
    let G : SimpleGraph V :=
      { Adj := fun u v ↦ (u = p ∧ v ≠ p) ∨ (v = p ∧ u ≠ p), symm := ⟨fun _ _ h ↦ h.symm⟩,
        loopless := ⟨fun _ h ↦ h.elim (fun a ↦ a.2 a.1) (fun a ↦ a.2 a.1)⟩ }
    have hG_conn : G.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨p, fun w ↦ ?_⟩
      by_cases hwp : w = p <;> [subst hwp; skip]
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hwp⟩)
    have hbr : ∀ z : su V, ⁅(⟨suSkew p q, suSkew_mem_su p q⟩ : su V), z⁆ ∈ I := fun z ↦ by
      rw [← lie_skew]; exact I.neg_mem (I.lie_mem hSkew_pq)
    have hstar : ∀ r : V, r ≠ p → suSymm p r ∈ L ∧ suSkew p r ∈ L := fun r hrp ↦ by
      by_cases hrq : r = q
      · subst hrq; exact ⟨⟨_, hSymm_pq, rfl⟩, ⟨_, hSkew_pq, rfl⟩⟩
      · exact ⟨⟨_, hbr ⟨suSymm q r, suSymm_mem_su (Ne.symm hrq)⟩,
            lie_suSkew_suSymm hpq (Ne.symm hrq) hrp.symm⟩,
          ⟨_, hbr ⟨suSkew q r, suSkew_mem_su q r⟩,
            lie_suSkew_suSkew hpq (Ne.symm hrq) hrp.symm⟩⟩
    have hL_eq : L = su V :=
        eq_su_of_connected_generators (by rintro _ ⟨z, _, rfl⟩; exact z.property)
      G hG_conn (fun i j h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ (hstar j h2).1)
        (fun ⟨h1, h2⟩ ↦ h1 ▸ suSymm_comm i p ▸ (hstar i h2).1))
      (fun i j h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ (hstar j h2).2)
        (fun ⟨h1, h2⟩ ↦ h1 ▸ by rw [suSkew_skew]; exact L.neg_mem (hstar i h2).2))
    refine le_antisymm le_top fun z _ ↦ ?_
    rcases (show z.val ∈ L by rw [hL_eq]; exact z.property) with ⟨w, hw, hwz⟩; exact
        (Subtype.ext hwz) ▸ hw

end Simplicity

/-! ### Altafini's two-generator criterion for `su(V)` -/

section Altafini

/-- A real spectrum `d : V → ℝ` is strongly regular if its entries are pairwise distinct and its
nonzero pairwise differences `d i - d j` (`i ≠ j`) are pairwise distinct. -/
def IsStronglyRegular {V : Type*} (d : V → ℝ) : Prop :=
  Function.Injective d ∧
    ∀ i j k l : V, i ≠ j → k ≠ l → d i - d j = d k - d l → i = k ∧ j = l

theorem isStronglyRegular_def {V : Type*} (d : V → ℝ) :
    IsStronglyRegular d ↔ Function.Injective d ∧
      ∀ i j k l : V, i ≠ j → k ≠ l → d i - d j = d k - d l → i = k ∧ j = l := by rfl

@[simp, grind =] theorem isStronglyRegular_iff {V : Type*} {d : V → ℝ} :
    IsStronglyRegular d ↔ Function.Injective d ∧
      ∀ i j k l : V, i ≠ j → k ≠ l → d i - d j = d k - d l → i = k ∧ j = l := by rfl

/-- The symmetric support graph of a real matrix `B`, connecting `i ≠ j` whenever
`B i j ≠ 0` and `B j i ≠ 0`. -/
def supportGraph {V : Type*} (B : Matrix V V ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ B i j ≠ 0 ∧ B j i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem supportGraph_def {V : Type*} (B : Matrix V V ℝ) (i j : V) :
    (supportGraph B).Adj i j ↔ i ≠ j ∧ B i j ≠ 0 ∧ B j i ≠ 0 := by rfl

@[simp, grind =] theorem supportGraph_adj {V : Type*} (B : Matrix V V ℝ) (i j : V) :
    (supportGraph B).Adj i j ↔ i ≠ j ∧ B i j ≠ 0 ∧ B j i ≠ 0 := by rfl

/-- For symmetric `Bᵀ = B`, adjacency in `supportGraph B` simplifies to `i ≠ j ∧ B i j ≠ 0`. -/
theorem supportGraph_adj_of_transpose_eq {V : Type*} {B : Matrix V V ℝ} (hB : Bᵀ = B) (i j : V) :
    (supportGraph B).Adj i j ↔ i ≠ j ∧ B i j ≠ 0 := by
  have hji : B j i = B i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hB i) j
  simp [hji]

private lemma aeval_ad_sq_mem {V : Type*} [Fintype V] [DecidableEq V]
    {L : LieSubalgebra ℝ (Matrix V V ℂ)} {D Y : Matrix V V ℂ} (hD : D ∈ L) (hY : Y ∈ L)
    (P : Polynomial ℝ) : Polynomial.aeval (LieAlgebra.ad ℝ (Matrix V V ℂ) D ^ 2) P Y ∈ L := by
  induction P using Polynomial.induction_on with
  | C a => simpa [Algebra.algebraMap_eq_smul_one] using L.smul_mem a hY
  | add _ _ hp hq => simpa using L.add_mem hp hq
  | monomial n _ ih =>
    rw [pow_succ' Polynomial.X n, ← mul_assoc, mul_comm _ Polynomial.X, mul_assoc, map_mul,
      mul_apply_eq_comp, Polynomial.aeval_X, sq, mul_apply_eq_comp, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply]; exact L.lie_mem hD (L.lie_mem hD ih)

private lemma aeval_ad_sq_apply {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (Y : Matrix V V ℂ) (P : Polynomial ℝ) (r s : V) :
    (Polynomial.aeval (LieAlgebra.ad ℝ (Matrix V V ℂ)
      (Complex.I • tracelessProj (Matrix.diagonal fun k ↦ (d k : ℂ))) ^ 2) P Y) r s =
      ((P.eval (-(d r - d s) ^ 2) : ℝ) : ℂ) * Y r s := by
  induction P using Polynomial.induction_on with
  | C _ =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Matrix.smul_apply, Complex.real_smul, Polynomial.eval_C]
  | add _ _ hp hq =>
    rw [map_add, LinearMap.add_apply, Matrix.add_apply, hp, hq, Polynomial.eval_add,
      Complex.ofReal_add, add_mul]
  | monomial n _ ih =>
    rw [pow_succ' Polynomial.X n, ← mul_assoc, mul_comm _ Polynomial.X, mul_assoc, map_mul,
      mul_apply_eq_comp, Polynomial.aeval_X, sq, mul_apply_eq_comp, LieAlgebra.ad_apply,
      LieAlgebra.ad_apply, ← sq, lie_I_tracelessProj_left, lie_I_tracelessProj_left,
      lie_I_diagonal_twice_apply, ih]; simp [Polynomial.eval_mul, mul_assoc]

/-- Altafini's generation theorem: if `d : V → ℝ` is strongly regular and `B : Matrix V V ℝ` is
symmetric with zero diagonal and connected support graph, then
`{i · tracelessProj(diag(d)), i · B}` generates `su V`. -/
theorem lieSpan_diag_symm_eq_su {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : IsStronglyRegular d)
    {B : Matrix V V ℝ} (hB_symm : Bᵀ = B) (hB_diag : ∀ i, B i i = 0)
    (hB_conn : (supportGraph B).Connected) :
    LieSubalgebra.lieSpan ℝ (Matrix V V ℂ)
      {Complex.I • tracelessProj (Matrix.diagonal fun i ↦ (d i : ℂ)),
       Complex.I • B.map (algebraMap ℝ ℂ)} = su V := by
  set D : Matrix V V ℂ := Complex.I • tracelessProj (Matrix.diagonal fun i ↦ (d i : ℂ))
  set X : Matrix V V ℂ := Complex.I • B.map (algebraMap ℝ ℂ)
  set L : LieSubalgebra ℝ (Matrix V V ℂ) := LieSubalgebra.lieSpan ℝ (Matrix V V ℂ) {D, X}
  have hD : D ∈ L := LieSubalgebra.subset_lieSpan (by simp)
  have hX : X ∈ L := LieSubalgebra.subset_lieSpan (by simp)
  have hL_le : L ≤ su V := LieSubalgebra.lieSpan_le.mpr fun _ hM ↦ hM.elim
    (fun h ↦ h ▸ I_smul_tracelessProj_diagonal_mem_su d)
    (fun h ↦ h ▸ I_smul_symm_map_mem_su hB_symm hB_diag)
  have hEdge : ∀ p q : V, (supportGraph B).Adj p q → suSymm p q ∈ L ∧ suSkew p q ∈ L := by
    intro p q ⟨hpq, hBpq, _⟩
    let S : Finset ℝ := ((Finset.univ ×ˢ Finset.univ).filter fun x : V × V ↦
        x.1 ≠ x.2 ∧ ¬((x.1 = p ∧ x.2 = q) ∨ (x.1 = q ∧ x.2 = p))).image
      fun x : V × V ↦ -(d x.1 - d x.2) ^ 2
    let P : Polynomial ℝ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
    have hP_ne : P.eval (-(d p - d q) ^ 2) ≠ 0 := by
      rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]; rintro heq
      rcases Finset.mem_image.mp hr with ⟨⟨i, j⟩, hij_mem, rfl⟩
      rcases (Finset.mem_filter.mp hij_mem).2 with ⟨hij, hnot⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (d i - d j) ^ 2 = (d p - d q) ^ 2 by linarith) with
        h1 | h2
      · exact hnot (Or.inl (hd.2 i j p q hij hpq h1))
      · exact hnot (Or.inr (hd.2 i j q p hij hpq.symm (by linarith)))
    have hY_eq : Polynomial.aeval (LieAlgebra.ad ℝ (Matrix V V ℂ) D ^ 2) P X =
        (P.eval (-(d p - d q) ^ 2) * B p q) • suSymm p q := by
      have hBqp : B q p = B p q := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hB_symm p) q
      ext r s; rw [aeval_ad_sq_apply, Matrix.smul_apply, Complex.real_smul, suSymm_apply]
      by_cases hrs : r = s
      · subst hrs; simp [X, Matrix.map_apply, hB_diag,
          show ¬(p = r ∧ q = r) from fun h ↦ hpq (h.1.trans h.2.symm),
          show ¬(q = r ∧ p = r) from fun h ↦ hpq (h.2.trans h.1.symm)]
      · by_cases h1 : r = p ∧ s = q
        · rcases h1 with ⟨rfl, rfl⟩
          simp [X, Matrix.map_apply, Ne.symm hrs]; ring
        · by_cases h2 : r = q ∧ s = p
          · rcases h2 with ⟨rfl, rfl⟩
            simp [X, Matrix.map_apply, Ne.symm hrs, hBqp,
              show -(d r - d s) ^ 2 = -(d s - d r) ^ 2 by ring]; ring
          · have hP0 : P.eval (-(d r - d s) ^ 2) = 0 := by
              rw [Polynomial.eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_image.mpr ⟨(r, s), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hrs,
                  fun h ↦ h.elim h1 h2⟩, rfl⟩) (by simp)
            simp [hP0, show ¬(p = r ∧ q = s) from fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩,
              show ¬(q = r ∧ p = s) from fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩]
    have hSymm_mem : suSymm p q ∈ L := by
      have hsc := L.smul_mem (P.eval (-(d p - d q) ^ 2) * B p q)⁻¹
        (hY_eq ▸ aeval_ad_sq_mem hD hX P)
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hP_ne hBpq), one_smul] at hsc
    refine ⟨hSymm_mem, ?_⟩
    have hsc := L.smul_mem (-(d p - d q))⁻¹
      (lie_I_tracelessProj_diagonal_suSymm d p q ▸ L.lie_mem hD hSymm_mem)
    rwa [neg_smul, ← neg_smul, smul_smul,
      inv_mul_cancel₀ (neg_ne_zero.mpr (sub_ne_zero.mpr (hd.1.ne hpq))), one_smul] at hsc
  exact eq_su_of_connected_generators hL_le (supportGraph B) hB_conn
    (fun i j hij ↦ (hEdge i j hij).1) (fun i j hij ↦ (hEdge i j hij).2)

end Altafini

/-! ### Genericity of strongly regular spectra and generating diagonal parameters -/

section Genericity

private lemma dense_of_volume_compl_eq_zero {V : Type*} [Fintype V] {s : Set (V → ℝ)}
    (hs : volume sᶜ = 0) : Dense s := by
  rw [dense_iff_inter_open]; intro U hU hUne; by_contra h
  exact hU.measure_ne_zero volume hUne (measure_mono_null (Set.subset_compl_iff_disjoint_right.mpr
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))) hs)

private lemma volume_ker_linear_eq_zero {V : Type*} [Fintype V] (f : (V → ℝ) →ₗ[ℝ] ℝ)
    {e : V → ℝ} (he : f e ≠ 0) : volume {d : V → ℝ | f d = 0} = 0 := by
  have hker : {d : V → ℝ | f d = 0} = (LinearMap.ker f : Set (V → ℝ)) := by ext d; simp
  rw [hker]; exact Measure.addHaar_submodule volume (LinearMap.ker f) fun htop ↦
    he (LinearMap.mem_ker.mp (show e ∈ LinearMap.ker f from htop.symm ▸ trivial))

/-- The set of strongly regular vectors `d : V → ℝ` is open in `V → ℝ`. -/
theorem isOpen_setOf_isStronglyRegular {V : Type*} [Finite V] :
    IsOpen {d : V → ℝ | IsStronglyRegular d} := by
  have heq : {d : V → ℝ | IsStronglyRegular d} =
      (⋂ p : {p : V × V // p.1 ≠ p.2}, {d : V → ℝ | d p.val.1 ≠ d p.val.2}) ∩
      (⋂ q : {q : (V × V) × (V × V) // q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2},
        {d : V → ℝ | d q.val.1.1 - d q.val.1.2 ≠ d q.val.2.1 - d q.val.2.2}) := by
    ext d; simp only [Set.mem_ofPred_eq, isStronglyRegular_iff, Set.mem_inter_iff, Set.mem_iInter,
      Subtype.forall, Prod.forall, ne_eq, Prod.mk.injEq]
    exact ⟨fun ⟨hi, hd⟩ ↦ ⟨fun _ _ h ↦ hi.ne h,
        fun i j k l ⟨h1, h2, h3⟩ h ↦ h3 (hd i j k l h1 h2 h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j h ↦ by by_contra hn; exact h1 i j hn h,
        fun i j k l hij hkl h ↦ by by_contra hn; exact h2 i j k l ⟨hij, hkl, hn⟩ h⟩⟩
  rw [heq]; exact (isOpen_iInter_of_finite fun p ↦ isOpen_ne_fun (continuous_apply p.val.1)
    (continuous_apply p.val.2)).inter (isOpen_iInter_of_finite fun q ↦ isOpen_ne_fun
      ((continuous_apply q.val.1.1).sub (continuous_apply q.val.1.2))
      ((continuous_apply q.val.2.1).sub (continuous_apply q.val.2.2)))

/-- The complement of the set of strongly regular vectors has Lebesgue measure zero. -/
theorem volume_compl_setOf_isStronglyRegular_eq_zero {V : Type*} [Fintype V] :
    volume {d : V → ℝ | IsStronglyRegular d}ᶜ = 0 := by
  classical
  have hsub : {d : V → ℝ | IsStronglyRegular d}ᶜ ⊆
      (⋃ p : {p : V × V // p.1 ≠ p.2}, {d : V → ℝ | d p.val.1 - d p.val.2 = 0}) ∪
      (⋃ q : {q : (V × V) × (V × V) // q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2},
        {d : V → ℝ | (d q.val.1.1 - d q.val.1.2) - (d q.val.2.1 - d q.val.2.2) = 0}) := by
    intro d hd; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isStronglyRegular_iff, not_and_or,
      Function.Injective, not_forall, Set.mem_union, Set.mem_iUnion, Subtype.exists, Prod.exists,
      ne_eq, Prod.mk.injEq] at hd ⊢
    rcases hd with ⟨i, j, hEq, hij⟩ | ⟨i, j, k, l, hij, hkl, hEq, hne⟩
    · exact Or.inl ⟨i, j, hij, sub_eq_zero.mpr hEq⟩
    · exact Or.inr ⟨i, j, k, l, ⟨hij, hkl, hne⟩, sub_eq_zero.mpr hEq⟩
  let pr (v : V) : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    (measure_iUnion_null fun ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, hij, hkl, hne⟩ ↦ ?_))
  · dsimp only at hij
    exact volume_ker_linear_eq_zero (pr i - pr j) (e := fun v ↦ if v = i then 1 else 0)
      (by simp [pr, Ne.symm hij])
  · dsimp only at hij hkl hne
    let f : (V → ℝ) →ₗ[ℝ] ℝ := (pr i - pr j) - (pr k - pr l)
    by_cases hik : i = k
    · subst hik; exact volume_ker_linear_eq_zero f (e := fun v ↦ if v = j then 1 else 0)
        (by simp [f, pr, show l ≠ j from fun h ↦ hne (Prod.ext rfl h.symm)])
    · exact volume_ker_linear_eq_zero f (e := fun v ↦ if v = i then 1 else 0)
        (by simp only [f, pr, LinearMap.sub_apply, LinearMap.proj_apply, ↓reduceIte, hij.symm,
          Ne.symm hik]; split_ifs <;> linarith)

/-- The set of strongly regular vectors `d : V → ℝ` is dense in `V → ℝ`. -/
theorem dense_setOf_isStronglyRegular {V : Type*} [Finite V] :
    Dense {d : V → ℝ | IsStronglyRegular d} := by
  let _ := Fintype.ofFinite V
  exact dense_of_volume_compl_eq_zero volume_compl_setOf_isStronglyRegular_eq_zero

private inductive LieWord : Type | genA | genB | bracket (l r : LieWord)

private noncomputable def diagSymmSpan {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (d : V → ℝ) : LieSubalgebra ℝ (Matrix V V ℂ) :=
  LieSubalgebra.lieSpan ℝ (Matrix V V ℂ)
    {Complex.I • tracelessProj (Matrix.diagonal fun i ↦ (d i : ℂ)),
     Complex.I • B.map (algebraMap ℝ ℂ)}

private noncomputable def evalWord {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (d : V → ℝ) : LieWord → Matrix V V ℂ
  | .genA => Complex.I • tracelessProj (Matrix.diagonal fun i ↦ (d i : ℂ))
  | .genB => Complex.I • B.map (algebraMap ℝ ℂ)
  | .bracket l r => ⁅evalWord B d l, evalWord B d r⁆

private lemma evalWord_mem_diagSymmSpan {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (d : V → ℝ) (w : LieWord) : evalWord B d w ∈ diagSymmSpan B d := by
  induction w with
  | genA | genB => exact LieSubalgebra.subset_lieSpan (by simp [evalWord])
  | bracket _ _ hl hr => exact LieSubalgebra.lie_mem _ hl hr

private lemma diagSymmSpan_le_span_range_evalWord {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (d : V → ℝ) :
    (diagSymmSpan B d).toSubmodule ≤ Submodule.span ℝ (Set.range (evalWord B d)) := by
  let S : Submodule ℝ (Matrix V V ℂ) := Submodule.span ℝ (Set.range (evalWord B d))
  have hlie : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := fun x hx y hy ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ ⁅x, y⁆ ∈ S) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [lie_add]; exact S.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [lie_smul]; exact S.smul_mem r ha) hy
    rintro _ ⟨w₂, rfl⟩
    exact Submodule.span_induction (p := fun x _ ↦ ⁅x, evalWord B d w₂⁆ ∈ S)
      (by rintro _ ⟨w₁, rfl⟩; exact Submodule.subset_span ⟨.bracket w₁ w₂, rfl⟩)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [add_lie]; exact S.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [smul_lie]; exact S.smul_mem r ha) hx
  exact (LieSubalgebra.lieSpan_le (K := ({ S with lie_mem' := fun hx hy ↦ hlie _ hx _ hy } :
      LieSubalgebra ℝ (Matrix V V ℂ)))).mpr fun _ hM ↦ hM.elim
    (fun h ↦ h ▸ Submodule.subset_span ⟨.genA, rfl⟩)
    (fun h ↦ h ▸ Submodule.subset_span ⟨.genB, rfl⟩)

private lemma continuous_evalWord {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (w : LieWord) : Continuous (fun d : V → ℝ ↦ evalWord B d w) := by
  induction w with
  | genA =>
    have hdiag : Continuous (fun d : V → ℝ ↦ Matrix.diagonal fun i ↦ (d i : ℂ)) :=
      continuous_matrix fun i j ↦ by
        by_cases hij : i = j <;> [subst hij; skip]
        · simp only [Matrix.diagonal_apply_eq]; fun_prop
        · simp [Matrix.diagonal_apply_ne _ hij, continuous_const]
    exact Continuous.const_smul (by
      simp_rw [tracelessProj_def]
      exact hdiag.sub ((hdiag.matrix_trace.div_const _).smul continuous_const)) Complex.I
  | genB => exact continuous_const
  | bracket l r hl hr =>
    change Continuous (fun d ↦ evalWord B d l * evalWord B d r - evalWord B d r * evalWord B d l)
    exact (hl.mul hr).sub (hr.mul hl)

/-- For a fixed symmetric zero-diagonal real matrix `B`, the set of diagonal vectors `d : V → ℝ`
for which `{i · tracelessProj(diag(d)), i · B}` generates `su V` is open in `V → ℝ`. -/
theorem isOpen_setOf_lieSpan_diag_symm_eq_su {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (hB_symm : Bᵀ = B) (hB_diag : ∀ i, B i i = 0) :
    IsOpen {d : V → ℝ |
      LieSubalgebra.lieSpan ℝ (Matrix V V ℂ)
        {Complex.I • tracelessProj (Matrix.diagonal fun i ↦ (d i : ℂ)),
         Complex.I • B.map (algebraMap ℝ ℂ)} = su V} := by
  classical
  change IsOpen {d : V → ℝ | diagSymmSpan B d = su V}
  have hL_le : ∀ d : V → ℝ, diagSymmSpan B d ≤ su V := fun d ↦
    LieSubalgebra.lieSpan_le.mpr fun _ hM ↦ hM.elim
      (fun h ↦ h ▸ I_smul_tracelessProj_diagonal_mem_su d)
      (fun h ↦ h ▸ I_smul_symm_map_mem_su hB_symm hB_diag)
  let evalSu : (V → ℝ) → LieWord → (su V).toSubmodule :=
    fun d w ↦ ⟨evalWord B d w, hL_le d (evalWord_mem_diagSymmSpan B d w)⟩
  have _ : FiniteDimensional ℝ (su V).toSubmodule :=
    Module.Finite.of_injective (su V).toSubmodule.subtype Subtype.val_injective
  let e := Module.finBasis ℝ (su V).toSubmodule
  have himg : ∀ {ι : Type} (d : V → ℝ) (g : ι → LieWord),
      Submodule.map (su V).toSubmodule.subtype (Submodule.span ℝ (Set.range (evalSu d ∘ g))) =
        Submodule.span ℝ (Set.range (evalWord B d ∘ g)) := fun _ _ ↦ by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [isOpen_iff_mem_nhds]; intro d₀ hd₀
  have hspan_top : Submodule.span ℝ (Set.range (evalSu d₀)) = ⊤ :=
    le_antisymm le_top fun x _ ↦ by
      have hxS : x.val ∈ Submodule.span ℝ (Set.range (evalWord B d₀ ∘ id)) :=
        diagSymmSpan_le_span_range_evalWord B d₀ (by
          change x.val ∈ diagSymmSpan B d₀; rw [hd₀]; exact x.property)
      rw [← himg d₀ id] at hxS; rcases hxS with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range (evalSu d₀))
  rw [hspan_top] at ht_span
  let b' : Module.Basis t ℝ (su V).toSubmodule := Module.Basis.mk ht_li (by simpa using ht_span.ge)
  have _ : Finite t := Module.Finite.finite_basis b'; let _ : Fintype t := Fintype.ofFinite t
  let eqv : Fin (Module.finrank ℝ (su V).toSubmodule) ≃ t :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b'])
  choose w hw using fun k ↦ ht_sub (eqv k).property
  let f : (V → ℝ) → ℝ := fun d ↦ e.det (fun k ↦ evalSu d (w k))
  have hf_cont : Continuous f := by
    rw [show f = fun d ↦ (Matrix.of fun i j ↦ e.equivFun (evalSu d (w j)) i).det by
      ext d; simp only [f, Module.Basis.det_apply]; rfl]
    exact (continuous_matrix fun i j ↦ (continuous_apply i).comp
      ((continuous_equivFun_basis e).comp
        (Continuous.subtype_mk (continuous_evalWord B (w j)) _))).matrix_det
  have hf_ne : f d₀ ≠ 0 := ((e.is_basis_iff_det).mp (by
    rw [show (fun k ↦ evalSu d₀ (w k)) = b' ∘ eqv from funext fun k ↦
      (hw k).trans (Module.Basis.mk_apply ht_li _ (eqv k)).symm]
    exact ⟨b'.linearIndependent.comp eqv eqv.injective, by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, b'.span_eq]⟩)).ne_zero
  refine mem_nhds_iff.mpr ⟨{d : V → ℝ | f d ≠ 0}, fun d hd ↦ ?_, isOpen_ne.preimage hf_cont, hf_ne⟩
  refine le_antisymm (hL_le d) fun A hA ↦ ?_
  have hA_span : A ∈ Submodule.span ℝ (Set.range (evalWord B d ∘ w)) := by
    rw [← himg d w]
    exact ⟨⟨A, hA⟩, ((e.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hd)).2.symm ▸
      Submodule.mem_top, rfl⟩
  exact Submodule.span_le.mpr
    (by rintro _ ⟨k, rfl⟩; exact evalWord_mem_diagSymmSpan B d (w k)) hA_span

/-- Under Altafini's hypotheses on `B`, the set of diagonal vectors `d : V → ℝ` generating `su V`
together with `B` is dense in `V → ℝ`. -/
theorem dense_setOf_lieSpan_diag_symm_eq_su {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB_symm : Bᵀ = B) (hB_diag : ∀ i, B i i = 0)
    (hB_conn : (supportGraph B).Connected) :
    Dense {d : V → ℝ |
      LieSubalgebra.lieSpan ℝ (Matrix V V ℂ)
        {Complex.I • tracelessProj (Matrix.diagonal fun i ↦ (d i : ℂ)),
         Complex.I • B.map (algebraMap ℝ ℂ)} = su V} :=
  dense_setOf_isStronglyRegular.mono fun _ hd ↦ lieSpan_diag_symm_eq_su hd hB_symm hB_diag hB_conn

/-- Under Altafini's hypotheses on `B`, the set of diagonal vectors `d : V → ℝ` failing to
generate `su V` together with `B` has Lebesgue measure zero. -/
theorem volume_compl_setOf_lieSpan_diag_symm_eq_su_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB_symm : Bᵀ = B) (hB_diag : ∀ i, B i i = 0)
    (hB_conn : (supportGraph B).Connected) :
    volume {d : V → ℝ |
      LieSubalgebra.lieSpan ℝ (Matrix V V ℂ)
        {Complex.I • tracelessProj (Matrix.diagonal fun i ↦ (d i : ℂ)),
         Complex.I • B.map (algebraMap ℝ ℂ)} = su V}ᶜ = 0 :=
  measure_mono_null
    (Set.compl_subset_compl.mpr fun _ hd ↦ lieSpan_diag_symm_eq_su hd hB_symm hB_diag hB_conn)
    volume_compl_setOf_isStronglyRegular_eq_zero

end Genericity

/-! ### Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- Symmetric zero-diagonal coupling matrix on `Fin 2` with unit off-diagonal entries. -/
def offDiagOneTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

theorem offDiagOneTwo_def :
    offDiagOneTwo = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by rfl

@[simp, grind =] theorem offDiagOneTwo_apply (i j : Fin 2) :
    offDiagOneTwo i j = if i = j then 0 else 1 := by rfl

/-- Concrete `Fin 2` strongly regular spectrum `i ↦ (i : ℝ)`. -/
theorem isStronglyRegular_fin_two_witness : IsStronglyRegular (fun i : Fin 2 ↦ (i : ℝ)) := by
  refine ⟨fun i j h ↦ ?_, fun i j k l hij hkl h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all <;> norm_num at h

/-- Concrete `Fin 2` witness that `offDiagOneTwo` and `i ↦ (i : ℝ)` generate `su (Fin 2)`. -/
theorem lieSpan_diag_symm_eq_su_fin_two :
    LieSubalgebra.lieSpan ℝ (Matrix (Fin 2) (Fin 2) ℂ)
      {Complex.I • tracelessProj (Matrix.diagonal fun i : Fin 2 ↦ ((i : ℝ) : ℂ)),
       Complex.I • offDiagOneTwo.map (algebraMap ℝ ℂ)} = su (Fin 2) := by
  refine lieSpan_diag_symm_eq_su isStronglyRegular_fin_two_witness
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun i ↦ by simp) ?_
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun w ↦ ?_⟩
  fin_cases w <;> [exact SimpleGraph.Reachable.refl 0; exact SimpleGraph.Adj.reachable (by simp)]

/-- Symmetric zero-diagonal path-graph adjacency matrix `0 — 1 — 2` on `Fin 3`. -/
def chainAdjThree : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

theorem chainAdjThree_def : chainAdjThree = Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by rfl

@[simp, grind =] theorem chainAdjThree_apply (i j : Fin 3) : chainAdjThree i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by rfl

/-- Concrete `Fin 3` strongly regular spectrum `(0, 1, 4)`. -/
theorem isStronglyRegular_fin_three_witness :
    IsStronglyRegular (fun i : Fin 3 ↦ ((i : ℕ) ^ 2 : ℝ)) := by
  refine ⟨fun i j h ↦ ?_, fun i j k l hij hkl h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all <;> norm_num at h

/-- Concrete `Fin 3` witness that `chainAdjThree` and `(0, 1, 4)` generate `su (Fin 3)`. -/
theorem lieSpan_diag_symm_eq_su_fin_three :
    LieSubalgebra.lieSpan ℝ (Matrix (Fin 3) (Fin 3) ℂ)
      {Complex.I • tracelessProj (Matrix.diagonal fun i : Fin 3 ↦ (((i : ℕ) ^ 2 : ℝ) : ℂ)),
       Complex.I • chainAdjThree.map (algebraMap ℝ ℂ)} = su (Fin 3) := by
  refine lieSpan_diag_symm_eq_su isStronglyRegular_fin_three_witness
    (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun i ↦ by fin_cases i <;> simp) ?_
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨1, fun w ↦ ?_⟩
  fin_cases w <;> [exact SimpleGraph.Adj.reachable (by simp);
    exact SimpleGraph.Reachable.refl 1; exact SimpleGraph.Adj.reachable (by simp)]

/-- Sharpness witness: `i ↦ (i : ℝ)` on `Fin 3` is injective yet fails to be strongly regular
because `1 - 0 = 2 - 1`. -/
theorem not_isStronglyRegular_fin_three_id : ¬IsStronglyRegular (fun i : Fin 3 ↦ (i : ℝ)) :=
  fun hd ↦ (by decide : (1 : Fin 3) ≠ 2) (hd.2 1 0 2 1 (by decide) (by decide) (by norm_num)).1

end Witnesses

end LieAlgebra.Unitary
