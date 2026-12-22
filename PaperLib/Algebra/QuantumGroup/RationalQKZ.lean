/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.RationalRMatrix
public import PaperLib.LinearAlgebra.QuantumInformation.SiteSwap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Quantum Knizhnik--Zamolodchikov Monodromy Operators

This module develops the Frenkel--Reshetikhin rational quantum Knizhnik--Zamolodchikov (qKZ)
monodromy operators associated with Yang's parametric rational $R$-matrix
`YangRMatrix.rMatrixParam` in an arbitrary associative unital $K$-algebra $A$ carrying a symmetric
group representation $\rho : \mathrm{Perm}(\mathrm{Fin}\,(N + 1)) \to A^\times$.

After developing ordered site products `particleProd` and proving the list-intertwining identity
from the Yang--Baxter equation, we construct the monodromy operators `monodromyOp` (with site $0$
acting as the impurity/boundary site and sites $1, \dots, N$ indexing the $N$ particles) and
prove the general-$N$ qKZ commutation relation `monodromyOp_comm`. We then formulate the
two-argument and shifted monodromy operators (`twoArgMonodromyOp`, `shiftedMonodromyOp`,
`leftShiftedMonodromyOp`), prove their equivalence with `monodromyOp` under additive spectral
shifts, establish the $N = 2$ algebraic converse `shiftedMonodromyOp_comm_imp_shift_eq`, and
specialize to the multi-qubit Hilbert space `QuantumInformation.QubitSpace` via
`QuantumInformation.sitePermHom` with concrete non-vacuity and sharpness witnesses.

## Main declarations

* `RationalQKZ.particleProd`: ordered product $\prod_{k \in L} R_{a, k+1}(s_k; \eta)$ along a
  list of particle indices, with `particleProd_def`, `particleProd_nil`, `particleProd_cons`,
  `particleProd_append`, `particleProd_congr`, `commute_rMatrixParam_particleProd`,
  `commute_particleProd_particleProd`, and `rMatrixParam_mul_particleProd_intertwine`.
* `RationalQKZ.hiList`, `RationalQKZ.loList`, `RationalQKZ.midList`: ordered index lists
  splitting $\mathrm{Fin}\,N$ around particle indices, with `hiList_eq_append_of_lt` and
  `loList_eq_append_of_lt`.
* `RationalQKZ.monodromyOp`, `RationalQKZ.monodromyOp_comm`: the rational qKZ monodromy operator
  and its general-$N$ commutation relation.
* `RationalQKZ.twoArgMonodromyOp`, `RationalQKZ.shiftedMonodromyOp`,
  `RationalQKZ.leftShiftedMonodromyOp`: two-argument and shifted monodromy realizations, their
  equivalence with `monodromyOp` (`shiftedMonodromyOp_eq_monodromyOp`,
  `leftShiftedMonodromyOp_eq_monodromyOp`), general-$N$ commutation (`shiftedMonodromyOp_comm`,
  `leftShiftedMonodromyOp_comm`), and the $N = 2$ converses (`twoArgMonodromyOp_comm_n_two_imp`,
  `shiftedMonodromyOp_comm_imp_shift_eq`, `leftShiftedMonodromyOp_comm_imp_shift_eq`).
* `RationalQKZ.swapElem_sitePermHom_ne_one`, `RationalQKZ.swapElem_sitePermHom_one_two_ne_one`,
  `RationalQKZ.monodromyOp_qubitSpace_comm`,
  `RationalQKZ.shiftedMonodromyOp_qubitSpace_three_comm_imp`,
  `RationalQKZ.leftShiftedMonodromyOp_qubitSpace_three_comm_imp`,
  `RationalQKZ.exists_qubitSpace_three_monodromy_witness`,
  `RationalQKZ.exists_qubitSpace_three_shifted_converse_witness`,
  `RationalQKZ.exists_qubitSpace_three_leftShifted_converse_witness`: multi-qubit specialization and
  concrete non-vacuity/sharpness witnesses on `QubitSpace 3`.

## References

* Parameshwar R. Pasnoori, *Beyond Integrability Preserving Renormalization-Group Protocol in
  Non-Hermitian Hamiltonians with Time-Dependent Interaction Strengths*, arXiv:2608.19519 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace RationalQKZ

/-! ### 1. Ordered Site Products and List Intertwining -/

section ParticleProd

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Ordered product $\prod_{k \in L} R_{a, k+1}(s_k; \eta)$ of parametric rational
$R$-matrices along a list $L$ of particle indices in $\mathrm{Fin}\,N$. -/
def particleProd {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (a : Fin (N + 1)) (s : Fin N → K) (L : List (Fin N)) : A :=
  (L.map fun k ↦ YangRMatrix.rMatrixParam ρ η a k.succ (s k)).prod

/-- Definitional formula for `RationalQKZ.particleProd`. -/
theorem particleProd_def {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (a : Fin (N + 1)) (s : Fin N → K) (L : List (Fin N)) :
    particleProd ρ η a s L =
      (L.map fun k ↦ YangRMatrix.rMatrixParam ρ η a k.succ (s k)).prod := by
  rfl

/-- Evaluating `particleProd` on the empty list yields `1`. -/
@[simp]
theorem particleProd_nil {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (a : Fin (N + 1)) (s : Fin N → K) :
    particleProd ρ η a s [] = 1 := by
  simp [particleProd_def]

/-- Evaluating `particleProd` on a cons cell splits off the head $R$-matrix on the left. -/
@[simp]
theorem particleProd_cons {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (a : Fin (N + 1)) (s : Fin N → K) (k : Fin N) (L : List (Fin N)) :
    particleProd ρ η a s (k :: L) =
      YangRMatrix.rMatrixParam ρ η a k.succ (s k) * particleProd ρ η a s L := by
  simp [particleProd_def]

/-- Concatenation of index lists corresponds to multiplication of ordered site products. -/
theorem particleProd_append {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (a : Fin (N + 1)) (s : Fin N → K) (L₁ L₂ : List (Fin N)) :
    particleProd ρ η a s (L₁ ++ L₂) =
      particleProd ρ η a s L₁ * particleProd ρ η a s L₂ := by
  simp [particleProd_def, List.map_append, List.prod_append]

/-- Two spectral functions agreeing on every index in $L$ produce equal ordered site
products. -/
theorem particleProd_congr {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (a : Fin (N + 1)) {s₁ s₂ : Fin N → K} {L : List (Fin N)}
    (hs : ∀ k ∈ L, s₁ k = s₂ k) :
    particleProd ρ η a s₁ L = particleProd ρ η a s₂ L := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [particleProd_cons]
    rw [hs k List.mem_cons_self, ih (fun l hl ↦ hs l (List.mem_cons_of_mem k hl))]

/-- A single $R$-matrix commutes with an ordered site product whenever its pair $\{a, b\}$ is
disjoint from $\{c\}$ and from every particle site $k + 1$ with $k \in L$. -/
theorem commute_rMatrixParam_particleProd {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ)
    (η u : K) {a b c : Fin (N + 1)} {s : Fin N → K} {L : List (Fin N)}
    (hac : a ≠ c) (hbc : b ≠ c) (hL : ∀ k ∈ L, a ≠ k.succ ∧ b ≠ k.succ) :
    Commute (YangRMatrix.rMatrixParam ρ η a b u) (particleProd ρ η c s L) := by
  induction L with
  | nil =>
    rw [particleProd_nil]
    exact Commute.one_right _
  | cons k L ih =>
    rw [particleProd_cons]
    have hk := hL k List.mem_cons_self
    refine Commute.mul_right ?_ (ih fun l hl ↦ hL l (List.mem_cons_of_mem k hl))
    exact YangRMatrix.rMatrixParam_comm_of_disjoint ρ η u (s k) hac hk.1 hbc hk.2

/-- Two ordered site products commute whenever their auxiliary sites $a \ne b$ and list supports
are mutually disjoint. -/
theorem commute_particleProd_particleProd {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ)
    (η : K) {a b : Fin (N + 1)} {s t : Fin N → K} {L₁ L₂ : List (Fin N)}
    (hab : a ≠ b) (h₁ : ∀ k ∈ L₁, b ≠ k.succ) (h₂ : ∀ l ∈ L₂, a ≠ l.succ)
    (hdisj : ∀ k ∈ L₁, ∀ l ∈ L₂, k ≠ l) :
    Commute (particleProd ρ η a s L₁) (particleProd ρ η b t L₂) := by
  induction L₁ with
  | nil =>
    rw [particleProd_nil]
    exact Commute.one_left _
  | cons k L₁ ih =>
    rw [particleProd_cons]
    refine Commute.mul_left ?_ (ih (fun m hm ↦ h₁ m (List.mem_cons_of_mem k hm))
      (fun m hm l hl ↦ hdisj m (List.mem_cons_of_mem k hm) l hl))
    refine commute_rMatrixParam_particleProd ρ η (s k) hab
      (h₁ k List.mem_cons_self).symm ?_
    intro l hl
    exact ⟨h₂ l hl, Fin.succ_inj.ne.mpr (hdisj k List.mem_cons_self l hl)⟩

/-- Fundamental list-intertwining lemma for `particleProd`: under $\beta_k = \alpha + \gamma_k$
along a duplicate-free list $L$ avoiding $\{i, j\}$, the $R$-matrix $R_{i+1, j+1}(\alpha; \eta)$
intertwines the ordered site products at auxiliary sites $i + 1$ and $j + 1$. -/
theorem rMatrixParam_mul_particleProd_intertwine {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) {η α : K} {i j : Fin N} (hij : i ≠ j)
    {β γ : Fin N → K} {L : List (Fin N)} (hL : L.Nodup) (hiL : i ∉ L) (hjL : j ∉ L)
    (hα : α + η ≠ 0) (hrel : ∀ k ∈ L, β k = α + γ k)
    (hβ : ∀ k ∈ L, β k + η ≠ 0) (hγ : ∀ k ∈ L, γ k + η ≠ 0) :
    YangRMatrix.rMatrixParam ρ η i.succ j.succ α *
        particleProd ρ η i.succ β L * particleProd ρ η j.succ γ L =
      particleProd ρ η j.succ γ L * particleProd ρ η i.succ β L *
        YangRMatrix.rMatrixParam ρ η i.succ j.succ α := by
  induction L with
  | nil => simp
  | cons k L ih =>
    rcases List.nodup_cons.mp hL with ⟨hkL, hL'⟩
    have hik : i ≠ k := fun h ↦ hiL (h ▸ List.mem_cons_self)
    have hjk : j ≠ k := fun h ↦ hjL (h ▸ List.mem_cons_self)
    have hiL' : i ∉ L := fun h ↦ hiL (List.mem_cons_of_mem k h)
    have hjL' : j ∉ L := fun h ↦ hjL (List.mem_cons_of_mem k h)
    have hαβγ : α + γ k = β k := (hrel k List.mem_cons_self).symm
    have hcomm1 : Commute (particleProd ρ η i.succ β L)
        (YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k)) := by
      refine (commute_rMatrixParam_particleProd ρ η (γ k) (Fin.succ_inj.ne.mpr hij.symm)
        (Fin.succ_inj.ne.mpr hik.symm) ?_).symm
      intro l hl
      exact ⟨Fin.succ_inj.ne.mpr (fun h ↦ hjL' (h ▸ hl)),
        Fin.succ_inj.ne.mpr (fun h ↦ hkL (h ▸ hl))⟩
    have hcomm2 : Commute (YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k))
        (particleProd ρ η j.succ γ L) := by
      refine commute_rMatrixParam_particleProd ρ η (β k) (Fin.succ_inj.ne.mpr hij)
        (Fin.succ_inj.ne.mpr hjk.symm) ?_
      intro l hl
      exact ⟨Fin.succ_inj.ne.mpr (fun h ↦ hiL' (h ▸ hl)),
        Fin.succ_inj.ne.mpr (fun h ↦ hkL (h ▸ hl))⟩
    have hybe : YangRMatrix.rMatrixParam ρ η i.succ j.succ α *
        YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) *
        YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k) =
      YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k) *
        YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) *
        YangRMatrix.rMatrixParam ρ η i.succ j.succ α := by
      rw [← hαβγ]
      exact YangRMatrix.rMatrixParam_ybe_add ρ (Fin.succ_inj.ne.mpr hij)
        (Fin.succ_inj.ne.mpr hik) (Fin.succ_inj.ne.mpr hjk) hα (hγ k List.mem_cons_self)
        (by rw [hαβγ]; exact hβ k List.mem_cons_self)
    have hih := ih hL' hiL' hjL'
      (fun l hl ↦ hrel l (List.mem_cons_of_mem k hl))
      (fun l hl ↦ hβ l (List.mem_cons_of_mem k hl))
      (fun l hl ↦ hγ l (List.mem_cons_of_mem k hl))
    rw [particleProd_cons, particleProd_cons]
    calc
      YangRMatrix.rMatrixParam ρ η i.succ j.succ α *
          (YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) * particleProd ρ η i.succ β L) *
          (YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k) * particleProd ρ η j.succ γ L)
        = YangRMatrix.rMatrixParam ρ η i.succ j.succ α *
            YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) *
            (particleProd ρ η i.succ β L * YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k)) *
            particleProd ρ η j.succ γ L := by simp only [mul_assoc]
      _ = (YangRMatrix.rMatrixParam ρ η i.succ j.succ α *
            YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) *
            YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k)) *
            particleProd ρ η i.succ β L * particleProd ρ η j.succ γ L := by
          rw [hcomm1.eq]; simp only [mul_assoc]
      _ = YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k) *
            YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) *
            (YangRMatrix.rMatrixParam ρ η i.succ j.succ α *
              particleProd ρ η i.succ β L * particleProd ρ η j.succ γ L) := by
          rw [hybe]; simp only [mul_assoc]
      _ = YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k) *
            (YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) * particleProd ρ η j.succ γ L) *
            particleProd ρ η i.succ β L *
            YangRMatrix.rMatrixParam ρ η i.succ j.succ α := by
          rw [hih]; simp only [mul_assoc]
      _ = (YangRMatrix.rMatrixParam ρ η j.succ k.succ (γ k) * particleProd ρ η j.succ γ L) *
            (YangRMatrix.rMatrixParam ρ η i.succ k.succ (β k) * particleProd ρ η i.succ β L) *
            YangRMatrix.rMatrixParam ρ η i.succ j.succ α := by
          rw [hcomm2.eq]; simp only [mul_assoc]

end ParticleProd

/-! ### 2. Monodromy Operators and the Frenkel--Reshetikhin Commutation Theorem -/

section IndexLists

/-- Strictly ascending list of particle indices $k \in \mathrm{Fin}\,N$ with $j < k$. -/
def hiList (N : ℕ) (j : Fin N) : List (Fin N) :=
  (List.finRange N).filter (fun k ↦ decide (j < k))

/-- Definitional formula for `RationalQKZ.hiList`. -/
theorem hiList_def (N : ℕ) (j : Fin N) :
    hiList N j = (List.finRange N).filter (fun k ↦ decide (j < k)) := by
  rfl

/-- Strictly ascending list of particle indices $k \in \mathrm{Fin}\,N$ with $k < j$. -/
def loList (N : ℕ) (j : Fin N) : List (Fin N) :=
  (List.finRange N).filter (fun k ↦ decide (k < j))

/-- Definitional formula for `RationalQKZ.loList`. -/
theorem loList_def (N : ℕ) (j : Fin N) :
    loList N j = (List.finRange N).filter (fun k ↦ decide (k < j)) := by
  rfl

/-- Strictly ascending list of particle indices $k \in \mathrm{Fin}\,N$ with $i < k < j$. -/
def midList (N : ℕ) (i j : Fin N) : List (Fin N) :=
  (List.finRange N).filter (fun k ↦ decide (i < k ∧ k < j))

/-- Definitional formula for `RationalQKZ.midList`. -/
theorem midList_def (N : ℕ) (i j : Fin N) :
    midList N i j = (List.finRange N).filter (fun k ↦ decide (i < k ∧ k < j)) := by
  rfl

/-- Membership characterization for `hiList`. -/
@[simp]
theorem mem_hiList {N : ℕ} {j k : Fin N} : k ∈ hiList N j ↔ j < k := by
  simp [hiList_def]

/-- Membership characterization for `loList`. -/
@[simp]
theorem mem_loList {N : ℕ} {j k : Fin N} : k ∈ loList N j ↔ k < j := by
  simp [loList_def]

/-- Membership characterization for `midList`. -/
@[simp]
theorem mem_midList {N : ℕ} {i j k : Fin N} : k ∈ midList N i j ↔ i < k ∧ k < j := by
  simp [midList_def]

/-- `hiList N j` is duplicate-free. -/
theorem nodup_hiList (N : ℕ) (j : Fin N) : (hiList N j).Nodup :=
  (List.nodup_finRange N).filter _

/-- `loList N j` is duplicate-free. -/
theorem nodup_loList (N : ℕ) (j : Fin N) : (loList N j).Nodup :=
  (List.nodup_finRange N).filter _

/-- `midList N i j` is duplicate-free. -/
theorem nodup_midList (N : ℕ) (i j : Fin N) : (midList N i j).Nodup :=
  (List.nodup_finRange N).filter _

private theorem pairwise_lt_finRange (N : ℕ) : (List.finRange N).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private theorem pairwise_filter_split {α : Type*} [LinearOrder α] {L : List α}
    (hL : L.Pairwise (· < ·)) (a : α) :
    L = L.filter (fun x ↦ decide (x < a)) ++ L.filter (fun x ↦ decide (a ≤ x)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hL with ⟨hx, hxs⟩
    by_cases hxa : x < a
    · simp only [List.filter_cons, decide_eq_true hxa, decide_eq_false (not_le.mpr hxa),
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (x :: ·) (ih hxs)
    · have hax : a ≤ x := le_of_not_gt hxa
      have h1 : xs.filter (fun y ↦ decide (y < a)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by
          simp [not_lt.mpr (le_trans hax (le_of_lt (hx y hy)))]
      have h2 : xs.filter (fun y ↦ decide (a ≤ y)) = xs :=
        List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (le_trans hax (le_of_lt (hx y hy)))
      simp [hxa, hax, h1, h2]

private theorem pairwise_filter_le_eq {α : Type*} [LinearOrder α] {L : List α}
    (hL : L.Pairwise (· < ·)) {a : α} (ha : a ∈ L) :
    L.filter (fun x ↦ decide (a ≤ x)) = [a] ++ L.filter (fun x ↦ decide (a < x)) := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hL with ⟨hx, hxs⟩
    rcases lt_trichotomy a x with hax | rfl | hxa
    · exfalso
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact lt_irrefl _ hax
      · exact absurd hax (lt_asymm (hx a hmem))
    · have h1 : xs.filter (fun y ↦ decide (a ≤ y)) = xs :=
        List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (le_of_lt (hx y hy))
      have h2 : xs.filter (fun y ↦ decide (a < y)) = xs :=
        List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (hx y hy)
      simp [h1, h2]
    · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (ne_of_gt hxa)
      simp only [List.filter_cons, decide_eq_false (not_le.mpr hxa),
        decide_eq_false (not_lt.mpr (le_of_lt hxa)), Bool.false_eq_true, ↓reduceIte]
      exact ih hxs ha_xs

/-- Index-splitting identity for `hiList`: when $i < j$,
$\mathrm{hiList}(i) = \mathrm{midList}(i, j) \mathbin{++} [j] \mathbin{++} \mathrm{hiList}(j)$. -/
theorem hiList_eq_append_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    hiList N i = midList N i j ++ [j] ++ hiList N j := by
  have hpair : (hiList N i).Pairwise (· < ·) := (pairwise_lt_finRange N).filter _
  have hj : j ∈ hiList N i := mem_hiList.mpr hij
  have hsplit := pairwise_filter_split hpair j
  have hge := pairwise_filter_le_eq hpair hj
  have hmid : (hiList N i).filter (fun k ↦ decide (k < j)) = midList N i j := by
    rw [hiList_def, midList_def, List.filter_filter]
    refine List.filter_congr fun k _ ↦ ?_
    simp [Bool.and_comm]
  have hhi : (hiList N i).filter (fun k ↦ decide (j < k)) = hiList N j := by
    rw [hiList_def, List.filter_filter]
    refine List.filter_congr fun k _ ↦ ?_
    by_cases hjk : j < k
    · simp [hjk, lt_trans hij hjk]
    · simp [hjk]
  rw [hge, hmid, hhi] at hsplit
  simpa only [List.append_assoc] using hsplit

/-- Index-splitting identity for `loList`: when $i < j$,
$\mathrm{loList}(j) = \mathrm{loList}(i) \mathbin{++} [i] \mathbin{++} \mathrm{midList}(i, j)$. -/
theorem loList_eq_append_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    loList N j = loList N i ++ [i] ++ midList N i j := by
  have hpair : (loList N j).Pairwise (· < ·) := (pairwise_lt_finRange N).filter _
  have hi : i ∈ loList N j := mem_loList.mpr hij
  have hsplit := pairwise_filter_split hpair i
  have hge := pairwise_filter_le_eq hpair hi
  have hlo : (loList N j).filter (fun k ↦ decide (k < i)) = loList N i := by
    rw [loList_def, List.filter_filter]
    refine List.filter_congr fun k _ ↦ ?_
    by_cases hki : k < i
    · simp [hki, lt_trans hki hij]
    · simp [hki]
  have hmid : (loList N j).filter (fun k ↦ decide (i < k)) = midList N i j := by
    rw [loList_def, midList_def, List.filter_filter]
    refine List.filter_congr fun k _ ↦ ?_
    simp
  rw [hge, hlo, hmid] at hsplit
  simpa only [List.append_assoc] using hsplit

end IndexLists

section Monodromy

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The Frenkel--Reshetikhin rational qKZ monodromy operator $M_j(u; u_0, \kappa)$ at particle
index $j \in \mathrm{Fin}\,N$, with site $0 \in \mathrm{Fin}\,(N + 1)$ acting as the
impurity/boundary site and sites $k + 1$ ($k \in \mathrm{Fin}\,N$) acting as the particle
sites. -/
def monodromyOp {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (u : Fin N → K) (u₀ κ : K) (j : Fin N) : A :=
  particleProd ρ η j.succ (fun k ↦ u j - u k - κ) (hiList N j) *
    YangRMatrix.rMatrixParam ρ η j.succ 0 (u j - u₀) *
    particleProd ρ η j.succ (fun k ↦ u j - u k) (loList N j)

/-- Definitional formula for `RationalQKZ.monodromyOp`. -/
theorem monodromyOp_def {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (u : Fin N → K) (u₀ κ : K) (j : Fin N) :
    monodromyOp ρ η u u₀ κ j =
      particleProd ρ η j.succ (fun k ↦ u j - u k - κ) (hiList N j) *
        YangRMatrix.rMatrixParam ρ η j.succ 0 (u j - u₀) *
        particleProd ρ η j.succ (fun k ↦ u j - u k) (loList N j) := by
  rfl

private theorem monodromyOp_comm_of_lt {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K) (u : Fin N → K) (u₀ κ : K)
    {i j : Fin N} (hij : i < j)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l + η ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l - κ + η ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l + κ + η ≠ 0)
    (hbdy : ∀ k : Fin N, u k - u₀ + η ≠ 0) :
    monodromyOp ρ η (Function.update u j (u j - κ)) u₀ κ i *
        monodromyOp ρ η u u₀ κ j =
      monodromyOp ρ η (Function.update u i (u i - κ)) u₀ κ j *
        monodromyOp ρ η u u₀ κ i := by
  have hij_ne : i ≠ j := ne_of_lt hij
  have hij_succ : i.succ ≠ j.succ := Fin.succ_inj.ne.mpr hij_ne
  have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
  let u' := Function.update u j (u j - κ)
  let u'' := Function.update u i (u i - κ)
  let Ai := particleProd ρ η i.succ (fun k ↦ u i - u k - κ) (midList N i j)
  let Bi := particleProd ρ η i.succ (fun k ↦ u i - u k - κ) (hiList N j)
  let Ci := particleProd ρ η i.succ (fun k ↦ u i - u k) (loList N i)
  let Di := YangRMatrix.rMatrixParam ρ η i.succ 0 (u i - u₀)
  let Aj := particleProd ρ η j.succ (fun k ↦ u j - u k) (midList N i j)
  let Bj := particleProd ρ η j.succ (fun k ↦ u j - u k - κ) (hiList N j)
  let Cj := particleProd ρ η j.succ (fun k ↦ u j - u k) (loList N i)
  let Dj := YangRMatrix.rMatrixParam ρ η j.succ 0 (u j - u₀)
  have hMi' : monodromyOp ρ η u' u₀ κ i =
      Ai * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) * Bi * Di * Ci := by
    rw [monodromyOp_def, hiList_eq_append_of_lt hij, particleProd_append, particleProd_append,
      particleProd_cons, particleProd_nil, mul_one]
    have hAi : particleProd ρ η i.succ (fun k ↦ u' i - u' k - κ) (midList N i j) = Ai := by
      refine particleProd_congr ρ η i.succ fun k hk ↦ ?_
      have hkj : k ≠ j := ne_of_lt (mem_midList.mp hk).2
      simp only [u', Function.update_of_ne hij_ne, Function.update_of_ne hkj]
    have hRj : u' i - u' j - κ = u i - u j := by
      simp only [u', Function.update_of_ne hij_ne, Function.update_self]
      ring
    have hBi : particleProd ρ η i.succ (fun k ↦ u' i - u' k - κ) (hiList N j) = Bi := by
      refine particleProd_congr ρ η i.succ fun k hk ↦ ?_
      have hkj : k ≠ j := ne_of_gt (mem_hiList.mp hk)
      simp only [u', Function.update_of_ne hij_ne, Function.update_of_ne hkj]
    have hDi : u' i - u₀ = u i - u₀ := by
      simp only [u', Function.update_of_ne hij_ne]
    have hCi : particleProd ρ η i.succ (fun k ↦ u' i - u' k) (loList N i) = Ci := by
      refine particleProd_congr ρ η i.succ fun k hk ↦ ?_
      have hkj : k ≠ j := ne_of_lt (lt_trans (mem_loList.mp hk) hij)
      simp only [u', Function.update_of_ne hij_ne, Function.update_of_ne hkj]
    rw [hAi, hRj, hBi, hDi, hCi]
  have hMj : monodromyOp ρ η u u₀ κ j =
      Bj * Dj * Cj * YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i) * Aj := by
    rw [monodromyOp_def, loList_eq_append_of_lt hij, particleProd_append, particleProd_append,
      particleProd_cons, particleProd_nil, mul_one]
    simp only [mul_assoc]; rfl
  have hMj'' : monodromyOp ρ η u'' u₀ κ j =
      Bj * Dj * Cj * YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i + κ) * Aj := by
    rw [monodromyOp_def, loList_eq_append_of_lt hij, particleProd_append, particleProd_append,
      particleProd_cons, particleProd_nil, mul_one]
    have hBj : particleProd ρ η j.succ (fun k ↦ u'' j - u'' k - κ) (hiList N j) = Bj := by
      refine particleProd_congr ρ η j.succ fun k hk ↦ ?_
      have hki : k ≠ i := ne_of_gt (lt_trans hij (mem_hiList.mp hk))
      simp only [u'', Function.update_of_ne hij_ne.symm, Function.update_of_ne hki]
    have hDj : u'' j - u₀ = u j - u₀ := by
      simp only [u'', Function.update_of_ne hij_ne.symm]
    have hCj : particleProd ρ η j.succ (fun k ↦ u'' j - u'' k) (loList N i) = Cj := by
      refine particleProd_congr ρ η j.succ fun k hk ↦ ?_
      have hki : k ≠ i := ne_of_lt (mem_loList.mp hk)
      simp only [u'', Function.update_of_ne hij_ne.symm, Function.update_of_ne hki]
    have hRi : u'' j - u'' i = u j - u i + κ := by
      simp only [u'', Function.update_of_ne hij_ne.symm, Function.update_self]
      ring
    have hAj : particleProd ρ η j.succ (fun k ↦ u'' j - u'' k) (midList N i j) = Aj := by
      refine particleProd_congr ρ η j.succ fun k hk ↦ ?_
      have hki : k ≠ i := ne_of_gt (mem_midList.mp hk).1
      simp only [u'', Function.update_of_ne hij_ne.symm, Function.update_of_ne hki]
    rw [hBj, hDj, hCj, hRi, hAj]
    simp only [mul_assoc]; rfl
  have hMi : monodromyOp ρ η u u₀ κ i =
      Ai * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) * Bi * Di * Ci := by
    rw [monodromyOp_def, hiList_eq_append_of_lt hij, particleProd_append, particleProd_append,
      particleProd_cons, particleProd_nil, mul_one]
  -- Step 1: commutation relations among disjoint blocks
  have hc_Di_Bj : Commute Di Bj :=
    commute_rMatrixParam_particleProd ρ η (u i - u₀) hij_succ hj0.symm fun k hk ↦
      ⟨Fin.succ_inj.ne.mpr (ne_of_lt (lt_trans hij (mem_hiList.mp hk))),
        (Fin.succ_ne_zero k).symm⟩
  have hc_Ci_Bj : Commute Ci Bj :=
    commute_particleProd_particleProd ρ η hij_succ
      (fun k hk ↦ Fin.succ_inj.ne.mpr (ne_of_gt (lt_trans (mem_loList.mp hk) hij)))
      (fun l hl ↦ Fin.succ_inj.ne.mpr (ne_of_lt (lt_trans hij (mem_hiList.mp hl))))
      (fun k hk l hl ↦ ne_of_lt (lt_trans (lt_trans (mem_loList.mp hk) hij) (mem_hiList.mp hl)))
  have hc_Ci_Dj : Commute Ci Dj :=
    (commute_rMatrixParam_particleProd ρ η (u j - u₀) hij_succ.symm hi0.symm fun k hk ↦
      ⟨Fin.succ_inj.ne.mpr (ne_of_gt (lt_trans (mem_loList.mp hk) hij)),
        (Fin.succ_ne_zero k).symm⟩).symm
  have hc_Ai_Bj : Commute Ai Bj :=
    commute_particleProd_particleProd ρ η hij_succ
      (fun k hk ↦ Fin.succ_inj.ne.mpr (ne_of_gt (mem_midList.mp hk).2))
      (fun l hl ↦ Fin.succ_inj.ne.mpr (ne_of_lt (lt_trans hij (mem_hiList.mp hl))))
      (fun k hk l hl ↦ ne_of_lt (lt_trans (mem_midList.mp hk).2 (mem_hiList.mp hl)))
  have hc_Ai_Dj : Commute Ai Dj :=
    (commute_rMatrixParam_particleProd ρ η (u j - u₀) hij_succ.symm hi0.symm fun k hk ↦
      ⟨Fin.succ_inj.ne.mpr (ne_of_gt (mem_midList.mp hk).2),
        (Fin.succ_ne_zero k).symm⟩).symm
  have hc_Bi_Dj : Commute Bi Dj :=
    (commute_rMatrixParam_particleProd ρ η (u j - u₀) hij_succ.symm hi0.symm fun k hk ↦
      ⟨Fin.succ_inj.ne.mpr (ne_of_lt (mem_hiList.mp hk)),
        (Fin.succ_ne_zero k).symm⟩).symm
  have hc_Ai_Cj : Commute Ai Cj :=
    commute_particleProd_particleProd ρ η hij_succ
      (fun k hk ↦ Fin.succ_inj.ne.mpr (ne_of_gt (mem_midList.mp hk).2))
      (fun l hl ↦ Fin.succ_inj.ne.mpr (ne_of_gt (mem_loList.mp hl)))
      (fun k hk l hl ↦ ne_of_gt (lt_trans (mem_loList.mp hl) (mem_midList.mp hk).1))
  have hc_Bi_Cj : Commute Bi Cj :=
    commute_particleProd_particleProd ρ η hij_succ
      (fun k hk ↦ Fin.succ_inj.ne.mpr (ne_of_lt (mem_hiList.mp hk)))
      (fun l hl ↦ Fin.succ_inj.ne.mpr (ne_of_gt (mem_loList.mp hl)))
      (fun k hk l hl ↦
        ne_of_gt (lt_trans (lt_trans (mem_loList.mp hl) hij) (mem_hiList.mp hk)))
  have hc_Di_Cj : Commute Di Cj :=
    commute_rMatrixParam_particleProd ρ η (u i - u₀) hij_succ hj0.symm fun k hk ↦
      ⟨Fin.succ_inj.ne.mpr (ne_of_gt (mem_loList.mp hk)), (Fin.succ_ne_zero k).symm⟩
  have hc_Bi_Aj : Commute Bi Aj :=
    commute_particleProd_particleProd ρ η hij_succ
      (fun k hk ↦ Fin.succ_inj.ne.mpr (ne_of_lt (mem_hiList.mp hk)))
      (fun l hl ↦ Fin.succ_inj.ne.mpr (ne_of_lt (mem_midList.mp hl).1))
      (fun k hk l hl ↦ ne_of_gt (lt_trans (mem_midList.mp hl).2 (mem_hiList.mp hk)))
  have hc_Di_Aj : Commute Di Aj :=
    commute_rMatrixParam_particleProd ρ η (u i - u₀) hij_succ hj0.symm fun k hk ↦
      ⟨Fin.succ_inj.ne.mpr (ne_of_lt (mem_midList.mp hk).1), (Fin.succ_ne_zero k).symm⟩
  have hc_Ci_Aj : Commute Ci Aj :=
    commute_particleProd_particleProd ρ η hij_succ
      (fun k hk ↦ Fin.succ_inj.ne.mpr (ne_of_gt (lt_trans (mem_loList.mp hk) hij)))
      (fun l hl ↦ Fin.succ_inj.ne.mpr (ne_of_lt (mem_midList.mp hl).1))
      (fun k hk l hl ↦ ne_of_lt (lt_trans (mem_loList.mp hk) (mem_midList.mp hl).1))
  -- Step 2: intertwine and boundary YBE steps
  have h_hi : YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) * Bi * Bj =
      Bj * Bi * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) := by
    refine rMatrixParam_mul_particleProd_intertwine ρ hij_ne (nodup_hiList N j)
      (fun h ↦ lt_irrefl _ (lt_trans hij (mem_hiList.mp h)))
      (fun h ↦ lt_irrefl _ (mem_hiList.mp h))
      (hdiff hij_ne) (fun k _ ↦ by ring) ?_ ?_
    · intro k hk
      exact hdiff_sub (ne_of_lt (lt_trans hij (mem_hiList.mp hk)))
    · intro k hk
      exact hdiff_sub (ne_of_lt (mem_hiList.mp hk))
  have h_bdy : YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) * Di * Dj =
      Dj * Di * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) := by
    have heq : (u i - u j) + (u j - u₀) = u i - u₀ := by ring
    have hy := YangRMatrix.rMatrixParam_ybe_add ρ hij_succ hi0 hj0
      (hdiff hij_ne) (hbdy j) (by rw [heq]; exact hbdy i)
    rwa [heq] at hy
  have h_lo : YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) * Ci * Cj =
      Cj * Ci * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) := by
    refine rMatrixParam_mul_particleProd_intertwine ρ hij_ne (nodup_loList N i)
      (fun h ↦ lt_irrefl _ (mem_loList.mp h))
      (fun h ↦ lt_irrefl _ (lt_trans (mem_loList.mp h) hij))
      (hdiff hij_ne) (fun k _ ↦ by ring) ?_ ?_
    · intro k hk
      exact hdiff (ne_of_gt (mem_loList.mp hk))
    · intro k hk
      exact hdiff (ne_of_gt (lt_trans (mem_loList.mp hk) hij))
  have h_unit1 : YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j) *
      YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i) = 1 := by
    rw [YangRMatrix.rMatrixParam_symm ρ η j.succ i.succ]
    have hneg : u j - u i = -(u i - u j) := by ring
    rw [hneg]
    exact YangRMatrix.rMatrixParam_unitarity ρ i.succ j.succ (hdiff hij_ne)
      (by rw [← hneg]; exact hdiff hij_ne.symm)
  have h_mid : Ai * Aj = YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i + κ) *
      Aj * Ai * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) := by
    have hinter : YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) * Ai * Aj =
        Aj * Ai * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) := by
      refine rMatrixParam_mul_particleProd_intertwine ρ hij_ne (nodup_midList N i j)
        (fun h ↦ lt_irrefl _ (mem_midList.mp h).1)
        (fun h ↦ lt_irrefl _ (mem_midList.mp h).2)
        (hdiff_sub hij_ne) (fun k _ ↦ by ring) ?_ ?_
      · intro k hk
        exact hdiff_sub (ne_of_lt (mem_midList.mp hk).1)
      · intro k hk
        exact hdiff (ne_of_gt (mem_midList.mp hk).2)
    have h_unit2 : YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i + κ) *
        YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) = 1 := by
      rw [YangRMatrix.rMatrixParam_symm ρ η j.succ i.succ]
      have hneg : u i - u j - κ = -(u j - u i + κ) := by ring
      rw [hneg]
      exact YangRMatrix.rMatrixParam_unitarity ρ i.succ j.succ (hdiff_add hij_ne.symm)
        (by rw [← hneg]; exact hdiff_sub hij_ne)
    calc
      Ai * Aj = 1 * (Ai * Aj) := (one_mul _).symm
      _ = (YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i + κ) *
            YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ)) * (Ai * Aj) := by
          rw [h_unit2]
      _ = YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i + κ) *
            (YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) * Ai * Aj) := by
          simp only [mul_assoc]
      _ = YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i + κ) *
            Aj * Ai * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) := by
          rw [hinter]; simp only [mul_assoc]
  -- Step 3: assemble LHS = RHS
  rw [hMi', hMj, hMj'', hMi]
  let Rij := YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j)
  let Rji := YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i)
  have h1 : Ai * Rij * Bi * Di * Ci * (Bj * Dj * Cj * Rji * Aj) =
      Ai * (Rij * Bi * Bj) * Di * Ci * Dj * Cj * Rji * Aj := by
    calc
      Ai * Rij * Bi * Di * Ci * (Bj * Dj * Cj * Rji * Aj)
        = Ai * Rij * Bi * (Di * (Ci * Bj)) * Dj * Cj * Rji * Aj := by
          simp only [mul_assoc]
      _ = Ai * Rij * Bi * ((Di * Bj) * Ci) * Dj * Cj * Rji * Aj := by
          rw [hc_Ci_Bj.eq]; simp only [mul_assoc]
      _ = Ai * (Rij * Bi * Bj) * Di * Ci * Dj * Cj * Rji * Aj := by
          rw [hc_Di_Bj.eq]; simp only [mul_assoc]
  have h2 : Ai * (Rij * Bi * Bj) * Di * Ci * Dj * Cj * Rji * Aj =
      Ai * Bj * Bi * (Rij * Di * Dj) * Ci * Cj * Rji * Aj := by
    rw [h_hi]; simp only [mul_assoc, hc_Ci_Dj.eq]; rfl
  have h3 : Ai * Bj * Bi * (Rij * Di * Dj) * Ci * Cj * Rji * Aj =
      Ai * Bj * Bi * Dj * Di * (Rij * Ci * Cj) * Rji * Aj := by
    rw [h_bdy]; simp only [mul_assoc]; rfl
  have h4 : Ai * Bj * Bi * Dj * Di * (Rij * Ci * Cj) * Rji * Aj =
      Ai * Bj * Bi * Dj * Di * Cj * Ci * Aj := by
    rw [h_lo]
    calc
      Ai * Bj * Bi * Dj * Di * (Cj * Ci * Rij) * Rji * Aj
        = Ai * Bj * Bi * Dj * Di * Cj * Ci * (Rij * Rji) * Aj := by
          simp only [mul_assoc]
      _ = Ai * Bj * Bi * Dj * Di * Cj * Ci * Aj := by
          rw [h_unit1, mul_one]
  have h5 : Ai * Bj * Bi * Dj * Di * Cj * Ci * Aj =
      Bj * Dj * Cj * (Ai * Aj) * Bi * Di * Ci := by
    calc
      Ai * Bj * Bi * Dj * Di * Cj * Ci * Aj
        = (Ai * Bj) * Bi * Dj * Di * Cj * Ci * Aj := by simp only [mul_assoc]
      _ = Bj * Ai * (Bi * Dj) * Di * Cj * Ci * Aj := by
          rw [hc_Ai_Bj.eq]; simp only [mul_assoc]
      _ = Bj * (Ai * Dj) * Bi * (Di * Cj) * Ci * Aj := by
          rw [hc_Bi_Dj.eq]; simp only [mul_assoc]
      _ = Bj * Dj * Ai * (Bi * Cj) * Di * Ci * Aj := by
          rw [hc_Ai_Dj.eq, hc_Di_Cj.eq]; simp only [mul_assoc]
      _ = Bj * Dj * (Ai * Cj) * Bi * Di * (Ci * Aj) := by
          rw [hc_Bi_Cj.eq]; simp only [mul_assoc]
      _ = Bj * Dj * Cj * Ai * Bi * (Di * Aj) * Ci := by
          rw [hc_Ai_Cj.eq, hc_Ci_Aj.eq]; simp only [mul_assoc]
      _ = Bj * Dj * Cj * Ai * (Bi * Aj) * Di * Ci := by
          rw [hc_Di_Aj.eq]; simp only [mul_assoc]
      _ = Bj * Dj * Cj * (Ai * Aj) * Bi * Di * Ci := by
          rw [hc_Bi_Aj.eq]; simp only [mul_assoc]
  calc
    Ai * Rij * Bi * Di * Ci * (Bj * Dj * Cj * Rji * Aj)
      = Bj * Dj * Cj * (Ai * Aj) * Bi * Di * Ci :=
        h1.trans (h2.trans (h3.trans (h4.trans h5)))
    _ = Bj * Dj * Cj * YangRMatrix.rMatrixParam ρ η j.succ i.succ (u j - u i + κ) *
          Aj * (Ai * YangRMatrix.rMatrixParam ρ η i.succ j.succ (u i - u j - κ) *
            Bi * Di * Ci) := by
        rw [h_mid]; simp only [mul_assoc]

/-- **Frenkel--Reshetikhin rational qKZ commutation theorem**: for all $N \in \mathbb{N}$ and
all particle indices $i, j \in \mathrm{Fin}\,N$, the shifted monodromy operators satisfy
$M_i(u - \kappa e_j) M_j(u) = M_j(u - \kappa e_i) M_i(u)$ whenever all denominator factors
are nonzero. -/
theorem monodromyOp_comm {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K) (u : Fin N → K) (u₀ κ : K)
    (i j : Fin N)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l + η ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l - κ + η ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l + κ + η ≠ 0)
    (hbdy : ∀ k : Fin N, u k - u₀ + η ≠ 0) :
    monodromyOp ρ η (Function.update u j (u j - κ)) u₀ κ i *
        monodromyOp ρ η u u₀ κ j =
      monodromyOp ρ η (Function.update u i (u i - κ)) u₀ κ j *
        monodromyOp ρ η u u₀ κ i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact monodromyOp_comm_of_lt ρ η u u₀ κ hij hdiff hdiff_sub hdiff_add hbdy
  · rfl
  · exact (monodromyOp_comm_of_lt ρ η u u₀ κ hji hdiff hdiff_sub hdiff_add hbdy).symm

end Monodromy

/-! ### 3. Two-Argument Monodromy, Shifted Spectral Realizations, and the $N = 2$ Converse -/

section ShiftedAndConverse

variable {K A X : Type*} [Field K] [Ring A] [Algebra K A]

/-- General two-argument monodromy operator with left-factor spectral kernel $f : X \to X \to K$
and boundary/right spectral map $g : X \to K$. -/
def twoArgMonodromyOp {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (f : X → X → K) (g : X → K) (z : Fin N → X) (u₀ : K) (j : Fin N) : A :=
  particleProd ρ η j.succ (fun k ↦ f (z j) (z k)) (hiList N j) *
    YangRMatrix.rMatrixParam ρ η j.succ 0 (g (z j) - u₀) *
    particleProd ρ η j.succ (fun k ↦ g (z j) - g (z k)) (loList N j)

/-- Definitional formula for `RationalQKZ.twoArgMonodromyOp`. -/
theorem twoArgMonodromyOp_def {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (f : X → X → K) (g : X → K) (z : Fin N → X) (u₀ : K) (j : Fin N) :
    twoArgMonodromyOp ρ η f g z u₀ j =
      particleProd ρ η j.succ (fun k ↦ f (z j) (z k)) (hiList N j) *
        YangRMatrix.rMatrixParam ρ η j.succ 0 (g (z j) - u₀) *
        particleProd ρ η j.succ (fun k ↦ g (z j) - g (z k)) (loList N j) := by
  rfl

/-- Right-shifted qKZ monodromy operator with left factors $g(z_j) - g(\sigma(z_k))$. -/
def shiftedMonodromyOp {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift : X → X) (z : Fin N → X) (u₀ : K) (j : Fin N) : A :=
  particleProd ρ η j.succ (fun k ↦ g (z j) - g (shift (z k))) (hiList N j) *
    YangRMatrix.rMatrixParam ρ η j.succ 0 (g (z j) - u₀) *
    particleProd ρ η j.succ (fun k ↦ g (z j) - g (z k)) (loList N j)

/-- Definitional formula for `RationalQKZ.shiftedMonodromyOp`. -/
theorem shiftedMonodromyOp_def {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift : X → X) (z : Fin N → X) (u₀ : K) (j : Fin N) :
    shiftedMonodromyOp ρ η g shift z u₀ j =
      particleProd ρ η j.succ (fun k ↦ g (z j) - g (shift (z k))) (hiList N j) *
        YangRMatrix.rMatrixParam ρ η j.succ 0 (g (z j) - u₀) *
        particleProd ρ η j.succ (fun k ↦ g (z j) - g (z k)) (loList N j) := by
  rfl

/-- Left-shifted qKZ monodromy operator with left factors $g(\sigma^{-1}(z_j)) - g(z_k)$. -/
def leftShiftedMonodromyOp {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift_inv : X → X) (z : Fin N → X) (u₀ : K) (j : Fin N) : A :=
  particleProd ρ η j.succ (fun k ↦ g (shift_inv (z j)) - g (z k)) (hiList N j) *
    YangRMatrix.rMatrixParam ρ η j.succ 0 (g (z j) - u₀) *
    particleProd ρ η j.succ (fun k ↦ g (z j) - g (z k)) (loList N j)

/-- Definitional formula for `RationalQKZ.leftShiftedMonodromyOp`. -/
theorem leftShiftedMonodromyOp_def {N : ℕ} (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift_inv : X → X) (z : Fin N → X) (u₀ : K) (j : Fin N) :
    leftShiftedMonodromyOp ρ η g shift_inv z u₀ j =
      particleProd ρ η j.succ (fun k ↦ g (shift_inv (z j)) - g (z k)) (hiList N j) *
        YangRMatrix.rMatrixParam ρ η j.succ 0 (g (z j) - u₀) *
        particleProd ρ η j.succ (fun k ↦ g (z j) - g (z k)) (loList N j) := by
  rfl

/-- Representation of `shiftedMonodromyOp` as a `twoArgMonodromyOp`. -/
theorem shiftedMonodromyOp_eq_twoArgMonodromyOp {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift : X → X) (z : Fin N → X) (u₀ : K) (j : Fin N) :
    shiftedMonodromyOp ρ η g shift z u₀ j =
      twoArgMonodromyOp ρ η (fun x y ↦ g x - g (shift y)) g z u₀ j := by
  rfl

/-- Representation of `leftShiftedMonodromyOp` as a `twoArgMonodromyOp`. -/
theorem leftShiftedMonodromyOp_eq_twoArgMonodromyOp {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift_inv : X → X) (z : Fin N → X) (u₀ : K) (j : Fin N) :
    leftShiftedMonodromyOp ρ η g shift_inv z u₀ j =
      twoArgMonodromyOp ρ η (fun x y ↦ g (shift_inv x) - g y) g z u₀ j := by
  rfl

/-- Representation of `monodromyOp` as a `twoArgMonodromyOp`. -/
theorem monodromyOp_eq_twoArgMonodromyOp {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (u : Fin N → K) (u₀ κ : K) (j : Fin N) :
    monodromyOp ρ η u u₀ κ j =
      twoArgMonodromyOp ρ η (fun x y ↦ x - y - κ) id u u₀ j := by
  rfl

/-- Equivalence of `shiftedMonodromyOp` with `monodromyOp` when $g(\sigma(x)) = g(x) + \kappa$. -/
theorem shiftedMonodromyOp_eq_monodromyOp {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift : X → X) (z : Fin N → X) (u₀ κ : K) (j : Fin N)
    (hshift : ∀ x, g (shift x) = g x + κ) :
    shiftedMonodromyOp ρ η g shift z u₀ j =
      monodromyOp ρ η (fun k ↦ g (z k)) u₀ κ j := by
  rw [shiftedMonodromyOp_def, monodromyOp_def]
  congr 2
  refine particleProd_congr ρ η j.succ fun k _ ↦ ?_
  rw [hshift (z k)]
  ring

/-- Equivalence of `leftShiftedMonodromyOp` with `monodromyOp` when
$g(\sigma^{-1}(x)) = g(x) - \kappa$. -/
theorem leftShiftedMonodromyOp_eq_monodromyOp {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift_inv : X → X) (z : Fin N → X) (u₀ κ : K) (j : Fin N)
    (hshift_inv : ∀ x, g (shift_inv x) = g x - κ) :
    leftShiftedMonodromyOp ρ η g shift_inv z u₀ j =
      monodromyOp ρ η (fun k ↦ g (z k)) u₀ κ j := by
  rw [leftShiftedMonodromyOp_def, monodromyOp_def]
  congr 2
  refine particleProd_congr ρ η j.succ fun k _ ↦ ?_
  rw [hshift_inv (z j)]
  ring

/-- Equality between the right-shifted and left-shifted monodromy operators under additive shifts
$g(\sigma(x)) = g(x) + \kappa$ and $g(\sigma^{-1}(x)) = g(x) - \kappa$. -/
theorem shiftedMonodromyOp_eq_leftShiftedMonodromyOp {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift shift_inv : X → X) (z : Fin N → X) (u₀ κ : K) (j : Fin N)
    (hshift : ∀ x, g (shift x) = g x + κ)
    (hshift_inv : ∀ x, g (shift_inv x) = g x - κ) :
    shiftedMonodromyOp ρ η g shift z u₀ j =
      leftShiftedMonodromyOp ρ η g shift_inv z u₀ j := by
  rw [shiftedMonodromyOp_eq_monodromyOp ρ η g shift z u₀ κ j hshift,
    leftShiftedMonodromyOp_eq_monodromyOp ρ η g shift_inv z u₀ κ j hshift_inv]

private lemma comp_update_shift_inv {N : ℕ} (g : X → K) (shift_inv : X → X)
    (z : Fin N → X) (j : Fin N) (κ : K) (hshift_inv : ∀ x, g (shift_inv x) = g x - κ) :
    (fun k ↦ g (Function.update z j (shift_inv (z j)) k)) =
      Function.update (fun k ↦ g (z k)) j (g (z j) - κ) := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [hshift_inv]
  · simp [hkj]

/-- General-$N$ qKZ commutation for `shiftedMonodromyOp` whenever
$g(\sigma(x)) = g(x) + \kappa$ and $g(\sigma^{-1}(x)) = g(x) - \kappa$. -/
theorem shiftedMonodromyOp_comm {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift shift_inv : X → X) (z : Fin N → X) (u₀ κ : K) (i j : Fin N)
    (hshift : ∀ x, g (shift x) = g x + κ)
    (hshift_inv : ∀ x, g (shift_inv x) = g x - κ)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) + η ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) - κ + η ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) + κ + η ≠ 0)
    (hbdy : ∀ k : Fin N, g (z k) - u₀ + η ≠ 0) :
    shiftedMonodromyOp ρ η g shift (Function.update z j (shift_inv (z j))) u₀ i *
        shiftedMonodromyOp ρ η g shift z u₀ j =
      shiftedMonodromyOp ρ η g shift (Function.update z i (shift_inv (z i))) u₀ j *
        shiftedMonodromyOp ρ η g shift z u₀ i := by
  simp only [shiftedMonodromyOp_eq_monodromyOp ρ η g shift _ u₀ κ _ hshift,
    comp_update_shift_inv g shift_inv z _ κ hshift_inv]
  exact monodromyOp_comm ρ η (fun k ↦ g (z k)) u₀ κ i j hdiff hdiff_sub hdiff_add hbdy

/-- General-$N$ qKZ commutation for `leftShiftedMonodromyOp` whenever
$g(\sigma^{-1}(x)) = g(x) - \kappa$. -/
theorem leftShiftedMonodromyOp_comm {N : ℕ}
    (ρ : Equiv.Perm (Fin (N + 1)) →* Aˣ) (η : K)
    (g : X → K) (shift_inv : X → X) (z : Fin N → X) (u₀ κ : K) (i j : Fin N)
    (hshift_inv : ∀ x, g (shift_inv x) = g x - κ)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) + η ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) - κ + η ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l → g (z k) - g (z l) + κ + η ≠ 0)
    (hbdy : ∀ k : Fin N, g (z k) - u₀ + η ≠ 0) :
    leftShiftedMonodromyOp ρ η g shift_inv (Function.update z j (shift_inv (z j))) u₀ i *
        leftShiftedMonodromyOp ρ η g shift_inv z u₀ j =
      leftShiftedMonodromyOp ρ η g shift_inv (Function.update z i (shift_inv (z i))) u₀ j *
        leftShiftedMonodromyOp ρ η g shift_inv z u₀ i := by
  simp only [leftShiftedMonodromyOp_eq_monodromyOp ρ η g shift_inv _ u₀ κ _ hshift_inv,
    comp_update_shift_inv g shift_inv z _ κ hshift_inv]
  exact monodromyOp_comm ρ η (fun k ↦ g (z k)) u₀ κ i j hdiff hdiff_sub hdiff_add hbdy

private lemma hiList_two_zero : hiList 2 0 = [1] := by decide

private lemma loList_two_zero : loList 2 0 = [] := by decide

private lemma hiList_two_one : hiList 2 1 = [] := by decide

private lemma loList_two_one : loList 2 1 = [0] := by decide

/-- Two-particle ($N = 2$) algebraic converse for `twoArgMonodromyOp`: when $P_{12} \ne 1$ and
$\eta \ne 0$, commutation at $(i, j) = (0, 1)$ together with the normalization
$f(z_0, z'_1) = g(z_0) - g(z_1)$ at a non-singular configuration forces
$f(z_0, z_1) = g(z'_0) - g(z_1)$. -/
theorem twoArgMonodromyOp_comm_n_two_imp
    (ρ : Equiv.Perm (Fin 3) →* Aˣ) {η : K}
    (f : X → X → K) (g : X → K) (z : Fin 2 → X) (z₀' z₁' : X) (u₀ : K)
    (hP : YangRMatrix.swapElem ρ 1 2 ≠ 1) (hη : η ≠ 0)
    (hmatch : f (z 0) z₁' = g (z 0) - g (z 1))
    (h01 : g (z 0) - g (z 1) + η ≠ 0)
    (h10 : g (z 1) - g (z 0) + η ≠ 0)
    (h0b : g (z 0) - u₀ + η ≠ 0) (h0b' : -(g (z 0) - u₀) + η ≠ 0)
    (h1b : g (z 1) - u₀ + η ≠ 0) (h1b' : -(g (z 1) - u₀) + η ≠ 0)
    (h10' : g (z 1) - g z₀' + η ≠ 0) (hf01 : f (z 0) (z 1) + η ≠ 0)
    (hcomm :
      twoArgMonodromyOp ρ η f g (Function.update z 1 z₁') u₀ 0 *
          twoArgMonodromyOp ρ η f g z u₀ 1 =
        twoArgMonodromyOp ρ η f g (Function.update z 0 z₀') u₀ 1 *
          twoArgMonodromyOp ρ η f g z u₀ 0) :
    f (z 0) (z 1) = g z₀' - g (z 1) := by
  have h1 : twoArgMonodromyOp ρ η f g (Function.update z 1 z₁') u₀ 0 =
      YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
        YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
    rw [twoArgMonodromyOp_def, hiList_two_zero, loList_two_zero, particleProd_cons,
      particleProd_nil, particleProd_nil, mul_one, mul_one]
    change YangRMatrix.rMatrixParam ρ η 1 2 (f (Function.update z 1 z₁' 0)
        (Function.update z 1 z₁' 1)) *
        YangRMatrix.rMatrixParam ρ η 1 0 (g (Function.update z 1 z₁' 0) - u₀) = _
    simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, hmatch]
  have h2 : twoArgMonodromyOp ρ η f g z u₀ 1 =
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
        YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0)) := by
    rw [twoArgMonodromyOp_def, hiList_two_one, loList_two_one, particleProd_nil, particleProd_cons,
      particleProd_nil, one_mul, mul_one]
    rfl
  have h3 : twoArgMonodromyOp ρ η f g (Function.update z 0 z₀') u₀ 1 =
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
        YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g z₀') := by
    rw [twoArgMonodromyOp_def, hiList_two_one, loList_two_one, particleProd_nil, particleProd_cons,
      particleProd_nil, one_mul, mul_one]
    change YangRMatrix.rMatrixParam ρ η 2 0 (g (Function.update z 0 z₀' 1) - u₀) *
        YangRMatrix.rMatrixParam ρ η 2 1
          (g (Function.update z 0 z₀' 1) - g (Function.update z 0 z₀' 0)) = _
    simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]
  have h4 : twoArgMonodromyOp ρ η f g z u₀ 0 =
      YangRMatrix.rMatrixParam ρ η 1 2 (f (z 0) (z 1)) *
        YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
    rw [twoArgMonodromyOp_def, hiList_two_zero, loList_two_zero, particleProd_cons,
      particleProd_nil, particleProd_nil, mul_one, mul_one]
    rfl
  rw [h1, h2, h3, h4] at hcomm
  have hybe : YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
      YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) =
    YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
      YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
      YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) := by
    have heq : (g (z 0) - g (z 1)) + (g (z 1) - u₀) = g (z 0) - u₀ := by ring
    have hy := YangRMatrix.rMatrixParam_ybe_add ρ (a := (1 : Fin 3)) (b := 2) (c := 0)
      (by decide) (by decide) (by decide) h01 h1b (by rw [heq]; exact h0b)
    rwa [heq] at hy
  have hunit : YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
      YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0)) = 1 := by
    rw [YangRMatrix.rMatrixParam_symm ρ η (2 : Fin 3) 1]
    have hneg : g (z 1) - g (z 0) = -(g (z 0) - g (z 1)) := by ring
    rw [hneg]
    exact YangRMatrix.rMatrixParam_unitarity ρ (1 : Fin 3) 2 h01 (by rw [← hneg]; exact h10)
  have hlhs : YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
      YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
      (YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
        YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0))) =
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
        YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
    calc
      YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
          YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
          (YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
            YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0)))
        = (YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
            YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
            YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀)) *
            YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0)) := by
          simp only [mul_assoc]
      _ = YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
            YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
            (YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
              YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0))) := by
          rw [hybe]; simp only [mul_assoc]
      _ = YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
            YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
          rw [hunit, mul_one]
  rw [hlhs] at hcomm
  have u20 : IsUnit (YangRMatrix.rMatrixParam ρ η (2 : Fin 3) 0 (g (z 1) - u₀)) :=
    YangRMatrix.rMatrixParam_isUnit ρ (2 : Fin 3) 0 h1b h1b'
  have u10 : IsUnit (YangRMatrix.rMatrixParam ρ η (1 : Fin 3) 0 (g (z 0) - u₀)) :=
    YangRMatrix.rMatrixParam_isUnit ρ (1 : Fin 3) 0 h0b h0b'
  have hmid : YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
      (1 * YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀)) =
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
        (YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g z₀') *
          YangRMatrix.rMatrixParam ρ η 1 2 (f (z 0) (z 1)) *
          YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀)) := by
    simpa only [one_mul, mul_assoc] using hcomm
  have hcanc := u10.mul_right_cancel (u20.mul_left_cancel hmid)
  have hprod : YangRMatrix.rMatrixParam ρ η (1 : Fin 3) 2 (g (z 1) - g z₀') *
      YangRMatrix.rMatrixParam ρ η (1 : Fin 3) 2 (f (z 0) (z 1)) = 1 := by
    rw [← YangRMatrix.rMatrixParam_symm ρ η (2 : Fin 3) 1]
    exact hcanc.symm
  have hsum := (YangRMatrix.rMatrixParam_mul_eq_one_iff ρ hP hη h10' hf01).mp hprod
  exact eq_sub_of_add_eq (by linear_combination hsum)

/-- **Two-particle ($N = 2$) converse to rational qKZ commutation**: when $P_{12} \ne 1$,
$\eta \ne 0$, and $g(\sigma(\sigma^{-1}(z_1))) = g(z_1)$, commutation of `shiftedMonodromyOp`
at $(0, 1)$ on a non-singular configuration $(z_0, z_1)$ implies
$g(\sigma(z_1)) - g(z_1) = g(z_0) - g(\sigma^{-1}(z_0))$. -/
theorem shiftedMonodromyOp_comm_imp_shift_eq
    (ρ : Equiv.Perm (Fin 3) →* Aˣ) {η : K}
    (g : X → K) (shift shift_inv : X → X) (z : Fin 2 → X) (u₀ : K)
    (hP : YangRMatrix.swapElem ρ 1 2 ≠ 1) (hη : η ≠ 0)
    (hinv : g (shift (shift_inv (z 1))) = g (z 1))
    (h01 : g (z 0) - g (z 1) + η ≠ 0)
    (h10 : g (z 1) - g (z 0) + η ≠ 0)
    (h0b : g (z 0) - u₀ + η ≠ 0) (h0b' : -(g (z 0) - u₀) + η ≠ 0)
    (h1b : g (z 1) - u₀ + η ≠ 0) (h1b' : -(g (z 1) - u₀) + η ≠ 0)
    (h10' : g (z 1) - g (shift_inv (z 0)) + η ≠ 0)
    (h01' : g (z 0) - g (shift (z 1)) + η ≠ 0)
    (hcomm :
      shiftedMonodromyOp ρ η g shift (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          shiftedMonodromyOp ρ η g shift z u₀ 1 =
        shiftedMonodromyOp ρ η g shift (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          shiftedMonodromyOp ρ η g shift z u₀ 0) :
    g (shift (z 1)) - g (z 1) = g (z 0) - g (shift_inv (z 0)) := by
  have himp := twoArgMonodromyOp_comm_n_two_imp ρ (fun x y ↦ g x - g (shift y)) g z
    (shift_inv (z 0)) (shift_inv (z 1)) u₀ hP hη (by rw [hinv])
    h01 h10 h0b h0b' h1b h1b' h10' h01' hcomm
  exact sub_eq_sub_iff_add_eq_add.mpr (by linear_combination -himp)

/-- **Two-particle ($N = 2$) converse to left-shifted rational qKZ commutation**: when
$P_{12} \ne 1$ and $\eta \ne 0$, commutation of `leftShiftedMonodromyOp` at $(0, 1)$ on a
non-singular configuration $(z_0, z_1)$ implies
$g(z_0) - g(\sigma^{-1}(z_0)) = g(z_1) - g(\sigma^{-1}(z_1))$ without assuming any prior shift
identity on $g$. -/
theorem leftShiftedMonodromyOp_comm_imp_shift_eq
    (ρ : Equiv.Perm (Fin 3) →* Aˣ) {η : K}
    (g : X → K) (shift_inv : X → X) (z : Fin 2 → X) (u₀ : K)
    (hP : YangRMatrix.swapElem ρ 1 2 ≠ 1) (hη : η ≠ 0)
    (h01 : g (z 0) - g (z 1) + η ≠ 0)
    (h10 : g (z 1) - g (z 0) + η ≠ 0)
    (h0b : g (z 0) - u₀ + η ≠ 0) (h0b' : -(g (z 0) - u₀) + η ≠ 0)
    (h1b : g (z 1) - u₀ + η ≠ 0) (h1b' : -(g (z 1) - u₀) + η ≠ 0)
    (h10' : g (z 1) - g (shift_inv (z 0)) + η ≠ 0)
    (h01' : g (shift_inv (z 0)) - g (z 1) + η ≠ 0)
    (h01_tau : g (shift_inv (z 0)) - g (shift_inv (z 1)) + η ≠ 0)
    (hcomm :
      leftShiftedMonodromyOp ρ η g shift_inv (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          leftShiftedMonodromyOp ρ η g shift_inv z u₀ 1 =
        leftShiftedMonodromyOp ρ η g shift_inv (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          leftShiftedMonodromyOp ρ η g shift_inv z u₀ 0) :
    g (z 0) - g (shift_inv (z 0)) = g (z 1) - g (shift_inv (z 1)) := by
  have h1 :
      leftShiftedMonodromyOp ρ η g shift_inv (Function.update z 1 (shift_inv (z 1))) u₀ 0 =
        YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) *
          YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
    rw [leftShiftedMonodromyOp_def, hiList_two_zero, loList_two_zero, particleProd_cons,
      particleProd_nil, particleProd_nil, mul_one, mul_one]
    change YangRMatrix.rMatrixParam ρ η 1 2
        (g (shift_inv (Function.update z 1 (shift_inv (z 1)) 0)) -
          g (Function.update z 1 (shift_inv (z 1)) 1)) *
        YangRMatrix.rMatrixParam ρ η 1 0 (g (Function.update z 1 (shift_inv (z 1)) 0) - u₀) = _
    simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
  have h2 : leftShiftedMonodromyOp ρ η g shift_inv z u₀ 1 =
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
        YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0)) := by
    rw [leftShiftedMonodromyOp_def, hiList_two_one, loList_two_one, particleProd_nil,
      particleProd_cons, particleProd_nil, one_mul, mul_one]
    rfl
  have h3 :
      leftShiftedMonodromyOp ρ η g shift_inv (Function.update z 0 (shift_inv (z 0))) u₀ 1 =
        YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
          YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (shift_inv (z 0))) := by
    rw [leftShiftedMonodromyOp_def, hiList_two_one, loList_two_one, particleProd_nil,
      particleProd_cons, particleProd_nil, one_mul, mul_one]
    change YangRMatrix.rMatrixParam ρ η 2 0
        (g (Function.update z 0 (shift_inv (z 0)) 1) - u₀) *
        YangRMatrix.rMatrixParam ρ η 2 1
          (g (Function.update z 0 (shift_inv (z 0)) 1) -
            g (Function.update z 0 (shift_inv (z 0)) 0)) = _
    simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]
  have h4 : leftShiftedMonodromyOp ρ η g shift_inv z u₀ 0 =
      YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (z 1)) *
        YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
    rw [leftShiftedMonodromyOp_def, hiList_two_zero, loList_two_zero, particleProd_cons,
      particleProd_nil, particleProd_nil, mul_one, mul_one]
    rfl
  rw [h1, h2, h3, h4] at hcomm
  have hunit_rhs :
      YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (shift_inv (z 0))) *
        YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (z 1)) = 1 := by
    rw [YangRMatrix.rMatrixParam_symm ρ η (2 : Fin 3) 1]
    have hneg : g (shift_inv (z 0)) - g (z 1) = -(g (z 1) - g (shift_inv (z 0))) := by ring
    rw [hneg]
    exact YangRMatrix.rMatrixParam_unitarity ρ (1 : Fin 3) 2 h10' (by rw [← hneg]; exact h01')
  have hrhs :
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
          YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (shift_inv (z 0))) *
          (YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (z 1)) *
            YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀)) =
        YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
          YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
    calc
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
          YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (shift_inv (z 0))) *
          (YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (z 1)) *
            YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀))
        = YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
            (YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (shift_inv (z 0))) *
              YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (z 1))) *
            YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
          simp only [mul_assoc]
      _ = YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
            YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) := by
          rw [hunit_rhs, mul_one]
  rw [hrhs] at hcomm
  have hunit_lhs :
      YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0)) *
        YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) = 1 := by
    rw [YangRMatrix.rMatrixParam_symm ρ η (2 : Fin 3) 1]
    have hneg : g (z 0) - g (z 1) = -(g (z 1) - g (z 0)) := by ring
    rw [hneg]
    exact YangRMatrix.rMatrixParam_unitarity ρ (1 : Fin 3) 2 h10 (by rw [← hneg]; exact h01)
  have hybe : YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
      YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) =
    YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
      YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
      YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) := by
    have heq : (g (z 0) - g (z 1)) + (g (z 1) - u₀) = g (z 0) - u₀ := by ring
    have hy := YangRMatrix.rMatrixParam_ybe_add ρ (a := (1 : Fin 3)) (b := 2) (c := 0)
      (by decide) (by decide) (by decide) h01 h1b (by rw [heq]; exact h0b)
    rwa [heq] at hy
  have hmulR := congrArg (· * YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1))) hcomm
  have hlhs' :
      YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) *
          YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
          (YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
            YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0))) *
          YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) =
        YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) *
          (YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
            YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀)) := by
    calc
      YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) *
          YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
          (YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
            YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0))) *
          YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1))
        = YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) *
            (YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
              YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀)) *
            (YangRMatrix.rMatrixParam ρ η 2 1 (g (z 1) - g (z 0)) *
              YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1))) := by
          simp only [mul_assoc]
      _ = YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) *
            (YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
              YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀)) := by
          rw [hunit_lhs, mul_one]
  have hrhs' :
      YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀) *
          YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
          YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) =
        YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) *
          (YangRMatrix.rMatrixParam ρ η 1 0 (g (z 0) - u₀) *
            YangRMatrix.rMatrixParam ρ η 2 0 (g (z 1) - u₀)) := by
    rw [← hybe, mul_assoc]
  rw [hlhs', hrhs'] at hmulR
  have u20 : IsUnit (YangRMatrix.rMatrixParam ρ η (2 : Fin 3) 0 (g (z 1) - u₀)) :=
    YangRMatrix.rMatrixParam_isUnit ρ (2 : Fin 3) 0 h1b h1b'
  have u10 : IsUnit (YangRMatrix.rMatrixParam ρ η (1 : Fin 3) 0 (g (z 0) - u₀)) :=
    YangRMatrix.rMatrixParam_isUnit ρ (1 : Fin 3) 0 h0b h0b'
  have h12_eq :
      YangRMatrix.rMatrixParam ρ η 1 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) =
        YangRMatrix.rMatrixParam ρ η 1 2 (g (z 0) - g (z 1)) :=
    (u10.mul u20).mul_right_cancel hmulR
  have hprod :
      YangRMatrix.rMatrixParam ρ η (1 : Fin 3) 2 (g (shift_inv (z 0)) - g (shift_inv (z 1))) *
        YangRMatrix.rMatrixParam ρ η (1 : Fin 3) 2 (g (z 1) - g (z 0)) = 1 := by
    rw [h12_eq]
    have hneg : g (z 1) - g (z 0) = -(g (z 0) - g (z 1)) := by ring
    rw [hneg]
    exact YangRMatrix.rMatrixParam_unitarity ρ (1 : Fin 3) 2 h01 (by rw [← hneg]; exact h10)
  have hsum := (YangRMatrix.rMatrixParam_mul_eq_one_iff ρ hP hη h01_tau h10).mp hprod
  linear_combination -hsum

end ShiftedAndConverse

/-! ### 4. Multi-Qubit Specialization and Non-Vacuity Witnesses -/

section QubitSpaceSpecialization

open QuantumInformation

/-- On `QubitSpace n`, `YangRMatrix.swapElem (sitePermHom n) a b` coincides with the qubit
site-swap operator `QuantumInformation.siteSwapOp a b`. -/
theorem swapElem_sitePermHom_eq_siteSwapOp {n : ℕ} (a b : Fin n) :
    YangRMatrix.swapElem (sitePermHom n) a b = siteSwapOp a b := by
  rw [YangRMatrix.swapElem_def, coe_sitePermHom_apply, ← siteSwapOp_def]

/-- For distinct qubit sites $a \ne b$, `YangRMatrix.swapElem (sitePermHom n) a b` is distinct
from the identity operator. -/
theorem swapElem_sitePermHom_ne_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    YangRMatrix.swapElem (sitePermHom n) a b ≠ 1 := by
  rw [swapElem_sitePermHom_eq_siteSwapOp]
  exact siteSwapOp_ne_id hab

/-- For $N \ge 2$, the site-swap operator $P_{12}$ on `QubitSpace (N + 1)` is distinct from the
identity operator. -/
theorem swapElem_sitePermHom_one_two_ne_one {N : ℕ} (hN : 2 ≤ N) :
    YangRMatrix.swapElem (sitePermHom (N + 1)) 1 2 ≠ 1 := by
  refine swapElem_sitePermHom_ne_one ?_
  intro h
  have hv := congrArg Fin.val h
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by
    change 1 % (N + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : ((2 : Fin (N + 1)) : ℕ) = 2 := by
    change 2 % (N + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  omega

/-- Specialization of the general-$N$ rational qKZ commutation theorem to `QubitSpace (N + 1)`. -/
theorem monodromyOp_qubitSpace_comm {N : ℕ} (η : ℂ) (u : Fin N → ℂ) (u₀ κ : ℂ)
    (i j : Fin N)
    (hdiff : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l + η ≠ 0)
    (hdiff_sub : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l - κ + η ≠ 0)
    (hdiff_add : ∀ ⦃k l : Fin N⦄, k ≠ l → u k - u l + κ + η ≠ 0)
    (hbdy : ∀ k : Fin N, u k - u₀ + η ≠ 0) :
    monodromyOp (sitePermHom (N + 1)) η (Function.update u j (u j - κ)) u₀ κ i *
        monodromyOp (sitePermHom (N + 1)) η u u₀ κ j =
      monodromyOp (sitePermHom (N + 1)) η (Function.update u i (u i - κ)) u₀ κ j *
        monodromyOp (sitePermHom (N + 1)) η u u₀ κ i :=
  monodromyOp_comm (sitePermHom (N + 1)) η u u₀ κ i j hdiff hdiff_sub hdiff_add hbdy

/-- Specialization of the $N = 2$ converse to `QubitSpace 3`, where $P_{12} \ne 1$ holds
unconditionally. -/
theorem shiftedMonodromyOp_qubitSpace_three_comm_imp {X : Type*} {η : ℂ}
    (g : X → ℂ) (shift shift_inv : X → X) (z : Fin 2 → X) (u₀ : ℂ) (hη : η ≠ 0)
    (hinv : g (shift (shift_inv (z 1))) = g (z 1))
    (h01 : g (z 0) - g (z 1) + η ≠ 0)
    (h10 : g (z 1) - g (z 0) + η ≠ 0)
    (h0b : g (z 0) - u₀ + η ≠ 0) (h0b' : -(g (z 0) - u₀) + η ≠ 0)
    (h1b : g (z 1) - u₀ + η ≠ 0) (h1b' : -(g (z 1) - u₀) + η ≠ 0)
    (h10' : g (z 1) - g (shift_inv (z 0)) + η ≠ 0)
    (h01' : g (z 0) - g (shift (z 1)) + η ≠ 0)
    (hcomm :
      shiftedMonodromyOp (sitePermHom 3) η g shift
          (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          shiftedMonodromyOp (sitePermHom 3) η g shift z u₀ 1 =
        shiftedMonodromyOp (sitePermHom 3) η g shift
          (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          shiftedMonodromyOp (sitePermHom 3) η g shift z u₀ 0) :
    g (shift (z 1)) - g (z 1) = g (z 0) - g (shift_inv (z 0)) :=
  shiftedMonodromyOp_comm_imp_shift_eq (sitePermHom 3) g shift shift_inv z u₀
    (swapElem_sitePermHom_one_two_ne_one (le_refl 2)) hη hinv
    h01 h10 h0b h0b' h1b h1b' h10' h01' hcomm

/-- Specialization of the left-shifted $N = 2$ converse to `QubitSpace 3`, where
$P_{12} \ne 1$ holds unconditionally. -/
theorem leftShiftedMonodromyOp_qubitSpace_three_comm_imp {X : Type*} {η : ℂ}
    (g : X → ℂ) (shift_inv : X → X) (z : Fin 2 → X) (u₀ : ℂ) (hη : η ≠ 0)
    (h01 : g (z 0) - g (z 1) + η ≠ 0)
    (h10 : g (z 1) - g (z 0) + η ≠ 0)
    (h0b : g (z 0) - u₀ + η ≠ 0) (h0b' : -(g (z 0) - u₀) + η ≠ 0)
    (h1b : g (z 1) - u₀ + η ≠ 0) (h1b' : -(g (z 1) - u₀) + η ≠ 0)
    (h10' : g (z 1) - g (shift_inv (z 0)) + η ≠ 0)
    (h01' : g (shift_inv (z 0)) - g (z 1) + η ≠ 0)
    (h01_tau : g (shift_inv (z 0)) - g (shift_inv (z 1)) + η ≠ 0)
    (hcomm :
      leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv
          (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv z u₀ 1 =
        leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv
          (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv z u₀ 0) :
    g (z 0) - g (shift_inv (z 0)) = g (z 1) - g (shift_inv (z 1)) :=
  leftShiftedMonodromyOp_comm_imp_shift_eq (sitePermHom 3) g shift_inv z u₀
    (swapElem_sitePermHom_one_two_ne_one (le_refl 2)) hη
    h01 h10 h0b h0b' h1b h1b' h10' h01' h01_tau hcomm

/-- Non-vacuity witness on `QubitSpace 3` ($N = 2$): there exist nontrivial spectral parameters
satisfying all non-singularity hypotheses and qKZ commutation, with $M_0 \ne 1$ and
$P_{12} \ne 1$. -/
theorem exists_qubitSpace_three_monodromy_witness :
    ∃ (u : Fin 2 → ℂ) (u₀ κ η : ℂ),
      YangRMatrix.swapElem (sitePermHom 3) 1 2 ≠ 1 ∧
      monodromyOp (sitePermHom 3) η u u₀ κ 0 ≠ 1 ∧
      monodromyOp (sitePermHom 3) η (Function.update u 1 (u 1 - κ)) u₀ κ 0 *
          monodromyOp (sitePermHom 3) η u u₀ κ 1 =
        monodromyOp (sitePermHom 3) η (Function.update u 0 (u 0 - κ)) u₀ κ 1 *
          monodromyOp (sitePermHom 3) η u u₀ κ 0 := by
  refine ⟨![3, 7], 0, 2, 1, swapElem_sitePermHom_one_two_ne_one (le_refl 2), ?_, ?_⟩
  · intro h
    have hket := congrArg (fun T : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 ↦
      (T (ket ![true, false, false])).ofLp ![false, false, true]) h
    have hs0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have hs1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [monodromyOp_def, hiList_two_zero, loList_two_zero, particleProd_cons, particleProd_nil,
      particleProd_nil, mul_one, mul_one, hs0, hs1] at hket
    simp only [YangRMatrix.rMatrixParam_def, swapElem_sitePermHom_eq_siteSwapOp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
      siteSwapOp_ket] at hket
    have hs10 : (fun k : Fin 3 ↦ ![true, false, false] (Equiv.swap 1 0 k)) =
        ![false, true, false] := by
      funext k; fin_cases k <;> rfl
    have hs12_a : (fun k : Fin 3 ↦ ![true, false, false] (Equiv.swap 1 2 k)) =
        ![true, false, false] := by
      funext k; fin_cases k <;> rfl
    have hs12_b : (fun k : Fin 3 ↦ ![false, true, false] (Equiv.swap 1 2 k)) =
        ![false, false, true] := by
      funext k; fin_cases k <;> rfl
    rw [hs10] at hket
    simp only [map_smul, map_add, siteSwapOp_ket, hs12_a, hs12_b, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, ket_apply] at hket
    have hd1 : (![false, false, true] = ![true, false, false]) = False := by decide
    have hd2 : (![false, false, true] = ![false, true, false]) = False := by decide
    simp only [hd1, hd2, ↓reduceIte] at hket
    norm_num at hket
  · refine monodromyOp_qubitSpace_comm (1 : ℂ) ![3, 7] 0 2 0 1 ?_ ?_ ?_ ?_
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k; fin_cases k <;> norm_num

/-- Non-vacuity and sharpness witnesses for the $N = 2$ converse on `QubitSpace 3`:
1. On integer-shifted linear spectral parameters, all non-singularity and commutation conditions
   hold and the converse recovers the constant step.
2. On a quadratic spectral function $g(x) = x^2$ with exact inverse shifts $\sigma(x) = x + 1$
   and $\sigma^{-1}(x) = x - 1$, all non-singularity conditions hold yet commutation fails. -/
theorem exists_qubitSpace_three_shifted_converse_witness :
    (∃ (g : ℤ → ℂ) (shift shift_inv : ℤ → ℤ) (z : Fin 2 → ℤ) (u₀ η : ℂ),
      η ≠ 0 ∧ (∀ x, shift (shift_inv x) = x) ∧
      shiftedMonodromyOp (sitePermHom 3) η g shift
          (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          shiftedMonodromyOp (sitePermHom 3) η g shift z u₀ 1 =
        shiftedMonodromyOp (sitePermHom 3) η g shift
          (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          shiftedMonodromyOp (sitePermHom 3) η g shift z u₀ 0 ∧
      g (shift (z 1)) - g (z 1) = g (z 0) - g (shift_inv (z 0))) ∧
    (∃ (g : ℂ → ℂ) (shift shift_inv : ℂ → ℂ) (z : Fin 2 → ℂ) (u₀ η : ℂ),
      η ≠ 0 ∧ (∀ x, shift (shift_inv x) = x) ∧
      shiftedMonodromyOp (sitePermHom 3) η g shift
          (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          shiftedMonodromyOp (sitePermHom 3) η g shift z u₀ 1 ≠
        shiftedMonodromyOp (sitePermHom 3) η g shift
          (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          shiftedMonodromyOp (sitePermHom 3) η g shift z u₀ 0) := by
  constructor
  · refine ⟨fun n ↦ (n : ℂ), fun n ↦ n + 2, fun n ↦ n - 2, ![3, 7], 0, 1,
      one_ne_zero, fun x ↦ by dsimp only; omega, ?_, by norm_num⟩
    refine shiftedMonodromyOp_comm (sitePermHom 3) (1 : ℂ) (fun n : ℤ ↦ (n : ℂ))
      (fun n ↦ n + 2) (fun n ↦ n - 2) ![3, 7] 0 (2 : ℂ) 0 1
      (fun x ↦ by push_cast; ring) (fun x ↦ by push_cast; ring) ?_ ?_ ?_ ?_
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k; fin_cases k <;> norm_num
  · refine ⟨fun x ↦ x ^ 2, fun x ↦ x + 1, fun x ↦ x - 1, ![5, 10], 0, 1,
      one_ne_zero, fun x ↦ by ring, ?_⟩
    intro hcomm
    have heq := shiftedMonodromyOp_qubitSpace_three_comm_imp (fun x : ℂ ↦ x ^ 2)
      (fun x ↦ x + 1) (fun x ↦ x - 1) ![5, 10] 0 one_ne_zero
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcomm
    norm_num at heq

/-- Non-vacuity and sharpness witnesses for the left-shifted $N = 2$ converse on `QubitSpace 3`:
1. On integer-shifted linear spectral parameters, `leftShiftedMonodromyOp` commutes and satisfies
   the constant-step identity.
2. On $g(x) = x^2$ with $\sigma^{-1}(x) = x - 1$, all non-singularity hypotheses hold yet
   `leftShiftedMonodromyOp` commutation fails. -/
theorem exists_qubitSpace_three_leftShifted_converse_witness :
    (∃ (g : ℤ → ℂ) (shift_inv : ℤ → ℤ) (z : Fin 2 → ℤ) (u₀ η : ℂ),
      η ≠ 0 ∧
      leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv
          (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv z u₀ 1 =
        leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv
          (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv z u₀ 0 ∧
      g (z 0) - g (shift_inv (z 0)) = g (z 1) - g (shift_inv (z 1))) ∧
    (∃ (g : ℂ → ℂ) (shift_inv : ℂ → ℂ) (z : Fin 2 → ℂ) (u₀ η : ℂ),
      η ≠ 0 ∧
      leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv
          (Function.update z 1 (shift_inv (z 1))) u₀ 0 *
          leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv z u₀ 1 ≠
        leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv
          (Function.update z 0 (shift_inv (z 0))) u₀ 1 *
          leftShiftedMonodromyOp (sitePermHom 3) η g shift_inv z u₀ 0) := by
  constructor
  · refine ⟨fun n ↦ (n : ℂ), fun n ↦ n - 2, ![3, 7], 0, 1, one_ne_zero, ?_, by norm_num⟩
    refine leftShiftedMonodromyOp_comm (sitePermHom 3) (1 : ℂ) (fun n : ℤ ↦ (n : ℂ))
      (fun n ↦ n - 2) ![3, 7] 0 (2 : ℂ) 0 1 (fun x ↦ by push_cast; ring) ?_ ?_ ?_ ?_
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all <;> norm_num
    · intro k; fin_cases k <;> norm_num
  · refine ⟨fun x ↦ x ^ 2, fun x ↦ x - 1, ![5, 10], 0, 1, one_ne_zero, ?_⟩
    intro hcomm
    have heq := leftShiftedMonodromyOp_qubitSpace_three_comm_imp (fun x : ℂ ↦ x ^ 2)
      (fun x ↦ x - 1) ![5, 10] 0 one_ne_zero
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcomm
    norm_num at heq

end QubitSpaceSpecialization

end RationalQKZ
