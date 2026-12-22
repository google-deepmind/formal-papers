module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.Data.Nat.Find

/-!
# O'Cinneide Relative Perturbation and Support-Preserving Sparse Truncation

This module develops three foundational tools for finite-state Markov chains:

1. **Support-preserving sparse reversible truncation** (`Matrix.sparseTrunc`): restricting a
   row-stochastic matrix $P$ to a symmetric edge relation $G$ while accumulating pruned off-diagonal
   mass onto the diagonal preserves row-stochasticity, detailed balance, irreducibility (when $G$
   is strongly connected on positive entries of $P$), and the unique stationary probability
   distribution.
2. **Rooted in-arborescences and the Markov Chain Tree Theorem** (`Matrix.IsInArborescence`,
   `Matrix.arborescenceWeight`, `Matrix.treeWeightSum`, `Matrix.isStationaryMeasure_treeWeightSum`):
   for every finite row-stochastic matrix $P$, the sum of weights of rooted in-arborescences
   $\tau_P(r)$ is a stationary measure of $P$ (proved via the Anantharam--Tsoucas functional-graph
   bijection), strictly positive for irreducible $P$, yielding the explicit stationary formula
   $\pi(r) = \tau_P(r) / \sum_s \tau_P(s)$.
3. **O'Cinneide's entrywise relative perturbation bound** (`Matrix.ocinneide_stationary_ratio_le`,
   `Matrix.ocinneide_stationary_max_ratio_le`): if two irreducible row-stochastic matrices $P, Q$
   have identical off-diagonal support and entrywise off-diagonal ratios bounded by $M \ge 1$, then
   every stationary probability ratio satisfies
   $\max\{\pi_Q(r)/\pi_P(r), \pi_P(r)/\pi_Q(r)\} \le M^{2(|S|-1)} \le M^{2|S|}$.

## Main declarations

* `Matrix.sparseTrunc`, `Matrix.isStochasticMatrix_sparseTrunc`,
  `Matrix.isReversibleMeasure_sparseTrunc`, `Matrix.isIrreducible_sparseTrunc`,
  `Matrix.isIrreducible_sparseTrunc_of_symm_connected`, `Matrix.sparseTrunc_unique_stationary`.
* `Matrix.pos_of_isIrreducible_isStationaryMeasure_isProbDist`,
  `Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist`.
* `Matrix.IsInArborescence`, `Matrix.arborescenceWeight`, `Matrix.treeWeightSum`,
  `Matrix.isStationaryMeasure_treeWeightSum`, `Matrix.treeWeightSum_pos_of_isIrreducible`,
  `Matrix.stationary_eq_treeWeightSum_div`.
* `Matrix.ocinneide_stationary_ratio_le`, `Matrix.ocinneide_stationary_ratio_le_symm`,
  `Matrix.ocinneide_stationary_max_ratio_le`,
  `Matrix.ocinneide_stationary_max_ratio_le_two_mul_card`,
  `Matrix.ocinneide_stationary_max_ratio_le_of_div`.
* Concrete `[Nontrivial]` witnesses on `Fin 2`:
  `Matrix.exists_isInArborescence_fin_two`, `Matrix.exists_not_isInArborescence_fin_two`,
  `Matrix.ocinneide_fin_two_sharp_witness`.

## References

* Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai, *Stochastic
  optimization: Glauber dynamics versus stochastic cellular automata*, arXiv:2211.06809 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Matrix

/-! ### 1. Support-preserving sparse reversible truncation -/

section SparseTrunc

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Support-preserving sparse truncation of a matrix $P$ onto a relation $G$: off-diagonal entries
outside $G$ are zeroed and their row mass is accumulated onto the diagonal. -/
def sparseTrunc (P : Matrix S S ℝ) (G : S → S → Prop) [DecidableRel G] : Matrix S S ℝ :=
  fun i j ↦
    if i = j then P i i + ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ ¬ G i k), P i k
    else if G i j then P i j else 0

lemma sparseTrunc_def (P : Matrix S S ℝ) (G : S → S → Prop) [DecidableRel G] :
    P.sparseTrunc G = fun i j ↦
      if i = j then P i i + ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ ¬ G i k), P i k
      else if G i j then P i j else 0 := rfl

@[simp, grind =]
lemma sparseTrunc_apply_of_ne (P : Matrix S S ℝ) (G : S → S → Prop) [DecidableRel G]
    {i j : S} (hij : i ≠ j) :
    P.sparseTrunc G i j = if G i j then P i j else 0 := by
  simp [sparseTrunc_def, hij]

@[simp, grind =]
lemma sparseTrunc_apply_diag (P : Matrix S S ℝ) (G : S → S → Prop) [DecidableRel G] (i : S) :
    P.sparseTrunc G i i = P i i + ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ ¬ G i k), P i k := by
  simp [sparseTrunc_def]

lemma sparseTrunc_nonneg {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (G : S → S → Prop)
    [DecidableRel G] (i j : S) : 0 ≤ P.sparseTrunc G i j := by
  by_cases hij : i = j
  · subst hij
    rw [sparseTrunc_apply_diag]
    exact add_nonneg (hP i i) (sum_nonneg fun k _ ↦ hP i k)
  · rw [sparseTrunc_apply_of_ne P G hij]
    split_ifs
    · exact hP i j
    · exact le_rfl

/-- Sparse truncation preserves row-stochasticity. -/
theorem isStochasticMatrix_sparseTrunc {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (G : S → S → Prop) [DecidableRel G] :
    IsStochasticMatrix (P.sparseTrunc G) := by
  refine ⟨sparseTrunc_nonneg hP.nonneg G, fun i ↦ ?_⟩
  rw [← add_sum_erase _ _ (mem_univ i), sparseTrunc_apply_diag]
  have hoff : ∑ j ∈ univ.erase i, P.sparseTrunc G i j =
      ∑ j ∈ univ.filter (fun k ↦ k ≠ i ∧ G i k), P i j := by
    calc ∑ j ∈ univ.erase i, P.sparseTrunc G i j
        = ∑ j ∈ univ.erase i, if G i j then P i j else 0 :=
          sum_congr rfl fun j hj ↦ sparseTrunc_apply_of_ne P G (ne_of_mem_erase hj).symm
      _ = ∑ j ∈ (univ.erase i).filter (fun k ↦ G i k), P i j := by
          rw [sum_filter]
      _ = ∑ j ∈ univ.filter (fun k ↦ k ≠ i ∧ G i k), P i j := by
          refine sum_congr ?_ fun _ _ ↦ rfl
          ext k
          simp [mem_erase, mem_filter]
  rw [hoff, add_assoc]
  have hpart : ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ ¬ G i k), P i k +
      ∑ k ∈ univ.filter (fun k ↦ k ≠ i ∧ G i k), P i k =
      ∑ k ∈ univ.erase i, P i k := by
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase]
      tauto
    · rw [disjoint_left]
      intro k hk1 hk2
      exact (mem_filter.mp hk1).2.2 (mem_filter.mp hk2).2.2
  rw [hpart, add_sum_erase _ _ (mem_univ i), hP.row_sum i]

/-- Sparse truncation onto a symmetric relation $G$ preserves detailed balance. -/
theorem isReversibleMeasure_sparseTrunc {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) {G : S → S → Prop} [DecidableRel G]
    (hGsymm : ∀ i j, G i j → G j i) :
    IsReversibleMeasure (P.sparseTrunc G) π := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · rw [sparseTrunc_apply_of_ne P G hij, sparseTrunc_apply_of_ne P G (Ne.symm hij)]
    by_cases hGij : G i j
    · have hGji : G j i := hGsymm i j hGij
      simp [hGij, hGji, hrev i j]
    · have hGji : ¬ G j i := fun h ↦ hGij (hGsymm j i h)
      simp [hGij, hGji]

private lemma sparseTrunc_pos_of_rel {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    {G : S → S → Prop} [DecidableRel G] (hpos : ∀ i j, G i j → 0 < P i j)
    {i j : S} (hGij : G i j) :
    0 < P.sparseTrunc G i j := by
  by_cases hij : i = j
  · subst hij
    rw [sparseTrunc_apply_diag]
    exact add_pos_of_pos_of_nonneg (hpos i i hGij) (sum_nonneg fun k _ ↦ hP i k)
  · rw [sparseTrunc_apply_of_ne P G hij, ite_eq_left_iff.mpr fun h ↦ absurd hGij h]
    exact hpos i j hGij

private lemma pow_apply_pos_of_path {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {m : ℕ} (k : Fin (m + 1) → S)
    (hstep : ∀ t : Fin m, 0 < A (k t.castSucc) (k t.succ)) :
    0 < (A ^ m) (k 0) (k (Fin.last m)) := by
  induction m with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k' : Fin (m + 1) → S := fun t ↦ k t.castSucc
    have hk' : 0 < (A ^ m) (k' 0) (k' (Fin.last m)) :=
      ih k' fun t ↦ by simpa [k'] using hstep t.castSucc
    have hlast : 0 < A (k' (Fin.last m)) (k (Fin.last (m + 1))) := by
      simpa [k', Fin.succ_last] using hstep (Fin.last m)
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (pow_apply_nonneg hA m _ z) (hA z _))
      ⟨k' (Fin.last m), mem_univ _, mul_pos hk' hlast⟩

/-- If $G$ is strongly connected and $P_{ij} > 0$ on $G$, then `P.sparseTrunc G` is irreducible. -/
theorem isIrreducible_sparseTrunc {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {G : S → S → Prop} [DecidableRel G]
    (hpos : ∀ i j, G i j → 0 < P i j)
    (hconn : ∀ i j : S, ∃ m : ℕ, 0 < m ∧ ∃ k : Fin (m + 1) → S,
      k 0 = i ∧ k (Fin.last m) = j ∧ ∀ t : Fin m, G (k t.castSucc) (k t.succ)) :
    (P.sparseTrunc G).IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ P.sparseTrunc G i j := sparseTrunc_nonneg hP.nonneg G
  rw [isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  obtain ⟨m, hm, k, hk0, hkm, hstep⟩ := hconn i j
  refine ⟨m, hm, ?_⟩
  have h := pow_apply_pos_of_path hnn k (fun t ↦ sparseTrunc_pos_of_rel hP.nonneg hpos (hstep t))
  rwa [hk0, hkm] at h

/-- If $G$ is reflexive and connected with $P_{ij} > 0$ on $G$, then `P.sparseTrunc G` is
irreducible. -/
theorem isIrreducible_sparseTrunc_of_symm_connected {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {G : S → S → Prop} [DecidableRel G]
    (hGrefl : ∀ i, G i i)
    (hpos : ∀ i j, G i j → 0 < P i j)
    (hconn : ∀ i j : S, ∃ m : ℕ, ∃ k : Fin (m + 1) → S,
      k 0 = i ∧ k (Fin.last m) = j ∧ ∀ t : Fin m, G (k t.castSucc) (k t.succ)) :
    (P.sparseTrunc G).IsIrreducible := by
  refine isIrreducible_sparseTrunc hP hpos fun i j ↦ ?_
  obtain ⟨m, k, hk0, hkm, hstep⟩ := hconn i j
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hij : i = j := hk0.symm.trans hkm
    subst hij
    refine ⟨1, Nat.one_pos, fun _ ↦ i, rfl, rfl, fun _ ↦ hGrefl i⟩
  · exact ⟨m, hm, k, hk0, hkm, hstep⟩

end SparseTrunc

/-! ### 2. Strict positivity and uniqueness of stationary distributions for irreducible chains -/

section StationaryUniqueness

variable {S : Type*} [Fintype S]

/-- Every stationary probability distribution of an irreducible real matrix is strictly positive. -/
theorem pos_of_isIrreducible_isStationaryMeasure_isProbDist {P : Matrix S S ℝ} {π : S → ℝ}
    (hIrr : P.IsIrreducible) (hstat : IsStationaryMeasure P π) (hprob : IsProbDist π) (x : S) :
    0 < π x := by
  have hne : π ≠ 0 := by
    intro h0
    have hsum := hprob.sum_eq_one
    simp [h0] at hsum
  have hmul : Pᵀ *ᵥ π = (1 : ℝ) • π := by
    rw [mulVec_transpose, one_smul]
    exact (isStationaryMeasure_iff P π).mp hstat
  exact hIrr.transpose.pos_of_mulVec_eq_smul hprob.nonneg hne hmul x

/-- An irreducible real matrix has at most one stationary probability distribution. -/
theorem eq_of_isIrreducible_isStationaryMeasure_isProbDist {P : Matrix S S ℝ} {π₁ π₂ : S → ℝ}
    (hIrr : P.IsIrreducible)
    (hstat₁ : IsStationaryMeasure P π₁) (hprob₁ : IsProbDist π₁)
    (hstat₂ : IsStationaryMeasure P π₂) (hprob₂ : IsProbDist π₂) :
    π₁ = π₂ := by
  have hpos₁ : ∀ x, 0 < π₁ x :=
    pos_of_isIrreducible_isStationaryMeasure_isProbDist hIrr hstat₁ hprob₁
  have hmul₁ : Pᵀ *ᵥ π₁ = (1 : ℝ) • π₁ := by
    rw [mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₁).mp hstat₁
  have hmul₂ : Pᵀ *ᵥ π₂ = (1 : ℝ) • π₂ := by
    rw [mulVec_transpose, one_smul]; exact (isStationaryMeasure_iff P π₂).mp hstat₂
  obtain ⟨c, hc⟩ := hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hpos₁ hmul₁ hmul₂
  have hsum : ∑ x, π₂ x = c * ∑ x, π₁ x := by
    rw [hc, mul_sum]
    rfl
  rw [hprob₁.sum_eq_one, hprob₂.sum_eq_one, mul_one] at hsum
  rw [hc, ← hsum, one_smul]

/-- Under reversibility and strong connectivity of $G$ on positive entries of $P$, the sparse
truncation `P.sparseTrunc G` is row-stochastic, reversible, irreducible, and shares the unique
stationary probability distribution of $P$. -/
theorem sparseTrunc_unique_stationary [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hprob : IsProbDist π)
    {G : S → S → Prop} [DecidableRel G]
    (hGsymm : ∀ i j, G i j → G j i)
    (hpos : ∀ i j, G i j → 0 < P i j)
    (hconn : ∀ i j : S, ∃ m : ℕ, 0 < m ∧ ∃ k : Fin (m + 1) → S,
      k 0 = i ∧ k (Fin.last m) = j ∧ ∀ t : Fin m, G (k t.castSucc) (k t.succ)) :
    IsStochasticMatrix (P.sparseTrunc G) ∧
      IsReversibleMeasure (P.sparseTrunc G) π ∧
      (P.sparseTrunc G).IsIrreducible ∧
      (∀ ν : S → ℝ, IsStationaryMeasure (P.sparseTrunc G) ν → IsProbDist ν → ν = π) := by
  have hst := isStochasticMatrix_sparseTrunc hP G
  have hrv := isReversibleMeasure_sparseTrunc hrev hGsymm
  have hirr := isIrreducible_sparseTrunc hP hpos hconn
  refine ⟨hst, hrv, hirr, fun ν hνstat hνprob ↦
    eq_of_isIrreducible_isStationaryMeasure_isProbDist hirr hνstat hνprob
      (hrv.isStationaryMeasure hst) hprob⟩

end StationaryUniqueness

/-! ### 3. Rooted in-arborescences and the Markov Chain Tree Theorem -/

section MarkovChainTree

variable {S : Type*}

/-- A functional map $f : S \to S$ is a *rooted in-arborescence* with root $r \in S$ if $f(r) = r$
and every state reaches $r$ under iteration of $f$. -/
def IsInArborescence (r : S) (f : S → S) : Prop :=
  f r = r ∧ ∀ x : S, ∃ k : ℕ, f^[k] x = r

lemma isInArborescence_def (r : S) (f : S → S) :
    IsInArborescence r f = (f r = r ∧ ∀ x : S, ∃ k : ℕ, f^[k] x = r) := rfl

@[simp, grind =]
lemma isInArborescence_iff (r : S) (f : S → S) :
    IsInArborescence r f ↔ f r = r ∧ ∀ x : S, ∃ k : ℕ, f^[k] x = r := Iff.rfl

/-- In a rooted in-arborescence, no non-root vertex is a fixed point. -/
lemma IsInArborescence.ne_self_of_ne {r : S} {f : S → S} (hf : IsInArborescence r f)
    {x : S} (hxr : x ≠ r) : f x ≠ x := by
  intro hfx
  obtain ⟨k, hk⟩ := hf.2 x
  have hfix : ∀ n : ℕ, f^[n] x = x := fun n ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfx]) n
  exact hxr ((hfix k).symm.trans hk)

/-- The transition weight of a map $f : S \to S$ rooted at $r$: product of $P(x, f(x))$ over all
non-root states $x \neq r$. -/
def arborescenceWeight [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (r : S) (f : S → S) : ℝ :=
  ∏ x ∈ univ.erase r, P x (f x)

lemma arborescenceWeight_def [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (r : S) (f : S → S) :
    arborescenceWeight P r f = ∏ x ∈ univ.erase r, P x (f x) := rfl

lemma arborescenceWeight_nonneg [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (r : S) (f : S → S) :
    0 ≤ arborescenceWeight P r f :=
  prod_nonneg fun x _ ↦ hP x (f x)

/-- Total weight $\tau_P(r)$ of all in-arborescences rooted at $r \in S$. -/
noncomputable def treeWeightSum [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (r : S) : ℝ := by
  classical
  exact ∑ f : {f : S → S // IsInArborescence r f}, arborescenceWeight P r f.val

lemma treeWeightSum_def [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (r : S) :
    treeWeightSum P r =
      let _ := Classical.decPred (IsInArborescence r)
      ∑ f : {f : S → S // IsInArborescence r f}, arborescenceWeight P r f.val := by
  classical
  unfold treeWeightSum
  congr 1

lemma treeWeightSum_nonneg [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (r : S) :
    0 ≤ treeWeightSum P r := by
  classical
  rw [treeWeightSum_def]
  exact sum_nonneg fun f _ ↦ arborescenceWeight_nonneg hP r f.val

/-! #### Anantharam–Tsoucas bijection for the Markov Chain Tree Theorem -/

/-- A unicyclic functional graph with $j$ on its unique cycle of length $\ge 2$. -/
private def IsCycleAt (j : S) (g : S → S) : Prop :=
  g j ≠ j ∧ (∃ m : ℕ, 1 ≤ m ∧ g^[m] j = j) ∧ (∀ x : S, ∃ k : ℕ, g^[k] x = j)

private lemma iterate_update_eq_of_not_hit [DecidableEq S] {f : S → S} {a b : S} {x : S} {k : ℕ}
    (h : ∀ t < k, f^[t] x ≠ a) :
    (Function.update f a b)^[k] x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : (Function.update f a b)^[k] x = f^[k] x := ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk]
    exact Function.update_of_ne (h k (Nat.lt_succ_self k)) b f

private lemma exists_min_hit {f : S → S} {r x : S} (hx : ∃ k : ℕ, f^[k] x = r) :
    ∃ k : ℕ, f^[k] x = r ∧ ∀ t < k, f^[t] x ≠ r := by
  classical
  exact ⟨Nat.find hx, Nat.find_spec hx, fun t ht ↦ Nat.find_min hx ht⟩

private lemma isCycleAt_update_left [DecidableEq S] {j i : S} (hij : i ≠ j) {f : S → S}
    (hf : IsInArborescence i f) :
    IsCycleAt j (Function.update f i j) := by
  have hgj_ne : Function.update f i j j ≠ j := by
    rw [Function.update_of_ne hij.symm]
    exact hf.ne_self_of_ne hij.symm
  obtain ⟨k, hfk, hkmin⟩ := exists_min_hit (hf.2 j)
  have hgk : (Function.update f i j)^[k] j = i := by
    rw [iterate_update_eq_of_not_hit hkmin, hfk]
  have hgret : (Function.update f i j)^[k + 1] j = j := by
    rw [Function.iterate_succ_apply', hgk, Function.update_self]
  refine ⟨hgj_ne, ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hgret⟩, fun x ↦ ?_⟩
  obtain ⟨n, hfn, hnmin⟩ := exists_min_hit (hf.2 x)
  have hgn : (Function.update f i j)^[n] x = i := by
    rw [iterate_update_eq_of_not_hit hnmin, hfn]
  exact ⟨n + 1, by rw [Function.iterate_succ_apply', hgn, Function.update_self]⟩

private lemma isCycleAt_update_right [DecidableEq S] {j k : S} (hkj : k ≠ j) {h : S → S}
    (hh : IsInArborescence j h) :
    IsCycleAt j (Function.update h j k) := by
  have hgj : Function.update h j k j = k := Function.update_self j k h
  obtain ⟨n, hhn, hnmin⟩ := exists_min_hit (hh.2 k)
  have hgn : (Function.update h j k)^[n] k = j := by
    rw [iterate_update_eq_of_not_hit hnmin, hhn]
  have hgret : (Function.update h j k)^[n + 1] j = j := by
    rw [Function.iterate_succ_apply, hgj, hgn]
  refine ⟨hgj.symm ▸ hkj, ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), hgret⟩, fun x ↦ ?_⟩
  obtain ⟨t, hht, htmin⟩ := exists_min_hit (hh.2 x)
  exact ⟨t, by rw [iterate_update_eq_of_not_hit htmin, hht]⟩

private lemma isInArborescence_update_self_of_isCycleAt [DecidableEq S] {j : S} {g : S → S}
    (hg : IsCycleAt j g) :
    IsInArborescence j (Function.update g j j) := by
  refine ⟨Function.update_self j j g, fun x ↦ ?_⟩
  obtain ⟨k, hgk, hkmin⟩ := exists_min_hit (hg.2.2 x)
  exact ⟨k, by rw [iterate_update_eq_of_not_hit hkmin, hgk]⟩

/-- The unique predecessor of `j` on the cycle of `g` when `IsCycleAt j g`. -/
private noncomputable def cyclePred {j : S} {g : S → S} (hg : IsCycleAt j g) : S :=
  g^[@Nat.find _ (Classical.decPred _) hg.2.1 - 1] j

private lemma cyclePred_spec [DecidableEq S] {j : S} {g : S → S} (hg : IsCycleAt j g) :
    cyclePred hg ≠ j ∧ g (cyclePred hg) = j ∧
      IsInArborescence (cyclePred hg) (Function.update g (cyclePred hg) (cyclePred hg)) := by
  set m := @Nat.find _ (Classical.decPred _) hg.2.1
  have hm : 1 ≤ m ∧ g^[m] j = j := @Nat.find_spec _ (Classical.decPred _) hg.2.1
  have hmmin : ∀ t, 1 ≤ t → t < m → g^[t] j ≠ j :=
    fun t ht1 htm hgj ↦ @Nat.find_min _ (Classical.decPred _) hg.2.1 t htm ⟨ht1, hgj⟩
  have hm2 : 2 ≤ m := by
    by_contra hm'; have hm1 : m = 1 := by omega
    rw [hm1, Function.iterate_one] at hm; exact hg.1 hm.2
  have hdef : cyclePred hg = g^[m - 1] j := rfl
  have hij : cyclePred hg ≠ j := hdef ▸ hmmin (m - 1) (by omega) (by omega)
  have hgi : g (cyclePred hg) = j := by
    rw [hdef]; simpa [← Function.iterate_succ_apply', show (m - 1) + 1 = m by omega] using hm.2
  have hreach : ∀ x : S, ∃ k : ℕ, g^[k] x = cyclePred hg := fun x ↦
    let ⟨k, hgk⟩ := hg.2.2 x
    ⟨k + (m - 1), by rw [add_comm, Function.iterate_add_apply, hgk, hdef]⟩
  refine ⟨hij, hgi, Function.update_self _ _ g, fun x ↦ ?_⟩
  obtain ⟨k, hgk, hkmin⟩ := exists_min_hit (hreach x)
  exact ⟨k, by rw [iterate_update_eq_of_not_hit hkmin, hgk]⟩

private lemma cyclePred_eq_of_reach {j : S} {g : S → S} (hg : IsCycleAt j g) {a : S}
    (hga : g a = j) (hreach : ∃ k : ℕ, g^[k] j = a) :
    cyclePred hg = a := by
  set m := @Nat.find _ (Classical.decPred _) hg.2.1
  have hm : 1 ≤ m ∧ g^[m] j = j := @Nat.find_spec _ (Classical.decPred _) hg.2.1
  have hmmin : ∀ t, 1 ≤ t → t < m → g^[t] j ≠ j :=
    fun t ht1 htm hgj ↦ @Nat.find_min _ (Classical.decPred _) hg.2.1 t htm ⟨ht1, hgj⟩
  obtain ⟨k, hgk, hkmin⟩ := exists_min_hit hreach
  have hkm : k < m := by
    by_contra hkge; push Not at hkge
    exact hkmin (k - m) (by omega)
      (by rw [← hm.2, ← Function.iterate_add_apply, Nat.sub_add_cancel hkge, hgk])
  have hmk : m ≤ k + 1 := by
    by_contra hlt; push Not at hlt
    exact hmmin (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hlt
      (by rw [Function.iterate_succ_apply', hgk, hga])
  change g^[m - 1] j = a
  rw [show m - 1 = k by omega, hgk]

private noncomputable def cycleWeightSum [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (j : S) :
    ℝ := by
  classical
  exact ∑ g : {g : S → S // IsCycleAt j g}, (∏ x : S, P x (g.val x))

private lemma sum_cycle_eq_left [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (j : S) :
    cycleWeightSum P j = ∑ i ∈ univ.erase j, treeWeightSum P i * P i j := by
  classical
  unfold cycleWeightSum
  let L := Σ i : {i : S // i ≠ j}, {f : S → S // IsInArborescence i.val f}
  let C := {g : S → S // IsCycleAt j g}
  let e : L ≃ C :=
    { toFun := fun ⟨⟨i, hij⟩, ⟨f, hf⟩⟩ ↦ ⟨Function.update f i j, isCycleAt_update_left hij hf⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨⟨cyclePred hg, (cyclePred_spec hg).1⟩,
          ⟨Function.update g (cyclePred hg) (cyclePred hg), (cyclePred_spec hg).2.2⟩⟩
      left_inv := by
        rintro ⟨⟨i, hij⟩, ⟨f, hf⟩⟩
        have hg := isCycleAt_update_left hij hf
        obtain ⟨k, hfk, hkmin⟩ := exists_min_hit (hf.2 j)
        have hpred : cyclePred hg = i := cyclePred_eq_of_reach hg (Function.update_self i j f)
          ⟨k, by rw [iterate_update_eq_of_not_hit hkmin, hfk]⟩
        have hf_eq : Function.update (Function.update f i j) (cyclePred hg) (cyclePred hg) = f := by
          ext x; rw [hpred, Function.update_idem]
          by_cases hxi : x = i
          · subst hxi; rw [Function.update_self, hf.1]
          · rw [Function.update_of_ne hxi]
        dsimp only
        refine Sigma.ext (Subtype.ext hpred) ?_
        have hsub : ∀ {a b : S} (hab : a = b) {u v : S → S} (huv : u = v)
            (hu : IsInArborescence a u) (hv : IsInArborescence b v),
            HEq (⟨u, hu⟩ : {f : S → S // IsInArborescence a f})
              (⟨v, hv⟩ : {f : S → S // IsInArborescence b f}) := by
          rintro a _ rfl u _ rfl hu hv; rfl
        exact hsub hpred hf_eq _ _
      right_inv := by
        rintro ⟨g, hg⟩; ext x; dsimp only; rw [Function.update_idem]
        by_cases hxi : x = cyclePred hg
        · subst hxi; rw [Function.update_self, (cyclePred_spec hg).2.1]
        · rw [Function.update_of_ne hxi] }
  have hsum : ∑ g : C, (∏ x : S, P x (g.val x)) = ∑ p : L, (∏ x : S, P x ((e p).val x)) :=
    (Fintype.sum_equiv e (fun p : L ↦ ∏ x : S, P x ((e p).val x))
      (fun g : C ↦ ∏ x : S, P x (g.val x)) (fun _ ↦ rfl)).symm
  have hinner (i : {i : S // i ≠ j}) :
      ∑ f : {f : S → S // IsInArborescence i.val f}, (∏ x : S, P x ((e ⟨i, f⟩).val x)) =
        treeWeightSum P i.val * P i.val j := by
    rw [treeWeightSum_def, sum_mul]
    refine sum_congr rfl fun ⟨f, hf⟩ _ ↦ ?_
    change (∏ x : S, P x (Function.update f i.val j x)) = arborescenceWeight P i.val f * P i.val j
    rw [arborescenceWeight_def, ← mul_prod_erase univ (fun x ↦ P x ((Function.update f i.val j) x))
      (mem_univ i.val), Function.update_self, mul_comm]
    exact congrArg (· * P i.val j) (prod_congr rfl fun x hx ↦
      by rw [Function.update_of_ne (ne_of_mem_erase hx)])
  refine Eq.trans (by convert rfl) (hsum.trans ?_)
  rw [Fintype.sum_sigma, sum_congr rfl fun i _ ↦ hinner i]
  exact (Finset.sum_subtype (univ.erase j) (fun x ↦ by simp [mem_erase])
    (fun i ↦ treeWeightSum P i * P i j)).symm

private lemma sum_cycle_eq_right [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (j : S) :
    cycleWeightSum P j = ∑ k ∈ univ.erase j, treeWeightSum P j * P j k := by
  classical
  unfold cycleWeightSum
  let R := {k : S // k ≠ j} × {h : S → S // IsInArborescence j h}
  let C := {g : S → S // IsCycleAt j g}
  let e : R ≃ C :=
    { toFun := fun ⟨⟨k, hkj⟩, ⟨h, hh⟩⟩ ↦ ⟨Function.update h j k, isCycleAt_update_right hkj hh⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨⟨g j, hg.1⟩, ⟨Function.update g j j, isInArborescence_update_self_of_isCycleAt hg⟩⟩
      left_inv := by
        rintro ⟨⟨k, hkj⟩, ⟨h, hh⟩⟩
        refine Prod.ext (Subtype.ext (Function.update_self j k h)) (Subtype.ext ?_)
        ext x; dsimp only; rw [Function.update_idem]
        by_cases hxj : x = j
        · subst hxj; rw [Function.update_self, hh.1]
        · rw [Function.update_of_ne hxj]
      right_inv := by
        rintro ⟨g, hg⟩; ext x; dsimp only; rw [Function.update_idem]
        by_cases hxj : x = j
        · subst hxj; rw [Function.update_self]
        · rw [Function.update_of_ne hxj] }
  have hsum : ∑ g : C, (∏ x : S, P x (g.val x)) = ∑ p : R, (∏ x : S, P x ((e p).val x)) :=
    (Fintype.sum_equiv e (fun p : R ↦ ∏ x : S, P x ((e p).val x))
      (fun g : C ↦ ∏ x : S, P x (g.val x)) (fun _ ↦ rfl)).symm
  have hinner (k : {k : S // k ≠ j}) :
      ∑ h : {h : S → S // IsInArborescence j h}, (∏ x : S, P x ((e (k, h)).val x)) =
        treeWeightSum P j * P j k.val := by
    rw [treeWeightSum_def, sum_mul]
    refine sum_congr rfl fun ⟨h, hh⟩ _ ↦ ?_
    change (∏ x : S, P x (Function.update h j k.val x)) = arborescenceWeight P j h * P j k.val
    rw [arborescenceWeight_def, ← mul_prod_erase univ (fun x ↦ P x ((Function.update h j k.val) x))
      (mem_univ j), Function.update_self, mul_comm]
    exact congrArg (· * P j k.val) (prod_congr rfl fun x hx ↦
      by rw [Function.update_of_ne (ne_of_mem_erase hx)])
  refine Eq.trans (by convert rfl) (hsum.trans ?_)
  rw [Fintype.sum_prod_type, sum_congr rfl fun k _ ↦ hinner k]
  exact (Finset.sum_subtype (univ.erase j) (fun x ↦ by simp [mem_erase])
    (fun k ↦ treeWeightSum P j * P j k)).symm

/-- **Markov Chain Tree Theorem** (Freidlin--Wentzell / Anantharam--Tsoucas): for every finite
row-stochastic matrix $P$, the rooted in-arborescence weight sum `treeWeightSum P` is a stationary
measure for $P$. -/
theorem isStationaryMeasure_treeWeightSum [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    IsStationaryMeasure P (treeWeightSum P) := by
  rw [isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct]
  have hbal : ∑ i ∈ univ.erase j, treeWeightSum P i * P i j =
      ∑ k ∈ univ.erase j, treeWeightSum P j * P j k :=
    (sum_cycle_eq_left P j).symm.trans (sum_cycle_eq_right P j)
  have h1 : treeWeightSum P j * P j j + ∑ i ∈ univ.erase j, treeWeightSum P i * P i j =
      ∑ i : S, treeWeightSum P i * P i j :=
    add_sum_erase univ (fun i ↦ treeWeightSum P i * P i j) (mem_univ j)
  have h2 : treeWeightSum P j * P j j + ∑ k ∈ univ.erase j, treeWeightSum P j * P j k =
      ∑ k : S, treeWeightSum P j * P j k :=
    add_sum_erase univ (fun k ↦ treeWeightSum P j * P j k) (mem_univ j)
  calc ∑ i : S, treeWeightSum P i * P i j
      = treeWeightSum P j * P j j + ∑ i ∈ univ.erase j, treeWeightSum P i * P i j := h1.symm
    _ = treeWeightSum P j * P j j + ∑ k ∈ univ.erase j, treeWeightSum P j * P j k := by rw [hbal]
    _ = ∑ k : S, treeWeightSum P j * P j k := h2
    _ = treeWeightSum P j * ∑ k : S, P j k := (mul_sum ..).symm
    _ = treeWeightSum P j := by rw [hP.row_sum j, mul_one]

/-- For an irreducible matrix $P$, every state has strictly positive total in-arborescence weight
$\tau_P(r) > 0$. -/
theorem treeWeightSum_pos_of_isIrreducible [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hIrr : P.IsIrreducible) (r : S) :
    0 < treeWeightSum P r := by
  classical
  have hreach : ∀ x : S, ∃ k : ℕ, 0 < (P ^ k) x r := fun x ↦ by
    obtain ⟨k, _, hk⟩ := (isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr x r
    exact ⟨k, hk⟩
  let dist : S → ℕ := fun x ↦ Nat.find (hreach x)
  have hdist_spec (x : S) : 0 < (P ^ (dist x)) x r := Nat.find_spec (hreach x)
  have hstep : ∀ x : S, x ≠ r → ∃ y : S, 0 < P x y ∧ dist y < dist x := by
    intro x hxr
    have hdpos : 0 < dist x := by
      by_contra h0
      have hd0 : dist x = 0 := by omega
      have hpos0 := hdist_spec x
      rw [hd0, pow_zero, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxr] at hpos0
      exact lt_irrefl 0 hpos0
    set m := dist x - 1
    have hdm : dist x = m + 1 := by omega
    have hmul : 0 < (P ^ (m + 1)) x r := hdm ▸ hdist_spec x
    rw [pow_succ', Matrix.mul_apply] at hmul
    obtain ⟨y, _, hypos⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
      mul_nonneg (hIrr.nonneg x z) (pow_apply_nonneg hIrr.nonneg m z r)).mp hmul
    have hPxy : 0 < P x y := by
      by_contra! hle
      have h0 : P x y = 0 := le_antisymm hle (hIrr.nonneg x y)
      simp [h0] at hypos
    have hPmy : 0 < (P ^ m) y r := by
      by_contra! hle
      have h0 : (P ^ m) y r = 0 := le_antisymm hle (pow_apply_nonneg hIrr.nonneg m y r)
      simp [h0] at hypos
    have hdy : dist y ≤ m := Nat.find_min' (hreach y) hPmy
    exact ⟨y, hPxy, by omega⟩
  let f : S → S := fun x ↦ if h : x = r then r else (hstep x h).choose
  have hf_r : f r = r := by simp [f]
  have hf_step {x : S} (hxr : x ≠ r) : 0 < P x (f x) ∧ dist (f x) < dist x := by
    simpa [f, hxr] using (hstep x hxr).choose_spec
  have hf_reach : ∀ n : ℕ, ∀ x : S, dist x ≤ n → ∃ k : ℕ, f^[k] x = r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have h0 : dist x = 0 := Nat.eq_zero_of_le_zero hx
      have hpos0 := hdist_spec x
      rw [h0, pow_zero, Matrix.one_apply] at hpos0
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · simp [hxr] at hpos0
    | succ n ih =>
      intro x hx
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · have hlt : dist (f x) ≤ n := by have := (hf_step hxr).2; omega
        obtain ⟨k, hk⟩ := ih (f x) hlt
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
  have hf_arb : IsInArborescence r f := ⟨hf_r, fun x ↦ hf_reach (dist x) x le_rfl⟩
  have hf_wt : 0 < arborescenceWeight P r f :=
    prod_pos fun x hx ↦ (hf_step (ne_of_mem_erase hx)).1
  rw [treeWeightSum_def]
  exact Finset.sum_pos'
    (fun g _ ↦ arborescenceWeight_nonneg hIrr.nonneg r g.val)
    ⟨⟨f, hf_arb⟩, mem_univ _, hf_wt⟩

/-- Explicit Markov Chain Tree formula for the unique stationary probability distribution of an
irreducible finite row-stochastic matrix: $\pi(r) = \tau_P(r) / \sum_{s \in S} \tau_P(s)$. -/
theorem stationary_eq_treeWeightSum_div [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hstat : IsStationaryMeasure P π) (hprob : IsProbDist π) (r : S) :
    π r = treeWeightSum P r / ∑ s : S, treeWeightSum P s := by
  set Z : ℝ := ∑ s : S, treeWeightSum P s
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun s _ ↦ treeWeightSum_pos_of_isIrreducible hIrr s) ⟨r, mem_univ r⟩
  let τ : S → ℝ := fun s ↦ treeWeightSum P s / Z
  have hτprob : IsProbDist τ := by
    refine ⟨fun s ↦ div_nonneg (treeWeightSum_nonneg hP.nonneg s) hZpos.le, ?_⟩
    simp only [τ, ← sum_div]
    exact div_self hZpos.ne'
  have hτstat : IsStationaryMeasure P τ := by
    have hsmul : τ = Z⁻¹ • treeWeightSum P := by
      ext s; simp [τ, div_eq_inv_mul]
    rw [isStationaryMeasure_iff, hsmul, smul_vecMul,
      (isStationaryMeasure_iff P (treeWeightSum P)).mp (isStationaryMeasure_treeWeightSum hP)]
  exact congrFun
    (eq_of_isIrreducible_isStationaryMeasure_isProbDist hIrr hstat hprob hτstat hτprob) r

end MarkovChainTree

/-! ### 4. O'Cinneide's entrywise relative perturbation bound -/

section Ocinneide

variable {S : Type*} [Fintype S]

private lemma treeWeightSum_le_pow_mul [DecidableEq S] {P Q : Matrix S S ℝ}
    (hQnn : ∀ i j, 0 ≤ Q i j) {M : ℝ}
    (hPQ : ∀ i j, i ≠ j → Q i j ≤ M * P i j) (r : S) :
    treeWeightSum Q r ≤ M ^ (Fintype.card S - 1) * treeWeightSum P r := by
  classical
  rw [treeWeightSum_def, treeWeightSum_def, mul_sum]
  refine sum_le_sum fun ⟨f, hf⟩ _ ↦ ?_
  rw [arborescenceWeight_def, arborescenceWeight_def]
  have hcard : (univ.erase r).card = Fintype.card S - 1 := by
    rw [card_erase_of_mem (mem_univ r), card_univ]
  have hprod : ∀ s : Finset S, (∀ x ∈ s, 0 ≤ Q x (f x) ∧ Q x (f x) ≤ M * P x (f x)) →
      ∏ x ∈ s, Q x (f x) ≤ ∏ x ∈ s, (M * P x (f x)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha]
      have ha' := hs a (mem_insert_self a s)
      have hs' := ih fun x hx ↦ hs x (mem_insert_of_mem hx)
      exact mul_le_mul ha'.2 hs' (prod_nonneg fun x _ ↦ hQnn x (f x)) (ha'.1.trans ha'.2)
  calc ∏ x ∈ univ.erase r, Q x (f x)
      ≤ ∏ x ∈ univ.erase r, (M * P x (f x)) :=
        hprod _ fun x hx ↦ ⟨hQnn x (f x), hPQ x (f x) (hf.ne_self_of_ne (ne_of_mem_erase hx)).symm⟩
    _ = (∏ _x ∈ univ.erase r, M) * ∏ x ∈ univ.erase r, P x (f x) := prod_mul_distrib
    _ = M ^ (Fintype.card S - 1) * ∏ x ∈ univ.erase r, P x (f x) := by
        rw [prod_const, hcard]

/-- **O'Cinneide's entrywise relative perturbation bound** (1993): if two irreducible
row-stochastic matrices $P, Q$ satisfy $Q_{ij} \le M P_{ij}$ and $P_{ij} \le M Q_{ij}$ for all
$i \neq j$ with $M \ge 1$, then their unique stationary probability distributions satisfy
$\pi_Q(r) / \pi_P(r) \le M^{2(|S| - 1)}$ for every state $r \in S$. -/
theorem ocinneide_stationary_ratio_le {P Q : Matrix S S ℝ} {πP πQ : S → ℝ} {M : ℝ}
    (hP : IsStochasticMatrix P) (hIrrP : P.IsIrreducible)
    (hQ : IsStochasticMatrix Q) (hIrrQ : Q.IsIrreducible)
    (hstatP : IsStationaryMeasure P πP) (hprobP : IsProbDist πP)
    (hstatQ : IsStationaryMeasure Q πQ) (hprobQ : IsProbDist πQ)
    (hM : 1 ≤ M)
    (hbound : ∀ i j, i ≠ j → Q i j ≤ M * P i j ∧ P i j ≤ M * Q i j)
    (r : S) :
    πQ r / πP r ≤ M ^ (2 * (Fintype.card S - 1)) := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hτP_pos : ∀ s, 0 < treeWeightSum P s := treeWeightSum_pos_of_isIrreducible hIrrP
  have hτQ_pos : ∀ s, 0 < treeWeightSum Q s := treeWeightSum_pos_of_isIrreducible hIrrQ
  set ZP : ℝ := ∑ s : S, treeWeightSum P s
  set ZQ : ℝ := ∑ s : S, treeWeightSum Q s
  have hZP_pos : 0 < ZP := Finset.sum_pos (fun s _ ↦ hτP_pos s) ⟨r, mem_univ r⟩
  have hZQ_pos : 0 < ZQ := Finset.sum_pos (fun s _ ↦ hτQ_pos s) ⟨r, mem_univ r⟩
  have hnum : treeWeightSum Q r ≤ M ^ (Fintype.card S - 1) * treeWeightSum P r :=
    treeWeightSum_le_pow_mul hQ.nonneg (fun i j hij ↦ (hbound i j hij).1) r
  have hden : ZP ≤ M ^ (Fintype.card S - 1) * ZQ := by
    rw [mul_sum]
    exact sum_le_sum fun s _ ↦
      treeWeightSum_le_pow_mul hP.nonneg (fun i j hij ↦ (hbound i j hij).2) s
  rw [stationary_eq_treeWeightSum_div hQ hIrrQ hstatQ hprobQ r,
    stationary_eq_treeWeightSum_div hP hIrrP hstatP hprobP r]
  have hratio : (treeWeightSum Q r / ZQ) / (treeWeightSum P r / ZP) =
      (treeWeightSum Q r / treeWeightSum P r) * (ZP / ZQ) := by
    field_simp [(hτP_pos r).ne', hZP_pos.ne', hZQ_pos.ne']
  rw [hratio, two_mul, pow_add]
  refine mul_le_mul
    ((div_le_iff₀ (hτP_pos r)).mpr hnum)
    ((div_le_iff₀ hZQ_pos).mpr hden)
    (div_nonneg hZP_pos.le hZQ_pos.le)
    (pow_nonneg hM0 _)

/-- Symmetric counterpart of `ocinneide_stationary_ratio_le`:
$\pi_P(r) / \pi_Q(r) \le M^{2(|S| - 1)}$. -/
theorem ocinneide_stationary_ratio_le_symm {P Q : Matrix S S ℝ} {πP πQ : S → ℝ} {M : ℝ}
    (hP : IsStochasticMatrix P) (hIrrP : P.IsIrreducible)
    (hQ : IsStochasticMatrix Q) (hIrrQ : Q.IsIrreducible)
    (hstatP : IsStationaryMeasure P πP) (hprobP : IsProbDist πP)
    (hstatQ : IsStationaryMeasure Q πQ) (hprobQ : IsProbDist πQ)
    (hM : 1 ≤ M)
    (hbound : ∀ i j, i ≠ j → Q i j ≤ M * P i j ∧ P i j ≤ M * Q i j)
    (r : S) :
    πP r / πQ r ≤ M ^ (2 * (Fintype.card S - 1)) :=
  ocinneide_stationary_ratio_le hQ hIrrQ hP hIrrP hstatQ hprobQ hstatP hprobP hM
    (fun i j hij ↦ (hbound i j hij).symm) r

/-- Two-sided sharp O'Cinneide relative perturbation bound:
$\max\{\pi_Q(r)/\pi_P(r), \pi_P(r)/\pi_Q(r)\} \le M^{2(|S| - 1)}$. -/
theorem ocinneide_stationary_max_ratio_le {P Q : Matrix S S ℝ} {πP πQ : S → ℝ} {M : ℝ}
    (hP : IsStochasticMatrix P) (hIrrP : P.IsIrreducible)
    (hQ : IsStochasticMatrix Q) (hIrrQ : Q.IsIrreducible)
    (hstatP : IsStationaryMeasure P πP) (hprobP : IsProbDist πP)
    (hstatQ : IsStationaryMeasure Q πQ) (hprobQ : IsProbDist πQ)
    (hM : 1 ≤ M)
    (hbound : ∀ i j, i ≠ j → Q i j ≤ M * P i j ∧ P i j ≤ M * Q i j)
    (r : S) :
    max (πQ r / πP r) (πP r / πQ r) ≤ M ^ (2 * (Fintype.card S - 1)) :=
  max_le
    (ocinneide_stationary_ratio_le hP hIrrP hQ hIrrQ hstatP hprobP hstatQ hprobQ hM hbound r)
    (ocinneide_stationary_ratio_le_symm hP hIrrP hQ hIrrQ hstatP hprobP hstatQ hprobQ hM hbound r)

/-- Coarse $M^{2|S|}$ form of O'Cinneide's bound:
$\max\{\pi_Q(r)/\pi_P(r), \pi_P(r)/\pi_Q(r)\} \le M^{2|S|}$. -/
theorem ocinneide_stationary_max_ratio_le_two_mul_card {P Q : Matrix S S ℝ} {πP πQ : S → ℝ}
    {M : ℝ}
    (hP : IsStochasticMatrix P) (hIrrP : P.IsIrreducible)
    (hQ : IsStochasticMatrix Q) (hIrrQ : Q.IsIrreducible)
    (hstatP : IsStationaryMeasure P πP) (hprobP : IsProbDist πP)
    (hstatQ : IsStationaryMeasure Q πQ) (hprobQ : IsProbDist πQ)
    (hM : 1 ≤ M)
    (hbound : ∀ i j, i ≠ j → Q i j ≤ M * P i j ∧ P i j ≤ M * Q i j)
    (r : S) :
    max (πQ r / πP r) (πP r / πQ r) ≤ M ^ (2 * Fintype.card S) :=
  (ocinneide_stationary_max_ratio_le hP hIrrP hQ hIrrQ hstatP hprobP hstatQ hprobQ hM
    hbound r).trans (pow_le_pow_right₀ hM (by omega))

/-- Ratio-hypothesis form of O'Cinneide's bound assuming equal off-diagonal support and entrywise
ratio bounds on positive off-diagonal transitions. -/
theorem ocinneide_stationary_max_ratio_le_of_div {P Q : Matrix S S ℝ} {πP πQ : S → ℝ} {M : ℝ}
    (hP : IsStochasticMatrix P) (hIrrP : P.IsIrreducible)
    (hQ : IsStochasticMatrix Q) (hIrrQ : Q.IsIrreducible)
    (hstatP : IsStationaryMeasure P πP) (hprobP : IsProbDist πP)
    (hstatQ : IsStationaryMeasure Q πQ) (hprobQ : IsProbDist πQ)
    (hM : 1 ≤ M)
    (hsupp : ∀ i j, i ≠ j → (P i j = 0 ↔ Q i j = 0))
    (hdiv : ∀ i j, i ≠ j → P i j ≠ 0 → Q i j / P i j ≤ M ∧ P i j / Q i j ≤ M)
    (r : S) :
    max (πQ r / πP r) (πP r / πQ r) ≤ M ^ (2 * (Fintype.card S - 1)) := by
  refine ocinneide_stationary_max_ratio_le hP hIrrP hQ hIrrQ hstatP hprobP hstatQ hprobQ hM
    (fun i j hij ↦ ?_) r
  by_cases hP0 : P i j = 0
  · have hQ0 : Q i j = 0 := (hsupp i j hij).mp hP0
    simp [hP0, hQ0]
  · have hQ0 : Q i j ≠ 0 := fun h ↦ hP0 ((hsupp i j hij).mpr h)
    have hPpos : 0 < P i j := lt_of_le_of_ne (hP.nonneg i j) (Ne.symm hP0)
    have hQpos : 0 < Q i j := lt_of_le_of_ne (hQ.nonneg i j) (Ne.symm hQ0)
    have ⟨h1, h2⟩ := hdiv i j hij hP0
    exact ⟨(div_le_iff₀ hPpos).mp h1, (div_le_iff₀ hQpos).mp h2⟩

end Ocinneide

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: the constant map to `0` is an in-arborescence rooted at `0`. -/
lemma exists_isInArborescence_fin_two :
    ∃ f : Fin 2 → Fin 2, IsInArborescence (0 : Fin 2) f :=
  ⟨fun _ ↦ 0, rfl, fun _ ↦ ⟨1, rfl⟩⟩

/-- Negative witness on `Fin 2`: the identity map is not an in-arborescence rooted at `0`. -/
lemma exists_not_isInArborescence_fin_two :
    ∃ f : Fin 2 → Fin 2, ¬ IsInArborescence (0 : Fin 2) f := by
  refine ⟨id, fun h ↦ ?_⟩
  have hne := h.ne_self_of_ne (x := (1 : Fin 2)) (by decide)
  exact hne rfl

private lemma finTwo_stoch_irred_stat {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) :
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 - a else a)
        else (if j = 0 then b else 1 - b)
    let π : Fin 2 → ℝ := fun i ↦ if i = 0 then b / (a + b) else a / (a + b)
    IsStochasticMatrix P ∧ P.IsIrreducible ∧ IsStationaryMeasure P π ∧ IsProbDist π := by
  intro P π
  have hab : 0 < a + b := add_pos ha0 hb0
  have hP00 : P 0 0 = 1 - a := rfl
  have hP01 : P 0 1 = a := rfl
  have hP10 : P 1 0 = b := rfl
  have hP11 : P 1 1 = 1 - b := rfl
  have hπ0 : π 0 = b / (a + b) := rfl
  have hπ1 : π 1 = a / (a + b) := rfl
  have hPnn : ∀ i j, 0 ≤ P i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
  have hPst : IsStochasticMatrix P := by
    refine ⟨hPnn, fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two, hP00, hP01, hP10, hP11]
  have hPirr : P.IsIrreducible := by
    rw [isIrreducible_iff_exists_pow_pos hPnn]
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨2, by decide, ?_⟩
      rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
      change 0 < P 0 0 * P 0 0 + P 0 1 * P 1 0
      rw [hP00, hP01, hP10]
      nlinarith [mul_self_nonneg (1 - a), mul_pos ha0 hb0]
    · exact ⟨1, by decide, by simpa [pow_one, hP01] using ha0⟩
    · exact ⟨1, by decide, by simpa [pow_one, hP10] using hb0⟩
    · refine ⟨2, by decide, ?_⟩
      rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
      change 0 < P 1 0 * P 0 1 + P 1 1 * P 1 1
      rw [hP10, hP01, hP11]
      nlinarith [mul_self_nonneg (1 - b), mul_pos hb0 ha0]
  have hstat : IsStationaryMeasure P π := by
    rw [isStationaryMeasure_iff]
    ext j
    fin_cases j
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.zero_eta]
      calc π 0 * P 0 0 + π 1 * P 1 0
          = (b / (a + b)) * (1 - a) + (a / (a + b)) * b := by rw [hπ0, hπ1, hP00, hP10]
        _ = b / (a + b) := by field_simp [hab.ne']; ring
        _ = π 0 := hπ0.symm
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.mk_one]
      calc π 0 * P 0 1 + π 1 * P 1 1
          = (b / (a + b)) * a + (a / (a + b)) * (1 - b) := by rw [hπ0, hπ1, hP01, hP11]
        _ = a / (a + b) := by field_simp [hab.ne']; ring
        _ = π 1 := hπ1.symm
  have hprob : IsProbDist π := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hπ0 ▸ div_nonneg hb0.le hab.le
      · exact hπ1 ▸ div_nonneg ha0.le hab.le
    · rw [Fin.sum_univ_two, hπ0, hπ1]
      field_simp [hab.ne']; ring
  exact ⟨hPst, hPirr, hstat, hprob⟩

/-- Non-vacuity and asymptotic sharpness witness on `Fin 2`: for every $M > 1$ and
$\varepsilon > 0$, there exist irreducible row-stochastic matrices $P, Q$ on `Fin 2` with
stationary probability distributions $\pi_P, \pi_Q$ satisfying the $M$-relative perturbation
hypotheses whose stationary ratio $\pi_Q(0) / \pi_P(0)$ lies strictly within $\varepsilon$ of the
O'Cinneide upper bound $M^{2(|\mathrm{Fin}\,2| - 1)} = M^2$. -/
theorem ocinneide_fin_two_sharp_witness {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε) :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (πP πQ : Fin 2 → ℝ),
      IsStochasticMatrix P ∧ P.IsIrreducible ∧ IsStationaryMeasure P πP ∧ IsProbDist πP ∧
      IsStochasticMatrix Q ∧ Q.IsIrreducible ∧ IsStationaryMeasure Q πQ ∧ IsProbDist πQ ∧
      (∀ i j, i ≠ j → Q i j ≤ M * P i j ∧ P i j ≤ M * Q i j) ∧
      M ^ (2 * (Fintype.card (Fin 2) - 1)) - ε < πQ 0 / πP 0 ∧
      πQ 0 / πP 0 ≤ M ^ (2 * (Fintype.card (Fin 2) - 1)) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hM2sub : 0 < M ^ 2 - 1 := by nlinarith
  set t : ℝ := min (1 / M) (ε / (2 * M * (M ^ 2 - 1)))
  have ht0 : 0 < t := lt_min (div_pos one_pos hM0) (div_pos hε (by positivity))
  have htM : t ≤ 1 / M := min_le_left _ _
  have htε : t ≤ ε / (2 * M * (M ^ 2 - 1)) := min_le_right _ _
  have ht1 : t ≤ 1 := htM.trans ((div_le_one hM0).mpr hM.le)
  set a : ℝ := 1 / 2
  set b : ℝ := t / (2 * M)
  set a' : ℝ := 1 / (2 * M)
  set b' : ℝ := t / 2
  have hb0 : 0 < b := div_pos ht0 (by positivity)
  have hb1 : b ≤ 1 := by
    rw [show b = t / (2 * M) from rfl, div_le_one (by positivity)]; linarith
  have ha'0 : 0 < a' := div_pos one_pos (by positivity)
  have ha'1 : a' ≤ 1 := by
    rw [show a' = 1 / (2 * M) from rfl, div_le_one (by positivity)]; linarith
  have hb'0 : 0 < b' := half_pos ht0
  have hb'1 : b' ≤ 1 := by
    rw [show b' = t / 2 from rfl]; linarith
  obtain ⟨hPst, hPirr, hPstat, hPprob⟩ :=
    finTwo_stoch_irred_stat (a := a) (b := b) (by norm_num) (by norm_num) hb0 hb1
  obtain ⟨hQst, hQirr, hQstat, hQprob⟩ :=
    finTwo_stoch_irred_stat (a := a') (b := b') ha'0 ha'1 hb'0 hb'1
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - a else a) else (if j = 0 then b else 1 - b)
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - a' else a') else (if j = 0 then b' else 1 - b')
  have hbound : ∀ i j : Fin 2, i ≠ j → Q i j ≤ M * P i j ∧ P i j ≤ M * Q i j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change a' ≤ M * a ∧ a ≤ M * a'
      constructor
      · have : 1 / (2 * M) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        have : a' ≤ a := this
        nlinarith
      · simp only [a, a']; field_simp [hM0.ne']; linarith
    · change b' ≤ M * b ∧ b ≤ M * b'
      constructor
      · simp only [b, b']; field_simp [hM0.ne']; linarith
      · have : t / (2 * M) ≤ t / 2 :=
          div_le_div_of_nonneg_left ht0.le (by positivity) (by linarith)
        have : b ≤ b' := this
        nlinarith
    · exact absurd rfl hij
  refine ⟨P, Q, _, _, hPst, hPirr, hPstat, hPprob, hQst, hQirr, hQstat, hQprob, hbound, ?_,
    ocinneide_stationary_ratio_le hPst hPirr hQst hQirr hPstat hPprob hQstat hQprob hM.le hbound 0⟩
  simp only [Fintype.card_fin, Nat.reduceSub, Nat.reduceMul, ↓reduceIte]
  have hab : 0 < a + b := add_pos (by norm_num) hb0
  have hab' : 0 < a' + b' := add_pos ha'0 hb'0
  have hMt : 0 < 1 + M * t := by positivity
  have hratio : (b' / (a' + b')) / (b / (a + b)) = M * (M + t) / (1 + M * t) := by
    simp only [a, b, a', b']
    field_simp [hM0.ne', ht0.ne', hab.ne', hab'.ne', hMt.ne']
  rw [hratio]
  have hdiff : M ^ 2 - M * (M + t) / (1 + M * t) = M * t * (M ^ 2 - 1) / (1 + M * t) := by
    field_simp [hMt.ne']
    ring
  have hsmall : M * t * (M ^ 2 - 1) / (1 + M * t) < ε := by
    have h1 : M * t * (M ^ 2 - 1) / (1 + M * t) ≤ M * t * (M ^ 2 - 1) :=
      div_le_self (by positivity) (by linarith [mul_pos hM0 ht0])
    have h2 : M * t * (M ^ 2 - 1) ≤ ε / 2 := by
      have htε' : t * (2 * M * (M ^ 2 - 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp htε
      linarith
    linarith
  linarith

end Witnesses

end Matrix
