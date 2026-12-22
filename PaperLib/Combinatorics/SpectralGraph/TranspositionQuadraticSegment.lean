module

public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Linear and Quadratic Spectral Segments of the Transposition Graph

This module proves unconditional linear-length and quadratic-length integer spectral-segment
theorems for the transposition graph $T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$
(`SimpleGraph.transpositionGraph n` from
`PaperLib.Combinatorics.SpectralGraph.CayleySpectrum`), together with the Young-diagram
first-row prepending and row-dropping formulas for total cell content:

1. **First-row prepending and dropping for `Nat.Partition.totalContent`**: prepending a row of
   length $\ell \ge \mu_1$ to $\mu \vdash m$ yields a partition $\lambda \vdash \ell + m$ with
   $\kappa(\lambda) = \kappa(\mu) + \binom{\ell}{2} - m$, and conversely dropping the first row
   $\lambda_1$ of any nonempty partition $\lambda \vdash n$ yields $\mu \vdash n - \lambda_1$ with
   $\kappa(\lambda) = \kappa(\mu) + \binom{\lambda_1}{2} - (n - \lambda_1)$.
2. **Linear-length spectral segments**: for every $n \ge 19$ and every integer $k \in [-n, n]$,
   there exists a partition $\mu \vdash n$ with $\kappa(\mu) = k$ and first-row length and column
   height at most $\lfloor (n + 3) / 2 \rfloor$; in particular, every integer in $[-n, n]$ lies in
   `(SimpleGraph.transpositionGraph n).adjSpectrum` (covering Kravchuk's $n \ge 31$ linear
   segment theorem unconditionally).
3. **Kravchuk's quadratic-length spectral-segment theorem and upper quadratic band**: for every
   $n \ge 48$, every integer in $[-y, -x] \cup [x, y]$, where
   $$x = \binom{\lceil n / 3 \rceil + 1}{2} - 2\bigl(\lfloor 2n / 3 \rfloor - 1\bigr), \qquad
     y = \binom{\lfloor (2n + 1) / 3 \rfloor}{2},$$
   belongs to `(SimpleGraph.transpositionGraph n).adjSpectrum`; moreover
   $x \le \binom{\lfloor n / 3 \rfloor}{2}$, so every integer in
   $\bigl[\binom{\lfloor n / 3 \rfloor}{2}, \binom{\lfloor (2n + 1) / 3 \rfloor}{2}\bigr]$ and its
   negation belong to `(SimpleGraph.transpositionGraph n).adjSpectrum`.
4. **Concrete spectrum and threshold sharpness on $T_4$**: $\{-6, -2, 0, 2, 6\}$ lie in
   `(SimpleGraph.transpositionGraph 4).adjSpectrum` whereas $1$ does not (even though
   $x(4) = 1 \le 1 \le 3 = y(4)$).

## Main declarations

- `Nat.Partition.exists_prepend_row_totalContent`,
  `Nat.Partition.exists_tail_row_totalContent`: total-content shift identity under prepending or
  dropping the first row of an integer partition.
- `Nat.Partition.exists_totalContent_eq_of_abs_le`,
  `SimpleGraph.mem_adjSpectrum_transpositionGraph_of_abs_le`: bounded-partition realization
  and unconditional spectral membership for every integer $k \in [-n, n]$ when $n \ge 19$.
- `SimpleGraph.mem_adjSpectrum_transpositionGraph_kravchuk`: Kravchuk's quadratic-length
  spectral-segment theorem on `SimpleGraph.transpositionGraph n` for $n \ge 48$.
- `SimpleGraph.kravchukLowerEndpoint_le_choose_floor_third`,
  `SimpleGraph.mem_adjSpectrum_transpositionGraph_upper_band`: upper-band comparison
  $x(n) \le \binom{\lfloor n / 3 \rfloor}{2}$ and spectral membership on
  $\bigl[\binom{\lfloor n / 3 \rfloor}{2}, \binom{\lfloor (2n + 1) / 3 \rfloor}{2}\bigr]$ for
  $n \ge 48$.
- `SimpleGraph.mem_adjSpectrum_transpositionGraph_four_of_mem`,
  `SimpleGraph.one_notMem_adjSpectrum_transpositionGraph_four`: concrete witnesses and
  small-$n$ threshold sharpness on $T_4$.

## References

* Cheng Yeaw Ku, Leyou Xu, *Proof of a conjecture on eigenvalues of transposition graph*,
  arXiv:2506.14419 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

private lemma two_mul_choose_two_int_mh (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h := Nat.choose_two_right m
  have hmul : 2 * m.choose 2 = m * (m - 1) := by
    rw [h]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hz := congrArg (Nat.cast : ℕ → ℤ) hmul
    push_cast [Nat.cast_sub hm1] at hz
    exact hz

private lemma eq_of_rowLens_eq {D₁ D₂ : YoungDiagram} (h : D₁.rowLens = D₂.rowLens) : D₁ = D₂ := by
  have h1 := YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := D₁)
  have h2 := YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := D₂)
  rw [← h1, ← h2]
  congr 1

namespace Nat.Partition

/-- **First-row prepending identity for total cell content** (A. Kravchuk, 2024, Lemma 1): if
$\mu \vdash m$ has first row at most $\ell$ with $\ell \ge 1$, then prepending a row of length
$\ell$ produces a partition $\lambda \vdash \ell + m$ whose Young diagram has row-length list
$\ell :: Y(\mu).\mathrm{rowLens}$ and total cell content
$\kappa(\lambda) = \kappa(\mu) + \binom{\ell}{2} - m$. -/
theorem exists_prepend_row_totalContent {m l : ℕ} (hl : 1 ≤ l) (μ : m.Partition)
    (hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ l) :
    ∃ lam : (l + m).Partition,
      (YoungDiagram.ofPartition lam).rowLens = l :: (YoungDiagram.ofPartition μ).rowLens ∧
        lam.totalContent = μ.totalContent + (l.choose 2 : ℤ) - (m : ℤ) := by
  set D := YoungDiagram.ofPartition μ
  have hsumD : D.rowLens.sum = m := D.sum_rowLens_eq_card.trans (YoungDiagram.card_ofPartition μ)
  have hpos : ∀ x ∈ l :: D.rowLens, x ≠ 0 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxD
    · omega
    · exact (D.pos_of_mem_rowLens x hxD).ne'
  have hle_l : ∀ x ∈ D.rowLens, x ≤ l := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [YoungDiagram.get_rowLens (h := hi)]
    exact le_trans (D.rowLen_anti 0 i (Nat.zero_le i)) hrow
  have hpairD : D.rowLens.Pairwise (· ≥ ·) :=
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦
      D.rowLens_sorted.getElem_ge_getElem_of_le hij.le
  have hsorted : (l :: D.rowLens).Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨hle_l, hpairD⟩
  let lam : (l + m).Partition :=
    Nat.Partition.ofSums (l + m) (((l :: D.rowLens : List ℕ) : Multiset ℕ))
      (by simp [hsumD])
  have hparts : lam.parts = ((l :: D.rowLens : List ℕ) : Multiset ℕ) := by
    simp only [lam, Nat.Partition.ofSums_parts]
    exact Multiset.filter_eq_self.mpr fun x hx ↦ hpos x (Multiset.mem_coe.mp hx)
  have hrl : (YoungDiagram.ofPartition lam).rowLens = l :: D.rowLens := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, hparts, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·) hsorted
  refine ⟨lam, hrl, ?_⟩
  set E := YoungDiagram.ofPartition lam
  have hcolE : E.colLen 0 = 1 + D.colLen 0 := by
    rw [← YoungDiagram.length_rowLens, hrl, List.length_cons, YoungDiagram.length_rowLens,
      Nat.add_comm]
  have hr0 : E.rowLen 0 = l := by
    have h0 : 0 < E.rowLens.length := by simp [hrl]
    rw [← YoungDiagram.get_rowLens (h := h0)]
    have hb : E.rowLens[0] = E.rowLens[0]! := (getElem!_pos E.rowLens 0 h0).symm
    rw [hb, hrl]; rfl
  have hr_succ : ∀ i < D.colLen 0, E.rowLen (1 + i) = D.rowLen i := by
    intro i hi
    have hiD : i < D.rowLens.length := by rwa [YoungDiagram.length_rowLens]
    have hiE : 1 + i < E.rowLens.length := by rw [hrl, List.length_cons]; omega
    rw [← YoungDiagram.get_rowLens (h := hiE), ← YoungDiagram.get_rowLens (h := hiD)]
    have hbE : E.rowLens[1 + i] = E.rowLens[1 + i]! := (getElem!_pos E.rowLens (1 + i) hiE).symm
    have hbD : D.rowLens[i] = D.rowLens[i]! := (getElem!_pos D.rowLens i hiD).symm
    rw [hbE, hbD, hrl, Nat.add_comm 1 i]
    simp
  have htwoE := YoungDiagram.two_mul_contentSum_eq_sum_range (μ := E) (le_refl _)
  have htwoD := YoungDiagram.two_mul_contentSum_eq_sum_range (μ := D) (le_refl _)
  rw [← Nat.Partition.totalContent_def] at htwoE htwoD
  rw [hcolE, Finset.sum_range_add] at htwoE
  have hhead :
      (∑ x ∈ Finset.range 1, (E.rowLen x : ℤ) * ((E.rowLen x : ℤ) - 1 - 2 * (x : ℤ))) =
        2 * (l.choose 2 : ℤ) := by
    simp only [Finset.range_one, Finset.sum_singleton, hr0, Nat.cast_zero, mul_zero, sub_zero]
    exact (two_mul_choose_two_int_mh l).symm
  have htail :
      (∑ x ∈ Finset.range (D.colLen 0),
        (E.rowLen (1 + x) : ℤ) * ((E.rowLen (1 + x) : ℤ) - 1 - 2 * ((1 + x : ℕ) : ℤ))) =
        (∑ x ∈ Finset.range (D.colLen 0),
          (D.rowLen x : ℤ) * ((D.rowLen x : ℤ) - 1 - 2 * (x : ℤ))) -
        2 * (∑ x ∈ Finset.range (D.colLen 0), (D.rowLen x : ℤ)) := by
    have hmul2 :
        2 * (∑ x ∈ Finset.range (D.colLen 0), (D.rowLen x : ℤ)) =
          ∑ x ∈ Finset.range (D.colLen 0), 2 * (D.rowLen x : ℤ) :=
      Finset.mul_sum _ _ _
    rw [hmul2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hr_succ i (Finset.mem_range.mp hi)]
    push_cast
    ring
  have hcardD : (∑ x ∈ Finset.range (D.colLen 0), (D.rowLen x : ℤ)) = (m : ℤ) := by
    exact_mod_cast (D.card_eq_sum_range_rowLen (le_refl _)).symm.trans
      (YoungDiagram.card_ofPartition μ)
  rw [hhead, htail, ← htwoD, hcardD] at htwoE
  linarith

private lemma exists_prepend_row_eq {n m l : ℕ} (hl : 1 ≤ l) (hadd : l + m = n)
    (μ : m.Partition) (hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ l) :
    ∃ lam : n.Partition,
      (YoungDiagram.ofPartition lam).rowLens = l :: (YoungDiagram.ofPartition μ).rowLens ∧
        lam.totalContent = μ.totalContent + (l.choose 2 : ℤ) - (m : ℤ) := by
  subst hadd
  exact exists_prepend_row_totalContent hl μ hrow

/-- **First-row dropping identity for total cell content** (A. Kravchuk, 2024, Lemma 1): for any
partition $\lambda \vdash n$ with $n \ge 1$, setting $\ell_1 = Y(\lambda).\mathrm{rowLen}\ 0$, we
have $1 \le \ell_1 \le n$ and there exists $\mu \vdash n - \ell_1$ with
$Y(\mu).\mathrm{rowLens} = Y(\lambda).\mathrm{rowLens}.\mathrm{tail}$ and
$\kappa(\lambda) = \kappa(\mu) + \binom{\ell_1}{2} - (n - \ell_1)$. -/
theorem exists_tail_row_totalContent {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    let l₁ := (YoungDiagram.ofPartition lam).rowLen 0
    1 ≤ l₁ ∧ l₁ ≤ n ∧
      ∃ μ : (n - l₁).Partition,
        (YoungDiagram.ofPartition μ).rowLens = (YoungDiagram.ofPartition lam).rowLens.tail ∧
          lam.totalContent = μ.totalContent + (l₁.choose 2 : ℤ) - ((n - l₁ : ℕ) : ℤ) := by
  set E := YoungDiagram.ofPartition lam
  have hsumE : E.rowLens.sum = n := E.sum_rowLens_eq_card.trans (YoungDiagram.card_ofPartition lam)
  cases hrl : E.rowLens with
  | nil =>
    rw [hrl] at hsumE
    simp at hsumE
    omega
  | cons l tail =>
    have hl_eq : E.rowLen 0 = l := by
      have h0 : 0 < E.rowLens.length := by simp [hrl]
      rw [← YoungDiagram.get_rowLens (h := h0)]
      have hb : E.rowLens[0] = E.rowLens[0]! := (getElem!_pos E.rowLens 0 h0).symm
      rw [hb, hrl]; rfl
    have hl1 : 1 ≤ l := E.pos_of_mem_rowLens l (by simp [hrl])
    have hsum_cons : l + tail.sum = n := by simpa [hrl] using hsumE
    have hln : l ≤ n := by omega
    have htail_sum : tail.sum = n - l := by omega
    have hpos_tail : ∀ x ∈ tail, x ≠ 0 := fun x hx ↦
      (E.pos_of_mem_rowLens x (by simp [hrl, hx])).ne'
    have hpairE : E.rowLens.Pairwise (· ≥ ·) :=
      List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦
        E.rowLens_sorted.getElem_ge_getElem_of_le hij.le
    have hsort_cons : (l :: tail).Pairwise (· ≥ ·) := by rwa [hrl] at hpairE
    have hle_tail : ∀ x ∈ tail, x ≤ l := (List.pairwise_cons.mp hsort_cons).1
    have hsort_tail : tail.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort_cons).2
    let μ : (n - l).Partition :=
      Nat.Partition.ofSums (n - l) ((tail : Multiset ℕ)) (by simp [htail_sum])
    have hpartsμ : μ.parts = (tail : Multiset ℕ) := by
      simp only [μ, Nat.Partition.ofSums_parts]
      exact Multiset.filter_eq_self.mpr fun x hx ↦ hpos_tail x (Multiset.mem_coe.mp hx)
    have hrlμ : (YoungDiagram.ofPartition μ).rowLens = tail := by
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, hpartsμ, Multiset.coe_sort]
      exact List.mergeSort_eq_self (· ≥ ·) hsort_tail
    have hrowμ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ l := by
      rcases Nat.eq_zero_or_pos ((YoungDiagram.ofPartition μ).colLen 0) with hc | hc
      · have hr0 : (YoungDiagram.ofPartition μ).rowLen 0 = 0 := by
          by_contra hne
          exact absurd ((YoungDiagram.ofPartition μ).mem_iff_lt_colLen.mp
            ((YoungDiagram.ofPartition μ).mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)))
            (by omega)
        omega
      · have h0 : 0 < (YoungDiagram.ofPartition μ).rowLens.length := by
          rwa [YoungDiagram.length_rowLens]
        rw [← YoungDiagram.get_rowLens (h := h0)]
        exact hle_tail _ (by rw [← hrlμ]; exact List.getElem_mem h0)
    obtain ⟨lam'', hrl'', htot''⟩ :=
      exists_prepend_row_eq hl1 (Nat.add_sub_of_le hln) μ hrowμ
    have hrl_eq : (YoungDiagram.ofPartition lam'').rowLens = E.rowLens := by
      rw [hrl'', hrlμ, hrl]
    have hlam_eq : lam = lam'' :=
      YoungDiagram.ofPartition_injective (eq_of_rowLens_eq hrl_eq.symm)
    have htot_eq : lam.totalContent = μ.totalContent + (l.choose 2 : ℤ) - ((n - l : ℕ) : ℤ) := by
      rw [hlam_eq, htot'']
    dsimp only
    rw [hl_eq]
    exact ⟨hl1, hln, μ, by simp [hrlμ], htot_eq⟩

end Nat.Partition

/-! ### Internal Multiplicity-Block Infrastructure for Linear and Small-`n` Segments -/

private structure RBlock where
  part : ℕ
  mult : ℕ

private def rblocksToList (bs : List RBlock) : List ℕ :=
  bs.flatMap fun b ↦ List.replicate b.mult b.part

private def rblocksSum (bs : List RBlock) : ℕ :=
  (bs.map fun b ↦ b.part * b.mult).sum

private def rblocksLen (bs : List RBlock) : ℕ :=
  (bs.map fun b ↦ b.mult).sum

private def rblockTwoSum : List RBlock → ℕ → ℤ
  | [], _ => 0
  | b :: bs, s =>
    (b.mult : ℤ) * (b.part : ℤ) * ((b.part : ℤ) - 2 * (s : ℤ) - (b.mult : ℤ)) +
      rblockTwoSum bs (s + b.mult)

@[local simp]
private lemma rblocksToList_nil : rblocksToList [] = [] := (rfl)

@[local simp]
private lemma rblocksToList_cons (b : RBlock) (bs : List RBlock) :
    rblocksToList (b :: bs) = List.replicate b.mult b.part ++ rblocksToList bs := (rfl)

@[local simp]
private lemma rblocksSum_nil : rblocksSum [] = 0 := (rfl)

@[local simp]
private lemma rblocksSum_cons (b : RBlock) (bs : List RBlock) :
    rblocksSum (b :: bs) = b.part * b.mult + rblocksSum bs := (rfl)

@[local simp]
private lemma rblocksLen_nil : rblocksLen [] = 0 := (rfl)

@[local simp]
private lemma rblocksLen_cons (b : RBlock) (bs : List RBlock) :
    rblocksLen (b :: bs) = b.mult + rblocksLen bs := (rfl)

@[local simp]
private lemma rblockTwoSum_nil (s : ℕ) : rblockTwoSum [] s = 0 := (rfl)

@[local simp]
private lemma rblockTwoSum_cons (b : RBlock) (bs : List RBlock) (s : ℕ) :
    rblockTwoSum (b :: bs) s =
      (b.mult : ℤ) * (b.part : ℤ) * ((b.part : ℤ) - 2 * (s : ℤ) - (b.mult : ℤ)) +
        rblockTwoSum bs (s + b.mult) := (rfl)

private def RChain : ℕ → List RBlock → Prop
  | _, [] => True
  | M, b :: bs => 0 < b.part ∧ b.part ≤ M ∧ RChain b.part bs

@[local simp]
private lemma RChain_nil (M : ℕ) : RChain M [] = True := (rfl)

@[local simp]
private lemma RChain_cons (M p m : ℕ) (bs : List RBlock) :
    RChain M (⟨p, m⟩ :: bs) = (0 < p ∧ p ≤ M ∧ RChain p bs) := (rfl)

private lemma RChain.mono {M M' : ℕ} {bs : List RBlock} (h : RChain M bs) (hle : M ≤ M') :
    RChain M' bs := by
  cases bs with
  | nil => trivial
  | cons b bs => exact ⟨h.1, le_trans h.2.1 hle, h.2.2⟩

private lemma length_rblocksToList (bs : List RBlock) :
    (rblocksToList bs).length = rblocksLen bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

private lemma sum_rblocksToList (bs : List RBlock) :
    (rblocksToList bs).sum = rblocksSum bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Nat.mul_comm b.mult b.part, ih]

private lemma mem_rblocksToList_iff {bs : List RBlock} {x : ℕ} :
    x ∈ rblocksToList bs ↔ ∃ b ∈ bs, 0 < b.mult ∧ x = b.part := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [rblocksToList_cons, List.mem_append, List.mem_replicate, List.mem_cons, ih]
    constructor
    · rintro (⟨hne, rfl⟩ | ⟨b', hb', hm, rfl⟩)
      · exact ⟨b, Or.inl rfl, Nat.pos_of_ne_zero hne, rfl⟩
      · exact ⟨b', Or.inr hb', hm, rfl⟩
    · rintro ⟨b', rfl | hb', hm, rfl⟩
      · exact Or.inl ⟨hm.ne', rfl⟩
      · exact Or.inr ⟨b', hb', hm, rfl⟩

private lemma RChain.part_pos {M : ℕ} {bs : List RBlock} (h : RChain M bs) :
    ∀ b ∈ bs, 0 < b.mult → 0 < b.part := by
  induction bs generalizing M with
  | nil => simp
  | cons b₀ bs ih =>
    simp only [List.mem_cons]
    rintro b (rfl | hb) hm
    · exact h.1
    · exact ih h.2.2 b hb hm

private lemma RChain.part_le {M : ℕ} {bs : List RBlock} (h : RChain M bs) :
    ∀ b ∈ bs, 0 < b.mult → b.part ≤ M := by
  induction bs generalizing M with
  | nil => simp
  | cons b₀ bs ih =>
    simp only [List.mem_cons]
    rintro b (rfl | hb) hm
    · exact h.2.1
    · exact ih (h.2.2.mono h.2.1) b hb hm

private lemma RChain.pairwise {M : ℕ} {bs : List RBlock} (h : RChain M bs) :
    (rblocksToList bs).Pairwise (· ≥ ·) := by
  induction bs generalizing M with
  | nil => simp
  | cons b bs ih =>
    rw [rblocksToList_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl _)), ih h.2.2, ?_⟩
    intro x hx y hy
    rw [List.mem_replicate] at hx
    obtain ⟨b', hb', hm, rfl⟩ := mem_rblocksToList_iff.mp hy
    rw [hx.2]
    exact h.2.2.part_le b' hb' hm

private lemma single_rblock_sum (μ t s : ℕ) :
    (∑ j ∈ Finset.range t, (μ : ℤ) * ((μ : ℤ) - 1 - 2 * ((s + j : ℕ) : ℤ))) =
      (t : ℤ) * (μ : ℤ) * ((μ : ℤ) - 2 * (s : ℤ) - (t : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_rblocksToList_eq (bs : List RBlock) (s : ℕ) :
    (∑ i ∈ Finset.range (rblocksToList bs).length,
      ((rblocksToList bs)[i]! : ℤ) *
        (((rblocksToList bs)[i]! : ℤ) - 1 - 2 * ((s + i : ℕ) : ℤ))) =
      rblockTwoSum bs s := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [rblocksToList_cons, List.length_append, List.length_replicate,
      Finset.sum_range_add, rblockTwoSum_cons]
    congr 1
    · have h1 : ∀ j ∈ Finset.range b.mult,
          ((List.replicate b.mult b.part ++ rblocksToList bs)[j]! : ℤ) *
            (((List.replicate b.mult b.part ++ rblocksToList bs)[j]! : ℤ) - 1 -
              2 * ((s + j : ℕ) : ℤ)) =
          (b.part : ℤ) * ((b.part : ℤ) - 1 - 2 * ((s + j : ℕ) : ℤ)) := by
        intro j hj
        have hlt : j < (List.replicate b.mult b.part).length := by
          simpa using Finset.mem_range.mp hj
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hlt,
          List.getElem?_replicate]
        simp [Finset.mem_range.mp hj]
      rw [Finset.sum_congr rfl h1, single_rblock_sum]
    · have h2 : ∀ j ∈ Finset.range (rblocksToList bs).length,
          ((List.replicate b.mult b.part ++ rblocksToList bs)[b.mult + j]! : ℤ) *
            (((List.replicate b.mult b.part ++ rblocksToList bs)[b.mult + j]! : ℤ) - 1 -
              2 * ((s + (b.mult + j) : ℕ) : ℤ)) =
          ((rblocksToList bs)[j]! : ℤ) *
            (((rblocksToList bs)[j]! : ℤ) - 1 - 2 * (((s + b.mult) + j : ℕ) : ℤ)) := by
        intro j _
        have hle : (List.replicate b.mult b.part).length ≤ b.mult + j := by simp
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hle]
        simp [Nat.add_assoc]
      rw [Finset.sum_congr rfl h2, ih (s + b.mult)]

private lemma exists_rchain_partition {n M : ℕ} {k : ℤ} (bs : List RBlock)
    (hchain : RChain M bs) (hsum : rblocksSum bs = n) (hlen : rblocksLen bs ≤ M)
    (hk : rblockTwoSum bs 0 = 2 * k) :
    ∃ μ : n.Partition,
      μ.totalContent = k ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ M := by
  let μ : n.Partition := Nat.Partition.ofSums n ((rblocksToList bs : Multiset ℕ))
    (by rw [Multiset.sum_coe, sum_rblocksToList, hsum])
  have hparts : μ.parts = (rblocksToList bs : Multiset ℕ) := by
    simp only [μ, Nat.Partition.ofSums_parts]
    refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
    obtain ⟨b, hb, hm, rfl⟩ := mem_rblocksToList_iff.mp (Multiset.mem_coe.mp hx)
    exact (hchain.part_pos b hb hm).ne'
  have hrl : (YoungDiagram.ofPartition μ).rowLens = rblocksToList bs := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, hparts, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·) hchain.pairwise
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 = rblocksLen bs := by
    rw [← YoungDiagram.length_rowLens, hrl, length_rblocksToList]
  have htwo := YoungDiagram.two_mul_contentSum_eq_sum_range
    (μ := YoungDiagram.ofPartition μ) (le_refl _)
  rw [← Nat.Partition.totalContent_def] at htwo
  have hsum_eq :
      (∑ i ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0),
        ((YoungDiagram.ofPartition μ).rowLen i : ℤ) *
          (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - 1 - 2 * (i : ℤ))) =
        rblockTwoSum bs 0 := by
    have hcl : (YoungDiagram.ofPartition μ).colLen 0 = (rblocksToList bs).length := by
      rw [← YoungDiagram.length_rowLens, hrl]
    rw [hcl, ← sum_range_rblocksToList_eq bs 0]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i < (YoungDiagram.ofPartition μ).rowLens.length := by
      rw [hrl]; exact Finset.mem_range.mp hi
    have hrow : (YoungDiagram.ofPartition μ).rowLen i = (rblocksToList bs)[i]! := by
      rw [← YoungDiagram.get_rowLens (h := hil)]
      have hi' : i < (rblocksToList bs).length := by rwa [hrl] at hil
      simp [hrl, hi']
    simp [hrow]
  have htot : μ.totalContent = k := by linarith
  have hr0 : (YoungDiagram.ofPartition μ).rowLen 0 ≤ M := by
    rcases Nat.eq_zero_or_pos ((YoungDiagram.ofPartition μ).colLen 0) with hc | hc
    · have hz : (YoungDiagram.ofPartition μ).rowLen 0 = 0 := by
        by_contra hne
        exact absurd ((YoungDiagram.ofPartition μ).mem_iff_lt_colLen.mp
          ((YoungDiagram.ofPartition μ).mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)))
          (by omega)
      omega
    · have hil : 0 < (YoungDiagram.ofPartition μ).rowLens.length := by
        rwa [YoungDiagram.length_rowLens]
      have hmem : (YoungDiagram.ofPartition μ).rowLen 0 ∈ rblocksToList bs := by
        rw [← hrl, ← YoungDiagram.get_rowLens (h := hil)]
        exact List.getElem_mem hil
      obtain ⟨b, hb, hm, heq⟩ := mem_rblocksToList_iff.mp hmem
      rw [heq]
      exact hchain.part_le b hb hm
  exact ⟨μ, htot, hr0, hcol ▸ hlen⟩

private lemma exists_rchain_neg {n M : ℕ} {k : ℤ}
    (h : ∃ μ : n.Partition,
      μ.totalContent = k ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ M) :
    ∃ μ : n.Partition,
      μ.totalContent = -k ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ M := by
  obtain ⟨μ, htot, hrow, hcol⟩ := h
  refine ⟨μ.conjugate, ?_, ?_, ?_⟩
  · rw [Nat.Partition.totalContent_conjugate, htot]
  · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
    exact hcol
  · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
    exact hrow

/-! ### Symbolic Linear-Segment Constructions Mod 4 -/

private lemma linear_mod4_one {q : ℕ} (hq : 4 ≤ q) {k : ℕ} (hk : k ≤ 4 * q + 1) :
    ∃ μ : (4 * q + 1).Partition,
      μ.totalContent = (k : ℤ) ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ (4 * q + 4) / 2 ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ (4 * q + 4) / 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine exists_rchain_partition [⟨2 * q + 1, 1⟩, ⟨1, 2 * q⟩]
      (by simp; omega) (by simp; omega) (by simp; omega) ?_
    simp; ring
  · rcases le_or_gt k (q - 1) with hk1 | hk1
    · set u := k - 1; set w := 2 * q - 2 - 2 * u
      have hw : 2 * w = 4 * q + 1 - (4 * u + 5) := by omega
      have hu : k = u + 1 := by omega
      refine exists_rchain_partition [⟨2 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega) ?_
      rw [hu]; simp; ring
    · rcases eq_or_lt_of_le (by omega : q ≤ k) with rfl | hk2
      · refine exists_rchain_partition
          [⟨q + 2, 1⟩, ⟨q, 1⟩, ⟨3, 2⟩, ⟨2, q - 4⟩, ⟨1, 1⟩]
          (by simp; omega) (by simp; omega) (by simp; omega) ?_
        obtain ⟨d, rfl⟩ : ∃ d, q = d + 4 := ⟨q - 4, by omega⟩
        simp; ring
      · rcases le_or_gt k (2 * q) with hk3 | hk3
        · set u := 2 * q - k; set w := 2 * q - 2 - 2 * u
          have hw : w = k - 2 - u := by omega
          have hk_eq : k = u + w + 2 := by omega
          refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨2 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
            (by simp; omega) (by simp; omega) (by simp; omega) ?_
          rw [hk_eq]; simp; ring
        · rcases eq_or_lt_of_le (by omega : 2 * q + 1 ≤ k) with rfl | hk4
          · refine exists_rchain_partition
              [⟨q + 2, 1⟩, ⟨q, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, q - 4⟩]
              (by simp; omega) (by simp; omega) (by simp; omega) ?_
            obtain ⟨d, rfl⟩ : ∃ d, q = d + 4 := ⟨q - 4, by omega⟩
            simp; ring
          · rcases le_or_gt k (3 * q) with hk5 | hk5
            · set u := k - (2 * q + 2); set w := 2 * q - 3 - 2 * u
              have hk_eq : k = 3 * u + w + 5 := by omega
              refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                (by simp; omega) (by simp; omega) (by simp; omega) ?_
              rw [hk_eq]; simp; ring
            · rcases eq_or_lt_of_le (by omega : 3 * q + 1 ≤ k) with rfl | hk6
              · refine exists_rchain_partition
                  [⟨q + 2, 1⟩, ⟨q + 1, 1⟩, ⟨4, 1⟩, ⟨2, q - 3⟩]
                  (by simp; omega) (by simp; omega) (by simp; omega) ?_
                obtain ⟨d, rfl⟩ : ∃ d, q = d + 3 := ⟨q - 3, by omega⟩
                simp; ring
              · rcases le_or_gt k (4 * q) with hk7 | hk7
                · set u := 4 * q - k; set w := 2 * q - 3 - 2 * u
                  have hk_eq : k = 3 * u + 2 * w + 6 := by omega
                  refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                    (by simp; omega) (by simp; omega) (by simp; omega) ?_
                  rw [hk_eq]; simp; ring
                · have rfl_k : k = 4 * q + 1 := by omega
                  subst rfl_k
                  refine exists_rchain_partition [⟨2 * q + 2, 1⟩, ⟨1, 2 * q - 1⟩]
                    (by simp; omega) (by simp; omega) (by simp; omega) ?_
                  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
                  simp [show 2 * (d + 1) - 1 = 2 * d + 1 by omega]; ring

private lemma linear_mod4_three {q : ℕ} (hq : 6 ≤ q) {k : ℕ} (hk : k ≤ 4 * q + 3) :
    ∃ μ : (4 * q + 3).Partition,
      μ.totalContent = (k : ℤ) ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ (4 * q + 6) / 2 ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ (4 * q + 6) / 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine exists_rchain_partition [⟨2 * q + 2, 1⟩, ⟨1, 2 * q + 1⟩]
      (by simp; omega) (by simp; omega) (by simp; omega) ?_
    simp; ring
  · rcases le_or_gt k q with hk1 | hk1
    · set u := k - 1; set w := 2 * q - 1 - 2 * u
      have hu : k = u + 1 := by omega
      refine exists_rchain_partition [⟨2 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega) ?_
      rw [hu]; simp; ring
    · rcases eq_or_lt_of_le (by omega : q + 1 ≤ k) with rfl | hk2
      · refine exists_rchain_partition
          [⟨q + 3, 1⟩, ⟨q, 1⟩, ⟨3, 2⟩, ⟨2, q - 4⟩, ⟨1, 2⟩]
          (by simp; omega) (by simp; omega) (by simp; omega) ?_
        obtain ⟨d, rfl⟩ : ∃ d, q = d + 4 := ⟨q - 4, by omega⟩
        simp; ring
      · rcases le_or_gt k (2 * q + 1) with hk3 | hk3
        · set u := 2 * q + 1 - k; set w := 2 * q - 1 - 2 * u
          have hk_eq : k = u + w + 2 := by omega
          refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨2 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
            (by simp; omega) (by simp; omega) (by simp; omega) ?_
          rw [hk_eq]; simp; ring
        · rcases eq_or_lt_of_le (by omega : 2 * q + 2 ≤ k) with rfl | hk4
          · refine exists_rchain_partition
              [⟨q + 4, 1⟩, ⟨q - 1, 1⟩, ⟨3, 3⟩, ⟨2, q - 6⟩, ⟨1, 3⟩]
              (by simp; omega) (by simp; omega) (by simp; omega) ?_
            obtain ⟨d, rfl⟩ : ∃ d, q = d + 6 := ⟨q - 6, by omega⟩
            simp [show d + 6 - 1 = d + 5 by omega]; ring
          · rcases le_or_gt k (3 * q + 1) with hk5 | hk5
            · set u := k - (2 * q + 3); set w := 2 * q - 2 - 2 * u
              have hk_eq : k = 3 * u + w + 5 := by omega
              refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                (by simp; omega) (by simp; omega) (by simp; omega) ?_
              rw [hk_eq]; simp; ring
            · rcases eq_or_lt_of_le (by omega : 3 * q + 2 ≤ k) with rfl | hk6
              · refine exists_rchain_partition
                  [⟨q + 2, 1⟩, ⟨q + 1, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨2, q - 4⟩]
                  (by simp; omega) (by simp; omega) (by simp; omega) ?_
                obtain ⟨d, rfl⟩ : ∃ d, q = d + 4 := ⟨q - 4, by omega⟩
                simp; ring
              · rcases le_or_gt k (4 * q + 2) with hk7 | hk7
                · set u := 4 * q + 2 - k; set w := 2 * q - 2 - 2 * u
                  have hk_eq : k = 3 * u + 2 * w + 6 := by omega
                  refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                    (by simp; omega) (by simp; omega) (by simp; omega) ?_
                  rw [hk_eq]; simp; ring
                · have rfl_k : k = 4 * q + 3 := by omega
                  subst rfl_k
                  refine exists_rchain_partition [⟨2 * q + 3, 1⟩, ⟨1, 2 * q⟩]
                    (by simp; omega) (by simp; omega) (by simp; omega) ?_
                  simp; ring

private lemma linear_mod4_zero {q : ℕ} (hq : 6 ≤ q) {k : ℕ} (hk : k ≤ 4 * q) :
    ∃ μ : (4 * q).Partition,
      μ.totalContent = (k : ℤ) ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ (4 * q + 3) / 2 ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ (4 * q + 3) / 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine exists_rchain_partition [⟨q + 1, 2⟩, ⟨2, q - 1⟩]
      (by simp; omega) (by simp; omega) (by simp; omega) ?_
    obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
    simp; ring
  · rcases eq_or_ne k 1 with rfl | hk1
    · refine exists_rchain_partition [⟨q + 1, 1⟩, ⟨q, 1⟩, ⟨4, 1⟩, ⟨2, q - 3⟩, ⟨1, 1⟩]
        (by simp; omega) (by simp; omega) (by simp; omega) ?_
      obtain ⟨d, rfl⟩ : ∃ d, q = d + 3 := ⟨q - 3, by omega⟩
      simp; ring
    · rcases le_or_gt k (q - 1) with hk2 | hk2
      · set u := k - 2; set w := 2 * q - 5 - 2 * u
        have hu : k = u + 2 := by omega
        refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
          (by simp; omega) (by simp; omega) (by simp; omega) ?_
        rw [hu]; simp; ring
      · rcases eq_or_lt_of_le (by omega : q ≤ k) with rfl | hk3
        · refine exists_rchain_partition [⟨q + 1, 1⟩, ⟨q, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, q - 4⟩]
            (by simp; omega) (by simp; omega) (by simp; omega) ?_
          obtain ⟨d, rfl⟩ : ∃ d, q = d + 4 := ⟨q - 4, by omega⟩
          simp; ring
        · rcases le_or_gt k (2 * q - 2) with hk4 | hk4
          · set u := 2 * q - 2 - k; set w := 2 * q - 5 - 2 * u
            have hk_eq : k = u + w + 3 := by omega
            refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
              (by simp; omega) (by simp; omega) (by simp; omega) ?_
            rw [hk_eq]; simp; ring
          · rcases eq_or_lt_of_le (by omega : 2 * q - 1 ≤ k) with rfl | hk5
            · refine exists_rchain_partition
                [⟨q + 2, 1⟩, ⟨q - 1, 1⟩, ⟨4, 1⟩, ⟨3, 2⟩, ⟨2, q - 6⟩, ⟨1, 1⟩]
                (by simp; omega) (by simp; omega) (by simp; omega) ?_
              obtain ⟨d, rfl⟩ : ∃ d, q = d + 6 := ⟨q - 6, by omega⟩
              simp [show d + 6 - 1 = d + 5 by omega, show 2 * (d + 6) - 1 = 2 * d + 11 by omega]
              ring
            · rcases eq_or_lt_of_le (by omega : 2 * q ≤ k) with rfl | hk6
              · refine exists_rchain_partition [⟨q + 2, 1⟩, ⟨q + 1, 1⟩, ⟨2, q - 2⟩, ⟨1, 1⟩]
                  (by simp; omega) (by simp; omega) (by simp; omega) ?_
                obtain ⟨d, rfl⟩ : ∃ d, q = d + 2 := ⟨q - 2, by omega⟩
                simp; ring
              · rcases eq_or_lt_of_le (by omega : 2 * q + 1 ≤ k) with rfl | hk7
                · refine exists_rchain_partition
                    [⟨q + 2, 1⟩, ⟨q - 1, 1⟩, ⟨4, 2⟩, ⟨2, q - 5⟩, ⟨1, 1⟩]
                    (by simp; omega) (by simp; omega) (by simp; omega) ?_
                  obtain ⟨d, rfl⟩ : ∃ d, q = d + 5 := ⟨q - 5, by omega⟩
                  simp [show d + 5 - 1 = d + 4 by omega]; ring
                · rcases le_or_gt k (3 * q - 2) with hk8 | hk8
                  · set u := k - (2 * q + 2); set w := 2 * q - 6 - 2 * u
                    have hk_eq : k = 3 * u + w + 8 := by omega
                    refine exists_rchain_partition
                      [⟨4 + u + w, 1⟩, ⟨5 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                      (by simp; omega) (by simp; omega) (by simp; omega) ?_
                    rw [hk_eq]; simp; ring
                  · rcases eq_or_lt_of_le (by omega : 3 * q - 1 ≤ k) with rfl | hk9
                    · refine exists_rchain_partition
                        [⟨q + 2, 1⟩, ⟨q, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, q - 5⟩, ⟨1, 1⟩]
                        (by simp; omega) (by simp; omega) (by simp; omega) ?_
                      obtain ⟨d, rfl⟩ : ∃ d, q = d + 5 := ⟨q - 5, by omega⟩
                      simp [show 3 * (d + 5) - 1 = 3 * d + 14 by omega]; ring
                    · rcases le_or_gt k (4 * q - 3) with hk10 | hk10
                      · set u := 4 * q - 3 - k; set w := 2 * q - 6 - 2 * u
                        have hk_eq : k = 3 * u + 2 * w + 9 := by omega
                        refine exists_rchain_partition
                          [⟨5 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                          (by simp; omega) (by simp; omega) (by simp; omega) ?_
                        rw [hk_eq]; simp; ring
                      · rcases eq_or_lt_of_le (by omega : 4 * q - 2 ≤ k) with rfl | hk11
                        · refine exists_rchain_partition [⟨q + 2, 2⟩, ⟨2, q - 3⟩, ⟨1, 2⟩]
                            (by simp; omega) (by simp; omega) (by simp; omega) ?_
                          obtain ⟨d, rfl⟩ : ∃ d, q = d + 3 := ⟨q - 3, by omega⟩
                          simp [show 4 * (d + 3) - 2 = 4 * d + 10 by omega]; ring
                        · rcases eq_or_lt_of_le (by omega : 4 * q - 1 ≤ k) with rfl | hk12
                          · refine exists_rchain_partition [⟨2 * q + 1, 1⟩, ⟨2, 1⟩, ⟨1, 2 * q - 3⟩]
                              (by simp; omega) (by simp; omega) (by simp; omega) ?_
                            obtain ⟨d, rfl⟩ : ∃ d, q = d + 2 := ⟨q - 2, by omega⟩
                            simp [show 2 * (d + 2) - 3 = 2 * d + 1 by omega,
                              show 4 * (d + 2) - 1 = 4 * d + 7 by omega]
                            ring
                          · have rfl_k : k = 4 * q := by omega
                            subst rfl_k
                            refine exists_rchain_partition [⟨q + 2, 2⟩, ⟨2, q - 2⟩]
                              (by simp; omega) (by simp; omega) (by simp; omega) ?_
                            obtain ⟨d, rfl⟩ : ∃ d, q = d + 2 := ⟨q - 2, by omega⟩
                            simp; ring

private lemma linear_mod4_two {q : ℕ} (hq : 6 ≤ q) {k : ℕ} (hk : k ≤ 4 * q + 2) :
    ∃ μ : (4 * q + 2).Partition,
      μ.totalContent = (k : ℤ) ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ (4 * q + 5) / 2 ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ (4 * q + 5) / 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine exists_rchain_partition [⟨q + 2, 1⟩, ⟨q + 1, 1⟩, ⟨2, q - 1⟩, ⟨1, 1⟩]
      (by simp; omega) (by simp; omega) (by simp; omega) ?_
    obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
    simp; ring
  · rcases eq_or_ne k 1 with rfl | hk1
    · refine exists_rchain_partition [⟨q + 2, 1⟩, ⟨q, 1⟩, ⟨3, 2⟩, ⟨2, q - 3⟩]
        (by simp; omega) (by simp; omega) (by simp; omega) ?_
      obtain ⟨d, rfl⟩ : ∃ d, q = d + 3 := ⟨q - 3, by omega⟩
      simp; ring
    · rcases le_or_gt k (q - 1) with hk2 | hk2
      · set u := k - 2; set w := 2 * q - 4 - 2 * u
        have hu : k = u + 2 := by omega
        refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
          (by simp; omega) (by simp; omega) (by simp; omega) ?_
        rw [hu]; simp; ring
      · rcases eq_or_lt_of_le (by omega : q ≤ k) with rfl | hk3
        · refine exists_rchain_partition
            [⟨q + 3, 1⟩, ⟨q - 1, 1⟩, ⟨5, 1⟩, ⟨2, q - 5⟩, ⟨1, 5⟩]
            (by simp; omega) (by simp; omega) (by simp; omega) ?_
          obtain ⟨d, rfl⟩ : ∃ d, q = d + 5 := ⟨q - 5, by omega⟩
          simp [show d + 5 - 1 = d + 4 by omega]; ring
        · rcases le_or_gt k (2 * q - 1) with hk4 | hk4
          · set u := 2 * q - 1 - k; set w := 2 * q - 4 - 2 * u
            have hk_eq : k = u + w + 3 := by omega
            refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
              (by simp; omega) (by simp; omega) (by simp; omega) ?_
            rw [hk_eq]; simp; ring
          · rcases eq_or_lt_of_le (by omega : 2 * q ≤ k) with rfl | hk5
            · refine exists_rchain_partition
                [⟨q + 1, 1⟩, ⟨q, 1⟩, ⟨6, 1⟩, ⟨4, 1⟩, ⟨2, q - 6⟩, ⟨1, 3⟩]
                (by simp; omega) (by simp; omega) (by simp; omega) ?_
              obtain ⟨d, rfl⟩ : ∃ d, q = d + 6 := ⟨q - 6, by omega⟩
              simp; ring
            · rcases eq_or_lt_of_le (by omega : 2 * q + 1 ≤ k) with rfl | hk6
              · refine exists_rchain_partition [⟨q + 2, 2⟩, ⟨2, q - 1⟩]
                  (by simp; omega) (by simp; omega) (by simp; omega) ?_
                obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
                simp; ring
              · rcases eq_or_lt_of_le (by omega : 2 * q + 2 ≤ k) with rfl | hk7
                · refine exists_rchain_partition
                    [⟨q + 3, 1⟩, ⟨q, 1⟩, ⟨3, 2⟩, ⟨2, q - 4⟩, ⟨1, 1⟩]
                    (by simp; omega) (by simp; omega) (by simp; omega) ?_
                  obtain ⟨d, rfl⟩ : ∃ d, q = d + 4 := ⟨q - 4, by omega⟩
                  simp; ring
                · rcases le_or_gt k (3 * q) with hk8 | hk8
                  · set u := k - (2 * q + 3); set w := 2 * q - 5 - 2 * u
                    have hk_eq : k = 3 * u + w + 8 := by omega
                    refine exists_rchain_partition
                      [⟨4 + u + w, 1⟩, ⟨5 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                      (by simp; omega) (by simp; omega) (by simp; omega) ?_
                    rw [hk_eq]; simp; ring
                  · rcases eq_or_lt_of_le (by omega : 3 * q + 1 ≤ k) with rfl | hk9
                    · refine exists_rchain_partition
                        [⟨q + 2, 1⟩, ⟨q + 1, 1⟩, ⟨5, 1⟩, ⟨2, q - 4⟩, ⟨1, 2⟩]
                        (by simp; omega) (by simp; omega) (by simp; omega) ?_
                      obtain ⟨d, rfl⟩ : ∃ d, q = d + 4 := ⟨q - 4, by omega⟩
                      simp; ring
                    · rcases le_or_gt k (4 * q - 1) with hk10 | hk10
                      · set u := 4 * q - 1 - k; set w := 2 * q - 5 - 2 * u
                        have hk_eq : k = 3 * u + 2 * w + 9 := by omega
                        refine exists_rchain_partition
                          [⟨5 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
                          (by simp; omega) (by simp; omega) (by simp; omega) ?_
                        rw [hk_eq]; simp; ring
                      · rcases eq_or_lt_of_le (by omega : 4 * q ≤ k) with rfl | hk11
                        · refine exists_rchain_partition
                            [⟨2 * q - 4, 1⟩, ⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2 * q - 11⟩]
                            (by simp; omega) (by simp; omega) (by simp; omega) ?_
                          obtain ⟨d, rfl⟩ : ∃ d, q = d + 6 := ⟨q - 6, by omega⟩
                          simp [show 2 * (d + 6) - 4 = 2 * d + 8 by omega,
                            show 2 * (d + 6) - 11 = 2 * d + 1 by omega]
                          ring
                        · rcases eq_or_lt_of_le (by omega : 4 * q + 1 ≤ k) with rfl | hk12
                          · refine exists_rchain_partition [⟨2 * q + 2, 1⟩, ⟨2, 1⟩, ⟨1, 2 * q - 2⟩]
                              (by simp; omega) (by simp; omega) (by simp; omega) ?_
                            obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
                            simp [show 2 * (d + 1) - 2 = 2 * d by omega]; ring
                          · have rfl_k : k = 4 * q + 2 := by omega
                            subst rfl_k
                            refine exists_rchain_partition
                              [⟨q + 3, 1⟩, ⟨q + 2, 1⟩, ⟨2, q - 2⟩, ⟨1, 1⟩]
                              (by simp; omega) (by simp; omega) (by simp; omega) ?_
                            obtain ⟨d, rfl⟩ : ∃ d, q = d + 2 := ⟨q - 2, by omega⟩
                            simp; ring

/-! ### Finite Base Witnesses for `m ∈ {16, 17, 18, 19, 20, 22, 23}` and `n ∈ [48, 55]` -/

private def okChainGo : List RBlock → ℕ → Bool
  | [], _ => true
  | b :: rest, cap => (0 < b.part) && (b.part ≤ cap) && okChainGo rest b.part

private def checkRowList (m M : ℕ) (r : ℤ) (bs : List RBlock) : Bool :=
  okChainGo bs M && (rblocksSum bs == m) && (rblocksLen bs ≤ M) && (rblockTwoSum bs 0 == 2 * r)

private lemma rchain_of_go :
    ∀ (bs : List RBlock) (cap : ℕ), okChainGo bs cap = true → RChain cap bs
  | [], _, _ => trivial
  | b :: rest, cap, h => by
    simp only [okChainGo, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, rchain_of_go rest b.part h.2⟩

private lemma exists_of_checkRowList {m M : ℕ} {r : ℤ} {bs : List RBlock}
    (h : checkRowList m M r bs = true) :
    ∃ μ : m.Partition,
      μ.totalContent = r ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ M := by
  simp only [checkRowList, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact exists_rchain_partition bs (rchain_of_go bs M h.1.1.1) h.1.1.2 h.1.2 h.2

private lemma small_linear_19_20_22_23 {m k : ℕ} (hm1 : 19 ≤ m) (hm2 : m ≤ 23) (hk : k ≤ m) :
    ∃ μ : m.Partition,
      μ.totalContent = (k : ℤ) ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ (m + 3) / 2 ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ (m + 3) / 2 := by
  rcases (show m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · rcases (show k = 0 ∨ (1 ≤ k ∧ k ≤ 4) ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 9) ∨ k = 10 ∨
        (11 ≤ k ∧ k ≤ 13) ∨ k = 14 ∨ (15 ≤ k ∧ k ≤ 18) ∨ k = 19 by omega) with
      rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl
    · exact exists_of_checkRowList (bs := [⟨10, 1⟩, ⟨1, 9⟩]) (by decide)
    · set u := k - 1; set w := 7 - 2 * u
      have hu : k = u + 1 := by omega
      refine exists_rchain_partition [⟨2 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hu]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨4, 1⟩, ⟨3, 2⟩, ⟨1, 2⟩]) (by decide)
    · set u := 9 - k; set w := 7 - 2 * u
      have hk_eq : k = u + w + 2 := by omega
      refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨2 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨4, 1⟩, ⟨2, 3⟩, ⟨1, 1⟩]) (by decide)
    · set u := k - 11; set w := 6 - 2 * u
      have hk_eq : k = 3 * u + w + 5 := by omega
      refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨6, 1⟩, ⟨5, 2⟩, ⟨3, 1⟩]) (by decide)
    · set u := 18 - k; set w := 6 - 2 * u
      have hk_eq : k = 3 * u + 2 * w + 6 := by omega
      refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨11, 1⟩, ⟨1, 8⟩]) (by decide)
  · rcases (show k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k ≤ 4) ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 8) ∨
        k = 9 ∨ k = 10 ∨ k = 11 ∨ (12 ≤ k ∧ k ≤ 13) ∨ k = 14 ∨
        (15 ≤ k ∧ k ≤ 17) ∨ k = 18 ∨ k = 19 ∨ k = 20 by omega) with
      rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl | rfl | ⟨h1, h2⟩ | rfl |
      ⟨h1, h2⟩ | rfl | rfl | rfl
    · exact exists_of_checkRowList (bs := [⟨6, 2⟩, ⟨2, 4⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨6, 1⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨2, 2⟩, ⟨1, 1⟩]) (by decide)
    · set u := k - 2; set w := 5 - 2 * u
      have hu : k = u + 2 := by omega
      refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hu]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨6, 1⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩]) (by decide)
    · set u := 8 - k; set w := 5 - 2 * u
      have hk_eq : k = u + w + 3 := by omega
      refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨6, 1⟩, ⟨3, 1⟩, ⟨1, 4⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨6, 1⟩, ⟨2, 3⟩, ⟨1, 1⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨4, 3⟩, ⟨1, 1⟩]) (by decide)
    · set u := k - 12; set w := 4 - 2 * u
      have hk_eq : k = 3 * u + w + 8 := by omega
      refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨5 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 1⟩]) (by decide)
    · set u := 17 - k; set w := 4 - 2 * u
      have hk_eq : k = 3 * u + 2 * w + 9 := by omega
      refine exists_rchain_partition [⟨5 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨7, 2⟩, ⟨2, 2⟩, ⟨1, 2⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨11, 1⟩, ⟨2, 1⟩, ⟨1, 7⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 2⟩, ⟨2, 3⟩]) (by decide)
  · simpa using linear_mod4_one (q := 5) (by decide) hk
  · rcases (show k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k ≤ 4) ∨ k = 5 ∨ (6 ≤ k ∧ k ≤ 9) ∨
        k = 10 ∨ k = 11 ∨ k = 12 ∨ (13 ≤ k ∧ k ≤ 15) ∨ k = 16 ∨
        (17 ≤ k ∧ k ≤ 19) ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with
      rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl | rfl | ⟨h1, h2⟩ | rfl |
      ⟨h1, h2⟩ | rfl | rfl | rfl
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨6, 1⟩, ⟨2, 4⟩, ⟨1, 1⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 2⟩]) (by decide)
    · set u := k - 2; set w := 6 - 2 * u
      have hu : k = u + 2 := by omega
      refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hu]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨5, 1⟩, ⟨2, 1⟩, ⟨1, 6⟩]) (by decide)
    · set u := 9 - k; set w := 6 - 2 * u
      have hk_eq : k = u + w + 3 := by omega
      refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨6, 1⟩, ⟨1, 7⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 2⟩, ⟨2, 4⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩]) (by decide)
    · set u := k - 13; set w := 5 - 2 * u
      have hk_eq : k = 3 * u + w + 8 := by omega
      refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨5 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨6, 1⟩, ⟨5, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩]) (by decide)
    · set u := 19 - k; set w := 5 - 2 * u
      have hk_eq : k = 3 * u + 2 * w + 9 := by omega
      refine exists_rchain_partition [⟨5 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨4, 1⟩, ⟨3, 3⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨12, 1⟩, ⟨2, 1⟩, ⟨1, 8⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨7, 1⟩, ⟨2, 3⟩, ⟨1, 1⟩]) (by decide)
  · rcases (show k = 0 ∨ (1 ≤ k ∧ k ≤ 5) ∨ k = 6 ∨ (7 ≤ k ∧ k ≤ 11) ∨ k = 12 ∨
        (13 ≤ k ∧ k ≤ 16) ∨ k = 17 ∨ (18 ≤ k ∧ k ≤ 22) ∨ k = 23 by omega) with
      rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl
    · exact exists_of_checkRowList (bs := [⟨12, 1⟩, ⟨1, 11⟩]) (by decide)
    · set u := k - 1; set w := 9 - 2 * u
      have hu : k = u + 1 := by omega
      refine exists_rchain_partition [⟨2 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hu]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 2⟩]) (by decide)
    · set u := 11 - k; set w := 9 - 2 * u
      have hk_eq : k = u + w + 2 := by omega
      refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨2 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨10, 1⟩, ⟨3, 2⟩, ⟨2, 2⟩, ⟨1, 3⟩]) (by decide)
    · set u := k - 13; set w := 8 - 2 * u
      have hk_eq : k = 3 * u + w + 5 := by omega
      refine exists_rchain_partition [⟨3 + u + w, 1⟩, ⟨4 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨6, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩]) (by decide)
    · set u := 22 - k; set w := 8 - 2 * u
      have hk_eq : k = 3 * u + 2 * w + 6 := by omega
      refine exists_rchain_partition [⟨4 + u + w, 1⟩, ⟨3 + u, 1⟩, ⟨2, u⟩, ⟨1, w⟩]
        (by simp; omega) (by simp; omega) (by simp; omega)
        (by rw [hk_eq]; simp; ring)
    · exact exists_of_checkRowList (bs := [⟨13, 1⟩, ⟨1, 10⟩]) (by decide)

namespace Nat.Partition

/-- **Bounded-partition linear-segment theorem**: for every $n \ge 19$ and every integer
$k \in [-n, n]$, there exists a partition $\mu \vdash n$ with $\kappa(\mu) = k$ whose first row
and first column both have length at most $\lfloor (n + 3) / 2 \rfloor$. -/
theorem exists_totalContent_eq_of_abs_le {n : ℕ} (hn : 19 ≤ n) {k : ℤ}
    (hk1 : -(n : ℤ) ≤ k) (hk2 : k ≤ (n : ℤ)) :
    ∃ μ : n.Partition,
      μ.totalContent = k ∧
        (YoungDiagram.ofPartition μ).rowLen 0 ≤ (n + 3) / 2 ∧
        (YoungDiagram.ofPartition μ).colLen 0 ≤ (n + 3) / 2 := by
  suffices hnonneg : ∀ c : ℕ, c ≤ n →
      ∃ μ : n.Partition,
        μ.totalContent = (c : ℤ) ∧
          (YoungDiagram.ofPartition μ).rowLen 0 ≤ (n + 3) / 2 ∧
          (YoungDiagram.ofPartition μ).colLen 0 ≤ (n + 3) / 2 by
    rcases le_total 0 k with hk0 | hk0
    · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
      rw [← hc]
      exact hnonneg c (by omega)
    · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = -k := ⟨(-k).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hk_eq : k = -(c : ℤ) := by omega
      rw [hk_eq]
      exact exists_rchain_neg (hnonneg c (by omega))
  intro c hc
  rcases le_or_gt n 23 with hn23 | hn24
  · exact small_linear_19_20_22_23 hn hn23 hc
  · have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · obtain ⟨q, hq, rfl⟩ : ∃ q, 6 ≤ q ∧ n = 4 * q := ⟨n / 4, by omega, by omega⟩
      exact linear_mod4_zero hq hc
    · obtain ⟨q, hq, rfl⟩ : ∃ q, 6 ≤ q ∧ n = 4 * q + 1 := ⟨n / 4, by omega, by omega⟩
      exact linear_mod4_one (by omega) hc
    · obtain ⟨q, hq, rfl⟩ : ∃ q, 6 ≤ q ∧ n = 4 * q + 2 := ⟨n / 4, by omega, by omega⟩
      exact linear_mod4_two hq hc
    · obtain ⟨q, hq, rfl⟩ : ∃ q, 6 ≤ q ∧ n = 4 * q + 3 := ⟨n / 4, by omega, by omega⟩
      exact linear_mod4_three hq hc

end Nat.Partition

/-! ### Small-`m` (`m ∈ {16, 17, 18}`) and Boundary (`n ∈ [48, 55]`) Helpers for `n ≥ 48` -/

private lemma exists_partition_16_17_18 {m : ℕ} {r : ℤ}
    (h : (m = 16 ∧ -16 ≤ r ∧ r ≤ 16 ∧ r ≠ 7 ∧ r ≠ -7) ∨
         (m = 17 ∧ -17 ≤ r ∧ r ≤ 17) ∨
         (m = 18 ∧ -18 ≤ r ∧ r ≤ 18 ∧ r ≠ 4 ∧ r ≠ -4 ∧ r ≠ 16 ∧ r ≠ -16)) :
    ∃ μ : m.Partition, μ.totalContent = r ∧ (YoungDiagram.ofPartition μ).rowLen 0 ≤ m := by
  suffices hpos : ∀ (m₀ c : ℕ),
      ((m₀ = 16 ∧ c ≤ 16 ∧ c ≠ 7) ∨ (m₀ = 17 ∧ c ≤ 17) ∨
        (m₀ = 18 ∧ c ≤ 18 ∧ c ≠ 4 ∧ c ≠ 16)) →
      ∃ μ : m₀.Partition,
        μ.totalContent = (c : ℤ) ∧
          (YoungDiagram.ofPartition μ).rowLen 0 ≤ m₀ ∧
          (YoungDiagram.ofPartition μ).colLen 0 ≤ m₀ by
    rcases le_total 0 r with hr0 | hr0
    · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = r := ⟨r.toNat, Int.toNat_of_nonneg hr0⟩
      rw [← hc] at h ⊢
      obtain ⟨μ, htot, hrow, _⟩ := hpos m c (by omega)
      exact ⟨μ, htot, hrow⟩
    · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = -r := ⟨(-r).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hr_eq : r = -(c : ℤ) := by omega
      rw [hr_eq] at h ⊢
      obtain ⟨μ, htot, hrow, _⟩ := exists_rchain_neg (hpos m c (by omega))
      exact ⟨μ, htot, hrow⟩
  rintro m₀ c (⟨rfl, hc, hne7⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc, hne4, hne16⟩)
  · rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 8 ∨
        c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨2, 1⟩, ⟨1, 6⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨5, 1⟩, ⟨4, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨6, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 3⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨4, 1⟩, ⟨1, 5⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨3, 1⟩, ⟨2, 2⟩, ⟨1, 2⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨6, 1⟩, ⟨5, 1⟩, ⟨2, 1⟩, ⟨1, 3⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨2, 2⟩, ⟨1, 4⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨1, 7⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨2, 3⟩, ⟨1, 2⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨4, 1⟩, ⟨2, 2⟩, ⟨1, 1⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨2, 4⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 3⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨6, 2⟩, ⟨2, 1⟩, ⟨1, 2⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨2, 1⟩, ⟨1, 5⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨4, 1⟩, ⟨1, 4⟩]) (by decide)
  · obtain ⟨μ, htot, hrow, hcol⟩ := linear_mod4_one (q := 4) (by decide) hc
    exact ⟨μ, htot, le_trans hrow (by decide), le_trans hcol (by decide)⟩
  · rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨
        c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 17 ∨ c = 18 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨2, 1⟩, ⟨1, 7⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨2, 4⟩, ⟨1, 2⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨1, 4⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨4, 1⟩, ⟨1, 6⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨3, 1⟩, ⟨2, 2⟩, ⟨1, 3⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨2, 2⟩, ⟨1, 5⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨3, 1⟩, ⟨2, 3⟩, ⟨1, 1⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨10, 1⟩, ⟨1, 8⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨6, 1⟩, ⟨1, 5⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 2⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨2, 3⟩, ⟨1, 3⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨8, 1⟩, ⟨5, 1⟩, ⟨1, 5⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 4⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨10, 1⟩, ⟨2, 1⟩, ⟨1, 6⟩]) (by decide)
    · exact exists_of_checkRowList (bs := [⟨9, 1⟩, ⟨4, 1⟩, ⟨1, 5⟩]) (by decide)

private lemma exists_partition_bridge_48_55 {n l : ℕ} {r k : ℤ}
    (hn48 : 48 ≤ n) (hl_max : l ≤ (2 * n + 1) / 3) (hln : l ≤ n)
    (hk_eq : k = (l.choose 2 : ℤ) - ((n - l : ℕ) : ℤ) + r)
    (hexc : (n - l = 16 ∧ (r = 7 ∨ r = -7)) ∨
            (n - l = 18 ∧ (r = 4 ∨ r = -4 ∨ r = 16 ∨ r = -16))) :
    ∃ lam : n.Partition, lam.totalContent = k := by
  have hn55 : n ≤ 55 := by omega
  suffices hchk : ∃ μ : n.Partition, μ.totalContent = k ∧
      (YoungDiagram.ofPartition μ).rowLen 0 ≤ n ∧ (YoungDiagram.ofPartition μ).colLen 0 ≤ n by
    obtain ⟨μ, htot, _, _⟩ := hchk
    exact ⟨μ, htot⟩
  rcases (show n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hexc with ⟨hl16, hr⟩ | ⟨hl18, hr⟩
    · have rfl_l : l = 32 := by omega
      subst rfl_l
      rcases hr with rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨31, 1⟩, ⟨10, 1⟩, ⟨3, 2⟩, ⟨1, 1⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨33, 1⟩, ⟨4, 1⟩, ⟨2, 2⟩, ⟨1, 7⟩]) (by decide)
    · have rfl_l : l = 30 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨31, 1⟩, ⟨4, 1⟩, ⟨3, 2⟩, ⟨2, 2⟩, ⟨1, 3⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨31, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 7⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨31, 1⟩, ⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 2⟩, ⟨1, 4⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨31, 1⟩, ⟨3, 2⟩, ⟨2, 3⟩, ⟨1, 5⟩]) (by decide)
  · rcases hexc with ⟨hl16, hr⟩ | ⟨hl18, hr⟩
    · have rfl_l : l = 33 := by omega
      subst rfl_l
      rcases hr with rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨34, 1⟩, ⟨5, 1⟩, ⟨2, 2⟩, ⟨1, 6⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨32, 1⟩, ⟨9, 1⟩, ⟨3, 2⟩, ⟨1, 2⟩]) (by decide)
    · have rfl_l : l = 31 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨32, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨2, 2⟩, ⟨1, 5⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨32, 1⟩, ⟨3, 4⟩, ⟨1, 5⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨32, 1⟩, ⟨7, 1⟩, ⟨2, 2⟩, ⟨1, 6⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨32, 1⟩, ⟨3, 1⟩, ⟨2, 6⟩, ⟨1, 2⟩]) (by decide)
  · rcases hexc with ⟨hl16, _⟩ | ⟨hl18, hr⟩
    · omega
    · have rfl_l : l = 32 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨33, 1⟩, ⟨6, 1⟩, ⟨3, 1⟩, ⟨1, 8⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨33, 1⟩, ⟨4, 2⟩, ⟨2, 1⟩, ⟨1, 7⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨33, 1⟩, ⟨8, 1⟩, ⟨1, 9⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨33, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 8⟩]) (by decide)
  · rcases hexc with ⟨hl16, _⟩ | ⟨hl18, hr⟩
    · omega
    · have rfl_l : l = 33 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨34, 1⟩, ⟨4, 2⟩, ⟨2, 2⟩, ⟨1, 5⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨34, 1⟩, ⟨5, 1⟩, ⟨2, 3⟩, ⟨1, 6⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨34, 1⟩, ⟨6, 1⟩, ⟨4, 1⟩, ⟨1, 7⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨32, 1⟩, ⟨9, 1⟩, ⟨4, 1⟩, ⟨2, 1⟩, ⟨1, 4⟩]) (by decide)
  · rcases hexc with ⟨hl16, _⟩ | ⟨hl18, hr⟩
    · omega
    · have rfl_l : l = 34 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨35, 1⟩, ⟨6, 1⟩, ⟨2, 2⟩, ⟨1, 7⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨36, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 11⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨36, 1⟩, ⟨3, 1⟩, ⟨2, 3⟩, ⟨1, 7⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨35, 1⟩, ⟨6, 1⟩, ⟨1, 11⟩]) (by decide)
  · rcases hexc with ⟨hl16, _⟩ | ⟨hl18, hr⟩
    · omega
    · have rfl_l : l = 35 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨36, 1⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨1, 8⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨36, 1⟩, ⟨6, 1⟩, ⟨2, 1⟩, ⟨1, 9⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨36, 1⟩, ⟨5, 2⟩, ⟨1, 7⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨36, 1⟩, ⟨4, 1⟩, ⟨2, 3⟩, ⟨1, 7⟩]) (by decide)
  · rcases hexc with ⟨hl16, _⟩ | ⟨hl18, hr⟩
    · omega
    · have rfl_l : l = 36 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨35, 1⟩, ⟨11, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 3⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨37, 1⟩, ⟨4, 1⟩, ⟨3, 1⟩, ⟨2, 2⟩, ⟨1, 6⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨37, 1⟩, ⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 6⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨35, 1⟩, ⟨7, 2⟩, ⟨2, 1⟩, ⟨1, 3⟩]) (by decide)
  · rcases hexc with ⟨hl16, _⟩ | ⟨hl18, hr⟩
    · omega
    · have rfl_l : l = 37 := by omega
      subst rfl_l
      rcases hr with rfl | rfl | rfl | rfl <;> subst hk_eq
      · exact exists_of_checkRowList (bs := [⟨38, 1⟩, ⟨7, 1⟩, ⟨1, 10⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨38, 1⟩, ⟨3, 2⟩, ⟨2, 4⟩, ⟨1, 3⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨38, 1⟩, ⟨4, 2⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, 4⟩]) (by decide)
      · exact exists_of_checkRowList (bs := [⟨38, 1⟩, ⟨3, 2⟩, ⟨2, 2⟩, ⟨1, 7⟩]) (by decide)

namespace SimpleGraph

/-- **Unconditional linear-length spectral-segment theorem for the transposition graph**
(sharpening A. Kravchuk, 2024, Theorem 1 from $n \ge 31$ to $n \ge 19$): for every $n \ge 19$ and
every integer $k \in [-n, n]$, $(k : \mathbb{R})$ belongs to the adjacency spectrum
`(SimpleGraph.transpositionGraph n).adjSpectrum`. -/
theorem mem_adjSpectrum_transpositionGraph_of_abs_le {n : ℕ} (hn : 19 ≤ n) {k : ℤ}
    (hk1 : -(n : ℤ) ≤ k) (hk2 : k ≤ (n : ℤ)) :
    (k : ℝ) ∈ (transpositionGraph n).adjSpectrum := by
  rw [mem_adjSpectrum_transpositionGraph_iff]
  obtain ⟨μ, htot, _, _⟩ := Nat.Partition.exists_totalContent_eq_of_abs_le hn hk1 hk2
  exact ⟨μ, by exact_mod_cast htot⟩

private lemma exists_shifted_band {n l₀ l : ℕ} (hl₀ : l₀ ≤ l) (hln : l ≤ (2 * n + 1) / 3)
    {k : ℤ}
    (hk1 : (l₀.choose 2 : ℤ) - 2 * ((n - l₀ : ℕ) : ℤ) ≤ k) (hk2 : k ≤ (l.choose 2 : ℤ)) :
    ∃ j : ℕ, l₀ ≤ j ∧ j ≤ l ∧
      (j.choose 2 : ℤ) - 2 * ((n - j : ℕ) : ℤ) ≤ k ∧ k ≤ (j.choose 2 : ℤ) := by
  induction l with
  | zero =>
    have rfl₀ : l₀ = 0 := by omega
    subst rfl₀
    exact ⟨0, le_refl 0, le_refl 0, hk1, hk2⟩
  | succ l ih =>
    rcases eq_or_lt_of_le hl₀ with rfl | hlt
    · exact ⟨l + 1, le_refl _, le_refl _, hk1, hk2⟩
    · by_cases htop : ((l + 1).choose 2 : ℤ) - 2 * ((n - (l + 1) : ℕ) : ℤ) ≤ k
      · exact ⟨l + 1, hl₀, le_refl _, htop, hk2⟩
      · have htop' : k < ((l + 1).choose 2 : ℤ) - 2 * ((n - (l + 1) : ℕ) : ℤ) :=
          lt_of_not_ge htop
        have hstep : (l.choose 2 : ℤ) + 1 ≥
            ((l + 1).choose 2 : ℤ) - 2 * ((n - (l + 1) : ℕ) : ℤ) := by
          have hc1 := two_mul_choose_two_int_mh l
          have hc2 := two_mul_choose_two_int_mh (l + 1)
          have hsub : ((n - (l + 1) : ℕ) : ℤ) = (n : ℤ) - ((l : ℤ) + 1) := by omega
          rw [hsub]
          push_cast at hc2
          have h3l : 3 * (l : ℤ) ≤ 2 * (n : ℤ) - 2 := by omega
          linarith
        obtain ⟨j, hj1, hj2, hjk1, hjk2⟩ :=
          ih (Nat.lt_succ_iff.mp hlt) (by omega) (by linarith)
        exact ⟨j, hj1, le_trans hj2 (Nat.le_succ l), hjk1, hjk2⟩

/-- **Kravchuk's quadratic-length spectral-segment theorem for the transposition graph**
(A. Kravchuk, 2024, *Constructing segments of quadratic length in $\mathrm{Spec}(T_n)$ through
segments of linear length*, Theorem 2): for every $n \ge 48$, setting
$x = \binom{\lceil n / 3 \rceil + 1}{2} - 2(\lfloor 2n / 3 \rfloor - 1)$ and
$y = \binom{\lfloor (2n + 1) / 3 \rfloor}{2}$, every integer $k \in [-y, -x] \cup [x, y]$ belongs
to `(SimpleGraph.transpositionGraph n).adjSpectrum`. -/
theorem mem_adjSpectrum_transpositionGraph_kravchuk {n : ℕ} (hn : 48 ≤ n) {k : ℤ}
    (hk :
      (-(((2 * n + 1) / 3).choose 2 : ℤ) ≤ k ∧
          k ≤ -((((n + 2) / 3 + 1).choose 2 : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1))) ∨
        ((((n + 2) / 3 + 1).choose 2 : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1) ≤ k ∧
          k ≤ (((2 * n + 1) / 3).choose 2 : ℤ))) :
    (k : ℝ) ∈ (transpositionGraph n).adjSpectrum := by
  suffices hpos : ∀ c : ℤ,
      (((n + 2) / 3 + 1).choose 2 : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1) ≤ c →
      c ≤ (((2 * n + 1) / 3).choose 2 : ℤ) →
      (c : ℝ) ∈ (transpositionGraph n).adjSpectrum by
    rcases hk with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hneg := hpos (-k) (by linarith) (by linarith)
      simpa using (neg_mem_adjSpectrum_transpositionGraph_iff n (k : ℝ)).mp
        (by simpa using hneg)
    · exact hpos k hlo hhi
  intro c hlo hhi
  rw [mem_adjSpectrum_transpositionGraph_iff]
  set l₀ := (n + 2) / 3 + 1
  set l₁ := (2 * n + 1) / 3
  have hl01 : l₀ ≤ l₁ := by omega
  have hrem0 : ((n - l₀ : ℕ) : ℤ) = ((2 * n) / 3 : ℤ) - 1 := by omega
  have hlo' : (l₀.choose 2 : ℤ) - 2 * ((n - l₀ : ℕ) : ℤ) ≤ c := by linarith
  obtain ⟨l, hl_lo, hl_hi, hcl1, hcl2⟩ := exists_shifted_band hl01 (le_refl l₁) hlo' hhi
  set m := n - l
  have hln : l ≤ n := by omega
  have hl1_pos : 1 ≤ l := by omega
  have hm16 : 16 ≤ m := by omega
  set r : ℤ := c - ((l.choose 2 : ℤ) - (m : ℤ))
  have hc_eq : c = (l.choose 2 : ℤ) - (m : ℤ) + r := by omega
  have hr1 : -(m : ℤ) ≤ r := by linarith
  have hr2 : r ≤ (m : ℤ) := by linarith
  rcases le_or_gt 19 m with hm19 | hm18
  · obtain ⟨μ, htot, hrow, _⟩ := Nat.Partition.exists_totalContent_eq_of_abs_le hm19 hr1 hr2
    have hrow_l : (YoungDiagram.ofPartition μ).rowLen 0 ≤ l := le_trans hrow (by omega)
    obtain ⟨lam, _, htot_lam⟩ :=
      Nat.Partition.exists_prepend_row_eq hl1_pos (by omega : l + m = n) μ hrow_l
    exact ⟨lam, by exact_mod_cast (by linarith : lam.totalContent = c)⟩
  · by_cases hexc : (m = 16 ∧ (r = 7 ∨ r = -7)) ∨ (m = 18 ∧ (r = 4 ∨ r = -4 ∨ r = 16 ∨ r = -16))
    · obtain ⟨lam, htot⟩ := exists_partition_bridge_48_55 hn hl_hi hln hc_eq hexc
      exact ⟨lam, by exact_mod_cast htot⟩
    · obtain ⟨μ, htot, hrow⟩ := exists_partition_16_17_18 (m := m) (r := r) (by omega)
      have hrow_l : (YoungDiagram.ofPartition μ).rowLen 0 ≤ l := le_trans hrow (by omega)
      obtain ⟨lam, _, htot_lam⟩ :=
        Nat.Partition.exists_prepend_row_eq hl1_pos (by omega : l + m = n) μ hrow_l
      exact ⟨lam, by exact_mod_cast (by linarith : lam.totalContent = c)⟩

/-- For every $n \ge 48$, Kravchuk's lower endpoint
$x = \binom{\lceil n / 3 \rceil + 1}{2} - 2(\lfloor 2n / 3 \rfloor - 1)$ satisfies
$x \le \binom{\lfloor n / 3 \rfloor}{2}$. -/
theorem kravchukLowerEndpoint_le_choose_floor_third {n : ℕ} (hn : 48 ≤ n) :
    (((n + 2) / 3 + 1).choose 2 : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1) ≤
      ((n / 3).choose 2 : ℤ) := by
  suffices h2 :
      2 * ((((n + 2) / 3 + 1).choose 2 : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1)) ≤
        2 * ((n / 3).choose 2 : ℤ) by linarith
  rw [mul_sub, two_mul_choose_two_int_mh ((n + 2) / 3 + 1), two_mul_choose_two_int_mh (n / 3)]
  push_cast
  set q : ℤ := (n : ℤ) / 3
  have hge : 16 ≤ q := by omega
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2m
  · have hq1 : ((n : ℤ) + 2) / 3 = q := by omega
    have hq2 : (2 * (n : ℤ)) / 3 = 2 * q := by omega
    rw [hq1, hq2]; nlinarith
  · have hq1 : ((n : ℤ) + 2) / 3 = q + 1 := by omega
    have hq2 : (2 * (n : ℤ)) / 3 = 2 * q := by omega
    rw [hq1, hq2]; nlinarith
  · have hq1 : ((n : ℤ) + 2) / 3 = q + 1 := by omega
    have hq2 : (2 * (n : ℤ)) / 3 = 2 * q + 1 := by omega
    rw [hq1, hq2]; nlinarith

/-- **Unconditional upper quadratic spectral band for $T_n$**: for every $n \ge 48$, every integer
$k$ in $\bigl[\binom{\lfloor n / 3 \rfloor}{2}, \binom{\lfloor (2n + 1) / 3 \rfloor}{2}\bigr]$ or
$\bigl[-\binom{\lfloor (2n + 1) / 3 \rfloor}{2}, -\binom{\lfloor n / 3 \rfloor}{2}\bigr]$ lies in
`(SimpleGraph.transpositionGraph n).adjSpectrum`. -/
theorem mem_adjSpectrum_transpositionGraph_upper_band {n : ℕ} (hn : 48 ≤ n) {k : ℤ}
    (hk :
      (-(((2 * n + 1) / 3).choose 2 : ℤ) ≤ k ∧ k ≤ -((n / 3).choose 2 : ℤ)) ∨
        (((n / 3).choose 2 : ℤ) ≤ k ∧ k ≤ (((2 * n + 1) / 3).choose 2 : ℤ))) :
    (k : ℝ) ∈ (transpositionGraph n).adjSpectrum := by
  have hx := kravchukLowerEndpoint_le_choose_floor_third hn
  refine mem_adjSpectrum_transpositionGraph_kravchuk hn ?_
  rcases hk with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact Or.inl ⟨hlo, le_trans hhi (neg_le_neg hx)⟩
  · exact Or.inr ⟨le_trans hx hlo, hhi⟩

/-! ### Concrete Spectrum and Threshold Sharpness on $T_4$ -/

private lemma length_le_sum_of_pos : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: l, hpos => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hl := length_le_sum_of_pos l fun x hx ↦ hpos x (by simp [hx])
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma totalContent_partition_four_bounds (lam : (4 : ℕ).Partition) :
    2 * lam.totalContent ∈ ({-12, -4, 0, 4, 12} : Finset ℤ) := by
  set D := YoungDiagram.ofPartition lam
  have hsum : D.rowLens.sum = 4 :=
    D.sum_rowLens_eq_card.trans (YoungDiagram.card_ofPartition lam)
  have hcol : D.colLen 0 ≤ 4 := by
    rw [← YoungDiagram.length_rowLens]
    have hlen := length_le_sum_of_pos D.rowLens fun x hx ↦ D.pos_of_mem_rowLens x hx
    omega
  have htwo := YoungDiagram.two_mul_contentSum_eq_sum_range (μ := D) hcol
  rw [← Nat.Partition.totalContent_def] at htwo
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at htwo
  have hanti01 : D.rowLen 1 ≤ D.rowLen 0 := D.rowLen_anti 0 1 (by omega)
  have hanti12 : D.rowLen 2 ≤ D.rowLen 1 := D.rowLen_anti 1 2 (by omega)
  have hanti23 : D.rowLen 3 ≤ D.rowLen 2 := D.rowLen_anti 2 3 (by omega)
  have hsum4 : D.rowLen 0 + D.rowLen 1 + D.rowLen 2 + D.rowLen 3 = 4 := by
    have hs : ∑ i ∈ Finset.range 4, D.rowLen i = 4 := by
      rw [← D.card_eq_sum_range_rowLen hcol, YoungDiagram.card_ofPartition]
    simpa [Finset.sum_range_succ, add_assoc] using hs
  have hcases :
      (D.rowLen 0 = 4 ∧ D.rowLen 1 = 0 ∧ D.rowLen 2 = 0 ∧ D.rowLen 3 = 0) ∨
      (D.rowLen 0 = 3 ∧ D.rowLen 1 = 1 ∧ D.rowLen 2 = 0 ∧ D.rowLen 3 = 0) ∨
      (D.rowLen 0 = 2 ∧ D.rowLen 1 = 2 ∧ D.rowLen 2 = 0 ∧ D.rowLen 3 = 0) ∨
      (D.rowLen 0 = 2 ∧ D.rowLen 1 = 1 ∧ D.rowLen 2 = 1 ∧ D.rowLen 3 = 0) ∨
      (D.rowLen 0 = 1 ∧ D.rowLen 1 = 1 ∧ D.rowLen 2 = 1 ∧ D.rowLen 3 = 1) := by
    omega
  rcases hcases with ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ |
    ⟨r0, r1, r2, r3⟩ | ⟨r0, r1, r2, r3⟩ <;>
    · simp [htwo, r0, r1, r2, r3]

/-- **Unconditional concrete witness on $T_4$**: every integer $k \in \{-6, -2, 0, 2, 6\}$ lies in
`(SimpleGraph.transpositionGraph 4).adjSpectrum`. -/
theorem mem_adjSpectrum_transpositionGraph_four_of_mem {k : ℤ}
    (hk : k ∈ ({-6, -2, 0, 2, 6} : Finset ℤ)) :
    (k : ℝ) ∈ (transpositionGraph 4).adjSpectrum := by
  have hmem : ∀ lam : (4 : ℕ).Partition,
      ((lam.totalContent : ℤ) : ℝ) ∈ (transpositionGraph 4).adjSpectrum :=
    totalContent_mem_adjSpectrum_transpositionGraph 4
  have h6 : ((6 : ℤ) : ℝ) ∈ (transpositionGraph 4).adjSpectrum := by
    obtain ⟨μ, htot, _, _⟩ := exists_of_checkRowList (m := 4) (M := 4) (r := 6)
      (bs := [⟨4, 1⟩]) (by decide)
    simpa [htot] using hmem μ
  have hm6 : ((-6 : ℤ) : ℝ) ∈ (transpositionGraph 4).adjSpectrum := by
    simpa using (neg_mem_adjSpectrum_transpositionGraph_iff 4 6).mpr h6
  have h2 : ((2 : ℤ) : ℝ) ∈ (transpositionGraph 4).adjSpectrum := by
    obtain ⟨μ, htot, _, _⟩ := exists_of_checkRowList (m := 4) (M := 4) (r := 2)
      (bs := [⟨3, 1⟩, ⟨1, 1⟩]) (by decide)
    simpa [htot] using hmem μ
  have hm2 : ((-2 : ℤ) : ℝ) ∈ (transpositionGraph 4).adjSpectrum := by
    simpa using (neg_mem_adjSpectrum_transpositionGraph_iff 4 2).mpr h2
  have h0 : ((0 : ℤ) : ℝ) ∈ (transpositionGraph 4).adjSpectrum := by
    obtain ⟨μ, htot, _, _⟩ := exists_of_checkRowList (m := 4) (M := 4) (r := 0)
      (bs := [⟨2, 2⟩]) (by decide)
    simpa [htot] using hmem μ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact hm6
  · exact hm2
  · exact h0
  · exact h2
  · exact h6

/-- **Small-$n$ threshold sharpness on $T_4$**: $1 \notin (T_4).\mathrm{adjSpectrum}$, even
though at $n = 4$ Kravchuk's endpoint expressions satisfy $x(4) = 1 \le 1 \le 3 = y(4)$, showing
that the large-$n$ hypothesis $48 \le n$ in
`SimpleGraph.mem_adjSpectrum_transpositionGraph_kravchuk` cannot be omitted. -/
theorem one_notMem_adjSpectrum_transpositionGraph_four :
    (1 : ℝ) ∉ (transpositionGraph 4).adjSpectrum := by
  rw [mem_adjSpectrum_transpositionGraph_iff]
  rintro ⟨lam, hlam⟩
  have htot : lam.totalContent = 1 := by exact_mod_cast hlam
  have hb := totalContent_partition_four_bounds lam
  simp [htot] at hb

end SimpleGraph
