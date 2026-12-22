/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Signless Laplacian Eigenvalues, Interval Multiplicities, and Interlacing

Ordered real signless Laplacian eigenvalues `SimpleGraph.signlessLapEigenvalues`
($q_0(G) \ge \dots \ge q_{n-1}(G) \ge 0$), interval multiplicities
`SimpleGraph.signlessLapEigenvalueCount` ($m_G(I)$), disjoint-union additivity across `G ⊕g H` and
`SimpleGraph.sigmaGraph`, spanning-subgraph and edge-deletion interlacing
(Cvetković–Rowlinson–Simić), and induced-subgraph / vertex-deletion interlacing (Wang–Belardo),
under standard Lean axioms.

## Main declarations

- **Spectrum**: `SimpleGraph.signlessLapEigenvalues_apply`,
  `SimpleGraph.Iso.signlessLapEigenvalues_eq`,
  `SimpleGraph.roots_charpoly_signlessLapMatrix`,
  `SimpleGraph.mem_spectrum_signlessLapMatrix_iff`.
- **Counts & unions**: `SimpleGraph.signlessLapEigenvalueCount`,
  `SimpleGraph.le_signlessLapEigenvalueCount_Ico_zero_iff`,
  `SimpleGraph.le_signlessLapEigenvalueCount_Ioi_iff`,
  `SimpleGraph.signlessLapEigenvalueCount_sum`,
  `SimpleGraph.signlessLapEigenvalueCount_sigmaGraph`,
  `SimpleGraph.signlessLapEigenvalues_sum_le_max`.
- **Interlacing**: `SimpleGraph.signlessLapEigenvalues_mono`,
  `SimpleGraph.signlessLapEigenvalues_succ_le_deleteEdges_singleton`,
  `SimpleGraph.signlessLapEigenvalues_add_le_deleteEdges`,
  `SimpleGraph.signlessLapEigenvalues_induce_le`,
  `SimpleGraph.signlessLapEigenvalues_add_le_induce_add`,
  `SimpleGraph.signlessLapEigenvalues_succ_le_induce_compl_singleton_add_one`,
  `SimpleGraph.signlessLapEigenvalues_add_two_le_induce_compl_pair_add_two`.

## References

* Leyou Xu, Bo Zhou, *Distribution of signless Laplacian eigenvalues and graph invariants*,
  arXiv:2312.04797 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial Finset

namespace SimpleGraph

/-! ### 1. Nonincreasing Signless Laplacian Eigenvalues -/

section SignlessLapEigenvalues
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Pointwise identification of `SimpleGraph.signlessLapEigenvalues` with
`Matrix.IsHermitian.eigenvalues₀`. -/
@[simp, grind =]
theorem signlessLapEigenvalues_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.signlessLapEigenvalues i = (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ i :=
  congr_fun G.signlessLapEigenvalues_def i

/-- On a nonempty vertex type, `q_0(G)` equals `G.signlessLapSpectralRadius`. -/
theorem signlessLapEigenvalues_zero_eq_signlessLapSpectralRadius [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.signlessLapEigenvalues ⟨0, Fintype.card_pos⟩ = G.signlessLapSpectralRadius := by
  rw [signlessLapEigenvalues_apply, G.signlessLapSpectralRadius_eq_eigenvalues₀_zero]

/-- Every signless Laplacian eigenvalue is at most `G.signlessLapSpectralRadius`. -/
theorem signlessLapEigenvalues_le_signlessLapSpectralRadius [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.signlessLapEigenvalues i ≤ G.signlessLapSpectralRadius := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  rw [← G.signlessLapEigenvalues_zero_eq_signlessLapSpectralRadius]
  exact G.signlessLapEigenvalues_antitone (Fin.zero_le i)

/-- Every signless Laplacian eigenvalue of `⊥` is `0`. -/
@[simp]
theorem signlessLapEigenvalues_bot [DecidableEq V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    (i : Fin (Fintype.card V)) :
    (⊥ : SimpleGraph V).signlessLapEigenvalues i = 0 := by
  exact le_antisymm
    (((⊥ : SimpleGraph V).signlessLapEigenvalues_le_signlessLapSpectralRadius i).trans_eq
      signlessLapSpectralRadius_bot)
    ((⊥ : SimpleGraph V).signlessLapEigenvalues_nonneg i)

/-- Every signless Laplacian eigenvalue on `V` is at most `2 * |V| - 2`. -/
theorem signlessLapEigenvalues_le_two_mul_card_sub_two [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.signlessLapEigenvalues i ≤ 2 * (Fintype.card V : ℝ) - 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  have hle := (G.signlessLapEigenvalues_le_signlessLapSpectralRadius i).trans
    (signlessLapSpectralRadius_mono (le_top : G ≤ ⊤))
  rw [signlessLapSpectralRadius_top] at hle; linarith

/-- The sum of all signless Laplacian eigenvalues of `G` equals `∑ v, G.degree v`. -/
theorem sum_signlessLapEigenvalues_eq_sum_degree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.signlessLapEigenvalues i = ∑ v : V, (G.degree v : ℝ) := by
  have hsum : ∑ i : Fin (Fintype.card V), G.signlessLapEigenvalues i =
      ∑ v : V, (G.isHermitian_signlessLapMatrix ℝ).eigenvalues v := by
    rw [signlessLapEigenvalues_def]
    exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _
      fun _ ↦ rfl).symm
  have htr := (G.isHermitian_signlessLapMatrix ℝ).trace_eq_sum_eigenvalues
  simp only [Matrix.trace, Matrix.diag_apply, signlessLapMatrix_apply_self,
    RCLike.ofReal_real_eq_id, id_eq] at htr
  exact hsum.trans htr.symm

/-- Graph isomorphisms preserve ordered signless Laplacian eigenvalues. -/
theorem Iso.signlessLapEigenvalues_eq [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (i : Fin (Fintype.card V)) : G.signlessLapEigenvalues i =
      H.signlessLapEigenvalues (Fin.cast (Fintype.card_congr e.toEquiv) i) := by
  have hchar : (G.signlessLapMatrix ℝ).charpoly = (H.signlessLapMatrix ℝ).charpoly := by
    rw [← e.reindex_signlessLapMatrix (R := ℝ), Matrix.charpoly_reindex]
  have hlist : List.ofFn G.signlessLapEigenvalues = List.ofFn H.signlessLapEigenvalues := by
    rw [signlessLapEigenvalues_def, signlessLapEigenvalues_def,
      ← (G.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg H.signlessLapEigenvalues (Fin.ext rfl))

/-- Root multiset of `(G.signlessLapMatrix ℝ).charpoly` as `G.signlessLapEigenvalues`. -/
theorem roots_charpoly_signlessLapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.signlessLapMatrix ℝ).charpoly.roots =
      Multiset.map G.signlessLapEigenvalues Finset.univ.val := by
  simpa [signlessLapEigenvalues_def] using
    (G.isHermitian_signlessLapMatrix ℝ).roots_charpoly_eq_eigenvalues₀

/-- `μ` is a root of `(G.signlessLapMatrix ℝ).charpoly` iff `μ` is in the range of
`G.signlessLapEigenvalues`. -/
theorem isRoot_charpoly_signlessLapMatrix_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    (G.signlessLapMatrix ℝ).charpoly.IsRoot μ ↔ μ ∈ Set.range G.signlessLapEigenvalues := by
  rw [← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    G.roots_charpoly_signlessLapMatrix, Multiset.mem_map]; simp [Set.mem_range]

/-- `μ ∈ spectrum ℝ (G.signlessLapMatrix ℝ)` iff `μ ∈ Set.range G.signlessLapEigenvalues`. -/
theorem mem_spectrum_signlessLapMatrix_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    μ ∈ spectrum ℝ (G.signlessLapMatrix ℝ) ↔ μ ∈ Set.range G.signlessLapEigenvalues := by
  rw [(G.isHermitian_signlessLapMatrix ℝ).spectrum_real_eq_range_eigenvalues,
    signlessLapEigenvalues_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨e.symm v, by simpa [Matrix.IsHermitian.eigenvalues, e] using hv⟩,
    fun ⟨i, hi⟩ ↦ ⟨e i, by simpa [Matrix.IsHermitian.eigenvalues, e] using hi⟩⟩

end SignlessLapEigenvalues

/-! ### 2. Interval Eigenvalue Counting Function and Disjoint Unions -/

section SignlessLapEigenvalueCount
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Number $m_G(I)$ of signless Laplacian eigenvalues of `G` (with multiplicity) in `I`. -/
noncomputable def signlessLapEigenvalueCount (G : SimpleGraph V) (I : Set ℝ) : ℕ :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  let _ := Classical.decPred (fun i : Fin (Fintype.card V) ↦ G.signlessLapEigenvalues i ∈ I)
  #{i : Fin (Fintype.card V) | G.signlessLapEigenvalues i ∈ I}

/-- Filter-cardinality formula for `SimpleGraph.signlessLapEigenvalueCount`. -/
theorem signlessLapEigenvalueCount_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Set ℝ) [DecidablePred (· ∈ I)] :
    G.signlessLapEigenvalueCount I =
      #{i : Fin (Fintype.card V) | G.signlessLapEigenvalues i ∈ I} := by
  unfold signlessLapEigenvalueCount; congr!

@[simp]
theorem signlessLapEigenvalueCount_empty (G : SimpleGraph V) :
    G.signlessLapEigenvalueCount ∅ = 0 := by
  classical rw [signlessLapEigenvalueCount_def]; simp

/-- `G.signlessLapEigenvalueCount I` equals `Multiset.countP (· ∈ I)` on `charpoly.roots`. -/
theorem signlessLapEigenvalueCount_eq_countP [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Set ℝ) [DecidablePred (· ∈ I)] : G.signlessLapEigenvalueCount I =
      Multiset.countP (· ∈ I) (G.signlessLapMatrix ℝ).charpoly.roots := by
  rw [signlessLapEigenvalueCount_def, G.roots_charpoly_signlessLapMatrix, Multiset.countP_map,
    Finset.card_def, Finset.filter_val]

/-- Set-inclusion monotonicity of `SimpleGraph.signlessLapEigenvalueCount`. -/
theorem signlessLapEigenvalueCount_mono_set (G : SimpleGraph V) {I J : Set ℝ} (hIJ : I ⊆ J) :
    G.signlessLapEigenvalueCount I ≤ G.signlessLapEigenvalueCount J := by
  classical
  rw [signlessLapEigenvalueCount_def, signlessLapEigenvalueCount_def]
  exact Finset.card_le_card fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hIJ hi.2⟩

private lemma signlessLapEigenvalueCount_le_card (G : SimpleGraph V) (I : Set ℝ) :
    G.signlessLapEigenvalueCount I ≤ Fintype.card V := by
  classical
  rw [signlessLapEigenvalueCount_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

@[simp]
theorem signlessLapEigenvalueCount_univ (G : SimpleGraph V) :
    G.signlessLapEigenvalueCount Set.univ = Fintype.card V := by
  classical rw [signlessLapEigenvalueCount_def]; simp

/-- All `|V|` signless Laplacian eigenvalues of `G` lie in `[0, 2 * |V| - 2]`. -/
theorem signlessLapEigenvalueCount_Icc_zero_two_mul_card_sub_two (G : SimpleGraph V) :
    G.signlessLapEigenvalueCount (Set.Icc 0 (2 * (Fintype.card V : ℝ) - 2)) = Fintype.card V := by
  classical
  rw [signlessLapEigenvalueCount_def, Finset.filter_true_of_mem]
  · simp
  · exact fun i _ ↦
      ⟨G.signlessLapEigenvalues_nonneg i, G.signlessLapEigenvalues_le_two_mul_card_sub_two i⟩

/-- Counting signless Laplacian eigenvalues in `(2, 2 * |V| - 2]` equals counting in `(2, ∞)`. -/
theorem signlessLapEigenvalueCount_Ioc_two_eq_Ioi_two (G : SimpleGraph V) :
    G.signlessLapEigenvalueCount (Set.Ioc 2 (2 * (Fintype.card V : ℝ) - 2)) =
      G.signlessLapEigenvalueCount (Set.Ioi 2) := by
  classical
  rw [signlessLapEigenvalueCount_def, signlessLapEigenvalueCount_def]; congr 1
  refine Finset.filter_congr fun i _ ↦ ?_
  simp only [Set.mem_Ioc, Set.mem_Ioi, and_iff_left_iff_imp]
  exact fun _ ↦ G.signlessLapEigenvalues_le_two_mul_card_sub_two i

/-- Graph isomorphisms preserve signless Laplacian eigenvalue counts on every `I : Set ℝ`. -/
theorem Iso.signlessLapEigenvalueCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Set ℝ) : G.signlessLapEigenvalueCount I = H.signlessLapEigenvalueCount I := by
  classical
  rw [signlessLapEigenvalueCount_def, signlessLapEigenvalueCount_def]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine Finset.card_bij (fun i _ ↦ Fin.cast hcard i) ?_
    (fun _ _ _ _ h ↦ Fin.cast_injective hcard h) ?_
  · intro i hi; rw [Finset.mem_filter] at hi ⊢; rw [← e.signlessLapEigenvalues_eq i]
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro j hj; rw [Finset.mem_filter] at hj; refine ⟨Fin.cast hcard.symm j, ?_, by simp⟩
    rw [Finset.mem_filter, e.signlessLapEigenvalues_eq]; simpa using hj.2

private lemma antitone_card_gt_ge_iff {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) {c : ℝ} {k : ℕ}
    (hk : 1 ≤ k) [DecidablePred fun i : Fin n ↦ c < f i] :
    k ≤ #{i : Fin n | c < f i} ↔ ∃ hkn : k ≤ n, c < f ⟨k - 1, by omega⟩ := by
  constructor
  · intro hle
    have hkn : k ≤ n := hle.trans ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))
    refine ⟨hkn, ?_⟩; by_contra! hc
    have hsub : #{i : Fin n | c < f i} ≤ (Finset.range (k - 1)).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ fun _ _ _ _ h ↦ Fin.ext h
      intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hi ⊢
      by_contra! hge; linarith [hf (a := ⟨k - 1, by omega⟩) (b := i) hge]
    rw [Finset.card_range] at hsub; omega
  · rintro ⟨hkn, hgt⟩
    have hinj : Function.Injective (fun j : Fin k ↦ (⟨j.val, by omega⟩ : Fin n)) :=
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    rw [← Finset.card_fin k, ← Finset.card_image_of_injective Finset.univ hinj]
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hgt.trans_le (hf (a := ⟨j.val, by omega⟩) (b := ⟨k - 1, by omega⟩) (by simp; omega))⟩

/-- Lower-tail threshold for `m_G([0, c))` when `1 ≤ k`. -/
theorem le_signlessLapEigenvalueCount_Ico_zero_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    k ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) ↔
      ∃ hkn : k ≤ Fintype.card V,
        G.signlessLapEigenvalues ⟨Fintype.card V - k, by omega⟩ < c := by
  classical
  rw [signlessLapEigenvalueCount_def]
  let g : Fin (Fintype.card V) → ℝ := fun i ↦ -G.signlessLapEigenvalues i.rev
  have hg : Antitone g :=
    fun _ _ hij ↦ neg_le_neg (G.signlessLapEigenvalues_antitone (Fin.rev_le_rev.mpr hij))
  have hbij : #{i : Fin (Fintype.card V) | G.signlessLapEigenvalues i ∈ Set.Ico 0 c} =
      #{j : Fin (Fintype.card V) | -c < g j} := by
    refine Finset.card_bij (fun i _ ↦ i.rev) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h)
      fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico, g,
        Fin.rev_rev, neg_lt_neg_iff] at hi ⊢; exact hi.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico, g, neg_lt_neg_iff]
        at hj ⊢; exact ⟨G.signlessLapEigenvalues_nonneg _, hj⟩
  rw [hbij, antitone_card_gt_ge_iff hg hk]; refine exists_congr fun hkn ↦ ?_
  have hidx : (⟨k - 1, by omega⟩ : Fin (Fintype.card V)).rev = ⟨Fintype.card V - k, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  simp [g, hidx]

/-- Upper-tail threshold: for `1 ≤ k`, `k ≤ m_G((c, ∞))` iff `k ≤ |V|` and `c < q_{k - 1}(G)`. -/
theorem le_signlessLapEigenvalueCount_Ioi_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    k ≤ G.signlessLapEigenvalueCount (Set.Ioi c) ↔
      ∃ hkn : k ≤ Fintype.card V, c < G.signlessLapEigenvalues ⟨k - 1, by omega⟩ := by
  classical
  rw [signlessLapEigenvalueCount_def]
  exact antitone_card_gt_ge_iff G.signlessLapEigenvalues_antitone hk

/-- Root-multiset additivity of `signlessLapMatrix` across `G ⊕g H`. -/
theorem roots_charpoly_signlessLapMatrix_sum [DecidableEq V] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G ⊕g H).signlessLapMatrix ℝ).charpoly.roots =
      (G.signlessLapMatrix ℝ).charpoly.roots + (H.signlessLapMatrix ℝ).charpoly.roots := by
  have hchar : ((G ⊕g H).signlessLapMatrix ℝ).charpoly =
      (G.signlessLapMatrix ℝ).charpoly * (H.signlessLapMatrix ℝ).charpoly := by
    rw [signlessLapMatrix_sum, Matrix.charpoly_fromBlocks_zero₁₂]
  rw [hchar, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
    (Matrix.charpoly_monic _).ne_zero)]

/-- Additivity of `SimpleGraph.signlessLapEigenvalueCount` across `G ⊕g H`. -/
@[simp]
theorem signlessLapEigenvalueCount_sum (G : SimpleGraph V) (H : SimpleGraph W) (I : Set ℝ) :
    (G ⊕g H).signlessLapEigenvalueCount I =
      G.signlessLapEigenvalueCount I + H.signlessLapEigenvalueCount I := by
  let _ := Classical.decEq V; let _ := Classical.decEq W
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  let _ := Classical.decPred (· ∈ I)
  rw [signlessLapEigenvalueCount_eq_countP, signlessLapEigenvalueCount_eq_countP,
    signlessLapEigenvalueCount_eq_countP, roots_charpoly_signlessLapMatrix_sum,
    Multiset.countP_add]

/-- Additivity of `SimpleGraph.signlessLapEigenvalueCount` across `SimpleGraph.sigmaGraph`. -/
theorem signlessLapEigenvalueCount_sigmaGraph {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) (I : Set ℝ) :
    (sigmaGraph G).signlessLapEigenvalueCount I =
      ∑ i : ι, (G i).signlessLapEigenvalueCount I := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (W : α → Type _) [∀ i, Fintype (W i)] (H : ∀ i, SimpleGraph (W i)),
        (sigmaGraph H).signlessLapEigenvalueCount I = ∑ i : α, (H i).signlessLapEigenvalueCount I)
    ?_ ?_ ?_ ι U G
  · intro α β _ e ih W _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := (sigmaGraphCongrIso e fun i ↦
      (Iso.refl : H (e i) ≃g H (e i))).signlessLapEigenvalueCount_eq I
    rw [← heq, ih (fun i ↦ W (e i)) (fun i ↦ H (e i))]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  · intro W _ H
    have hle := (sigmaGraph H).signlessLapEigenvalueCount_le_card I
    rw [Fintype.card_eq_zero] at hle; simp [Nat.eq_zero_of_le_zero hle]
  · intro α _ ih W _ H
    rw [(sigmaGraphOptionIso H).signlessLapEigenvalueCount_eq I, signlessLapEigenvalueCount_sum,
      ih (fun i ↦ W (some i)) (fun i ↦ H (some i)), Fintype.sum_option]

private lemma count_Ioi_le_of_bound {U : Type*} [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    [DecidableRel G.Adj] (c : ℝ) {i : ℕ} (hi : i ≤ Fintype.card U)
    (hc : ∀ h : i < Fintype.card U, G.signlessLapEigenvalues ⟨i, h⟩ ≤ c) :
    G.signlessLapEigenvalueCount (Set.Ioi c) ≤ i := by
  rcases hi.eq_or_lt with rfl | hlt
  · exact G.signlessLapEigenvalueCount_le_card _
  · by_contra! hgt
    obtain ⟨_, hltG⟩ := (G.le_signlessLapEigenvalueCount_Ioi_iff (k := i + 1) (by omega)).mp hgt
    have heq : (⟨(i + 1) - 1, by omega⟩ : Fin (Fintype.card U)) = ⟨i, hlt⟩ := Fin.ext (by simp)
    rw [heq] at hltG; linarith [hc hlt]

/-- Upper bound on ordered signless Laplacian eigenvalues of `G ⊕g H`. -/
theorem signlessLapEigenvalues_sum_le_max [DecidableEq V] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] {i j k : ℕ}
    (hi : i ≤ Fintype.card V) (hj : j ≤ Fintype.card W) (hk : i + j ≤ k)
    (hklt : k < Fintype.card (V ⊕ W)) :
    (G ⊕g H).signlessLapEigenvalues ⟨k, hklt⟩ ≤
      max (if h1 : i < Fintype.card V then G.signlessLapEigenvalues ⟨i, h1⟩ else 0)
        (if h2 : j < Fintype.card W then H.signlessLapEigenvalues ⟨j, h2⟩ else 0) := by
  let c := max (if h1 : i < Fintype.card V then G.signlessLapEigenvalues ⟨i, h1⟩ else 0)
    (if h2 : j < Fintype.card W then H.signlessLapEigenvalues ⟨j, h2⟩ else 0)
  change (G ⊕g H).signlessLapEigenvalues ⟨k, hklt⟩ ≤ c
  by_contra! hgt
  have hsum : k + 1 ≤ (G ⊕g H).signlessLapEigenvalueCount (Set.Ioi c) :=
    ((G ⊕g H).le_signlessLapEigenvalueCount_Ioi_iff (k := k + 1) (by omega)).mpr
      ⟨by omega, by simpa using hgt⟩
  have hG := count_Ioi_le_of_bound G c hi fun h1 ↦ le_max_of_le_left (by simp [h1])
  have hH := count_Ioi_le_of_bound H c hj fun h2 ↦ le_max_of_le_right (by simp [h2])
  rw [signlessLapEigenvalueCount_sum] at hsum; omega

end SignlessLapEigenvalueCount

/-! ### 3. Spanning-Subgraph Monotonicity and Edge-Deletion Interlacing -/

section EdgeDeletionInterlacing
variable {V : Type*} [Fintype V]

/-- For `H ≤ G`, `G.signlessLapMatrix ℝ - H.signlessLapMatrix ℝ = (G \ H).signlessLapMatrix ℝ`. -/
theorem signlessLapMatrix_sub_of_le [DecidableEq V] {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] [DecidableRel (G \ H).Adj] (hHG : H ≤ G) :
    G.signlessLapMatrix ℝ - H.signlessLapMatrix ℝ = (G \ H).signlessLapMatrix ℝ := by
  have hdeg : ∀ v : V, G.degree v = H.degree v + (G \ H).degree v := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree, show G.neighborFinset v =
        H.neighborFinset v ∪ (G \ H).neighborFinset v by
          ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
          exact ⟨fun hG ↦ if hH : H.Adj v w then Or.inl hH else Or.inr ⟨hG, hH⟩,
            fun h ↦ h.elim (hHG ·) And.left⟩,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (by simp +contextual))]
  ext u v; by_cases huv : u = v
  · subst huv; simp [hdeg u]
  · simp only [Matrix.sub_apply, signlessLapMatrix_apply_of_ne _ huv]
    by_cases hH : H.Adj u v
    · simp [hH, hHG hH]
    · by_cases hG : G.Adj u v <;> simp [hH, hG]

/-- Spanning-subgraph monotonicity: if `H ≤ G`, then `q_i(H) ≤ q_i(G)`. -/
theorem signlessLapEigenvalues_mono [DecidableEq V] {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) (i : Fin (Fintype.card V)) :
    H.signlessLapEigenvalues i ≤ G.signlessLapEigenvalues i := by
  classical
  rw [signlessLapEigenvalues_apply, signlessLapEigenvalues_apply]
  refine (H.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_le_of_posSemidef_sub
    (G.isHermitian_signlessLapMatrix ℝ) ?_ i
  rw [signlessLapMatrix_sub_of_le hHG]; exact (G \ H).posSemidef_signlessLapMatrix ℝ

/-- If `H ≤ G`, then `m_G([0, c)) ≤ m_H([0, c))`. -/
theorem signlessLapEigenvalueCount_Ico_zero_anti {H G : SimpleGraph V} (hHG : H ≤ G) (c : ℝ) :
    G.signlessLapEigenvalueCount (Set.Ico 0 c) ≤ H.signlessLapEigenvalueCount (Set.Ico 0 c) := by
  classical
  rw [signlessLapEigenvalueCount_def, signlessLapEigenvalueCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico] at hi ⊢
  exact ⟨H.signlessLapEigenvalues_nonneg i, (signlessLapEigenvalues_mono hHG i).trans_lt hi.2⟩

/-- If `H ≤ G`, then `m_H((c, ∞)) ≤ m_G((c, ∞))`. -/
theorem signlessLapEigenvalueCount_Ioi_mono {H G : SimpleGraph V} (hHG : H ≤ G) (c : ℝ) :
    H.signlessLapEigenvalueCount (Set.Ioi c) ≤ G.signlessLapEigenvalueCount (Set.Ioi c) := by
  classical
  rw [signlessLapEigenvalueCount_def, signlessLapEigenvalueCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioi] at hi ⊢
  exact hi.trans_le (signlessLapEigenvalues_mono hHG i)

/-- Deleting a single edge `e` satisfies `q_i(G - e) ≤ q_i(G)`. -/
theorem signlessLapEigenvalues_deleteEdges_singleton_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) (i : Fin (Fintype.card V)) :
    (G.deleteEdges {e}).signlessLapEigenvalues i ≤ G.signlessLapEigenvalues i :=
  signlessLapEigenvalues_mono (G.deleteEdges_le {e}) i

private lemma rank_signlessLapMatrix_sub_deleteEdges_adj_le [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hab : G.Adj u v) [DecidableRel G.Adj]
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.signlessLapMatrix ℝ - (G.deleteEdges {s(u, v)}).signlessLapMatrix ℝ).rank ≤ 1 := by
  classical
  have hne : u ≠ v := G.ne_of_adj hab
  let K : SimpleGraph V := G \ G.deleteEdges {s(u, v)}
  have hK_adj : ∀ x y : V, K.Adj x y ↔ s(x, y) = s(u, v) := fun x y ↦ by
    simp only [K, sdiff_adj, deleteEdges_adj, Set.mem_singleton_iff, not_and, not_not]
    exact ⟨fun ⟨hxy, h⟩ ↦ h hxy,
      fun heq ↦ ⟨G.mem_edgeSet.mp (heq.symm ▸ G.mem_edgeSet.mpr hab), fun _ ↦ heq⟩⟩
  let w : V → ℝ := Pi.single u 1 + Pi.single v 1
  have hsub : G.signlessLapMatrix ℝ - (G.deleteEdges {s(u, v)}).signlessLapMatrix ℝ =
      Matrix.vecMulVec w w := by
    have h1 : G.signlessLapMatrix ℝ - (G.deleteEdges {s(u, v)}).signlessLapMatrix ℝ =
        K.signlessLapMatrix ℝ := by convert signlessLapMatrix_sub_of_le (G.deleteEdges_le _)
    rw [h1]; ext x y
    simp only [Matrix.vecMulVec_apply, w, Pi.add_apply, Pi.single_apply]
    by_cases hxy : x = y
    · subst hxy; rw [signlessLapMatrix_apply_self, ← card_neighborFinset_eq_degree, show
        K.neighborFinset x = if x = u then {v} else if x = v then {u} else ∅ by
          ext z; simp only [mem_neighborFinset, hK_adj, Sym2.eq_iff]
          by_cases x = u <;> by_cases x = v <;> by_cases z = u <;> by_cases z = v <;> simp_all]
      by_cases x = u <;> by_cases x = v <;> simp_all
    · rw [signlessLapMatrix_apply_of_ne K hxy]; simp only [adjMatrix_apply, hK_adj, Sym2.eq_iff]
      by_cases x = u <;> by_cases x = v <;> by_cases y = u <;> by_cases y = v <;> simp_all
  rw [hsub]; exact Matrix.rank_vecMulVec_le w w

/-- **Cvetković–Rowlinson–Simić edge-deletion interlacing**: `q_{i + 1}(G) ≤ q_i(G - e)`. -/
theorem signlessLapEigenvalues_succ_le_deleteEdges_singleton [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) {i : ℕ} (hi : i + 1 < Fintype.card V) :
    G.signlessLapEigenvalues ⟨i + 1, hi⟩ ≤
      (G.deleteEdges {e}).signlessLapEigenvalues ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  classical
  refine Sym2.ind (fun u v ↦ ?_) e
  by_cases hab : G.Adj u v
  · rw [signlessLapEigenvalues_apply, signlessLapEigenvalues_apply]
    exact (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_le_of_rank_sub_le
      ((G.deleteEdges {s(u, v)}).isHermitian_signlessLapMatrix ℝ)
      (rank_signlessLapMatrix_sub_deleteEdges_adj_le hab) (by simp)
  · have hG : G.deleteEdges {s(u, v)} = G := by
      ext x y; simp only [deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact fun hxy hsym ↦ hab (G.mem_edgeSet.mp (hsym ▸ G.mem_edgeSet.mpr hxy))
    have hcongr : (G.deleteEdges {s(u, v)}).signlessLapEigenvalues ⟨i, Nat.lt_of_succ_lt hi⟩ =
        G.signlessLapEigenvalues ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      congr!
    rw [hcongr]; exact G.signlessLapEigenvalues_antitone (Nat.le_succ i)

/-- **Multi-edge deletion interlacing**: `q_{i + |S|}(G) ≤ q_i(G - S)` for `i + |S| < |V|`. -/
theorem signlessLapEigenvalues_add_le_deleteEdges [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) {i : ℕ} (hi : i + S.card < Fintype.card V) :
    G.signlessLapEigenvalues ⟨i + S.card, hi⟩ ≤
      (G.deleteEdges (S : Set (Sym2 V))).signlessLapEigenvalues ⟨i, by omega⟩ := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty => simp
  | @insert e T he ih =>
    have hcard : (insert e T).card = T.card + 1 := Finset.card_insert_of_notMem he
    have hiT : (i + 1) + T.card < Fintype.card V := by omega
    have hstep1 : G.signlessLapEigenvalues ⟨i + (insert e T).card, hi⟩ =
        G.signlessLapEigenvalues ⟨(i + 1) + T.card, hiT⟩ :=
      congrArg G.signlessLapEigenvalues (Fin.ext (by dsimp only; omega))
    have hstep3 :=
      (G.deleteEdges (T : Set (Sym2 V))).signlessLapEigenvalues_succ_le_deleteEdges_singleton
        e (i := i) (by omega)
    have hdel : (G.deleteEdges (T : Set (Sym2 V))).deleteEdges {e} =
        G.deleteEdges ((insert e T : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [deleteEdges_deleteEdges, Finset.coe_insert, Set.union_comm, Set.singleton_union]
    have hstep4 : ((G.deleteEdges (T : Set (Sym2 V))).deleteEdges {e}).signlessLapEigenvalues
          ⟨i, by omega⟩ =
        (G.deleteEdges ((insert e T : Finset (Sym2 V)) : Set (Sym2 V))).signlessLapEigenvalues
          ⟨i, by omega⟩ := by
      congr!
    rw [hstep1]; exact (ih hiT).trans (hstep3.trans_eq hstep4)

end EdgeDeletionInterlacing

/-! ### 4. Induced-Subgraph and Vertex-Deletion Interlacing (Wang–Belardo) -/

section VertexDeletionInterlacing
variable {V : Type*} [Fintype V]

private lemma induce_degree_le_and_degree_le_add (G : SimpleGraph V) (S : Set V) [Fintype S]
    [DecidableRel G.Adj] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x ≤ G.degree x.val ∧
      G.degree x.val ≤ (G.induce S).degree x + (Fintype.card V - Fintype.card S) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x.val) (· ∈ S)
  have hin : ((G.neighborFinset x.val).filter (· ∈ S)).card = (G.induce S).degree x := by
    rw [← card_neighborFinset_eq_degree, show (G.neighborFinset x.val).filter (· ∈ S) =
      ((G.induce S).neighborFinset x).map (Function.Embedding.subtype _) by ext u; simp,
      Finset.card_map]
  have hout : ((G.neighborFinset x.val).filter fun u ↦ u ∉ S).card ≤
      (Finset.univ.filter fun u : V ↦ u ∉ S).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have huniv := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (· ∈ S)
  rw [Finset.card_univ, ← Fintype.card_subtype (· ∈ S)] at huniv
  change Fintype.card S + _ = Fintype.card V at huniv
  rw [card_neighborFinset_eq_degree, hin] at hpart; omega

/-- **Upper induced-subgraph interlacing**: `q_i(G[S]) ≤ q_i(G)` for every `S : Set V`. -/
theorem signlessLapEigenvalues_induce_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] (i : Fin (Fintype.card S)) :
    (G.induce S).signlessLapEigenvalues i ≤
      G.signlessLapEigenvalues
        (Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.subtype _)) i) := by
  classical
  let f : S ↪ V := Function.Embedding.subtype _
  have hdiag : (G.signlessLapMatrix ℝ).submatrix f f - (G.induce S).signlessLapMatrix ℝ =
      Matrix.diagonal (fun x : S ↦ (G.degree x.val : ℝ) - ((G.induce S).degree x : ℝ)) := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [f]
    · simp [f, Matrix.diagonal_apply_ne _ hxy,
        signlessLapMatrix_apply_of_ne G (fun h ↦ hxy (Subtype.ext h)),
        signlessLapMatrix_apply_of_ne (G.induce S) hxy]
  have hpsd : ((G.signlessLapMatrix ℝ).submatrix f f -
      (G.induce S).signlessLapMatrix ℝ).PosSemidef := by
    rw [hdiag]; exact Matrix.PosSemidef.diagonal fun x ↦ sub_nonneg.mpr
      (by exact_mod_cast (induce_degree_le_and_degree_le_add G S x).1)
  rw [signlessLapEigenvalues_apply, signlessLapEigenvalues_apply]
  exact (((G.induce S).isHermitian_signlessLapMatrix ℝ).eigenvalues₀_le_of_posSemidef_sub
    ((G.isHermitian_signlessLapMatrix ℝ).submatrix f) hpsd i).trans
    ((G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_submatrix_le f i)

/-- **Wang–Belardo `k`-vertex deletion interlacing**: if `|S| + k = |V|`, then
`q_{i + k}(G) ≤ q_i(G[S]) + k` whenever `i + k < |V|`. -/
theorem signlessLapEigenvalues_add_le_induce_add [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] {i k : ℕ}
    (hk : Fintype.card S + k = Fintype.card V) (hi : i + k < Fintype.card V) :
    G.signlessLapEigenvalues ⟨i + k, hi⟩ ≤
      (G.induce S).signlessLapEigenvalues ⟨i, by omega⟩ + (k : ℝ) := by
  classical
  let f : S ↪ V := Function.Embedding.subtype _
  let idx : Fin (Fintype.card S) := ⟨i, by omega⟩
  have hB := (G.isHermitian_signlessLapMatrix ℝ).submatrix f
  have hcauchy := (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_le_eigenvalues₀_submatrix f idx
  have hcast : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      (idx.addNat (Fintype.card V - Fintype.card S)) = ⟨i + k, hi⟩ :=
    Fin.ext (by dsimp only [Fin.val_cast, Fin.val_addNat, idx]; omega)
  rw [hcast] at hcauchy
  have hH_shift : ((G.induce S).signlessLapMatrix ℝ + (k : ℝ) • (1 : Matrix S S ℝ)).IsHermitian :=
    ((G.induce S).isHermitian_signlessLapMatrix ℝ).add
      (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hdiag : ((G.induce S).signlessLapMatrix ℝ + (k : ℝ) • (1 : Matrix S S ℝ)) -
      (G.signlessLapMatrix ℝ).submatrix f f = Matrix.diagonal
        (fun x : S ↦ ((G.induce S).degree x : ℝ) + (k : ℝ) - (G.degree x.val : ℝ)) := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [f]
    · simp [f, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy,
        signlessLapMatrix_apply_of_ne G (fun h ↦ hxy (Subtype.ext h)),
        signlessLapMatrix_apply_of_ne (G.induce S) hxy]
  have hpsd : (((G.induce S).signlessLapMatrix ℝ + (k : ℝ) • (1 : Matrix S S ℝ)) -
      (G.signlessLapMatrix ℝ).submatrix f f).PosSemidef := by
    rw [hdiag]; refine Matrix.PosSemidef.diagonal fun x ↦ sub_nonneg.mpr ?_
    have hdeg := (induce_degree_le_and_degree_le_add G S x).2
    rw [show Fintype.card V - Fintype.card S = k by omega] at hdeg; exact_mod_cast hdeg
  have hle_shift := hB.eigenvalues₀_le_of_posSemidef_sub hH_shift hpsd idx
  have hadd_eig := congrFun
    (((G.induce S).isHermitian_signlessLapMatrix ℝ).eigenvalues₀_add_smul_one (k : ℝ) hH_shift) idx
  simp only [Pi.add_apply] at hadd_eig
  rw [hadd_eig] at hle_shift
  rw [signlessLapEigenvalues_apply, signlessLapEigenvalues_apply]; exact hcauchy.trans hle_shift

private lemma card_compl_singleton_add_one (v : V) [Fintype ({v}ᶜ : Set V)] :
    Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (· ∈ ({v}ᶜ : Set V))
  rw [Finset.card_univ, ← Fintype.card_subtype (· ∈ ({v}ᶜ : Set V)),
    show (Finset.univ.filter fun x : V ↦ ¬ x ∈ ({v}ᶜ : Set V)) = {v} by ext x; simp,
    Finset.card_singleton] at hpart; exact hpart

/-- **Wang–Belardo single-vertex deletion interlacing**: `q_{i + 1}(G) ≤ q_i(G - v) + 1`. -/
theorem signlessLapEigenvalues_succ_le_induce_compl_singleton_add_one [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) [Fintype ({v}ᶜ : Set V)] {i : ℕ}
    (hi : i + 1 < Fintype.card V) :
    G.signlessLapEigenvalues ⟨i + 1, hi⟩ ≤ (G.induce ({v}ᶜ : Set V)).signlessLapEigenvalues
      ⟨i, by have := card_compl_singleton_add_one v; omega⟩ + 1 := by
  simpa using G.signlessLapEigenvalues_add_le_induce_add ({v}ᶜ : Set V)
    (card_compl_singleton_add_one v) hi

private lemma card_compl_pair_add_two {u v : V} (huv : u ≠ v) [Fintype ({u, v}ᶜ : Set V)] :
    Fintype.card ({u, v}ᶜ : Set V) + 2 = Fintype.card V := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (· ∈ ({u, v}ᶜ : Set V))
  rw [Finset.card_univ, ← Fintype.card_subtype (· ∈ ({u, v}ᶜ : Set V)),
    show (Finset.univ.filter fun x : V ↦ ¬ x ∈ ({u, v}ᶜ : Set V)) = {u, v} by ext x; simp; tauto,
    Finset.card_pair huv] at hpart; exact hpart

/-- **Two-vertex deletion interlacing**: for `u ≠ v`, `q_{i + 2}(G) ≤ q_i(G - {u, v}) + 2`. -/
theorem signlessLapEigenvalues_add_two_le_induce_compl_pair_add_two [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    [Fintype ({u, v}ᶜ : Set V)] {i : ℕ} (hi : i + 2 < Fintype.card V) :
    G.signlessLapEigenvalues ⟨i + 2, hi⟩ ≤ (G.induce ({u, v}ᶜ : Set V)).signlessLapEigenvalues
      ⟨i, by have := card_compl_pair_add_two huv; omega⟩ + 2 := by
  simpa using G.signlessLapEigenvalues_add_le_induce_add ({u, v}ᶜ : Set V)
    (card_compl_pair_add_two huv) hi

end VertexDeletionInterlacing

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Witnesses on `Fin 3` -/

section Witnesses

private lemma sum_fin_card_two (f : Fin (Fintype.card (Fin 2)) → ℝ) :
    ∑ i, f i = f ⟨0, by simp⟩ + f ⟨1, by simp⟩ :=
  (Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) f
    (fun j : Fin 2 ↦ f (Fin.cast (Fintype.card_fin 2).symm j))
    fun _ ↦ congrArg f (Fin.ext rfl)).trans (Fin.sum_univ_two _)

private lemma signlessLapEigenvalues_fin_three_of_charpoly (G : SimpleGraph (Fin 3))
    [DecidableRel G.Adj] {a b c : ℝ} (hcb : c ≤ b) (hba : b ≤ a)
    (hchar : (G.signlessLapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c)) :
    G.signlessLapEigenvalues ⟨0, by simp⟩ = a ∧ G.signlessLapEigenvalues ⟨1, by simp⟩ = b ∧
      G.signlessLapEigenvalues ⟨2, by simp⟩ = c := by
  have hroots : (G.signlessLapMatrix ℝ).charpoly.roots = ↑[a, b, c] := by
    have hab := mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hab (Polynomial.X_sub_C_ne_zero c)),
      Polynomial.roots_mul hab, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]; rfl
  have hlist : List.ofFn G.signlessLapEigenvalues = [a, b, c] := by
    classical
    rw [signlessLapEigenvalues_def,
      ← (G.isHermitian_signlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, hroots]
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
      (Multiset.pairwise_sort _ _) (by simp [hba, hcb, hcb.trans hba])
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  have hget (k : ℕ) (hk : k < Fintype.card (Fin 3)) :
      some (G.signlessLapEigenvalues ⟨k, hk⟩) = [a, b, c][k]? := by
    simpa only [List.getElem?_ofFn, hk, ↓reduceDIte] using congrArg (·[k]?) hlist
  exact ⟨Option.some.inj (hget 0 (by simp)), Option.some.inj (hget 1 (by simp)),
    Option.some.inj (hget 2 (by simp))⟩

/-- Exact ordered signless Laplacian spectrum `(4, 1, 1)` of `completeGraph (Fin 3)`. -/
theorem signlessLapEigenvalues_completeGraph_fin_three :
    (completeGraph (Fin 3)).signlessLapEigenvalues ⟨0, by simp⟩ = 4 ∧
      (completeGraph (Fin 3)).signlessLapEigenvalues ⟨1, by simp⟩ = 1 ∧
      (completeGraph (Fin 3)).signlessLapEigenvalues ⟨2, by simp⟩ = 1 := by
  refine signlessLapEigenvalues_fin_three_of_charpoly _ (by norm_num) (by norm_num) ?_
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, signlessLapMatrix_def, degMatrix, map_ofNat,
    show ∀ v : Fin 3, (completeGraph (Fin 3)).degree v = 2 by decide]; ring

/-- Deleting edge `s(0, 1)` from `completeGraph (Fin 3)` yields `(3, 1, 0)`, witnessing strict
top-eigenvalue decrease (`3 < 4`) and sharpness `q_2(K_3) = 1 = q_1(K_3 - e)`. -/
theorem signlessLapEigenvalues_deleteEdges_completeGraph_fin_three :
    let H := (completeGraph (Fin 3)).deleteEdges {s(0, 1)}
    H.signlessLapEigenvalues ⟨0, by simp⟩ = 3 ∧ H.signlessLapEigenvalues ⟨1, by simp⟩ = 1 ∧
      H.signlessLapEigenvalues ⟨2, by simp⟩ = 0 := by
  intro H; classical
  refine signlessLapEigenvalues_fin_three_of_charpoly H (by norm_num) (by norm_num) ?_
  have hd : ∀ u : Fin 3, H.degree u = ![1, 1, 2] u := fun u ↦ by
    fin_cases u <;> dsimp <;> rw [← card_neighborFinset_eq_degree]
    · rw [show H.neighborFinset 0 = {2} by ext z; fin_cases z <;> simp [H, deleteEdges_adj]]; rfl
    · rw [show H.neighborFinset 1 = {2} by ext z; fin_cases z <;> simp [H, deleteEdges_adj]]; rfl
    · rw [show H.neighborFinset 2 = {0, 1} by ext z; fin_cases z <;> simp [H, deleteEdges_adj]]
      decide
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, signlessLapMatrix_def, degMatrix, adjMatrix_apply, hd, H,
    deleteEdges_adj, map_ofNat]; ring

/-- Deleting vertex `0` from `completeGraph (Fin 3)` yields `(2, 0)`, witnessing sharpness
`q_2(K_3) = 1 = q_1(K_3 - 0) + 1`. -/
theorem signlessLapEigenvalues_induce_compl_completeGraph_fin_three :
    ((completeGraph (Fin 3)).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3))).signlessLapEigenvalues
        ⟨0, by have := card_compl_singleton_add_one (0 : Fin 3)
               have := Fintype.card_fin 3; omega⟩ = 2 ∧
      ((completeGraph (Fin 3)).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3))).signlessLapEigenvalues
        ⟨1, by have := card_compl_singleton_add_one (0 : Fin 3)
               have := Fintype.card_fin 3; omega⟩ = 0 := by
  have h0 : (⊤ : SimpleGraph (Fin 2)).signlessLapEigenvalues ⟨0, by simp⟩ = 2 := by
    rw [signlessLapEigenvalues_zero_eq_signlessLapSpectralRadius,
      signlessLapSpectralRadius_top_fin_two]
  have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by decide
  have hdeg : ∑ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) = 2 := by
    rw [Fin.sum_univ_two, hd 0, hd 1]; norm_num
  have hsum := (⊤ : SimpleGraph (Fin 2)).sum_signlessLapEigenvalues_eq_sum_degree
  rw [sum_fin_card_two, hdeg] at hsum
  have h1 : (⊤ : SimpleGraph (Fin 2)).signlessLapEigenvalues ⟨1, by simp⟩ = 0 := by linarith
  have hcard : Fintype.card ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = 2 := by
    have := card_compl_singleton_add_one (0 : Fin 3); have := Fintype.card_fin 3; omega
  let eEquiv : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) ≃ Fin 2 :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  let eIso : (completeGraph (Fin 3)).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3)) ≃g
      (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := eEquiv
      map_rel_iff' := by intro a b; simp [Subtype.ext_iff, eEquiv.injective.eq_iff] }
  exact ⟨(eIso.signlessLapEigenvalues_eq _).trans h0, (eIso.signlessLapEigenvalues_eq _).trans h1⟩

end Witnesses

end SimpleGraph
