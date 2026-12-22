/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Rosenthal
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak-* Convergent Convex Blocks in Duals of Spaces Containing No Copy of `ℓ¹`

This module proves the Bourgain–Haydon weak-$*$ convex-block convergence theorem under standard Lean
axioms: if a real or complex normed space `E` contains no `ℓ¹`-sequence, then every norm-bounded
sequence in `StrongDual 𝕜 E` admits a strictly increasing sequence of strictly positive finite
convex block combinations converging in the weak-$*$ topology (`WeakDual 𝕜 E`).

## Main results

- `PaperLib.NormedSpace.exists_convexBlock_tendsto_toWeakDual_of_not_isEllOneSeq`: weak-$*$
  convex-block convergence in `StrongDual 𝕜 E` whenever `E` contains no `ℓ¹`-sequence.

## References

* Jean Bourgain and Joe Diestel, *Limited operators and strict cosingularity*, Mathematische
  Nachrichten, vol. 119, no. 1, 1984, pp. 55–58, doi:10.1002/mana.19841190105.
* Joseph Diestel, *Sequences and Series in Banach Spaces*, Graduate Texts in Mathematics, vol. 92,
  Springer, 1984, doi:10.1007/978-1-4612-5200-9.
* Marián Fabian, Petr Habala, Petr Hájek, Vicente Montesinos Santalucía, Jan Pelant, and Václav
  Zizler, *Functional Analysis and Infinite-Dimensional Geometry*, CMS Books in Mathematics,
  Springer, 2001, doi:10.1007/978-1-4757-3480-5.
* Fernando Albiac and Nigel J. Kalton, *Topics in Banach Space Theory*, Graduate Texts in
  Mathematics, vol. 233, Springer, 2016, doi:10.1007/978-3-319-31557-7.

## Tags

Bourgain–Haydon, convex blocks, weak-star convergence, Rosenthal theorem, dual space
-/

public section

open Filter Finset Function Metric Set Topology NormedSpace
open scoped BigOperators

namespace PaperLib.NormedSpace

section WeakStarBlocks

/-! ### Section 1: Probability Blocks, Block Sequences, and Refinement -/

private structure ProbBlock where
  I : Finset ℕ
  w : ℕ → ℝ
  nonempty : I.Nonempty
  pos : ∀ m ∈ I, 0 < w m
  sum_eq_one : ∑ m ∈ I, w m = 1

private def ProbBlock.eval (b : ProbBlock) (u : ℕ → ℝ) : ℝ := ∑ m ∈ b.I, b.w m * u m

private lemma ProbBlock.eval_neg (b : ProbBlock) (u : ℕ → ℝ) : b.eval (-u) = -b.eval u := by
  simp [ProbBlock.eval, Finset.sum_neg_distrib]

private lemma ProbBlock.eval_mem_Icc (b : ProbBlock) {u : ℕ → ℝ}
    (hu : ∀ m, u m ∈ Icc (-1 : ℝ) 1) : b.eval u ∈ Icc (-1 : ℝ) 1 := by
  have hle (v : ℕ → ℝ) (hv : ∀ m, v m ≤ 1) : b.eval v ≤ 1 :=
    (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hv m) (b.pos m hm).le).trans_eq
      (by simpa only [mul_one] using b.sum_eq_one)
  have h := hle (-u) fun m ↦ by rw [Pi.neg_apply]; linarith [(hu m).1]
  rw [b.eval_neg] at h; exact ⟨by linarith, hle u fun m ↦ (hu m).2⟩

private noncomputable def ProbBlock.dualSum {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : ProbBlock) (f : ℕ → StrongDual 𝕜 E) :
    StrongDual 𝕜 E :=
  ∑ m ∈ b.I, (b.w m : 𝕜) • f m

private lemma ProbBlock.norm_dualSum_le_one {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : ProbBlock) {f : ℕ → StrongDual 𝕜 E}
    (hf : ∀ m, ‖f m‖ ≤ 1) : ‖b.dualSum f‖ ≤ 1 :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m hm ↦ by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (b.pos m hm).le]
    exact mul_le_of_le_one_right (b.pos m hm).le (hf m)).trans_eq b.sum_eq_one

private lemma ProbBlock.re_dualSum_apply {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : ProbBlock) (f : ℕ → StrongDual 𝕜 E) (z : E) :
    RCLike.re (b.dualSum f z) = b.eval (fun m ↦ RCLike.re (f m z)) := by
  simp only [ProbBlock.dualSum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, map_sum, RCLike.re_ofReal_mul, ProbBlock.eval]

private def BlockLt (b₁ b₂ : ProbBlock) : Prop := ∀ m₁ ∈ b₁.I, ∀ m₂ ∈ b₂.I, m₁ < m₂

private structure BlockSeq where
  seq : ℕ → ProbBlock
  strict : ∀ k, BlockLt (seq k) (seq (k + 1))

private lemma BlockSeq.strict_of_lt (μ : BlockSeq) {i j : ℕ} (h : i < j) :
    BlockLt (μ.seq i) (μ.seq j) := by
  induction j with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · exact fun m₁ hm₁ m₃ hm₃ ↦ (μ.seq j).nonempty.elim fun m₂ hm₂ ↦
        (ih hlt m₁ hm₁ m₂ hm₂).trans (μ.strict j m₂ hm₂ m₃ hm₃)
    · exact μ.strict i

private lemma BlockSeq.le_of_mem (μ : BlockSeq) : ∀ k, ∀ m ∈ (μ.seq k).I, k ≤ m
  | 0, _, _ => Nat.zero_le _
  | k + 1, m, hm => (μ.seq k).nonempty.elim fun m₀ hm₀ ↦ by
      have := μ.le_of_mem k m₀ hm₀; have := μ.strict k m₀ hm₀ m hm; omega

private lemma BlockSeq.exists_lt_block (μ : BlockSeq) (b : ProbBlock) :
    ∃ k, BlockLt b (μ.seq k) := ⟨b.I.sup id + 1, fun m₁ hm₁ m₂ hm₂ ↦ by
  have h1 : m₁ ≤ b.I.sup id := Finset.le_sup (f := id) hm₁
  have := μ.le_of_mem (b.I.sup id + 1) m₂ hm₂; omega⟩

private def BlockSeq.subseq (μ : BlockSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) : BlockSeq :=
  ⟨fun k ↦ μ.seq (φ k), fun k ↦ μ.strict_of_lt (hφ (Nat.lt_succ_self k))⟩

private def BlockSeq.shift (μ : BlockSeq) (k₀ : ℕ) : BlockSeq :=
  μ.subseq (fun _ _ h ↦ Nat.add_lt_add_right h k₀)

private def Refines (ν μ : BlockSeq) : Prop :=
  ∀ j : ℕ, ∃ (J : Finset ℕ) (c : ℕ → ℝ), J.Nonempty ∧ (∀ i ∈ J, 0 < c i) ∧
    (∑ i ∈ J, c i = 1) ∧ (ν.seq j).I = J.biUnion (fun i ↦ (μ.seq i).I) ∧
    (∀ u : ℕ → ℝ, (ν.seq j).eval u = ∑ i ∈ J, c i * (μ.seq i).eval u)

private lemma Refines.refl (μ : BlockSeq) : Refines μ μ := fun j ↦
  ⟨{j}, fun _ ↦ 1, Finset.singleton_nonempty j, fun _ _ ↦ zero_lt_one, by simp, by simp, by simp⟩

private lemma Refines.of_subseq (μ : BlockSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Refines (μ.subseq hφ) μ := fun j ↦
  ⟨{φ j}, fun _ ↦ 1, Finset.singleton_nonempty _, fun _ _ ↦ zero_lt_one, by simp,
    by simp [BlockSeq.subseq], by simp [BlockSeq.subseq]⟩

private lemma blockLt_index_lt {μ : BlockSeq} {b₁ b₂ : ProbBlock} {J₁ J₂ : Finset ℕ}
    (h1 : b₁.I = J₁.biUnion (fun i ↦ (μ.seq i).I))
    (h2 : b₂.I = J₂.biUnion (fun i ↦ (μ.seq i).I))
    (hlt : BlockLt b₁ b₂) : ∀ i₁ ∈ J₁, ∀ i₂ ∈ J₂, i₁ < i₂ := fun i₁ hi₁ i₂ hi₂ ↦ by
  by_contra hnot; rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | h21
  · exact (μ.seq i₂).nonempty.elim fun m hm ↦ lt_irrefl m (hlt m
      (h1 ▸ Finset.mem_biUnion.2 ⟨i₂, hi₁, hm⟩) m (h2 ▸ Finset.mem_biUnion.2 ⟨i₂, hi₂, hm⟩))
  · obtain ⟨m₁, hm₁⟩ := (μ.seq i₁).nonempty; obtain ⟨m₂, hm₂⟩ := (μ.seq i₂).nonempty
    have := hlt m₁ (h1 ▸ Finset.mem_biUnion.2 ⟨i₁, hi₁, hm₁⟩) m₂
      (h2 ▸ Finset.mem_biUnion.2 ⟨i₂, hi₂, hm₂⟩)
    have := μ.strict_of_lt h21 m₂ hm₂ m₁ hm₁; omega

private lemma Refines.trans {ξ ν μ : BlockSeq} (h1 : Refines ξ ν) (h2 : Refines ν μ) :
    Refines ξ μ := by
  classical
  intro k; obtain ⟨J, a, ⟨j₀, hj₀⟩, ha_pos, ha_sum, hξI, hξe⟩ := h1 k
  choose I c hIne hc_pos hc_sum hνI hνe using h2
  have hdisj : Set.PairwiseDisjoint (J : Set ℕ) I := fun j₁ _ j₂ _ hne ↦ by
    change Disjoint (I j₁) (I j₂); rw [Finset.disjoint_left]; intro i hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact lt_irrefl i (blockLt_index_lt (hνI j₁) (hνI j₂) (ν.strict_of_lt hlt) i hi₁ i hi₂)
    · exact lt_irrefl i (blockLt_index_lt (hνI j₂) (hνI j₁) (ν.strict_of_lt hlt) i hi₂ i hi₁)
  let c' (i : ℕ) := ∑ j ∈ J, if i ∈ I j then a j * c j i else 0
  have hc'_eq (j : ℕ) (hj : j ∈ J) (i : ℕ) (hi : i ∈ I j) : c' i = a j * c j i := by
    dsimp only [c']; rw [Finset.sum_eq_single j (fun j' hj' hne ↦ by
      have : i ∉ I j' := fun hi' ↦ Finset.disjoint_left.1 (hdisj hj hj' hne.symm) hi hi'
      simp [this]) (fun hnot ↦ (hnot hj).elim)]; simp [hi]
  refine ⟨J.biUnion I, c', (hIne j₀).elim fun i hi ↦ ⟨i, Finset.mem_biUnion.2 ⟨j₀, hj₀, hi⟩⟩,
    fun i hi ↦ by obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 hi
                  rw [hc'_eq j hj i hij]; exact mul_pos (ha_pos j hj) (hc_pos j i hij),
    by rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl fun j hj ↦
         (Finset.sum_congr rfl fun i hi ↦ hc'_eq j hj i hi).trans (Finset.mul_sum _ _ _).symm]
       simpa only [hc_sum, mul_one] using ha_sum,
    by rw [hξI, Finset.biUnion_biUnion]; exact Finset.biUnion_congr rfl fun j _ ↦ hνI j,
    fun u ↦ ?_⟩
  rw [hξe u, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hνe j u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hc'_eq j hj i hi, mul_assoc]

private lemma Refines.le_index {ν μ : BlockSeq} (h : Refines ν μ) :
    ∀ j, ∀ {J : Finset ℕ}, (ν.seq j).I = J.biUnion (fun i ↦ (μ.seq i).I) → ∀ i ∈ J, j ≤ i
  | 0, _, _, _, _ => Nat.zero_le _
  | j + 1, J, hI, i, hi => by
    obtain ⟨J₀, _, ⟨i₀, hi₀⟩, -, -, hI₀, -⟩ := h j
    have := h.le_index j hI₀ i₀ hi₀; have := blockLt_index_lt hI₀ hI (ν.strict j) i₀ hi₀ i hi
    omega

private lemma Refines.shift_both {ν μ : BlockSeq} (h : Refines ν μ) (k₀ : ℕ) :
    Refines (ν.shift k₀) (μ.shift k₀) := fun j ↦ by
  obtain ⟨J, c, hJne, hc_pos, hc_sum, hI, he⟩ := h (j + k₀)
  have hge (i : ℕ) (hi : i ∈ J) : k₀ ≤ i :=
    (Nat.le_add_left k₀ j).trans (h.le_index (j + k₀) hI i hi)
  have hinj : Set.InjOn (· - k₀) (J : Set ℕ) := fun a ha b hb hab ↦ by
    dsimp only at hab; have := hge a ha; have := hge b hb; omega
  refine ⟨J.image (· - k₀), fun r ↦ c (r + k₀), hJne.image _, fun r hr ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
      simpa only [Nat.sub_add_cancel (hge i hi)] using hc_pos i hi,
    by rw [Finset.sum_image hinj]
       exact (Finset.sum_congr rfl fun i hi ↦ by rw [Nat.sub_add_cancel (hge i hi)]).trans hc_sum,
    by change (ν.seq (j + k₀)).I = (J.image (· - k₀)).biUnion (fun r ↦ (μ.seq (r + k₀)).I)
       rw [hI]; ext m; simp only [Finset.mem_biUnion, Finset.mem_image]
       exact ⟨fun ⟨i, hi, hm⟩ ↦ ⟨i - k₀, ⟨i, hi, rfl⟩, by rwa [Nat.sub_add_cancel (hge i hi)]⟩,
         fun ⟨_, ⟨i, hi, rfl⟩, hm⟩ ↦ ⟨i, hi, by rwa [Nat.sub_add_cancel (hge i hi)] at hm⟩⟩,
    fun u ↦ by
      change (ν.seq (j + k₀)).eval u = ∑ r ∈ J.image (· - k₀), c (r + k₀) * (μ.seq (r + k₀)).eval u
      rw [he u, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [Nat.sub_add_cancel (hge i hi)]⟩

private lemma Refines.eval_le {ν μ : BlockSeq} (h : Refines ν μ) {u : ℕ → ℝ} {C : ℝ}
    (hC : ∀ i, (μ.seq i).eval u ≤ C) (j : ℕ) : (ν.seq j).eval u ≤ C := by
  obtain ⟨J, c, -, hc_pos, hc_sum, -, he⟩ := h j; rw [he u]
  exact (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hC i) (hc_pos i hi).le).trans_eq
    (by rw [← Finset.sum_mul, hc_sum, one_mul])

private noncomputable def diagIdx (η : ℕ → BlockSeq) : ℕ → ℕ
  | 0 => 0
  | r + 1 => ((η (r + 1)).exists_lt_block ((η r).seq (diagIdx η r))).choose

private noncomputable def diagSeq (η : ℕ → BlockSeq) : BlockSeq :=
  ⟨fun r ↦ (η r).seq (diagIdx η r),
   fun r ↦ ((η (r + 1)).exists_lt_block ((η r).seq (diagIdx η r))).choose_spec⟩

private lemma diagSeq_shift_refines {η : ℕ → BlockSeq} (hη : ∀ r, Refines (η (r + 1)) (η r))
    (r : ℕ) : Refines ((diagSeq η).shift r) (η r) := by
  have hchain : ∀ d r, Refines (η (r + d)) (η r) := fun d ↦ by
    induction d with | zero => exact fun r ↦ Refines.refl _
                     | succ d ih => exact fun r ↦ (hη (r + d)).trans (ih r)
  exact fun j ↦ (Nat.add_comm j r ▸ hchain j r) (diagIdx η (j + r))

private lemma biUnion_avg_sum {ι : Type*} [Fintype ι]
    (I : ι → Finset ℕ) (w : ι → ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.univ.biUnion I,
      ((Fintype.card ι : ℝ)⁻¹ * ∑ s, if m ∈ I s then w s m else 0) * g m =
    (Fintype.card ι : ℝ)⁻¹ * ∑ s, ∑ m ∈ I s, w s m * g m := by
  classical
  calc _ = (Fintype.card ι : ℝ)⁻¹ * ∑ m ∈ Finset.univ.biUnion I,
          ∑ s : ι, (if m ∈ I s then w s m else 0) * g m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_assoc, Finset.sum_mul]
    _ = _ := by
        rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ s))]

/-! ### Section 2: Oscillation via `limsup` -/

private lemma limsup_mem_Icc {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Icc (-1 : ℝ) 1) :
    limsup a atTop ∈ Icc (-1 : ℝ) 1 :=
  have hb1 : IsBoundedUnder (· ≤ ·) atTop a := isBoundedUnder_of ⟨1, fun k ↦ (ha k).2⟩
  have hb2 : IsBoundedUnder (· ≥ ·) atTop a := isBoundedUnder_of ⟨-1, fun k ↦ (ha k).1⟩
  ⟨(le_liminf_of_le hb1.isCoboundedUnder_ge (Eventually.of_forall fun k ↦ (ha k).1)).trans
      (liminf_le_limsup hb1 hb2),
    limsup_le_of_le hb2.isCoboundedUnder_le (Eventually.of_forall fun k ↦ (ha k).2)⟩

private lemma limsup_shift (a : ℕ → ℝ) (k₀ : ℕ) :
    limsup (fun k ↦ a (k + k₀)) atTop = limsup a atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; congr 1; ext b; simp only [Filter.eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N + k₀, fun k hk ↦ by
      simpa only [Nat.sub_add_cancel (by omega : k₀ ≤ k)] using hN (k - k₀) (by omega)⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ hN (k + k₀) (by omega)⟩⟩

private lemma limsup_refines_le {ν μ : BlockSeq} (h : Refines ν μ) {u : ℕ → ℝ}
    (hu : ∀ m, u m ∈ Icc (-1 : ℝ) 1) :
    limsup (fun k ↦ (ν.seq k).eval u) atTop ≤ limsup (fun k ↦ (μ.seq k).eval u) atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  refine csInf_le_csInf ⟨-1, fun b hb ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb
      exact ((ν.seq N).eval_mem_Icc hu).1.trans (hN N le_rfl)⟩
    ⟨1, Eventually.of_forall fun k ↦ ((μ.seq k).eval_mem_Icc hu).2⟩ fun b hb ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb
  refine Filter.eventually_atTop.2 ⟨N, fun j hj ↦ ?_⟩
  obtain ⟨J, c, -, hc_pos, hc_sum, hI, he⟩ := h j; rw [he u]
  exact (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (hN i (hj.trans (h.le_index j hI i hi))) (hc_pos i hi).le).trans_eq
    (by rw [← Finset.sum_mul, hc_sum, one_mul])

private lemma limsup_avg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ → ℝ) (ha : ∀ s k, a s k ∈ Icc (-1 : ℝ) 1) :
    limsup (fun k ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ s, a s k) atTop ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ s, limsup (a s) atTop := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hlow (k : ℕ) : (-1 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ s, a s k :=
    (by field_simp [hcard.ne'] :
      (-1 : ℝ) = (Fintype.card ι : ℝ)⁻¹ * -(Fintype.card ι : ℝ)).trans_le
      (mul_le_mul_of_nonneg_left ((by simp : -(Fintype.card ι : ℝ) = ∑ _ : ι, (-1 : ℝ)).trans_le
        (Finset.sum_le_sum fun s _ ↦ (ha s k).1)) (inv_nonneg.2 hcard.le))
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le
    (isBoundedUnder_of ⟨-1, hlow⟩).isCoboundedUnder_le
    ((Filter.eventually_all.2 fun s ↦ (Filter.eventually_lt_add_pos_of_limsup_le
      (isBoundedUnder_of ⟨1, fun k ↦ (ha s k).2⟩) le_rfl hε).mono fun _ h ↦ h.le).mono
        fun k hk ↦ (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun s _ ↦ hk s).trans_eq
          (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
          (inv_nonneg.2 hcard.le)).trans_eq
          (by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]))

private noncomputable def oscAt (μ : BlockSeq) (u : ℕ → ℝ) : ℝ :=
  limsup (fun k ↦ (μ.seq k).eval u) atTop + limsup (fun k ↦ (μ.seq k).eval (-u)) atTop

private lemma neg_mem_Icc {u : ℕ → ℝ} (hu : ∀ m, u m ∈ Icc (-1 : ℝ) 1) (m : ℕ) :
    (-u) m ∈ Icc (-1 : ℝ) 1 :=
  ⟨by simp only [Pi.neg_apply]; linarith [(hu m).2],
   by simp only [Pi.neg_apply]; linarith [(hu m).1]⟩

private lemma oscAt_bounds (μ : BlockSeq) {u : ℕ → ℝ} (hu : ∀ m, u m ∈ Icc (-1 : ℝ) 1) :
    0 ≤ oscAt μ u ∧ oscAt μ u ≤ 2 := by
  have ha (k : ℕ) := (μ.seq k).eval_mem_Icc hu
  have hna (k : ℕ) := (μ.seq k).eval_mem_Icc (neg_mem_Icc hu)
  refine ⟨by by_contra hlt; push Not at hlt; let ε := -oscAt μ u / 2
             have hε : 0 < ε := by dsimp [ε]; linarith
             obtain ⟨k, hk1, hk2⟩ := ((Filter.eventually_lt_add_pos_of_limsup_le
               (isBoundedUnder_of ⟨1, fun k ↦ (ha k).2⟩) le_rfl hε).and
               (Filter.eventually_lt_add_pos_of_limsup_le
                 (isBoundedUnder_of ⟨1, fun k ↦ (hna k).2⟩) le_rfl hε)).exists
             rw [ProbBlock.eval_neg] at hk2; dsimp only [oscAt, ε] at *; linarith,
    by dsimp only [oscAt]; linarith [(limsup_mem_Icc ha).2, (limsup_mem_Icc hna).2]⟩

private lemma tendsto_of_oscAt_eq_zero {μ : BlockSeq} {u : ℕ → ℝ}
    (hu : ∀ m, u m ∈ Icc (-1 : ℝ) 1) (h0 : oscAt μ u = 0) :
    ∃ L : ℝ, Tendsto (fun k ↦ (μ.seq k).eval u) atTop (𝓝 L) := by
  refine ⟨limsup (fun k ↦ (μ.seq k).eval u) atTop, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.eventually_lt_add_pos_of_limsup_le
    (isBoundedUnder_of ⟨1, fun k ↦ ((μ.seq k).eval_mem_Icc hu).2⟩) le_rfl hε).and
    (Filter.eventually_lt_add_pos_of_limsup_le
      (isBoundedUnder_of ⟨1, fun k ↦ ((μ.seq k).eval_mem_Icc (neg_mem_Icc hu)).2⟩) le_rfl hε))
  exact ⟨N, fun k hk ↦ by
    obtain ⟨hk1, hk2⟩ := hN k hk; rw [ProbBlock.eval_neg] at hk2
    rw [Real.dist_eq, abs_lt]; dsimp only [oscAt] at h0; exact ⟨by linarith, by linarith⟩⟩

private lemma exists_subseq_of_lt_limsup {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Icc (-1 : ℝ) 1)
    {U : ℝ} (hU : U < limsup a atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, U ≤ a (φ k) := by
  have hfreq (N : ℕ) : ∃ k ≥ N, U < a k := Filter.frequently_atTop.1
    (Filter.frequently_lt_of_lt_limsup
      (isBoundedUnder_of ⟨-1, fun k ↦ (ha k).1⟩).isCoboundedUnder_le hU) N
  let step : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ prev ↦ (hfreq (prev + 1)).choose)
  refine ⟨step, strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hfreq (step n + 1)).choose_spec.1, fun n ↦ ?_⟩
  cases n with
  | zero => exact (hfreq 0).choose_spec.2.le
  | succ m => exact (hfreq (step m + 1)).choose_spec.2.le

/-! ### Section 3: Level-Uniform Monochromatic Binary Subtree Lemma -/

private abbrev TreeNode := Σ n : ℕ, (Fin n → Bool)

private def Extends (u v : TreeNode) : Prop :=
  ∃ h : u.1 ≤ v.1, ∀ i : Fin u.1, v.2 (Fin.castLE h i) = u.2 i

private lemma Extends.trans {u v w : TreeNode} (h1 : Extends u v) (h2 : Extends v w) :
    Extends u w := ⟨h1.1.trans h2.1, fun i ↦ by
  have : Fin.castLE (h1.1.trans h2.1) i = Fin.castLE h2.1 (Fin.castLE h1.1 i) := rfl
  rw [this, h2.2, h1.2]⟩

private lemma extends_snoc (n : ℕ) (s : Fin n → Bool) (b : Bool) :
    Extends ⟨n, s⟩ ⟨n + 1, Fin.snoc s b⟩ :=
  ⟨Nat.le_succ n, fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) b s i⟩

private lemma exists_monochromatic_level_subtree {L : ℕ} (col : TreeNode → Fin L) :
    ∃ (c : Fin L) (lvl : ℕ → ℕ) (node : (k : ℕ) → (Fin k → Bool) → (Fin (lvl k) → Bool)),
      (∀ k p, col ⟨lvl k, node k p⟩ = c) ∧
      (∀ k p b, Extends ⟨lvl k + 1, Fin.snoc (node k p) b⟩
        ⟨lvl (k + 1), node (k + 1) (Fin.snoc p b)⟩) := by
  let HasAt (c : Fin L) (u : TreeNode) (m : ℕ) : Prop :=
    ∃ s : Fin m → Bool, Extends u ⟨m, s⟩ ∧ col ⟨m, s⟩ = c
  let FullOn (A : Set ℕ) (c : Fin L) (u : TreeNode) : Prop :=
    ∀ w : TreeNode, Extends u w → {m ∈ A | ¬ HasAt c w m}.Finite
  have hfull_ex : ∃ (A : Set ℕ) (c : Fin L) (u : TreeNode), A.Infinite ∧ FullOn A c u := by
    by_contra hnone; push Not at hnone
    have hclaim : ∀ k ≤ L, ∃ (A : Set ℕ) (u : TreeNode),
        A.Infinite ∧ ∀ j : Fin L, j.val < k → ∀ m ∈ A, ¬ HasAt j u m := fun k ↦ by
      induction k with
      | zero => intro _; exact ⟨Set.univ, ⟨0, Fin.elim0⟩, Set.infinite_univ, fun j hj ↦ by omega⟩
      | succ k ih =>
        intro hk; obtain ⟨A, u, hAinf, havoid⟩ := ih (Nat.le_of_succ_le hk)
        let c : Fin L := ⟨k, hk⟩
        have hnotfull := hnone A c u hAinf; dsimp only [FullOn] at hnotfull; push Not at hnotfull
        obtain ⟨w, huw, hA'inf⟩ := hnotfull
        refine ⟨{m ∈ A | ¬ HasAt c w m}, w, hA'inf, fun j hj m hm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
        · exact fun ⟨s, hws, hcs⟩ ↦ havoid j hlt m hm.1 ⟨s, huw.trans hws, hcs⟩
        · obtain rfl : j = c := Fin.ext heq; exact hm.2
    obtain ⟨A, u, hAinf, havoid⟩ := hclaim L le_rfl
    obtain ⟨m, hmA, hm_not⟩ := (hAinf.sdiff (Set.finite_Iio u.1)).nonempty
    let s : Fin m → Bool := fun i ↦ if h : i.val < u.1 then u.2 ⟨i.val, h⟩ else false
    exact havoid (col ⟨m, s⟩) (col ⟨m, s⟩).isLt m hmA
      ⟨s, ⟨Nat.le_of_not_lt hm_not, fun i ↦ by simp [s, i.isLt]⟩, rfl⟩
  obtain ⟨A, c, u, hAinf, hfull⟩ := hfull_ex
  let ML (k : ℕ) := Σ lvl : ℕ, {node : (Fin k → Bool) → (Fin lvl → Bool) //
    (∀ p, col ⟨lvl, node p⟩ = c) ∧ (∀ p, Extends u ⟨lvl, node p⟩)}
  have hbase : Nonempty (ML 0) := by
    obtain ⟨m, hmA, hmhas⟩ := (hAinf.sdiff (hfull u ⟨le_rfl, fun _ ↦ rfl⟩)).nonempty
    obtain ⟨s, hus, hcs⟩ : HasAt c u m := by by_contra hnot; exact hmhas ⟨hmA, hnot⟩
    exact ⟨⟨m, fun _ ↦ s, fun _ ↦ hcs, fun _ ↦ hus⟩⟩
  have hstep (k : ℕ) (M : ML k) : ∃ M' : ML (k + 1),
      ∀ p b, Extends ⟨M.1 + 1, Fin.snoc (M.2.val p) b⟩ ⟨M'.1, M'.2.val (Fin.snoc p b)⟩ := by
    obtain ⟨m, hmA, hm_not⟩ := (hAinf.sdiff (Set.finite_iUnion fun pb : (Fin k → Bool) × Bool ↦
      hfull _ ((M.2.property.2 pb.1).trans (extends_snoc M.1 (M.2.val pb.1) pb.2)))).nonempty
    have hhas (p : Fin k → Bool) (b : Bool) : HasAt c ⟨M.1 + 1, Fin.snoc (M.2.val p) b⟩ m := by
      by_contra hnot; exact hm_not (Set.mem_iUnion.2 ⟨(p, b), ⟨hmA, hnot⟩⟩)
    let pick (q : Fin (k + 1) → Bool) : Fin m → Bool := (hhas (Fin.init q) (q (Fin.last k))).choose
    refine ⟨⟨m, pick, fun q ↦ (hhas _ _).choose_spec.2, fun q ↦
        ((M.2.property.2 (Fin.init q)).trans (extends_snoc M.1 _ _)).trans
          (hhas _ _).choose_spec.1⟩,
      fun p b ↦ by
        let q : Fin (k + 1) → Bool := Fin.snoc p b
        have hq := (hhas (Fin.init q) (q (Fin.last k))).choose_spec.1
        simpa only [pick, q, Fin.init_snoc, Fin.snoc_last] using hq⟩
  let build : (k : ℕ) → ML k := Nat.rec (Classical.choice hbase) (fun k M ↦ (hstep k M).choose)
  exact ⟨c, fun k ↦ (build k).1, fun k ↦ (build k).2.val,
    fun k p ↦ (build k).2.property.1 p, fun k p b ↦ (hstep k (build k)).choose_spec p b⟩

/-! ### Section 4: Bounded Unit-Ball Case via Bourgain–Haydon Dyadic Tree -/

section UnitBall

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {f : ℕ → StrongDual 𝕜 E}

private def reVec (f : ℕ → StrongDual 𝕜 E) (x : E) : ℕ → ℝ := fun m ↦ RCLike.re (f m x)

private lemma reVec_mem_Icc (hf : ∀ m, ‖f m‖ ≤ 1) {x : E} (hx : ‖x‖ ≤ 1) (m : ℕ) :
    reVec f x m ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((RCLike.abs_re_le_norm (f m x)).trans
    (((f m).le_opNorm x).trans (by nlinarith [hf m, norm_nonneg x])))

private noncomputable def osc (f : ℕ → StrongDual 𝕜 E) (μ : BlockSeq) : ℝ :=
  sSup {r : ℝ | ∃ x : E, ‖x‖ ≤ 1 ∧ r = oscAt μ (reVec f x)}

private lemma osc_bddAbove (hf : ∀ m, ‖f m‖ ≤ 1) (μ : BlockSeq) :
    BddAbove {r : ℝ | ∃ x : E, ‖x‖ ≤ 1 ∧ r = oscAt μ (reVec f x)} :=
  ⟨2, fun _ ⟨_, hx, h⟩ ↦ h ▸ (oscAt_bounds μ (reVec_mem_Icc hf hx)).2⟩

private lemma osc_nonneg (hf : ∀ m, ‖f m‖ ≤ 1) (μ : BlockSeq) : 0 ≤ osc f μ :=
  (oscAt_bounds μ (reVec_mem_Icc hf (by simp : ‖(0 : E)‖ ≤ 1))).1.trans
    (le_csSup (osc_bddAbove hf μ) ⟨0, by simp, rfl⟩)

private lemma oscAt_le_osc (hf : ∀ m, ‖f m‖ ≤ 1) (μ : BlockSeq) {x : E} (hx : ‖x‖ ≤ 1) :
    oscAt μ (reVec f x) ≤ osc f μ := le_csSup (osc_bddAbove hf μ) ⟨x, hx, rfl⟩

private lemma osc_shift (f : ℕ → StrongDual 𝕜 E) (μ : BlockSeq) (k₀ : ℕ) :
    osc f (μ.shift k₀) = osc f μ := by
  dsimp only [osc]; congr 1; ext r
  have h (u : ℕ → ℝ) : oscAt (μ.shift k₀) u = oscAt μ u := by
    dsimp only [oscAt, BlockSeq.shift, BlockSeq.subseq]
    rw [limsup_shift (fun k ↦ (μ.seq k).eval u) k₀, limsup_shift (fun k ↦ (μ.seq k).eval (-u)) k₀]
  simp [h]

private lemma osc_mono (hf : ∀ m, ‖f m‖ ≤ 1) {ν μ : BlockSeq} (h : Refines ν μ) :
    osc f ν ≤ osc f μ :=
  csSup_le ⟨oscAt ν (reVec f 0), 0, by simp, rfl⟩ fun _ ⟨_, hx, heq⟩ ↦
    heq ▸ (add_le_add (limsup_refines_le h (reVec_mem_Icc hf hx))
      (limsup_refines_le h (neg_mem_Icc (reVec_mem_Icc hf hx)))).trans (oscAt_le_osc hf μ hx)

private noncomputable def alpha (f : ℕ → StrongDual 𝕜 E) (μ : BlockSeq) : ℝ :=
  sInf {r : ℝ | ∃ ν, Refines ν μ ∧ r = osc f ν}

private lemma alpha_bddBelow (hf : ∀ m, ‖f m‖ ≤ 1) (μ : BlockSeq) :
    BddBelow {r : ℝ | ∃ ν, Refines ν μ ∧ r = osc f ν} := ⟨0, fun _ ⟨ν, _, h⟩ ↦ h ▸ osc_nonneg hf ν⟩

private lemma alpha_le_osc (hf : ∀ m, ‖f m‖ ≤ 1) (μ : BlockSeq) : alpha f μ ≤ osc f μ :=
  csInf_le (alpha_bddBelow hf μ) ⟨μ, Refines.refl μ, rfl⟩

private lemma alpha_mono (hf : ∀ m, ‖f m‖ ≤ 1) {ν μ : BlockSeq} (h : Refines ν μ) :
    alpha f μ ≤ alpha f ν :=
  csInf_le_csInf (alpha_bddBelow hf μ) ⟨osc f ν, ν, Refines.refl ν, rfl⟩
    fun _ ⟨ξ, hξ, heq⟩ ↦ ⟨ξ, hξ.trans h, heq⟩

private lemma alpha_shift (hf : ∀ m, ‖f m‖ ≤ 1) (μ : BlockSeq) (k₀ : ℕ) :
    alpha f (μ.shift k₀) = alpha f μ :=
  le_antisymm (le_csInf ⟨osc f μ, μ, Refines.refl μ, rfl⟩ fun _ ⟨ν, hν, heq⟩ ↦
      heq ▸ (csInf_le (alpha_bddBelow hf (μ.shift k₀))
        ⟨ν.shift k₀, hν.shift_both k₀, rfl⟩).trans_eq (osc_shift f ν k₀))
    (alpha_mono hf (Refines.of_subseq μ fun _ _ h ↦ Nat.add_lt_add_right h k₀))

private lemma exists_refines_osc_lt (hf : ∀ m, ‖f m‖ ≤ 1) {μ : BlockSeq} {t : ℝ}
    (ht : alpha f μ < t) : ∃ ν : BlockSeq, Refines ν μ ∧ osc f ν < t := by
  obtain ⟨_, ⟨ν, hν, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (alpha_bddBelow hf μ) ⟨osc f μ, μ, Refines.refl μ, rfl⟩).1 ht
  exact ⟨ν, hν, hlt⟩

private lemma exists_stabilized (hf : ∀ m, ‖f m‖ ≤ 1) (hno0 : ∀ μ : BlockSeq, osc f μ ≠ 0) :
    ∃ (γ : BlockSeq) (M : ℝ), 0 < M ∧ ∀ ν, Refines ν γ → alpha f ν = M := by
  have hpos : ∃ ν₀ : BlockSeq, 0 < alpha f ν₀ := by
    by_contra hnot; push Not at hnot
    have hstep (μ : BlockSeq) (r : ℕ) := exists_refines_osc_lt hf
      (lt_of_le_of_lt (hnot μ) (by positivity : (0 : ℝ) < 1 / ((r : ℝ) + 1)))
    let single : BlockSeq :=
      ⟨fun k ↦ ⟨{k}, fun _ ↦ 1, Finset.singleton_nonempty k, fun _ _ ↦ zero_lt_one, by simp⟩,
       fun k m₁ hm₁ m₂ hm₂ ↦ by simp only [Finset.mem_singleton] at hm₁ hm₂; omega⟩
    let η : ℕ → BlockSeq := Nat.rec single (fun r prev ↦ (hstep prev r).choose)
    have hη (r : ℕ) : Refines (η (r + 1)) (η r) := (hstep (η r) r).choose_spec.1
    refine hno0 (diagSeq η) (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (osc_nonneg hf _))
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    have h1 := ((osc_shift f (diagSeq η) (r + 1)).symm.trans_le
      (osc_mono hf (diagSeq_shift_refines hη (r + 1)))).trans_lt (hstep (η r) r).choose_spec.2
    linarith
  obtain ⟨ν₀, hν₀⟩ := hpos
  let S (μ : BlockSeq) := sSup {a : ℝ | ∃ ν, Refines ν μ ∧ a = alpha f ν}
  have hSbdd (μ : BlockSeq) : BddAbove {a : ℝ | ∃ ν, Refines ν μ ∧ a = alpha f ν} :=
    ⟨2, fun _ ⟨ν, _, h⟩ ↦ h ▸ (alpha_le_osc hf ν).trans
      (csSup_le ⟨oscAt ν (reVec f 0), 0, by simp, rfl⟩ fun _ ⟨_, hx, heq⟩ ↦
        heq ▸ (oscAt_bounds ν (reVec_mem_Icc hf hx)).2)⟩
  have hstep (μ : BlockSeq) (r : ℕ) : ∃ μ', Refines μ' μ ∧ S μ - (2 : ℝ)⁻¹ ^ r < alpha f μ' := by
    have hlt : S μ - (2 : ℝ)⁻¹ ^ r < S μ := by
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r := by positivity
      linarith
    obtain ⟨_, ⟨μ', hμ', rfl⟩, ha⟩ :=
      (lt_csSup_iff (hSbdd μ) ⟨alpha f μ, μ, Refines.refl μ, rfl⟩).1 hlt
    exact ⟨μ', hμ', ha⟩
  let η : ℕ → BlockSeq := Nat.rec ν₀ (fun r prev ↦ (hstep prev r).choose)
  have hη (r : ℕ) : Refines (η (r + 1)) (η r) := (hstep (η r) r).choose_spec.1
  refine ⟨diagSeq η, alpha f (diagSeq η),
    hν₀.trans_le ((alpha_mono hf (diagSeq_shift_refines hη 0)).trans_eq (alpha_shift hf _ 0)),
    fun ν hν ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (alpha_mono hf hν)⟩
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  have h1 : alpha f ν ≤ S (η r) := (alpha_shift hf ν r).symm.trans_le <|
    le_csSup (hSbdd (η r)) ⟨ν.shift r, (hν.shift_both r).trans (diagSeq_shift_refines hη r), rfl⟩
  have h2 := (hstep (η r) r).choose_spec.2.trans_le
    ((alpha_mono hf (diagSeq_shift_refines hη (r + 1))).trans_eq (alpha_shift hf _ (r + 1)))
  linarith

private structure TreeStep (f : ℕ → StrongDual 𝕜 E) (γ : BlockSeq) (M : ℝ) (n : ℕ)
    (u : (Fin n → Bool) → BlockSeq) where
  next : (Fin (n + 1) → Bool) → BlockSeq
  hRefγ : ∀ t, Refines (next t) γ
  hRefStep : ∀ s b, Refines (next (Fin.snoc s b)) (u s)
  x : E
  hx : ‖x‖ ≤ 1
  r : (Fin n → Bool) → ℝ
  hr : ∀ s, r s ∈ Icc (-1 : ℝ) 1
  hFalse : ∀ s k, ((next (Fin.snoc s false)).seq k).eval (reVec f x) ≤ r s - M / 3
  hTrue : ∀ s k, r s + M / 3 ≤ ((next (Fin.snoc s true)).seq k).eval (reVec f x)

private lemma exists_treeStep (hf : ∀ m, ‖f m‖ ≤ 1) {γ : BlockSeq} {M : ℝ} (hM : 0 < M)
    (hstab : ∀ ν, Refines ν γ → alpha f ν = M) {n : ℕ} (u : (Fin n → Bool) → BlockSeq)
    (hu : ∀ s, Refines (u s) γ) : Nonempty (TreeStep f γ M n u) := by
  classical
  let ι := Fin n → Bool; let N : ℝ := (Fintype.card ι : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 Fintype.card_pos
  let ε : ℝ := M / (10 * N); have hε : 0 < ε := by positivity
  choose v hv_ref hv_osc using fun s : ι ↦
    exists_refines_osc_lt hf (by rw [hstab (u s) (hu s)]; linarith : alpha f (u s) < M + ε)
  let idx : ℕ → ι → ℕ := Nat.rec (fun _ ↦ 0) fun _ prev s ↦
    max (prev s + 1) (Finset.univ.sup (fun t : ι ↦ ((v t).seq (prev t)).I.sup id) + 1)
  have hidx_mono (s : ι) : StrictMono (fun k ↦ idx k s) :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  let v' (s : ι) : BlockSeq := (v s).subseq (hidx_mono s)
  let μ : BlockSeq :=
    ⟨fun k ↦ ⟨Finset.univ.biUnion fun s : ι ↦ ((v' s).seq k).I,
      fun m ↦ N⁻¹ * ∑ s : ι, if m ∈ ((v' s).seq k).I then ((v' s).seq k).w m else 0,
      ((v' (fun _ ↦ false)).seq k).nonempty.elim fun m hm ↦
        ⟨m, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hm⟩⟩,
      fun m hm ↦ by
        obtain ⟨s₀, -, hs₀⟩ := Finset.mem_biUnion.1 hm
        exact mul_pos (inv_pos.2 hNpos) (Finset.sum_pos'
          (fun s _ ↦ by split_ifs with h <;> [exact (((v' s).seq k).pos m h).le; exact le_rfl])
          ⟨s₀, Finset.mem_univ s₀, by simp [hs₀, ((v' s₀).seq k).pos m hs₀]⟩),
      by have h := biUnion_avg_sum (fun s : ι ↦ ((v' s).seq k).I) (fun s ↦ ((v' s).seq k).w)
           (fun _ ↦ 1)
         simp only [mul_one, ProbBlock.sum_eq_one, Finset.sum_const, Finset.card_univ,
           nsmul_eq_mul] at h; rw [h]; exact inv_mul_cancel₀ hNpos.ne'⟩,
     fun k m₁ hm₁ m₂ hm₂ ↦ by
      obtain ⟨s₁, -, h1⟩ := Finset.mem_biUnion.1 hm₁; obtain ⟨s₂, -, h2⟩ := Finset.mem_biUnion.1 hm₂
      have ha : m₁ ≤ ((v s₁).seq (idx k s₁)).I.sup id := Finset.le_sup (f := id) h1
      have hb : ((v s₁).seq (idx k s₁)).I.sup id ≤
          Finset.univ.sup (fun t : ι ↦ ((v t).seq (idx k t)).I.sup id) :=
        Finset.le_sup (f := fun t : ι ↦ ((v t).seq (idx k t)).I.sup id) (Finset.mem_univ s₁)
      have hc : Finset.univ.sup (fun t : ι ↦ ((v t).seq (idx k t)).I.sup id) + 1 ≤
          idx (k + 1) s₂ := le_max_right _ _
      have := (v s₂).le_of_mem (idx (k + 1) s₂) m₂ h2; omega⟩
  have havg_eval (k : ℕ) (z : ℕ → ℝ) :
      (μ.seq k).eval z = N⁻¹ * ∑ s : ι, ((v' s).seq k).eval z :=
    biUnion_avg_sum (fun s : ι ↦ ((v' s).seq k).I) (fun s ↦ ((v' s).seq k).w) z
  have hμ_ref : Refines μ γ := fun k ↦ by
    choose I c hIne hc_pos hc_sum hI he using fun s ↦
      (((Refines.of_subseq (v s) (hidx_mono s)).trans (hv_ref s)).trans (hu s)) k
    let c' (i : ℕ) := N⁻¹ * ∑ s : ι, if i ∈ I s then c s i else 0
    refine ⟨Finset.univ.biUnion I, c', (hIne (fun _ ↦ false)).elim fun i hi ↦
        ⟨i, Finset.mem_biUnion.2 ⟨fun _ ↦ false, Finset.mem_univ _, hi⟩⟩,
      fun i hi ↦ by obtain ⟨s₀, -, hs₀⟩ := Finset.mem_biUnion.1 hi
                    exact mul_pos (inv_pos.2 hNpos) (Finset.sum_pos'
                      (fun s _ ↦ by split_ifs with h <;> [exact (hc_pos s i h).le; exact le_rfl])
                      ⟨s₀, Finset.mem_univ s₀, by simp [hs₀, hc_pos s₀ i hs₀]⟩),
      by have h := biUnion_avg_sum I c (fun _ ↦ 1)
         simp only [mul_one, hc_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
         rw [show ∑ i ∈ Finset.univ.biUnion I, c' i = _ from h]; exact inv_mul_cancel₀ hNpos.ne',
      by change Finset.univ.biUnion (fun s : ι ↦ ((v' s).seq k).I) = _
         rw [Finset.biUnion_biUnion]; exact Finset.biUnion_congr rfl fun s _ ↦ hI s,
      fun z ↦ by rw [havg_eval k z, biUnion_avg_sum I c (fun i ↦ (γ.seq i).eval z)]
                 congr 1; exact Finset.sum_congr rfl fun s _ ↦ he s z⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hosc_x⟩ :=
    (lt_csSup_iff (osc_bddAbove hf μ) ⟨oscAt μ (reVec f 0), 0, by simp, rfl⟩).1
      (by have : M ≤ osc f μ := by rw [← hstab μ hμ_ref]; exact alpha_le_osc hf μ
          linarith : M - ε < osc f μ)
  have hosc_avg : oscAt μ (reVec f x) ≤ N⁻¹ * ∑ s : ι, oscAt (v' s) (reVec f x) := by
    dsimp only [oscAt]; simp_rw [havg_eval, Finset.sum_add_distrib, mul_add]
    exact add_le_add
      (limsup_avg_le (fun s k ↦ ((v' s).seq k).eval (reVec f x))
        fun s k ↦ ((v' s).seq k).eval_mem_Icc (reVec_mem_Icc hf hx))
      (limsup_avg_le (fun s k ↦ ((v' s).seq k).eval (-reVec f x))
        fun s k ↦ ((v' s).seq k).eval_mem_Icc (neg_mem_Icc (reVec_mem_Icc hf hx)))
  have hosc_each (s₀ : ι) : 4 * M / 5 < oscAt (v' s₀) (reVec f x) := by
    have hsum_gt : N * (M - ε) < ∑ s : ι, oscAt (v' s) (reVec f x) := by
      have h2 := mul_lt_mul_of_pos_left (hosc_x.trans_le hosc_avg) hNpos
      rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at h2
    have herase : ∑ s ∈ Finset.univ.erase s₀, oscAt (v' s) (reVec f x) ≤ (N - 1) * (M + ε) :=
      (Finset.sum_le_sum fun s _ ↦ ((oscAt_le_osc hf (v' s) hx).trans_lt
        ((osc_mono hf (Refines.of_subseq (v s) (hidx_mono s))).trans_lt (hv_osc s))).le).trans_eq
        (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one])
    have hsplit := Finset.add_sum_erase Finset.univ (fun s ↦ oscAt (v' s) (reVec f x))
      (Finset.mem_univ s₀)
    have hNε : N * ε = M / 10 := by dsimp only [ε]; field_simp [hNpos.ne']
    nlinarith
  let U (s : ι) := limsup (fun k ↦ ((v' s).seq k).eval (reVec f x)) atTop
  let V (s : ι) := limsup (fun k ↦ ((v' s).seq k).eval (-reVec f x)) atTop
  let r (s : ι) := (U s - V s) / 2
  have ha (s : ι) (k : ℕ) := ((v' s).seq k).eval_mem_Icc (reVec_mem_Icc hf hx)
  have hna (s : ι) (k : ℕ) := ((v' s).seq k).eval_mem_Icc (neg_mem_Icc (reVec_mem_Icc hf hx))
  choose φ₀ hφ₀_mono hφ₀_le using fun s : ι ↦ exists_subseq_of_lt_limsup (hna s)
    (by have := hosc_each s; dsimp only [oscAt, U, V, r] at *; linarith : -(r s - M / 3) < V s)
  choose φ₁ hφ₁_mono hφ₁_ge using fun s : ι ↦ exists_subseq_of_lt_limsup (ha s)
    (by have := hosc_each s; dsimp only [oscAt, U, V, r] at *; linarith : r s + M / 3 < U s)
  let next (t : Fin (n + 1) → Bool) : BlockSeq :=
    if t (Fin.last n) then (v' (Fin.init t)).subseq (hφ₁_mono (Fin.init t))
    else (v' (Fin.init t)).subseq (hφ₀_mono (Fin.init t))
  have hRefStep (s : ι) (b : Bool) : Refines (next (Fin.snoc s b)) (u s) := by
    cases b <;> simp only [next, Fin.snoc_last, Fin.init_snoc, Bool.false_eq_true, ↓reduceIte] <;>
      exact ((Refines.of_subseq _ _).trans (Refines.of_subseq _ _)).trans (hv_ref s)
  exact ⟨⟨next, fun t ↦ by rw [← Fin.snoc_init_self t]; exact (hRefStep _ _).trans (hu _),
    hRefStep, x, hx, r, fun s ↦ by
      have h1 := limsup_mem_Icc (ha s); have h2 := limsup_mem_Icc (hna s)
      exact ⟨by dsimp [r, U, V]; linarith [h1.1, h2.2], by dsimp [r, U, V]; linarith [h1.2, h2.1]⟩,
    fun s k ↦ by have h := hφ₀_le s k; rw [ProbBlock.eval_neg] at h
                 simpa [next, BlockSeq.subseq] using neg_le.1 h,
    fun s k ↦ by simpa [next, BlockSeq.subseq] using hφ₁_ge s k⟩⟩

private lemma exists_osc_eq_zero (hf : ∀ m, ‖f m‖ ≤ 1) (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) :
    ∃ μ : BlockSeq, osc f μ = 0 := by
  by_contra hnone; push Not at hnone
  obtain ⟨γ, M, hM, hstab⟩ := exists_stabilized hf hnone
  let stepOf {n : ℕ} (T : {u : (Fin n → Bool) → BlockSeq // ∀ s, Refines (u s) γ}) :=
    Classical.choice (exists_treeStep hf hM hstab T.val T.property)
  let tree : (n : ℕ) → {u : (Fin n → Bool) → BlockSeq // ∀ s, Refines (u s) γ} :=
    Nat.rec ⟨fun _ ↦ γ, fun _ ↦ Refines.refl γ⟩ (fun _ T ↦ ⟨(stepOf T).next, (stepOf T).hRefγ⟩)
  have hTree_ref : ∀ {u v : TreeNode}, Extends u v →
      Refines ((tree v.1).val v.2) ((tree u.1).val u.2) := fun {u v} ⟨hmn, heq⟩ ↦ by
    obtain ⟨m, s⟩ := u; obtain ⟨n, t⟩ := v; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have haux : ∀ d (t : Fin (m + d) → Bool),
        (∀ i : Fin m, t (Fin.castLE (Nat.le_add_right m d) i) = s i) →
        Refines ((tree (m + d)).val t) ((tree m).val s) := fun d ↦ by
      induction d with
      | zero => intro t h; obtain rfl : t = s := funext h; exact Refines.refl _
      | succ d ih =>
        intro t h
        have h1 : Refines ((tree (m + d + 1)).val t) ((tree (m + d)).val (Fin.init t)) := by
          simpa only [Fin.snoc_init_self] using
            (stepOf (tree (m + d))).hRefStep (Fin.init t) (t (Fin.last (m + d)))
        exact h1.trans (ih (Fin.init t) fun i ↦ h i)
    exact haux d t heq
  let L : ℕ := Nat.ceil (12 / M) + 1
  have hLpos : 0 < L := Nat.succ_pos _; have hLp : (0 : ℝ) < L := Nat.cast_pos.2 hLpos
  have hL_inv : (1 : ℝ) / (L : ℝ) < M / 12 := by
    have hL_real : 12 / M < (L : ℝ) := by
      have := Nat.le_ceil (12 / M); have : (L : ℝ) = (Nat.ceil (12 / M) : ℝ) + 1 := by simp [L]
      linarith
    rw [div_lt_div_iff₀ hLp (by norm_num : (0 : ℝ) < 12)]
    have := mul_lt_mul_of_pos_right hL_real hM; rw [div_mul_cancel₀ _ hM.ne'] at this; linarith
  let bin (r : ℝ) : Fin L := ⟨min (L - 1) (Nat.floor ((r + 1) * (L : ℝ) / 2)),
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hLpos Nat.one_pos)⟩
  have hbin_dist (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) :
      |r - (-1 + (2 * ((bin r : ℕ) : ℝ) + 1) / (L : ℝ))| ≤ 1 / (L : ℝ) := by
    let t := (r + 1) * (L : ℝ) / 2; let j := min (L - 1) (Nat.floor t)
    have hj_le : (j : ℝ) ≤ t :=
      (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by dsimp [t]; nlinarith [hr.1]))
    have ht_le : t ≤ (j : ℝ) + 1 := by
      by_cases h : Nat.floor t ≤ L - 1
      · rw [show j = Nat.floor t from min_eq_right h]; exact (Nat.lt_floor_add_one t).le
      · rw [show j = L - 1 from min_eq_left (Nat.le_of_not_le h), Nat.cast_sub hLpos, Nat.cast_one]
        dsimp [t]; nlinarith [hr.2]
    have heq : r - (-1 + (2 * (j : ℝ) + 1) / (L : ℝ)) = (2 * t - (2 * (j : ℝ) + 1)) / (L : ℝ) := by
      dsimp only [t]; field_simp [hLp.ne']; ring
    rw [show ((bin r : ℕ) : ℝ) = (j : ℝ) from rfl, heq, abs_le]
    have hlow : -(1 / (L : ℝ)) ≤ (2 * t - (2 * (j : ℝ) + 1)) / (L : ℝ) := by
      rw [show -(1 / (L : ℝ)) = (-1) / (L : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hLp.le
    exact ⟨hlow, div_le_div_of_nonneg_right (by linarith) hLp.le⟩
  obtain ⟨cstar, lvl, node, hcol, hnode_step⟩ :=
    exists_monochromatic_level_subtree (fun u : TreeNode ↦ bin ((stepOf (tree u.1)).r u.2))
  let rstar : ℝ := -1 + (2 * ((cstar : ℕ) : ℝ) + 1) / (L : ℝ)
  let a := rstar - M / 4; let b := rstar + M / 4
  have hr_close (k : ℕ) (p : Fin k → Bool) :
      |(stepOf (tree (lvl k))).r (node k p) - rstar| < M / 12 := by
    have h1 := hbin_dist _ ((stepOf (tree (lvl k))).hr (node k p))
    rw [show bin ((stepOf (tree (lvl k))).r (node k p)) = cstar from hcol k p] at h1
    exact h1.trans_lt hL_inv
  -- Step 1: Apply Rosenthal's `ℓ¹` dichotomy to the chosen node sequence `y`
  let y (k : ℕ) : E := (stepOf (tree (lvl k))).x
  obtain ⟨σ, hσ_mono, hwc | hell1⟩ :=
    exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq (𝕜 := 𝕜)
      ((Metric.isBounded_iff_subset_closedBall (0 : E)).2 ⟨1, by
        rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
        exact (stepOf (tree (lvl k))).hx⟩)
  · -- Step 2: Construct finite-prefix separating convex dual blocks in `B_{E*}`
    have hfin_sep (r : ℕ) : ∃ ψ : StrongDual 𝕜 E, ‖ψ‖ ≤ 1 ∧
        ∀ k : Fin r, b ≤ RCLike.re (ψ (y (σ (2 * k.val)))) ∧
          RCLike.re (ψ (y (σ (2 * k.val + 1)))) ≤ a := by
      let D := σ (2 * r) + 1
      let p : Fin D → Bool := fun i ↦ decide (∃ k < r, σ (2 * k) = i.val)
      let B := ((tree (lvl D)).val (node D p)).seq 0
      let ψ : StrongDual 𝕜 E := B.dualSum f
      have hψ_norm : ‖ψ‖ ≤ 1 := B.norm_dualSum_le_one hf
      have hψ_re (z : E) : RCLike.re (ψ z) = B.eval (reVec f z) := B.re_dualSum_apply f z
      let pref (m : ℕ) (hm : m ≤ D) : Fin m → Bool := fun t ↦ p (Fin.castLE hm t)
      have hext_pref (j : Fin D) :
          Extends ⟨lvl j.val + 1, Fin.snoc (node j.val (pref j.val j.isLt.le)) (p j)⟩
            ⟨lvl D, node D p⟩ := by
        obtain ⟨jv, hj⟩ := j
        have hstep : ∀ (m : ℕ) (hm : m ≤ D), jv + 1 ≤ m →
            Extends ⟨lvl jv + 1, Fin.snoc (node jv (pref jv hj.le)) (p ⟨jv, hj⟩)⟩
              ⟨lvl m, node m (pref m hm)⟩ := fun m ↦ by
          induction m with
          | zero => intro _ h0; omega
          | succ m ih =>
            intro hm hjm
            have hsnoc : pref (m + 1) hm =
                Fin.snoc (pref m (Nat.le_of_succ_le hm)) (p ⟨m, hm⟩) := by
              ext t; refine Fin.lastCases (by simp only [pref, Fin.snoc_last]; rfl)
                (fun i ↦ by simp only [pref, Fin.snoc_castSucc]; rfl) t
            rw [hsnoc]; rcases Nat.lt_succ_iff_lt_or_eq.1 hjm with hlt | heq
            · exact ((ih (Nat.le_of_succ_le hm) hlt).trans (extends_snoc _ _ _)).trans
                (hnode_step m _ _)
            · obtain rfl : jv = m := by omega
              exact hnode_step jv _ (p ⟨jv, hj⟩)
        simpa [pref] using hstep D le_rfl hj
      have hsep_j (j : Fin D) :
          (p j = true → b ≤ RCLike.re (ψ (y j.val))) ∧
          (p j = false → RCLike.re (ψ (y j.val)) ≤ a) := by
        have hcl := abs_lt.1 (hr_close j.val (pref j.val j.isLt.le))
        exact ⟨fun hpj ↦ by
            have hge := (hTree_ref (hpj ▸ hext_pref j)).eval_le (u := -reVec f (y j.val))
              (C := -((stepOf (tree (lvl j.val))).r
                (node j.val (pref j.val j.isLt.le)) + M / 3))
              (fun i ↦ by rw [ProbBlock.eval_neg]; exact neg_le_neg ((stepOf _).hTrue _ i)) 0
            rw [ProbBlock.eval_neg, ← hψ_re] at hge; dsimp only [b]; linarith,
          fun hpj ↦ by
            have hle := (hTree_ref (hpj ▸ hext_pref j)).eval_le
              (fun i ↦ (stepOf (tree (lvl j.val))).hFalse (node j.val (pref j.val j.isLt.le)) i) 0
            rw [← hψ_re] at hle; dsimp only [a]; linarith⟩
      refine ⟨ψ, hψ_norm, fun k ↦ ⟨(hsep_j ⟨σ (2 * k.val),
          (hσ_mono (by omega : 2 * k.val < 2 * r)).trans (Nat.lt_succ_self _)⟩).1
            (by simp only [p, decide_eq_true_eq]; exact ⟨k.val, k.isLt, rfl⟩),
        (hsep_j ⟨σ (2 * k.val + 1),
          (hσ_mono (by omega : 2 * k.val + 1 < 2 * r)).trans (Nat.lt_succ_self _)⟩).2
            (by simp only [p, decide_eq_false_iff_not, not_exists, not_and]
                intro k' _ heq; have := hσ_mono.injective heq; omega)⟩⟩
    -- Step 3: Extract a weak-$*$ cluster functional via Banach–Alaoglu and refute weak Cauchyness
    let Bball : Set (WeakDual 𝕜 E) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
    let K (r : ℕ) : Set (WeakDual 𝕜 E) := Bball ∩
      ⋂ k : Fin r,
        ((fun φ : WeakDual 𝕜 E ↦ RCLike.re (φ (y (σ (2 * k.val))))) ⁻¹' Set.Ici b ∩
         (fun φ : WeakDual 𝕜 E ↦ RCLike.re (φ (y (σ (2 * k.val + 1))))) ⁻¹' Set.Iic a)
    have hBcomp : IsCompact Bball := WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1
    obtain ⟨φ₀, hφ₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun r φ ⟨hB, hsep⟩ ↦ ⟨hB, Set.mem_iInter.2 fun k ↦
        Set.mem_iInter.1 hsep ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩⟩)
      (fun r ↦ (hfin_sep r).elim fun ψ ⟨hψ_norm, hψ_sep⟩ ↦ ⟨StrongDual.toWeakDual ψ,
        by change ψ ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1
           rw [Metric.mem_closedBall, dist_zero_right]; exact hψ_norm,
        Set.mem_iInter.2 fun k ↦ hψ_sep k⟩)
      (by convert hBcomp using 1; ext φ; simp [K])
      (fun r ↦ hBcomp.isClosed.inter <| isClosed_iInter fun k ↦
        (isClosed_Ici.preimage
          (RCLike.continuous_re.comp (WeakDual.continuous_eval continuous_id _))).inter
        (isClosed_Iic.preimage
          (RCLike.continuous_re.comp (WeakDual.continuous_eval continuous_id _))))
    let φ : StrongDual 𝕜 E := WeakDual.toStrongDual φ₀
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hwc φ) (b - a) (by dsimp [a, b]; linarith)
    have hsepN := Set.mem_iInter.1 (Set.mem_iInter.1 hφ₀ (N + 1)).2 ⟨N, Nat.lt_succ_self N⟩
    have hdist : b - a ≤ dist (φ (y (σ (2 * N)))) (φ (y (σ (2 * N + 1)))) := by
      rw [dist_eq_norm]
      exact (by rw [map_sub]; exact sub_le_sub hsepN.1 hsepN.2 :
        b - a ≤ RCLike.re (φ (y (σ (2 * N))) - φ (y (σ (2 * N + 1))))).trans (RCLike.re_le_norm _)
    exact not_lt_of_ge hdist (hN (2 * N) (by omega) (2 * N + 1) (by omega))
  · exact hno (y ∘ σ) hell1

end UnitBall

/-! ### Section 5: Main Theorem -/

/-- **Bourgain–Haydon weak-* convex-block convergence theorem**: if a real or complex normed space
`E` contains no `ℓ¹`-sequence, then every norm-bounded sequence `f : ℕ → StrongDual 𝕜 E` admits a
strictly increasing sequence of strictly positive finite convex block combinations converging in the
weak-$*$ topology `WeakDual 𝕜 E`. -/
theorem exists_convexBlock_tendsto_toWeakDual_of_not_isEllOneSeq.{u, v}
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y)
    {f : ℕ → StrongDual 𝕜 E} (hf : Bornology.IsBounded (Set.range f)) :
    ∃ (I : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (g : StrongDual 𝕜 E),
      (∀ k, (I k).Nonempty) ∧
      (∀ k, ∀ m ∈ I k, 0 < w k m) ∧
      (∀ k, ∑ m ∈ I k, w k m = 1) ∧
      (∀ k, ∀ m₁ ∈ I k, ∀ m₂ ∈ I (k + 1), m₁ < m₂) ∧
      Filter.Tendsto (fun k ↦ StrongDual.toWeakDual (∑ m ∈ I k, (w k m : 𝕜) • f m))
        Filter.atTop (nhds (StrongDual.toWeakDual g)) := by
  -- Step 1: Normalize `f` into the unit ball and extract a zero-oscillation block sequence `μ`
  obtain ⟨C, hC, hCf⟩ := hf.exists_pos_norm_le
  let f' (m : ℕ) : StrongDual 𝕜 E := (RCLike.ofReal C⁻¹ : 𝕜) • f m
  have hf' (m : ℕ) : ‖f' m‖ ≤ 1 := by
    dsimp only [f']; rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hC.le)]
    exact (mul_le_mul_of_nonneg_left (hCf (f m) (Set.mem_range_self m))
      (inv_nonneg.2 hC.le)).trans_eq (inv_mul_cancel₀ hC.ne')
  obtain ⟨μ, hμ⟩ := exists_osc_eq_zero hf' hno
  let I (k : ℕ) := (μ.seq k).I; let w (k m : ℕ) := (μ.seq k).w m
  let gk (k : ℕ) : StrongDual 𝕜 E := (μ.seq k).dualSum f'
  have hgk_norm (k : ℕ) : ‖gk k‖ ≤ 1 := (μ.seq k).norm_dualSum_le_one hf'
  have hgk_re (k : ℕ) (x : E) : RCLike.re (gk k x) = (μ.seq k).eval (reVec f' x) :=
    (μ.seq k).re_dualSum_apply f' x
  -- Step 2: Deduce pointwise convergence of `RCLike.re (gk k x)` and reconstruct `gk k x` in `𝕜`
  have hre_conv (x : E) : ∃ L : ℝ, Tendsto (fun k ↦ RCLike.re (gk k x)) atTop (𝓝 L) := by
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, by simp⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      let x' : E := (RCLike.ofReal ‖x‖⁻¹ : 𝕜) • x
      have hx' : ‖x'‖ ≤ 1 := by
        dsimp only [x']; rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hnx.le),
          inv_mul_cancel₀ hnx.ne']
      obtain ⟨L', hL'⟩ := tendsto_of_oscAt_eq_zero (reVec_mem_Icc hf' hx')
        (le_antisymm ((oscAt_le_osc hf' μ hx').trans hμ.le)
          (oscAt_bounds μ (reVec_mem_Icc hf' hx')).1)
      refine ⟨‖x‖ * L', ?_⟩
      have hscale (k : ℕ) : RCLike.re (gk k x) = ‖x‖ * (μ.seq k).eval (reVec f' x') := by
        rw [← hgk_re k x']
        have hx_eq : x = (RCLike.ofReal ‖x‖ : 𝕜) • x' := by
          dsimp only [x']
          rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hnx.ne', RCLike.ofReal_one, one_smul]
        conv_lhs => rw [hx_eq]; rw [map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
      simp_rw [hscale]; exact hL'.const_mul ‖x‖
  have him_eq (z : 𝕜) : RCLike.im z = -RCLike.re (RCLike.I * z) := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · simp [hI, RCLike.im_eq_zero hI]
    · have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := (RCLike.I_mul_I (K := 𝕜)).resolve_left hI
      have hmul : RCLike.I * z = (RCLike.re z : 𝕜) * RCLike.I - (RCLike.im z : 𝕜) := by
        conv_lhs => rw [← RCLike.re_add_im z]
        linear_combination (RCLike.im z : 𝕜) * hI2
      have h := congrArg RCLike.re hmul
      rw [map_sub, RCLike.ofReal_re, RCLike.re_ofReal_mul, RCLike.I_re, mul_zero, zero_sub] at h
      linarith
  have hconv (x : E) : ∃ z : 𝕜, Tendsto (fun k ↦ gk k x) atTop (𝓝 z) := by
    obtain ⟨Lre, hLre⟩ := hre_conv x; obtain ⟨LreI, hLreI⟩ := hre_conv ((RCLike.I : 𝕜) • x)
    have hLim : Tendsto (fun k ↦ RCLike.im (gk k x)) atTop (𝓝 (-LreI)) :=
      hLreI.neg.congr fun k ↦ by rw [map_smul, smul_eq_mul]; exact (him_eq (gk k x)).symm
    exact ⟨(Lre : 𝕜) + ((-LreI : ℝ) : 𝕜) * RCLike.I,
      Tendsto.congr (fun k ↦ RCLike.re_add_im (gk k x))
        ((((RCLike.continuous_ofReal (K := 𝕜)).tendsto Lre).comp hLre).add
          ((((RCLike.continuous_ofReal (K := 𝕜)).tendsto (-LreI)).comp hLim).mul_const RCLike.I))⟩
  -- Step 3: Assemble the weak-$*$ limit functional `g'` and rescale back by `C`
  choose limVal hlim using hconv
  let g' : StrongDual 𝕜 E := LinearMap.mkContinuous
    { toFun := limVal
      map_add' := fun x y ↦ tendsto_nhds_unique (hlim (x + y))
        (by simpa only [map_add] using (hlim x).add (hlim y))
      map_smul' := fun c x ↦ tendsto_nhds_unique (hlim (c • x))
        (by simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (hlim x).const_mul c) }
    1 fun x ↦ le_of_tendsto (hlim x).norm (Eventually.of_forall fun k ↦
      ((gk k).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hgk_norm k) (norm_nonneg x)))
  have htend : Tendsto (fun k ↦ StrongDual.toWeakDual (gk k)) atTop
      (𝓝 (StrongDual.toWeakDual g')) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.2 hlim
  refine ⟨I, w, (C : 𝕜) • g', fun k ↦ (μ.seq k).nonempty, fun k m hm ↦ (μ.seq k).pos m hm,
    fun k ↦ (μ.seq k).sum_eq_one, fun k ↦ μ.strict k, ?_⟩
  have hscale (k : ℕ) : StrongDual.toWeakDual (∑ m ∈ I k, (w k m : 𝕜) • f m) =
      (C : 𝕜) • StrongDual.toWeakDual (gk k) := by
    dsimp only [gk, ProbBlock.dualSum]
    rw [← map_smul, Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [f']; rw [smul_smul, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul,
      mul_comm C, mul_assoc, mul_inv_cancel₀ hC.ne', mul_one]
  simp_rw [hscale]; rw [map_smul]; exact htend.const_smul (C : 𝕜)

end WeakStarBlocks

end PaperLib.NormedSpace
