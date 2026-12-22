module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Combinatorics.SetFamily.Compression.UV

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.ZMod.Basic

/-!
# Harper's Hamming-Ball Vertex Isoperimetry and Binomial Tail Bounds

This module develops the closed Hamming neighborhood operator on `Finset (Fin m)`, its metric-sumset
correspondence with `Fin m → ZMod 2` via support sets, Harper's vertex-isoperimetric inequality for
Hamming balls via down-compression and elementary coordinate shifting, exponential upper and
Gaussian-scale lower binomial tail bounds, and sharpness witnesses.

## Main declarations

- `Finset.closedHammingNbr`, `Finset.mem_closedHammingNbr_iff`,
  `Finset.mem_iterate_closedHammingNbr_iff`: the closed Hamming neighborhood $\Gamma_+(\mathcal{A})$
  and its $k$-fold iterate $\Gamma_+^k(\mathcal{A})$.
- `ZMod.hammingWeight`, `ZMod.hammingBall`, `ZMod.supportEquivFinset`, `ZMod.card_hammingBall`,
  `ZMod.map_supportEquivFinset_add_hammingBall`: Hamming weight, Hamming balls in
  `Fin m → ZMod 2`, and the sumset-neighborhood bridge under `ZMod.supportEquivFinset`.
- `Finset.closedHammingNbr_downCompression_subset`,
  `Finset.closedHammingNbr_uvCompression_singleton_subset`,
  `Finset.sum_choose_succ_le_card_closedHammingNbr`,
  `Finset.sum_choose_add_le_card_iterate_closedHammingNbr`,
  `ZMod.sum_choose_add_le_card_add_hammingBall`: compression monotonicity of $\Gamma_+$ and
  Harper's Hamming-ball vertex-isoperimetric theorem.
- `Nat.sum_choose_le_two_pow_mul_exp`, `Nat.exists_two_pow_mul_le_sum_choose`: Hoeffding-type
  exponential upper tail and central-scale lower tail bounds for binomial sums.
- `ZMod.hammingBall_add_hammingBall`, `Finset.card_closedHammingNbr_filter_card_le`,
  `Finset.exists_card_closedHammingNbr_eq_sum_choose_sub_one`,
  `Finset.not_forall_sum_choose_sub_one_imp_le_card_closedHammingNbr`: Hamming-ball equality
  attainment and threshold-sharpness counterexamples.

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise BigOperators Finset FinsetFamily symmDiff

/-! ### 1. Closed Hamming Neighborhood and `ZMod 2` Cube Bridge -/

namespace Finset

section ClosedHammingNbr

/-- The closed Hamming neighborhood $\Gamma_+(\mathcal{A})$ of a family of subsets of `Fin m`,
consisting of all `t : Finset (Fin m)` at symmetric-difference distance at most `1` from some
member of `𝒜`. -/
def closedHammingNbr {m : ℕ} (𝒜 : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun t ↦ ∃ s ∈ 𝒜, #(s ∆ t) ≤ 1

/-- Definitional unfolding of `Finset.closedHammingNbr`. -/
theorem closedHammingNbr_def {m : ℕ} (𝒜 : Finset (Finset (Fin m))) :
    closedHammingNbr 𝒜 = Finset.univ.filter fun t ↦ ∃ s ∈ 𝒜, #(s ∆ t) ≤ 1 := rfl

@[simp, grind =]
theorem mem_closedHammingNbr_iff {m : ℕ} {𝒜 : Finset (Finset (Fin m))} {t : Finset (Fin m)} :
    t ∈ closedHammingNbr 𝒜 ↔ ∃ s ∈ 𝒜, #(s ∆ t) ≤ 1 := by
  simp [closedHammingNbr_def]

/-- Every set family is contained in its closed Hamming neighborhood. -/
theorem subset_closedHammingNbr {m : ℕ} (𝒜 : Finset (Finset (Fin m))) :
    𝒜 ⊆ closedHammingNbr 𝒜 :=
  fun s hs ↦ mem_closedHammingNbr_iff.mpr ⟨s, hs, by simp⟩

/-- Monotonicity of `Finset.closedHammingNbr` with respect to family inclusion. -/
theorem closedHammingNbr_mono {m : ℕ} {𝒜 ℬ : Finset (Finset (Fin m))} (h : 𝒜 ⊆ ℬ) :
    closedHammingNbr 𝒜 ⊆ closedHammingNbr ℬ := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := mem_closedHammingNbr_iff.mp ht
  exact mem_closedHammingNbr_iff.mpr ⟨s, h hs, hst⟩

@[simp]
theorem closedHammingNbr_empty (m : ℕ) :
    closedHammingNbr (∅ : Finset (Finset (Fin m))) = ∅ := by
  ext t; simp

@[simp]
theorem closedHammingNbr_nonempty_iff {m : ℕ} {𝒜 : Finset (Finset (Fin m))} :
    (closedHammingNbr 𝒜).Nonempty ↔ 𝒜.Nonempty := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ h.mono (subset_closedHammingNbr 𝒜)⟩
  obtain ⟨s, hs, -⟩ := mem_closedHammingNbr_iff.mp ht
  exact ⟨s, hs⟩

/-- Distributivity of `Finset.closedHammingNbr` over binary unions. -/
theorem closedHammingNbr_union {m : ℕ} (𝒜 ℬ : Finset (Finset (Fin m))) :
    closedHammingNbr (𝒜 ∪ ℬ) = closedHammingNbr 𝒜 ∪ closedHammingNbr ℬ := by
  ext t
  simp only [mem_closedHammingNbr_iff, mem_union]
  exact ⟨fun ⟨s, hs, hst⟩ ↦ hs.elim (fun h ↦ Or.inl ⟨s, h, hst⟩) (fun h ↦ Or.inr ⟨s, h, hst⟩),
    fun h ↦ h.elim (fun ⟨s, hs, hst⟩ ↦ ⟨s, Or.inl hs, hst⟩)
      fun ⟨s, hs, hst⟩ ↦ ⟨s, Or.inr hs, hst⟩⟩

@[simp]
theorem iterate_closedHammingNbr_empty (m k : ℕ) :
    (closedHammingNbr)^[k] (∅ : Finset (Finset (Fin m))) = ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, closedHammingNbr_empty]

private lemma symmDiff_eq_empty_iff {α : Type*} [DecidableEq α] {s t : Finset α} :
    s ∆ t = ∅ ↔ s = t := by
  simp

private lemma symmDiff_singleton_cancel {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    s ∆ {x} ∆ s = {x} := by
  ext y; simp only [mem_symmDiff, mem_singleton]; grind

private lemma symmDiff_singleton_eq_erase {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∈ s) : s ∆ {x} = s.erase x := by
  ext y; simp only [mem_symmDiff, mem_singleton, mem_erase]; grind

private lemma symmDiff_singleton_eq_insert {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∉ s) : s ∆ {x} = insert x s := by
  ext y; simp only [mem_symmDiff, mem_singleton, mem_insert]; grind

/-- Iterating `Finset.closedHammingNbr` $k$ times produces the family of subsets within
symmetric-difference distance $k$ of `𝒜`. -/
@[simp, grind =]
theorem mem_iterate_closedHammingNbr_iff {m : ℕ} (k : ℕ) (𝒜 : Finset (Finset (Fin m)))
    (t : Finset (Fin m)) :
    t ∈ (closedHammingNbr)^[k] 𝒜 ↔ ∃ s ∈ 𝒜, #(s ∆ t) ≤ k := by
  induction k generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.le_zero, card_eq_zero, symmDiff_eq_empty_iff]
    exact ⟨fun ht ↦ ⟨t, ht, rfl⟩, fun ⟨s, hs, hst⟩ ↦ hst ▸ hs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_closedHammingNbr_iff]
    refine ⟨fun ⟨u, hu, hut⟩ ↦ ?_, fun ⟨s, hs, hst⟩ ↦ ?_⟩
    · obtain ⟨s, hs, hsu⟩ := (ih u).mp hu
      have hsub : s ∆ t ⊆ s ∆ u ∪ u ∆ t := symmDiff_triangle s u t
      exact ⟨s, hs, ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)⟩
    · rcases Nat.lt_or_eq_of_le hst with hlt | heq
      · exact ⟨t, (ih t).mpr ⟨s, hs, Nat.le_of_lt_succ hlt⟩, by simp⟩
      · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(s ∆ t))
        refine ⟨t ∆ {x}, (ih (t ∆ {x})).mpr ⟨s, hs, ?_⟩, ?_⟩
        · rw [← symmDiff_assoc, symmDiff_singleton_eq_erase hx, card_erase_of_mem hx, heq]
          omega
        · rw [symmDiff_singleton_cancel, card_singleton]

end ClosedHammingNbr

end Finset

namespace ZMod

section CubeBridge

/-- The Hamming weight $|x|_1 = |\{i \in \mathrm{Fin}\, m : x_i = 1\}|$ of a binary vector
`x : Fin m → ZMod 2`. -/
def hammingWeight {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  #(Finset.univ.filter fun i ↦ x i = 1)

/-- Definitional unfolding of `ZMod.hammingWeight`. -/
theorem hammingWeight_def {m : ℕ} (x : Fin m → ZMod 2) :
    hammingWeight x = #(Finset.univ.filter fun i ↦ x i = 1) := rfl

@[simp]
theorem hammingWeight_zero (m : ℕ) : hammingWeight (0 : Fin m → ZMod 2) = 0 := by
  simp [hammingWeight_def]

/-- Every vector in `Fin m → ZMod 2` has Hamming weight at most `m`. -/
theorem hammingWeight_le {m : ℕ} (x : Fin m → ZMod 2) : hammingWeight x ≤ m := by
  rw [hammingWeight_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

@[simp]
theorem hammingWeight_neg {m : ℕ} (x : Fin m → ZMod 2) :
    hammingWeight (-x) = hammingWeight x := by
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  simp only [hammingWeight_def, Pi.neg_apply, hneg]

/-- The closed Hamming ball $\{x \in (\mathbb{Z}/2\mathbb{Z})^m : |x|_1 \le r\}$ around `0`. -/
def hammingBall (m r : ℕ) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun x ↦ hammingWeight x ≤ r

/-- Definitional unfolding of `ZMod.hammingBall`. -/
theorem hammingBall_def (m r : ℕ) :
    hammingBall m r = Finset.univ.filter fun x ↦ hammingWeight x ≤ r := rfl

@[simp, grind =]
theorem mem_hammingBall_iff {m r : ℕ} {x : Fin m → ZMod 2} :
    x ∈ hammingBall m r ↔ hammingWeight x ≤ r := by
  simp [hammingBall_def]

/-- Zero belongs to every closed Hamming ball in `Fin m → ZMod 2`. -/
theorem zero_mem_hammingBall (m r : ℕ) : (0 : Fin m → ZMod 2) ∈ hammingBall m r := by
  simp

/-- Every closed Hamming ball in `Fin m → ZMod 2` is nonempty, as it contains `0`. -/
theorem hammingBall_nonempty (m r : ℕ) : (hammingBall m r).Nonempty :=
  ⟨0, zero_mem_hammingBall m r⟩

/-- Radius monotonicity of `ZMod.hammingBall`. -/
theorem hammingBall_mono {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hammingBall m r₁ ⊆ hammingBall m r₂ :=
  fun _ hx ↦ mem_hammingBall_iff.mpr ((mem_hammingBall_iff.mp hx).trans h)

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod_two_ite_eq_one (a : ZMod 2) : (if a = 1 then (1 : ZMod 2) else 0) = a := by
  revert a; decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod_two_add_eq_one_iff (a b : ZMod 2) :
    a + b = 1 ↔ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) := by revert a b; decide

@[simp]
theorem hammingBall_zero (m : ℕ) : hammingBall m 0 = {0} := by
  ext x
  rw [mem_hammingBall_iff, Nat.le_zero, hammingWeight_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_singleton]
  refine ⟨fun hx ↦ funext fun i ↦
    (zmod_two_eq_zero_or_one (x i)).resolve_right (hx (Finset.mem_univ i)), ?_⟩
  rintro rfl; simp

/-- When `m ≤ r`, the Hamming ball of radius `r` in `Fin m → ZMod 2` is the entire cube. -/
theorem hammingBall_eq_univ_of_le {m r : ℕ} (h : m ≤ r) : hammingBall m r = Finset.univ := by
  ext x; simp [(hammingWeight_le x).trans h]

/-- Canonical equivalence sending `x : Fin m → ZMod 2` to its `1`-support `{i : Fin m | x i = 1}`
and `s : Finset (Fin m)` to its `{0, 1}`-indicator vector. -/
def supportEquivFinset (m : ℕ) : (Fin m → ZMod 2) ≃ Finset (Fin m) where
  toFun x := Finset.univ.filter fun i ↦ x i = 1
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := funext fun i ↦ by simp [zmod_two_ite_eq_one]
  right_inv s := by ext i; simp

/-- Definitional unfolding of `ZMod.supportEquivFinset`. -/
theorem supportEquivFinset_def (m : ℕ) :
    supportEquivFinset m =
      { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = 1
        invFun := fun s i ↦ if i ∈ s then 1 else 0
        left_inv := fun x ↦ funext fun i ↦ by simp [zmod_two_ite_eq_one]
        right_inv := fun s ↦ by ext i; simp } := rfl

theorem supportEquivFinset_apply (m : ℕ) (x : Fin m → ZMod 2) :
    supportEquivFinset m x = Finset.univ.filter fun i ↦ x i = 1 := rfl

@[simp, grind =]
theorem mem_supportEquivFinset_iff {m : ℕ} {x : Fin m → ZMod 2} {i : Fin m} :
    i ∈ supportEquivFinset m x ↔ x i = 1 := by
  simp [supportEquivFinset_apply]

@[simp, grind =]
theorem supportEquivFinset_symm_apply (m : ℕ) (s : Finset (Fin m)) (i : Fin m) :
    (supportEquivFinset m).symm s i = if i ∈ s then 1 else 0 := rfl

@[simp]
theorem card_supportEquivFinset {m : ℕ} (x : Fin m → ZMod 2) :
    #(supportEquivFinset m x) = hammingWeight x := rfl

@[simp]
theorem supportEquivFinset_zero (m : ℕ) : supportEquivFinset m 0 = ∅ := by ext i; simp

/-- Support sets turn vector addition in `Fin m → ZMod 2` into symmetric difference of subsets. -/
@[simp]
theorem supportEquivFinset_add {m : ℕ} (x y : Fin m → ZMod 2) :
    supportEquivFinset m (x + y) = supportEquivFinset m x ∆ supportEquivFinset m y := by
  ext i; simp [Finset.mem_symmDiff, zmod_two_add_eq_one_iff]

/-- The Hamming weight of `x + y` in `Fin m → ZMod 2` equals the symmetric-difference size of their
supports. -/
theorem hammingWeight_add_eq_card_symmDiff {m : ℕ} (x y : Fin m → ZMod 2) :
    hammingWeight (x + y) = #(supportEquivFinset m x ∆ supportEquivFinset m y) := by
  rw [← card_supportEquivFinset, supportEquivFinset_add]

/-- Subadditivity of `ZMod.hammingWeight` under vector addition in `Fin m → ZMod 2`. -/
theorem hammingWeight_add_le {m : ℕ} (x y : Fin m → ZMod 2) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  rw [hammingWeight_add_eq_card_symmDiff, ← card_supportEquivFinset x, ← card_supportEquivFinset y]
  exact (Finset.card_le_card symmDiff_le_sup).trans (Finset.card_union_le _ _)

/-- Under `ZMod.supportEquivFinset`, `ZMod.hammingBall m r` corresponds to `{s | #s ≤ r}`. -/
theorem map_supportEquivFinset_hammingBall (m r : ℕ) :
    (hammingBall m r).map (supportEquivFinset m).toEmbedding =
      Finset.univ.filter fun s : Finset (Fin m) ↦ #s ≤ r := by
  ext s
  simp only [Finset.mem_map_equiv, mem_hammingBall_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, ← card_supportEquivFinset, Equiv.apply_symm_apply]

private lemma card_filter_card_le_fin (m r : ℕ) :
    #(Finset.univ.filter fun s : Finset (Fin m) ↦ #s ≤ r) =
      ∑ j ∈ Finset.range (r + 1), m.choose j := by
  have hbi : (Finset.univ.filter fun s : Finset (Fin m) ↦ #s ≤ r) =
      (Finset.range (r + 1)).biUnion fun j ↦ Finset.powersetCard j Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun hs ↦ ⟨#s, hs, rfl⟩, fun ⟨j, hj, hcard⟩ ↦ hcard ▸ hj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun s hsi hsj ↦
      hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)

/-- Exact binomial-sum formula for the cardinality of `ZMod.hammingBall m r`. -/
@[simp]
theorem card_hammingBall (m r : ℕ) :
    #(hammingBall m r) = ∑ j ∈ Finset.range (r + 1), m.choose j := by
  rw [← Finset.card_map (supportEquivFinset m).toEmbedding, map_supportEquivFinset_hammingBall,
    card_filter_card_le_fin]

private lemma zmod_two_vec_add_cancel_left {m : ℕ} (a b : Fin m → ZMod 2) : a + (a + b) = b := by
  ext i; rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmod_two_add_self, zero_add]

/-- Bijective correspondence between the sumset `A + ZMod.hammingBall m k` in `Fin m → ZMod 2` and
the $k$-step closed Hamming neighborhood `(Finset.closedHammingNbr)^[k]` of `A`'s support family. -/
theorem map_supportEquivFinset_add_hammingBall {m : ℕ} (A : Finset (Fin m → ZMod 2)) (k : ℕ) :
    (A + hammingBall m k).map (supportEquivFinset m).toEmbedding =
      (Finset.closedHammingNbr)^[k] (A.map (supportEquivFinset m).toEmbedding) := by
  ext t
  simp only [Finset.mem_add, mem_hammingBall_iff, Finset.mem_iterate_closedHammingNbr_iff,
    Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨supportEquivFinset m a, ⟨a, ha, rfl⟩, ?_⟩
    have hbt : supportEquivFinset m b =
        supportEquivFinset m a ∆ supportEquivFinset m (a + b) := by
      conv_lhs => rw [← zmod_two_vec_add_cancel_left a b, supportEquivFinset_add]
    rwa [← hbt, card_supportEquivFinset]
  · rintro ⟨_, ⟨a, ha, rfl⟩, hdist⟩
    refine ⟨(supportEquivFinset m).symm t, ⟨a, ha, a + (supportEquivFinset m).symm t, ?_,
      zmod_two_vec_add_cancel_left _ _⟩, Equiv.apply_symm_apply _ _⟩
    rwa [hammingWeight_add_eq_card_symmDiff, Equiv.apply_symm_apply]

/-- Inverse bridge mapping `(Finset.closedHammingNbr)^[k] 𝒜` to a sumset with `ZMod.hammingBall`. -/
theorem map_supportEquivFinset_symm_iterate_closedHammingNbr {m : ℕ}
    (𝒜 : Finset (Finset (Fin m))) (k : ℕ) :
    ((Finset.closedHammingNbr)^[k] 𝒜).map (supportEquivFinset m).symm.toEmbedding =
      𝒜.map (supportEquivFinset m).symm.toEmbedding + hammingBall m k := by
  apply Finset.map_injective (supportEquivFinset m).toEmbedding
  rw [map_supportEquivFinset_add_hammingBall, Finset.map_map, Finset.map_map]
  simp

/-- The cardinality of `A + ZMod.hammingBall m k` equals that of the $k$-fold closed Hamming
neighborhood of `A.map (ZMod.supportEquivFinset m).toEmbedding`. -/
theorem card_add_hammingBall_eq_card_iterate_closedHammingNbr {m : ℕ}
    (A : Finset (Fin m → ZMod 2)) (k : ℕ) :
    #(A + hammingBall m k) =
      #((Finset.closedHammingNbr)^[k] (A.map (supportEquivFinset m).toEmbedding)) := by
  rw [← map_supportEquivFinset_add_hammingBall, Finset.card_map]

end CubeBridge

end ZMod

/-! ### 2. Harper's Hamming-Ball Vertex Isoperimetric Theorem -/

namespace Finset

section HarperIsoperimetry

private lemma mem_closedHammingNbr_iff_or_exists_symmDiff {m : ℕ}
    {ℱ : Finset (Finset (Fin m))} {t : Finset (Fin m)} :
    t ∈ closedHammingNbr ℱ ↔ t ∈ ℱ ∨ ∃ k : Fin m, t ∆ {k} ∈ ℱ := by
  rw [mem_closedHammingNbr_iff]
  refine ⟨fun ⟨u, hu, hut⟩ ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos #(u ∆ t) with h0 | hpos
    · rw [card_eq_zero, symmDiff_eq_empty_iff] at h0
      exact Or.inl (h0 ▸ hu)
    · obtain ⟨k, hk⟩ := card_eq_one.mp (by omega : #(u ∆ t) = 1)
      have hu_eq : u = t ∆ {k} := by rw [← hk, symmDiff_comm t, symmDiff_symmDiff_cancel_right]
      exact Or.inr ⟨k, hu_eq ▸ hu⟩
  · rintro (ht | ⟨k, hk⟩)
    · exact ⟨t, ht, by simp⟩
    · exact ⟨t ∆ {k}, hk, by rw [symmDiff_singleton_cancel, card_singleton]⟩

private lemma symmDiff_insert_singleton_of_ne {α : Type*} [DecidableEq α] {s : Finset α} {i k : α}
    (hki : k ≠ i) : (insert i s) ∆ {k} = insert i (s ∆ {k}) := by
  ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]; grind

private lemma notMem_symmDiff_singleton_of_ne {α : Type*} [DecidableEq α] {s : Finset α} {i k : α}
    (hi : i ∉ s) (hki : k ≠ i) : i ∉ s ∆ {k} := by
  simp [mem_symmDiff, hi, Ne.symm hki]

private lemma mem_downCompression_of_notMem {α : Type*} [DecidableEq α] {i : α}
    {ℱ : Finset (Finset α)} {s : Finset α} (hi : i ∉ s) :
    s ∈ 𝓓 i ℱ ↔ s ∈ ℱ ∨ insert i s ∈ ℱ := by
  rw [Down.mem_compression, erase_eq_of_notMem hi]; grind

private lemma insert_mem_downCompression_of_notMem {α : Type*} [DecidableEq α] {i : α}
    {ℱ : Finset (Finset α)} {s : Finset α} (hi : i ∉ s) :
    insert i s ∈ 𝓓 i ℱ ↔ s ∈ ℱ ∧ insert i s ∈ ℱ := by
  rw [Down.mem_compression, erase_insert hi, insert_idem]; grind

/-- Down-compression commutes submultiplicatively with `Finset.closedHammingNbr`:
`closedHammingNbr (𝓓 i 𝒜) ⊆ 𝓓 i (closedHammingNbr 𝒜)`. -/
theorem closedHammingNbr_downCompression_subset {m : ℕ} (i : Fin m)
    (𝒜 : Finset (Finset (Fin m))) :
    closedHammingNbr (𝓓 i 𝒜) ⊆ 𝓓 i (closedHammingNbr 𝒜) := by
  intro t ht
  set s := t.erase i
  have his : i ∉ s := notMem_erase i t
  by_cases hit : i ∈ t
  · rw [← insert_erase hit] at ht ⊢
    rw [insert_mem_downCompression_of_notMem his]
    rcases mem_closedHammingNbr_iff_or_exists_symmDiff.mp ht with hins | ⟨k, hk⟩
    · obtain ⟨hs𝒜, hi𝒜⟩ := (insert_mem_downCompression_of_notMem his).mp hins
      exact ⟨subset_closedHammingNbr 𝒜 hs𝒜, subset_closedHammingNbr 𝒜 hi𝒜⟩
    · by_cases hki : k = i
      · subst hki
        rw [symmDiff_singleton_eq_erase (mem_insert_self k s), erase_insert his] at hk
        rcases (mem_downCompression_of_notMem his).mp hk with hs𝒜 | hi𝒜
        · exact ⟨subset_closedHammingNbr 𝒜 hs𝒜, mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
            (Or.inr ⟨k, by rwa [symmDiff_singleton_eq_erase (mem_insert_self k s),
              erase_insert his]⟩)⟩
        · exact ⟨mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
            (Or.inr ⟨k, by rwa [symmDiff_singleton_eq_insert his]⟩),
            subset_closedHammingNbr 𝒜 hi𝒜⟩
      · rw [symmDiff_insert_singleton_of_ne hki] at hk
        obtain ⟨hk1, hk2⟩ :=
          (insert_mem_downCompression_of_notMem (notMem_symmDiff_singleton_of_ne his hki)).mp hk
        exact ⟨mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, hk1⟩),
          mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
            (Or.inr ⟨k, by rwa [symmDiff_insert_singleton_of_ne hki]⟩)⟩
  · rw [← erase_eq_of_notMem hit] at ht ⊢
    rw [mem_downCompression_of_notMem his]
    rcases mem_closedHammingNbr_iff_or_exists_symmDiff.mp ht with hs | ⟨k, hk⟩
    · rcases (mem_downCompression_of_notMem his).mp hs with hs𝒜 | hi𝒜
      · exact Or.inl (subset_closedHammingNbr 𝒜 hs𝒜)
      · exact Or.inr (subset_closedHammingNbr 𝒜 hi𝒜)
    · by_cases hki : k = i
      · subst hki
        rw [symmDiff_singleton_eq_insert his] at hk
        exact Or.inl (subset_closedHammingNbr 𝒜
          ((insert_mem_downCompression_of_notMem his).mp hk).1)
      · rcases (mem_downCompression_of_notMem (notMem_symmDiff_singleton_of_ne his hki)).mp hk with
          hk1 | hk2
        · exact Or.inl (mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, hk1⟩))
        · exact Or.inr (mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
            (Or.inr ⟨k, by rwa [symmDiff_insert_singleton_of_ne hki]⟩))

/-- Down-compression does not increase the cardinality of the closed Hamming neighborhood. -/
theorem card_closedHammingNbr_downCompression_le {m : ℕ} (i : Fin m)
    (𝒜 : Finset (Finset (Fin m))) :
    #(closedHammingNbr (𝓓 i 𝒜)) ≤ #(closedHammingNbr 𝒜) :=
  (card_le_card (closedHammingNbr_downCompression_subset i 𝒜)).trans
    (Down.card_compression i (closedHammingNbr 𝒜)).le

private lemma uvCompress_singleton_eq {α : Type*} [DecidableEq α] (i j : α) (A : Finset α) :
    UV.compress {i} {j} A = if i ∉ A ∧ j ∈ A then insert i (A.erase j) else A := by
  rw [UV.compress]
  have hcond : (Disjoint {i} A ∧ ({j} : Finset α) ≤ A) ↔ (i ∉ A ∧ j ∈ A) := by simp
  by_cases h : i ∉ A ∧ j ∈ A
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    ext x; simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]; grind
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

private lemma mem_uvCompression_00 {α : Type*} [DecidableEq α] {i j : α}
    {ℱ : Finset (Finset α)} {s : Finset α} (hi : i ∉ s) (hj : j ∉ s) :
    s ∈ 𝓒 {i} {j} ℱ ↔ s ∈ ℱ := by
  rw [UV.mem_compression, uvCompress_singleton_eq, ite_eq_right (by simp [hj])]
  refine ⟨?_, fun hs ↦ Or.inl ⟨hs, hs⟩⟩
  rintro (⟨hs, -⟩ | ⟨hs, b, hb, hcomp⟩)
  · exact hs
  · rw [uvCompress_singleton_eq] at hcomp
    split_ifs at hcomp with hc
    · subst hcomp; exact (hi (mem_insert_self _ _)).elim
    · subst hcomp; exact (hs hb).elim

private lemma mem_uvCompression_11 {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    {ℱ : Finset (Finset α)} {s : Finset α} :
    insert i (insert j s) ∈ 𝓒 {i} {j} ℱ ↔ insert i (insert j s) ∈ ℱ := by
  rw [UV.mem_compression, uvCompress_singleton_eq, ite_eq_right (by simp)]
  refine ⟨?_, fun hs ↦ Or.inl ⟨hs, hs⟩⟩
  rintro (⟨hs, -⟩ | ⟨hs, b, hb, hcomp⟩)
  · exact hs
  · rw [uvCompress_singleton_eq] at hcomp
    split_ifs at hcomp with hc
    · have hmem : j ∈ insert i (b.erase j) := hcomp ▸ mem_insert_of_mem (mem_insert_self j s)
      simp [Ne.symm hij] at hmem
    · subst hcomp; exact (hs hb).elim

private lemma mem_uvCompression_10 {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    {ℱ : Finset (Finset α)} {s : Finset α} (hi : i ∉ s) (hj : j ∉ s) :
    insert i s ∈ 𝓒 {i} {j} ℱ ↔ insert i s ∈ ℱ ∨ insert j s ∈ ℱ := by
  rw [UV.mem_compression, uvCompress_singleton_eq, ite_eq_right (by simp)]
  refine ⟨?_, ?_⟩
  · rintro (⟨hs, -⟩ | ⟨hs, b, hb, hcomp⟩)
    · exact Or.inl hs
    · rw [uvCompress_singleton_eq] at hcomp
      split_ifs at hcomp with hc
      · have hber : b.erase j = s := by
          have heq := congrArg (fun u ↦ u.erase i) hcomp
          rwa [erase_insert (mt mem_of_mem_erase hc.1), erase_insert hi] at heq
        exact Or.inr ((by rw [← hber, insert_erase hc.2] : b = insert j s) ▸ hb)
      · subst hcomp; exact (hs hb).elim
  · rintro (hins | hjns)
    · exact Or.inl ⟨hins, hins⟩
    · by_cases hins : insert i s ∈ ℱ
      · exact Or.inl ⟨hins, hins⟩
      · refine Or.inr ⟨hins, insert j s, hjns, ?_⟩
        rw [uvCompress_singleton_eq, ite_eq_left ⟨by simp [hij, hi], mem_insert_self j s⟩,
          erase_insert hj]

private lemma mem_uvCompression_01 {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    {ℱ : Finset (Finset α)} {s : Finset α} (hi : i ∉ s) (hj : j ∉ s) :
    insert j s ∈ 𝓒 {i} {j} ℱ ↔ insert i s ∈ ℱ ∧ insert j s ∈ ℱ := by
  rw [UV.mem_compression, uvCompress_singleton_eq,
    ite_eq_left ⟨by simp [hij, hi], mem_insert_self j s⟩, erase_insert hj]
  refine ⟨?_, fun ⟨hiℱ, hjℱ⟩ ↦ Or.inl ⟨hjℱ, hiℱ⟩⟩
  rintro (⟨hjℱ, hiℱ⟩ | ⟨hjℱ, b, hb, hcomp⟩)
  · exact ⟨hiℱ, hjℱ⟩
  · rw [uvCompress_singleton_eq] at hcomp
    split_ifs at hcomp with hc
    · have hmem : j ∈ insert i (b.erase j) := hcomp ▸ mem_insert_self j s
      simp [Ne.symm hij] at hmem
    · subst hcomp; exact (hjℱ hb).elim

/-- Elementary coordinate shifting commutes submultiplicatively with `Finset.closedHammingNbr`:
`closedHammingNbr (𝓒 {i} {j} 𝒜) ⊆ 𝓒 {i} {j} (closedHammingNbr 𝒜)`. -/
theorem closedHammingNbr_uvCompression_singleton_subset {m : ℕ} (i j : Fin m)
    (𝒜 : Finset (Finset (Fin m))) :
    closedHammingNbr (𝓒 {i} {j} 𝒜) ⊆ 𝓒 {i} {j} (closedHammingNbr 𝒜) := by
  by_cases hij : i = j
  · subst hij; simp
  intro t ht
  set s := (t.erase i).erase j
  have his : i ∉ s := fun h ↦ notMem_erase i t (mem_of_mem_erase h)
  have hjs : j ∉ s := notMem_erase j _
  have his_ins : i ∉ insert j s := by simp [hij, his]
  have hjs_ins : j ∉ insert i s := by simp [Ne.symm hij, hjs]
  by_cases hit : i ∈ t
  · by_cases hjt : j ∈ t
    · have ht_eq : t = insert i (insert j s) := by
        ext x; simp only [mem_insert, mem_erase, s]; grind
      rw [ht_eq] at ht ⊢
      rw [mem_uvCompression_11 hij]
      rcases mem_closedHammingNbr_iff_or_exists_symmDiff.mp ht with hijC | ⟨k, hk⟩
      · exact subset_closedHammingNbr 𝒜 ((mem_uvCompression_11 hij).mp hijC)
      · by_cases hki : k = i
        · subst hki
          rw [symmDiff_singleton_eq_erase (mem_insert_self k _), erase_insert his_ins] at hk
          exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
            rw [symmDiff_singleton_eq_erase (mem_insert_self k _), erase_insert his_ins]
            exact ((mem_uvCompression_01 hij his hjs).mp hk).2⟩)
        · by_cases hkj : k = j
          · subst hkj
            rw [symmDiff_insert_singleton_of_ne hki,
              symmDiff_singleton_eq_erase (mem_insert_self k s), erase_insert hjs] at hk
            rcases (mem_uvCompression_10 hij his hjs).mp hk with hi𝒜 | hj𝒜
            · exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
                rwa [symmDiff_insert_singleton_of_ne hki,
                  symmDiff_singleton_eq_erase (mem_insert_self k s), erase_insert hjs]⟩)
            · exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨i, by
                rwa [symmDiff_singleton_eq_erase (mem_insert_self i _), erase_insert his_ins]⟩)
          · rw [symmDiff_insert_singleton_of_ne hki, symmDiff_insert_singleton_of_ne hkj] at hk
            exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
              rw [symmDiff_insert_singleton_of_ne hki, symmDiff_insert_singleton_of_ne hkj]
              exact (mem_uvCompression_11 hij).mp hk⟩)
    · have ht_eq : t = insert i s := by ext x; simp only [mem_insert, mem_erase, s]; grind
      rw [ht_eq] at ht ⊢
      rw [mem_uvCompression_10 hij his hjs]
      rcases mem_closedHammingNbr_iff_or_exists_symmDiff.mp ht with hiC | ⟨k, hk⟩
      · rcases (mem_uvCompression_10 hij his hjs).mp hiC with hi𝒜 | hj𝒜
        · exact Or.inl (subset_closedHammingNbr 𝒜 hi𝒜)
        · exact Or.inr (subset_closedHammingNbr 𝒜 hj𝒜)
      · by_cases hki : k = i
        · subst hki
          rw [symmDiff_singleton_eq_erase (mem_insert_self k s), erase_insert his] at hk
          exact Or.inl (mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
            rw [symmDiff_singleton_eq_erase (mem_insert_self k s), erase_insert his]
            exact (mem_uvCompression_00 his hjs).mp hk⟩))
        · by_cases hkj : k = j
          · subst hkj
            rw [symmDiff_singleton_eq_insert hjs_ins, insert_comm k i s] at hk
            exact Or.inl (mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
              rw [symmDiff_singleton_eq_insert hjs_ins, insert_comm k i s]
              exact (mem_uvCompression_11 hij).mp hk⟩))
          · rw [symmDiff_insert_singleton_of_ne hki] at hk
            rcases (mem_uvCompression_10 hij (notMem_symmDiff_singleton_of_ne his hki)
              (notMem_symmDiff_singleton_of_ne hjs hkj)).mp hk with hk1 | hk2
            · exact Or.inl (mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
                (Or.inr ⟨k, by rwa [symmDiff_insert_singleton_of_ne hki]⟩))
            · exact Or.inr (mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
                (Or.inr ⟨k, by rwa [symmDiff_insert_singleton_of_ne hkj]⟩))
  · by_cases hjt : j ∈ t
    · have ht_eq : t = insert j s := by ext x; simp only [mem_insert, mem_erase, s]; grind
      rw [ht_eq] at ht ⊢
      rw [mem_uvCompression_01 hij his hjs]
      rcases mem_closedHammingNbr_iff_or_exists_symmDiff.mp ht with hjC | ⟨k, hk⟩
      · obtain ⟨hi𝒜, hj𝒜⟩ := (mem_uvCompression_01 hij his hjs).mp hjC
        exact ⟨subset_closedHammingNbr 𝒜 hi𝒜, subset_closedHammingNbr 𝒜 hj𝒜⟩
      · by_cases hkj : k = j
        · subst hkj
          rw [symmDiff_singleton_eq_erase (mem_insert_self k s), erase_insert hjs] at hk
          have hs𝒜 := (mem_uvCompression_00 his hjs).mp hk
          exact ⟨mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨i, by
              rwa [symmDiff_singleton_eq_erase (mem_insert_self i s), erase_insert his]⟩),
            mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
              rwa [symmDiff_singleton_eq_erase (mem_insert_self k s), erase_insert hjs]⟩)⟩
        · by_cases hki : k = i
          · subst hki
            rw [symmDiff_singleton_eq_insert his_ins] at hk
            have hij𝒜 := (mem_uvCompression_11 hij).mp hk
            exact ⟨mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨j, by
                rwa [symmDiff_singleton_eq_insert hjs_ins, insert_comm j k s]⟩),
              mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
                rwa [symmDiff_singleton_eq_insert his_ins]⟩)⟩
          · rw [symmDiff_insert_singleton_of_ne hkj] at hk
            obtain ⟨hk1, hk2⟩ := (mem_uvCompression_01 hij
              (notMem_symmDiff_singleton_of_ne his hki)
              (notMem_symmDiff_singleton_of_ne hjs hkj)).mp hk
            exact ⟨mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
                (Or.inr ⟨k, by rwa [symmDiff_insert_singleton_of_ne hki]⟩),
              mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
                (Or.inr ⟨k, by rwa [symmDiff_insert_singleton_of_ne hkj]⟩)⟩
    · have ht_eq : t = s := by ext x; simp only [mem_erase, s]; grind
      rw [ht_eq] at ht ⊢
      rw [mem_uvCompression_00 his hjs]
      rcases mem_closedHammingNbr_iff_or_exists_symmDiff.mp ht with hsC | ⟨k, hk⟩
      · exact subset_closedHammingNbr 𝒜 ((mem_uvCompression_00 his hjs).mp hsC)
      · by_cases hki : k = i
        · subst hki
          rw [symmDiff_singleton_eq_insert his] at hk
          rcases (mem_uvCompression_10 hij his hjs).mp hk with hi𝒜 | hj𝒜
          · exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
              (Or.inr ⟨k, by rwa [symmDiff_singleton_eq_insert his]⟩)
          · exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr
              (Or.inr ⟨j, by rwa [symmDiff_singleton_eq_insert hjs]⟩)
        · by_cases hkj : k = j
          · subst hkj
            rw [symmDiff_singleton_eq_insert hjs] at hk
            exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k, by
              rw [symmDiff_singleton_eq_insert hjs]
              exact ((mem_uvCompression_01 hij his hjs).mp hk).2⟩)
          · exact mem_closedHammingNbr_iff_or_exists_symmDiff.mpr (Or.inr ⟨k,
              (mem_uvCompression_00 (notMem_symmDiff_singleton_of_ne his hki)
                (notMem_symmDiff_singleton_of_ne hjs hkj)).mp hk⟩)

private lemma card_uvCompression_singleton {m : ℕ} (i j : Fin m)
    (ℱ : Finset (Finset (Fin m))) : #(𝓒 {i} {j} ℱ) = #ℱ := by
  rw [UV.compression, card_union_of_disjoint UV.compress_disjoint, filter_image,
    card_image_of_injOn UV.compress_injOn,
    ← card_union_of_disjoint (disjoint_filter_filter_not ℱ _ _),
    filter_union_filter_not_eq]

/-- Elementary coordinate shifting does not increase `#(closedHammingNbr 𝒜)`. -/
theorem card_closedHammingNbr_uvCompression_singleton_le {m : ℕ} (i j : Fin m)
    (𝒜 : Finset (Finset (Fin m))) :
    #(closedHammingNbr (𝓒 {i} {j} 𝒜)) ≤ #(closedHammingNbr 𝒜) :=
  (card_le_card (closedHammingNbr_uvCompression_singleton_subset i j 𝒜)).trans
    (card_uvCompression_singleton i j (closedHammingNbr 𝒜)).le

private def harperPotential {m : ℕ} (𝒜 : Finset (Finset (Fin m))) : ℕ :=
  ∑ s ∈ 𝒜, ((m + 1) ^ 2 * #s + ∑ x ∈ s, (x : ℕ))

private lemma harperPotential_downCompression_lt {m : ℕ} {i : Fin m}
    {𝒜 : Finset (Finset (Fin m))} (hne : 𝓓 i 𝒜 ≠ 𝒜) :
    harperPotential (𝓓 i 𝒜) < harperPotential 𝒜 := by
  have hu : {s ∈ 𝒜 | s.erase i ∈ 𝒜} ∪ {s ∈ 𝒜 | s.erase i ∉ 𝒜} = 𝒜 :=
    filter_union_filter_not_eq _ _
  have hmov_ne : {s ∈ 𝒜 | s.erase i ∉ 𝒜}.Nonempty := by
    contrapose! hne
    ext s
    rw [Down.mem_compression]
    refine ⟨?_, fun hs ↦ ?_⟩
    · rintro (⟨hs, -⟩ | ⟨hs, hins⟩)
      · exact hs
      · have hnot : (insert i s).erase i ∈ 𝒜 := by
          by_contra hmem
          have hm : insert i s ∈ {t ∈ 𝒜 | t.erase i ∉ 𝒜} := mem_filter.mpr ⟨hins, hmem⟩
          rw [hne] at hm; exact notMem_empty _ hm
        by_cases his : i ∈ s
        · rwa [insert_eq_of_mem his] at hins
        · rwa [erase_insert his] at hnot
    · refine Or.inl ⟨hs, ?_⟩
      by_contra hmem
      have hm : s ∈ {t ∈ 𝒜 | t.erase i ∉ 𝒜} := mem_filter.mpr ⟨hs, hmem⟩
      rw [hne] at hm; exact notMem_empty _ hm
  have hmem : ∀ s ∈ {s ∈ 𝒜 | s.erase i ∉ 𝒜}, i ∈ s := fun s hs ↦ by
    rw [mem_filter] at hs
    refine erase_ne_self.mp fun heq ↦ ?_
    have hs1 : s ∈ 𝒜 := hs.1
    rw [← heq] at hs1; exact hs.2 hs1
  have hinj : Set.InjOn (fun s : Finset (Fin m) ↦ s.erase i) ↑{s ∈ 𝒜 | s.erase i ∉ 𝒜} :=
    (erase_injOn' i).mono fun s hs ↦ hmem s hs
  rw [harperPotential, harperPotential, Down.compression, sum_disjUnion, filter_image,
    sum_image hinj]
  conv_rhs => rw [← hu]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left]
  refine sum_lt_sum_of_nonempty hmov_ne fun s hs ↦ ?_
  have his : i ∈ s := hmem s hs
  have hcard : #(s.erase i) < #s := card_erase_lt_of_mem his
  have hsum : ∑ x ∈ s.erase i, (x : ℕ) ≤ ∑ x ∈ s, (x : ℕ) := by
    rw [← add_sum_erase s (fun x : Fin m ↦ (x : ℕ)) his]; omega
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hcard (by positivity)) hsum

private lemma harperPotential_uvCompression_lt {m : ℕ} {i j : Fin m} (hij : i < j)
    {𝒜 : Finset (Finset (Fin m))} (hne : 𝓒 {i} {j} 𝒜 ≠ 𝒜) :
    harperPotential (𝓒 {i} {j} 𝒜) < harperPotential 𝒜 := by
  have hu : {s ∈ 𝒜 | UV.compress {i} {j} s ∈ 𝒜} ∪ {s ∈ 𝒜 | UV.compress {i} {j} s ∉ 𝒜} = 𝒜 :=
    filter_union_filter_not_eq _ _
  have hmov_ne : {s ∈ 𝒜 | UV.compress {i} {j} s ∉ 𝒜}.Nonempty := by
    contrapose! hne
    rw [UV.compression, filter_image, hne, image_empty, union_empty]
    rwa [hne, union_empty] at hu
  rw [harperPotential, harperPotential, UV.compression, sum_union UV.compress_disjoint]
  conv_rhs => rw [← hu]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty hmov_ne fun s hs ↦ ?_
  rw [mem_filter] at hs
  have hcond : i ∉ s ∧ j ∈ s := by
    by_contra hnot
    have heq : UV.compress {i} {j} s = s := by rw [uvCompress_singleton_eq, ite_eq_right hnot]
    have hs1 : s ∈ 𝒜 := hs.1
    rw [← heq] at hs1; exact hs.2 hs1
  have hcard : #(UV.compress {i} {j} s) = #s := by
    rw [uvCompress_singleton_eq, ite_eq_left hcond,
      card_insert_of_notMem (mt mem_of_mem_erase hcond.1), card_erase_add_one hcond.2]
  rw [hcard, add_lt_add_iff_left, uvCompress_singleton_eq, ite_eq_left hcond,
    sum_insert (mt mem_of_mem_erase hcond.1), ← add_sum_erase s (fun x : Fin m ↦ (x : ℕ)) hcond.2]
  exact Nat.add_lt_add_right hij _

private lemma exists_compressed_closedHammingNbr_le {m : ℕ} (𝒜 : Finset (Finset (Fin m))) :
    ∃ ℬ : Finset (Finset (Fin m)), #ℬ = #𝒜 ∧ #(closedHammingNbr ℬ) ≤ #(closedHammingNbr 𝒜) ∧
      (∀ s ∈ ℬ, ∀ i : Fin m, s.erase i ∈ ℬ) ∧
      (∀ s ∈ ℬ, ∀ i j : Fin m, i < j → i ∉ s → j ∈ s → insert i (s.erase j) ∈ ℬ) := by
  classical
  let w := harperPotential 𝒜
  have hw : harperPotential 𝒜 = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing 𝒜 with
  | ind w ih =>
    by_cases hdown : ∀ i : Fin m, 𝓓 i 𝒜 = 𝒜
    · by_cases hshift : ∀ i j : Fin m, i < j → 𝓒 {i} {j} 𝒜 = 𝒜
      · refine ⟨𝒜, rfl, le_rfl, fun s hs i ↦ ?_, fun s hs i j hij hi hj ↦ ?_⟩
        · rw [← hdown i]; exact Down.erase_mem_compression hs
        · have hmem : UV.compress {i} {j} s ∈ 𝓒 {i} {j} 𝒜 := UV.compress_mem_compression hs
          rwa [hshift i j hij, uvCompress_singleton_eq, ite_eq_left ⟨hi, hj⟩] at hmem
      · push Not at hshift
        obtain ⟨i, j, hij, hne⟩ := hshift
        obtain ⟨ℬ, hcard, hnbr, hd, hs⟩ :=
          ih _ (hw ▸ harperPotential_uvCompression_lt hij hne) (𝓒 {i} {j} 𝒜) rfl
        exact ⟨ℬ, hcard.trans (card_uvCompression_singleton i j 𝒜),
          hnbr.trans (card_closedHammingNbr_uvCompression_singleton_le i j 𝒜), hd, hs⟩
    · push Not at hdown
      obtain ⟨i, hne⟩ := hdown
      obtain ⟨ℬ, hcard, hnbr, hd, hs⟩ :=
        ih _ (hw ▸ harperPotential_downCompression_lt hne) (𝓓 i 𝒜) rfl
      exact ⟨ℬ, hcard.trans (Down.card_compression i 𝒜),
        hnbr.trans (card_closedHammingNbr_downCompression_le i 𝒜), hd, hs⟩

private lemma card_split_last {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    #ℱ = #(univ.filter fun s : Finset (Fin n) ↦ s.map Fin.castSuccEmb ∈ ℱ) +
      #(univ.filter fun s : Finset (Fin n) ↦ insert (Fin.last n) (s.map Fin.castSuccEmb) ∈ ℱ) := by
  have hpart : #ℱ = #{t ∈ ℱ | Fin.last n ∉ t} + #{t ∈ ℱ | Fin.last n ∈ t} :=
    (card_filter_add_card_filter_not (fun t : Finset (Fin (n + 1)) ↦ Fin.last n ∈ t)).symm.trans
      (add_comm _ _)
  rw [hpart]
  congr 1
  · refine card_nbij' (fun t ↦ univ.filter fun i : Fin n ↦ i.castSucc ∈ t)
      (fun s ↦ s.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_coe, mem_filter] at ht ⊢
      refine ⟨mem_univ _, ?_⟩
      convert ht.1 using 1
      ext x; exact Fin.lastCases (by simp [ht.2]) (fun i ↦ by simp) x
    · intro s hs; rw [mem_coe, mem_filter] at hs ⊢; exact ⟨hs.2, by simp⟩
    · intro t ht; rw [mem_coe, mem_filter] at ht
      ext x; exact Fin.lastCases (by simp [ht.2]) (fun i ↦ by simp) x
    · intro s _; ext i; simp
  · refine card_nbij' (fun t ↦ univ.filter fun i : Fin n ↦ i.castSucc ∈ t)
      (fun s ↦ insert (Fin.last n) (s.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_coe, mem_filter] at ht ⊢
      refine ⟨mem_univ _, ?_⟩
      convert ht.1 using 1
      ext x; exact Fin.lastCases (by simp [ht.2]) (fun i ↦ by simp) x
    · intro s hs; rw [mem_coe, mem_filter] at hs ⊢; exact ⟨hs.2, mem_insert_self _ _⟩
    · intro t ht; rw [mem_coe, mem_filter] at ht
      ext x; exact Fin.lastCases (by simp [ht.2]) (fun i ↦ by simp) x
    · intro s _; ext i; simp

private lemma sum_range_succ_choose_succ (n r : ℕ) :
    ∑ j ∈ range (r + 2), (n + 1).choose j =
      (∑ j ∈ range (r + 1), n.choose j) + ∑ j ∈ range (r + 2), n.choose j := by
  rw [sum_range_succ' _ (r + 1), sum_range_succ' _ (r + 1)]
  simp only [Nat.choose_zero_right, Nat.succ_eq_add_one, Nat.choose_succ_succ, sum_add_distrib]
  omega

/-- **Harper's Hamming-Ball Vertex Isoperimetric Theorem**: if a family `𝒜` of subsets of `Fin m`
has cardinality at least $\sum_{j = 0}^q \binom{m}{j}$, then its closed Hamming neighborhood
`closedHammingNbr 𝒜` has cardinality at least $\sum_{j = 0}^{q + 1} \binom{m}{j}$. -/
theorem sum_choose_succ_le_card_closedHammingNbr {m q : ℕ} (𝒜 : Finset (Finset (Fin m)))
    (h𝒜 : ∑ j ∈ range (q + 1), m.choose j ≤ #𝒜) :
    ∑ j ∈ range (q + 2), m.choose j ≤ #(closedHammingNbr 𝒜) := by
  induction m generalizing q with
  | zero =>
    have h1 : 1 ≤ #𝒜 := by
      have h0 : 0 ∈ range (q + 1) := mem_range.mpr (Nat.succ_pos q)
      have hle := single_le_sum (f := fun j ↦ (0 : ℕ).choose j) (fun _ _ ↦ Nat.zero_le _) h0
      simp only [Nat.choose_zero_right] at hle
      exact hle.trans h𝒜
    have hsum : ∑ j ∈ range (q + 2), (0 : ℕ).choose j = 1 := by rw [sum_range_succ']; simp
    rw [hsum]
    exact h1.trans (card_le_card (subset_closedHammingNbr 𝒜))
  | succ n ih =>
    obtain ⟨ℬ, hℬcard, hℬnbr, hdown, hshift⟩ := exists_compressed_closedHammingNbr_le 𝒜
    refine le_trans ?_ hℬnbr
    rw [← hℬcard] at h𝒜
    let ℬ₀ : Finset (Finset (Fin n)) := univ.filter fun s ↦ s.map Fin.castSuccEmb ∈ ℬ
    let ℬ₁ : Finset (Finset (Fin n)) :=
      univ.filter fun s ↦ insert (Fin.last n) (s.map Fin.castSuccEmb) ∈ ℬ
    have hsplitℬ : #ℬ = #ℬ₀ + #ℬ₁ := card_split_last ℬ
    have hsub₁₀ : closedHammingNbr ℬ₁ ⊆ ℬ₀ := by
      intro t ht
      obtain ⟨s, hs, hst⟩ := mem_closedHammingNbr_iff.mp ht
      rw [mem_filter] at hs ⊢
      refine ⟨mem_univ _, ?_⟩
      have hS : insert (Fin.last n) (s.map Fin.castSuccEmb) ∈ ℬ := hs.2
      have hs_erase : (insert (Fin.last n) (s.map Fin.castSuccEmb)).erase (Fin.last n) =
          s.map Fin.castSuccEmb := erase_insert (by simp)
      rcases Nat.eq_zero_or_pos #(s ∆ t) with h0 | hpos
      · rw [card_eq_zero, symmDiff_eq_empty_iff] at h0
        subst h0; simpa [hs_erase] using hdown _ hS (Fin.last n)
      · obtain ⟨i, hi⟩ := card_eq_one.mp (by omega : #(s ∆ t) = 1)
        have ht_eq : t = s ∆ {i} := by rw [← hi, symmDiff_symmDiff_cancel_left]
        by_cases his : i ∈ s
        · rw [symmDiff_singleton_eq_erase his] at ht_eq
          subst ht_eq
          have hmem₀ : s.map Fin.castSuccEmb ∈ ℬ := by
            simpa [hs_erase] using hdown _ hS (Fin.last n)
          have herase_map : (s.erase i).map Fin.castSuccEmb =
              (s.map Fin.castSuccEmb).erase i.castSucc := by
            ext x; simp only [mem_map, mem_erase, Fin.castSuccEmb_apply]
            exact ⟨fun ⟨j, ⟨hji, hjs⟩, hjx⟩ ↦ ⟨hjx ▸ Fin.castSucc_inj.not.mpr hji, j, hjs, hjx⟩,
              fun ⟨hxi, j, hjs, hjx⟩ ↦ ⟨j, ⟨fun hji ↦ hxi (hjx ▸ congrArg _ hji), hjs⟩, hjx⟩⟩
          rw [herase_map]; exact hdown _ hmem₀ i.castSucc
        · rw [symmDiff_singleton_eq_insert his] at ht_eq
          subst ht_eq
          have hi_not : i.castSucc ∉ insert (Fin.last n) (s.map Fin.castSuccEmb) := by simp [his]
          have hshifted := hshift _ hS i.castSucc (Fin.last n) (Fin.castSucc_lt_last i) hi_not
            (mem_insert_self _ _)
          rw [hs_erase] at hshifted
          rwa [show (insert i s).map Fin.castSuccEmb =
            insert i.castSucc (s.map Fin.castSuccEmb) by simp]
    have hnbr_lb : #(closedHammingNbr ℬ₀) + #ℬ₀ ≤ #(closedHammingNbr ℬ) := by
      rw [card_split_last (closedHammingNbr ℬ)]
      refine Nat.add_le_add (card_le_card fun t ht ↦ ?_) (card_le_card fun t ht ↦ ?_)
      · obtain ⟨s, hs, hst⟩ := mem_closedHammingNbr_iff.mp ht
        rw [mem_filter] at hs ⊢
        refine ⟨mem_univ _, mem_closedHammingNbr_iff.mpr ⟨s.map Fin.castSuccEmb, hs.2, ?_⟩⟩
        have hmap : s.map Fin.castSuccEmb ∆ t.map Fin.castSuccEmb =
            (s ∆ t).map Fin.castSuccEmb := by
          ext x; simp only [mem_symmDiff, mem_map, Fin.castSuccEmb_apply]
          exact Fin.lastCases (by simp) (fun i ↦ by simp) x
        rwa [hmap, card_map]
      · rw [mem_filter] at ht ⊢
        refine ⟨mem_univ _, mem_closedHammingNbr_iff.mpr ⟨t.map Fin.castSuccEmb, ht.2, ?_⟩⟩
        have hnot : Fin.last n ∉ t.map Fin.castSuccEmb := by simp
        rw [← symmDiff_singleton_eq_insert hnot, symmDiff_symmDiff_cancel_left, card_singleton]
    rcases q with _ | q'
    · have hℬ₀_pos : ∑ j ∈ range 1, n.choose j ≤ #ℬ₀ := by
        simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_zero_right] at h𝒜 ⊢
        by_contra h0
        have hℬ₀_card : #ℬ₀ = 0 := by omega
        have hℬ₀_eq : ℬ₀ = ∅ := card_eq_zero.mp hℬ₀_card
        have hℬ₁_eq : ℬ₁ = ∅ := subset_empty.mp ((subset_closedHammingNbr ℬ₁).trans
          (hsub₁₀.trans (hℬ₀_eq ▸ Subset.rfl)))
        have hℬ₁_card : #ℬ₁ = 0 := card_eq_zero.mpr hℬ₁_eq
        rw [hℬ₀_card, hℬ₁_card] at hsplitℬ
        omega
      have hih₀ := ih ℬ₀ hℬ₀_pos
      rw [sum_range_succ_choose_succ n 0]
      exact (Nat.add_le_add hℬ₀_pos hih₀).trans ((Nat.add_comm _ _).trans_le hnbr_lb)
    · rw [sum_range_succ_choose_succ n q', hsplitℬ] at h𝒜
      have hℬ₀_ge : ∑ j ∈ range (q' + 2), n.choose j ≤ #ℬ₀ := by
        by_cases h₁ : ∑ j ∈ range (q' + 1), n.choose j ≤ #ℬ₁
        · exact (ih ℬ₁ h₁).trans (card_le_card hsub₁₀)
        · omega
      have hih₀ := ih ℬ₀ hℬ₀_ge
      rw [sum_range_succ_choose_succ n (q' + 1)]
      exact (Nat.add_le_add hℬ₀_ge hih₀).trans ((Nat.add_comm _ _).trans_le hnbr_lb)

/-- Iterated $k$-step Harper vertex-isoperimetric theorem: if
$\sum_{j = 0}^q \binom{m}{j} \le |\mathcal{A}|$, then
$\sum_{j = 0}^{q + k} \binom{m}{j} \le |\Gamma_+^k(\mathcal{A})|$. -/
theorem sum_choose_add_le_card_iterate_closedHammingNbr {m q k : ℕ}
    (𝒜 : Finset (Finset (Fin m))) (h𝒜 : ∑ j ∈ range (q + 1), m.choose j ≤ #𝒜) :
    ∑ j ∈ range (q + k + 1), m.choose j ≤ #((closedHammingNbr)^[k] 𝒜) := by
  induction k with
  | zero => simpa using h𝒜
  | succ k ih =>
    rw [Function.iterate_succ_apply', show q + (k + 1) + 1 = (q + k) + 2 by omega]
    exact sum_choose_succ_le_card_closedHammingNbr _ ih

end HarperIsoperimetry

end Finset

namespace ZMod

/-- Harper's sumset inequality on `Fin m → ZMod 2`: if $\sum_{j = 0}^q \binom{m}{j} \le |A|$,
then $\sum_{j = 0}^{q + k} \binom{m}{j} \le |A + B(0, k)|$. -/
theorem sum_choose_add_le_card_add_hammingBall {m q k : ℕ} (A : Finset (Fin m → ZMod 2))
    (hA : ∑ j ∈ Finset.range (q + 1), m.choose j ≤ #A) :
    ∑ j ∈ Finset.range (q + k + 1), m.choose j ≤ #(A + hammingBall m k) := by
  rw [card_add_hammingBall_eq_card_iterate_closedHammingNbr]
  refine Finset.sum_choose_add_le_card_iterate_closedHammingNbr _ ?_
  rwa [Finset.card_map]

/-- One-step specialization of `ZMod.sum_choose_add_le_card_add_hammingBall` at radius `1`. -/
theorem sum_choose_succ_le_card_add_hammingBall_one {m q : ℕ} (A : Finset (Fin m → ZMod 2))
    (hA : ∑ j ∈ Finset.range (q + 1), m.choose j ≤ #A) :
    ∑ j ∈ Finset.range (q + 2), m.choose j ≤ #(A + hammingBall m 1) :=
  sum_choose_add_le_card_add_hammingBall (k := 1) A hA

end ZMod

/-! ### 3. Binomial Tail Bounds for Hypercube Constructions -/

namespace Nat

section BinomialTails

private lemma sum_choose_le_two_pow_mul_exp_two {m k : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    (hk : (k : ℝ) ≤ (m : ℝ) / 2 - t) :
    (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) ≤
      (2 : ℝ) ^ m * Real.exp (-2 * t ^ 2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hkm : k ≤ m := Nat.cast_le.mp (by linarith : (k : ℝ) ≤ m)
  let u : ℝ := 4 * t / m
  have hu_nonneg : 0 ≤ u := by positivity
  have hsum_exp : (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) * Real.exp (-u * k) ≤
      (Real.exp (-u) + 1) ^ m := by
    rw [Finset.sum_mul]
    calc ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * Real.exp (-u * k)
        ≤ ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * Real.exp (-u) ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : (j : ℝ) ≤ k := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          have hexp : Real.exp (-u * k) ≤ Real.exp (-u) ^ j := by
            rw [← Real.exp_natCast_mul, show (j : ℝ) * -u = -u * j by ring]
            exact Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * Real.exp (-u) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hkm))
            (fun _ _ _ ↦ by positivity)
      _ = (Real.exp (-u) + 1) ^ m := by
          rw [add_pow]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  have hbase : Real.exp (-u) + 1 ≤ 2 * Real.exp (-u / 2 + u ^ 2 / 8) := by
    have hcosh_id : 2 * Real.exp (-u / 2) * Real.cosh (u / 2) = Real.exp (-u) + 1 :=
      calc 2 * Real.exp (-u / 2) * Real.cosh (u / 2)
          = Real.exp (-u / 2) * Real.exp (u / 2) + Real.exp (-u / 2) * Real.exp (-(u / 2)) := by
              rw [Real.cosh_eq]; ring
        _ = Real.exp (-u / 2 + u / 2) + Real.exp (-u / 2 + -(u / 2)) := by
              rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp (-u) + 1 := by
              rw [show -u / 2 + u / 2 = (0 : ℝ) by ring,
                show -u / 2 + -(u / 2) = -u by ring, Real.exp_zero]; ring
    calc Real.exp (-u) + 1
        = 2 * Real.exp (-u / 2) * Real.cosh (u / 2) := hcosh_id.symm
      _ ≤ 2 * Real.exp (-u / 2) * Real.exp ((u / 2) ^ 2 / 2) := by
          gcongr; exact Real.cosh_le_exp_half_sq (u / 2)
      _ = 2 * Real.exp (-u / 2 + u ^ 2 / 8) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpow : (Real.exp (-u) + 1) ^ m ≤ (2 : ℝ) ^ m * Real.exp ((m : ℝ) * (-u / 2 + u ^ 2 / 8)) :=
    (pow_le_pow_left₀ (by positivity) hbase m).trans_eq (by rw [mul_pow, ← Real.exp_natCast_mul])
  calc ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)
      = ((∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) * Real.exp (-u * k)) *
          Real.exp (u * k) := by
            rw [mul_assoc, ← Real.exp_add, show -u * (k : ℝ) + u * k = 0 by ring, Real.exp_zero,
              mul_one]
    _ ≤ (Real.exp (-u) + 1) ^ m * Real.exp (u * k) := by gcongr
    _ ≤ ((2 : ℝ) ^ m * Real.exp ((m : ℝ) * (-u / 2 + u ^ 2 / 8))) * Real.exp (u * k) := by gcongr
    _ = (2 : ℝ) ^ m * Real.exp ((m : ℝ) * (-u / 2 + u ^ 2 / 8) + u * k) := by
          rw [mul_assoc, ← Real.exp_add]
    _ ≤ (2 : ℝ) ^ m * Real.exp (-2 * t ^ 2 / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hexp_le : (m : ℝ) * (-u / 2 + u ^ 2 / 8) + u * k ≤ (m : ℝ) * u ^ 2 / 8 - u * t := by
            nlinarith
          have hexp_eq : (m : ℝ) * u ^ 2 / 8 - u * t = -2 * t ^ 2 / (m : ℝ) := by
            dsimp [u]; field_simp; ring
          linarith

/-- **Binomial Lower-Tail Bound**: for `0 < m`, `0 ≤ t`, and `(k : ℝ) ≤ m / 2 - t`,
$\sum_{j = 0}^k \binom{m}{j} \le 2^m \exp(-t^2 / (2m))$. -/
theorem sum_choose_le_two_pow_mul_exp {m k : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    (hk : (k : ℝ) ≤ (m : ℝ) / 2 - t) :
    (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) ≤
      (2 : ℝ) ^ m * Real.exp (-t ^ 2 / (2 * (m : ℝ))) := by
  refine (sum_choose_le_two_pow_mul_exp_two hm ht hk).trans ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hdiff : 0 ≤ -t ^ 2 / (2 * (m : ℝ)) - (-2 * t ^ 2 / (m : ℝ)) := by
    have heq : -t ^ 2 / (2 * (m : ℝ)) - (-2 * t ^ 2 / (m : ℝ)) = 3 * t ^ 2 / (2 * (m : ℝ)) := by
      field_simp; ring
    rw [heq]; positivity
  linarith

private lemma two_pow_le_two_mul_sum_choose_half (m : ℕ) :
    2 ^ m ≤ 2 * ∑ j ∈ Finset.range (m / 2 + 1), m.choose j := by
  rw [← Nat.sum_range_choose m, ← Finset.sum_range_add_sum_Ico _ (by omega : m / 2 + 1 ≤ m + 1),
    two_mul]
  refine Nat.add_le_add_left ?_ _
  have hinj : Set.InjOn (fun j : ℕ ↦ m - j) ↑(Finset.Ico (m / 2 + 1) (m + 1)) := by
    intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    dsimp at h; omega
  have hsub :
      (Finset.Ico (m / 2 + 1) (m + 1)).image (fun j ↦ m - j) ⊆ Finset.range (m / 2 + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
  calc ∑ j ∈ Finset.Ico (m / 2 + 1) (m + 1), m.choose j
      = ∑ j ∈ Finset.Ico (m / 2 + 1) (m + 1), m.choose (m - j) :=
          Finset.sum_congr rfl fun j hj ↦
            (Nat.choose_symm (by rw [Finset.mem_Ico] at hj; omega)).symm
    _ = ∑ i ∈ (Finset.Ico (m / 2 + 1) (m + 1)).image (fun j ↦ m - j), m.choose i :=
          (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range (m / 2 + 1), m.choose i := Finset.sum_le_sum_of_subset hsub

private lemma two_pow_le_twelve_sqrt_mul_choose_half {m : ℕ} (hm : 16 ≤ m) :
    (2 : ℝ) ^ m ≤ 12 * Real.sqrt m * (m.choose (m / 2) : ℝ) := by
  have hm_pos : 0 < m := by omega
  have hm_real : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hnn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsqrt_ge : 4 ≤ Real.sqrt m := by nlinarith
  have harg_nn : 0 ≤ (m : ℝ) / 2 - Real.sqrt m := by nlinarith
  let a := ⌊(m : ℝ) / 2 - Real.sqrt m⌋₊
  let b := m / 2
  have ha_le : (a : ℝ) ≤ (m : ℝ) / 2 - Real.sqrt m := Nat.floor_le harg_nn
  have ha_gt : (m : ℝ) / 2 - Real.sqrt m - 1 < a := Nat.sub_one_lt_floor _
  have hb_bounds : 2 * b ≤ m ∧ m ≤ 2 * b + 1 := ⟨Nat.mul_div_le m 2, by omega⟩
  have hb_le : (b : ℝ) ≤ (m : ℝ) / 2 := by
    have h : (2 : ℝ) * b ≤ m := by exact_mod_cast hb_bounds.1
    linarith
  have hb_gt : (m : ℝ) / 2 - 1 < b := by
    have h : (m : ℝ) ≤ 2 * b + 1 := by exact_mod_cast hb_bounds.2
    linarith
  have hab : a < b := Nat.cast_lt.mp (by linarith : (a : ℝ) < b)
  have hhalf : (2 : ℝ) ^ m / 2 ≤ ∑ j ∈ Finset.range (b + 1), (m.choose j : ℝ) := by
    have hnat : (2 ^ m : ℝ) ≤ (2 * ∑ j ∈ Finset.range (b + 1), m.choose j : ℕ) := by
      exact_mod_cast two_pow_le_two_mul_sum_choose_half m
    push_cast at hnat; linarith
  have htail : ∑ j ∈ Finset.range (a + 1), (m.choose j : ℝ) ≤ (2 : ℝ) ^ m / 3 := by
    have hch := sum_choose_le_two_pow_mul_exp_two hm_pos hnn ha_le
    have hexp_eq : -2 * (Real.sqrt m) ^ 2 / (m : ℝ) = -2 := by
      rw [hsq]; have : (m : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hexp_eq] at hch
    have hexp2 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      exact ((inv_le_inv₀ (Real.exp_pos 2) (by positivity)).mpr h3).trans_eq (by ring)
    exact (hch.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))).trans_eq (by ring)
  have hmid : (2 : ℝ) ^ m / 6 ≤ ∑ j ∈ Finset.Ico (a + 1) (b + 1), (m.choose j : ℝ) := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ (m.choose j : ℝ))
      (by omega : a + 1 ≤ b + 1)
    linarith
  have hmid_ub : ∑ j ∈ Finset.Ico (a + 1) (b + 1), (m.choose j : ℝ) ≤
      2 * Real.sqrt m * (m.choose b : ℝ) := by
    calc ∑ j ∈ Finset.Ico (a + 1) (b + 1), (m.choose j : ℝ)
        ≤ ∑ _j ∈ Finset.Ico (a + 1) (b + 1), (m.choose b : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by exact_mod_cast Nat.choose_le_middle j m
      _ = ((b - a : ℕ) : ℝ) * (m.choose b : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; congr 2; omega
      _ ≤ 2 * Real.sqrt m * (m.choose b : ℝ) := by
          gcongr; rw [Nat.cast_sub hab.le]; linarith
  linarith

private lemma choose_mono_le_half {m j₁ j₂ : ℕ} (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ m / 2) :
    m.choose j₁ ≤ m.choose j₂ := by
  refine Nat.le_induction (fun _ ↦ le_rfl) (fun r hr ih ↦ ?_) j₂ hj₁₂ hj₂
  intro hr1
  have hr_half : r ≤ m / 2 := Nat.le_trans (Nat.le_succ r) hr1
  have hle : m.choose r * (r + 1) ≤ m.choose (r + 1) * (r + 1) := by
    rw [Nat.choose_succ_right_eq m r]
    exact Nat.mul_le_mul_left _ (by omega : r + 1 ≤ m - r)
  exact (ih hr_half).trans (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos r))

/-- **Binomial Central-Scale Lower-Tail Bound**: for every `θ ≥ 0`, there exist `c > 0` and `M₀ : ℕ`
such that $\sum_{j = 0}^{\lfloor m / 2 - \theta \sqrt{m} \rfloor} \binom{m}{j} \ge c \cdot 2^m$ for
all `m ≥ M₀`. -/
theorem exists_two_pow_mul_le_sum_choose {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ c > (0 : ℝ), ∃ M₀ : ℕ, ∀ m ≥ M₀,
      c * (2 : ℝ) ^ m ≤
        ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ) := by
  refine ⟨Real.exp (-12 * (θ + 2) * (θ + 3)) / 12, by positivity,
    ⌈(4 * (θ + 2)) ^ 2⌉₊ + 16, fun m hm ↦ ?_⟩
  have hm16 : 16 ≤ m := by omega
  have hm16_real : (16 : ℝ) ≤ m := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hsqrt_ge4 : 4 ≤ Real.sqrt m := by nlinarith
  have hB_sq : (4 * (θ + 2)) ^ 2 ≤ (m : ℝ) := by
    have h1 : (⌈(4 * (θ + 2)) ^ 2⌉₊ : ℝ) ≤ m := by
      exact_mod_cast (by omega : ⌈(4 * (θ + 2)) ^ 2⌉₊ ≤ m)
    exact (Nat.le_ceil _).trans h1
  have hB_le : 4 * (θ + 2) * Real.sqrt m ≤ m := by
    have hprod : ((m : ℝ) + 4 * (θ + 2) * Real.sqrt m) *
        ((m : ℝ) - 4 * (θ + 2) * Real.sqrt m) = (m : ℝ) * ((m : ℝ) - (4 * (θ + 2)) ^ 2) :=
      calc ((m : ℝ) + 4 * (θ + 2) * Real.sqrt m) * ((m : ℝ) - 4 * (θ + 2) * Real.sqrt m)
          = (m : ℝ) ^ 2 - (4 * (θ + 2)) ^ 2 * (Real.sqrt m) ^ 2 := by ring
        _ = (m : ℝ) * ((m : ℝ) - (4 * (θ + 2)) ^ 2) := by rw [hsqrt_sq]; ring
    have hsum_pos : 0 < (m : ℝ) + 4 * (θ + 2) * Real.sqrt m := by positivity
    nlinarith
  let k₀ := ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊
  let k₁ := ⌊(m : ℝ) / 2 - (θ + 2) * Real.sqrt m⌋₊
  let b := m / 2
  have hk₁_arg_nn : 0 ≤ (m : ℝ) / 2 - (θ + 2) * Real.sqrt m := by linarith
  have hk₀_arg_nn : 0 ≤ (m : ℝ) / 2 - θ * Real.sqrt m := by nlinarith
  have hk₁_le : (k₁ : ℝ) ≤ (m : ℝ) / 2 - (θ + 2) * Real.sqrt m := Nat.floor_le hk₁_arg_nn
  have hk₁_gt : (m : ℝ) / 2 - (θ + 2) * Real.sqrt m - 1 < k₁ := Nat.sub_one_lt_floor _
  have hk₀_le : (k₀ : ℝ) ≤ (m : ℝ) / 2 - θ * Real.sqrt m := Nat.floor_le hk₀_arg_nn
  have hk₀_gt : (m : ℝ) / 2 - θ * Real.sqrt m - 1 < k₀ := Nat.sub_one_lt_floor _
  have hb_le : (b : ℝ) ≤ (m : ℝ) / 2 := by
    have h : (2 : ℝ) * b ≤ m := by exact_mod_cast Nat.mul_div_le m 2
    linarith
  have hk₁_lt_k₀ : k₁ ≤ k₀ := Nat.cast_le.mp (by nlinarith : (k₁ : ℝ) ≤ k₀)
  have hk₀_le_b : k₀ ≤ b := by
    have h2nat : 2 * k₀ ≤ m := by exact_mod_cast (by nlinarith : (2 * k₀ : ℝ) ≤ m)
    omega
  have hk₁_le_b : k₁ ≤ b := hk₁_lt_k₀.trans hk₀_le_b
  let α : ℝ := 12 * (θ + 2) / Real.sqrt m
  have hstep : ∀ d : ℕ, k₁ + d ≤ b →
      (m.choose (k₁ + d) : ℝ) ≤ (m.choose k₁ : ℝ) * Real.exp ((d : ℝ) * α) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      set r := k₁ + d
      have hr_lt_m : r ≤ m := by omega
      have hrat_eq : (m.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
          (m.choose r : ℝ) * ((m : ℝ) - r) := by
        have hcast : ((m.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((m.choose r * (m - r) : ℕ) : ℝ) :=
          congrArg Nat.cast (Nat.choose_succ_right_eq m r)
        simpa [Nat.cast_sub hr_lt_m] using hcast
      have hr_ge : (k₁ : ℝ) ≤ r := by exact_mod_cast Nat.le_add_right k₁ d
      have hr1_gt : (m : ℝ) / 4 < (r : ℝ) + 1 := by linarith
      have hr1_pos : 0 < (r : ℝ) + 1 := by linarith
      have hnum_le : (m : ℝ) - 2 * r - 1 ≤ 3 * (θ + 2) * Real.sqrt m := by nlinarith
      have hdiv_le : ((m : ℝ) - r) / ((r : ℝ) + 1) ≤ Real.exp α := by
        have hdecomp : ((m : ℝ) - r) / ((r : ℝ) + 1) =
            1 + ((m : ℝ) - 2 * r - 1) / ((r : ℝ) + 1) := by field_simp; ring
        have hfrac : ((m : ℝ) - 2 * r - 1) / ((r : ℝ) + 1) ≤ α :=
          calc ((m : ℝ) - 2 * r - 1) / ((r : ℝ) + 1)
              ≤ (3 * (θ + 2) * Real.sqrt m) / ((r : ℝ) + 1) := by gcongr
            _ ≤ (3 * (θ + 2) * Real.sqrt m) / ((m : ℝ) / 4) := by gcongr
            _ = α := by
                dsimp [α]
                rw [div_eq_div_iff (by positivity) hsqrt_pos.ne']
                nlinarith [hsqrt_sq]
        rw [hdecomp]
        exact (add_le_add_right hfrac 1).trans ((add_comm _ _).trans_le (Real.add_one_le_exp α))
      have hchoose_step : (m.choose (r + 1) : ℝ) ≤ (m.choose r : ℝ) * Real.exp α := by
        rw [show (m.choose (r + 1) : ℝ) = (m.choose r : ℝ) * (((m : ℝ) - r) / ((r : ℝ) + 1)) by
          rw [← mul_div_assoc, ← hrat_eq, mul_div_cancel_right₀ _ hr1_pos.ne']]
        gcongr
      calc (m.choose (k₁ + (d + 1)) : ℝ)
          ≤ (m.choose r : ℝ) * Real.exp α := hchoose_step
        _ ≤ ((m.choose k₁ : ℝ) * Real.exp ((d : ℝ) * α)) * Real.exp α := by
              gcongr; exact ih (by omega)
        _ = (m.choose k₁ : ℝ) * Real.exp (((d + 1 : ℕ) : ℝ) * α) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hb_le_k₁ : (m.choose b : ℝ) ≤
      (m.choose k₁ : ℝ) * Real.exp (12 * (θ + 2) * (θ + 3)) := by
    have hd := hstep (b - k₁) (by omega)
    rw [Nat.add_sub_of_le hk₁_le_b] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
    have hdiff_le : ((b - k₁ : ℕ) : ℝ) ≤ (θ + 3) * Real.sqrt m := by
      rw [Nat.cast_sub hk₁_le_b]; nlinarith
    calc ((b - k₁ : ℕ) : ℝ) * α
        ≤ ((θ + 3) * Real.sqrt m) * α :=
          mul_le_mul_of_nonneg_right hdiff_le (by positivity : 0 ≤ α)
      _ = 12 * (θ + 2) * (θ + 3) := by dsimp [α]; field_simp
  have hk₁_lb : Real.exp (-12 * (θ + 2) * (θ + 3)) * (m.choose b : ℝ) ≤ (m.choose k₁ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hb_le_k₁
      (Real.exp_pos (-12 * (θ + 2) * (θ + 3))).le
    rwa [mul_left_comm, ← Real.exp_add,
      show -12 * (θ + 2) * (θ + 3) + 12 * (θ + 2) * (θ + 3) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
  have hcard_Icc : Real.sqrt m ≤ ((#(Finset.Icc k₁ k₀) : ℕ) : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega : k₁ ≤ k₀ + 1)]; push_cast; linarith
  have hIcc_sub : Finset.Icc k₁ k₀ ⊆ Finset.range (k₀ + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
  calc (Real.exp (-12 * (θ + 2) * (θ + 3)) / 12) * (2 : ℝ) ^ m
      ≤ (Real.exp (-12 * (θ + 2) * (θ + 3)) / 12) * (12 * Real.sqrt m * (m.choose b : ℝ)) := by
          gcongr; exact two_pow_le_twelve_sqrt_mul_choose_half hm16
    _ = Real.sqrt m * (Real.exp (-12 * (θ + 2) * (θ + 3)) * (m.choose b : ℝ)) := by ring
    _ ≤ ((#(Finset.Icc k₁ k₀) : ℕ) : ℝ) * (m.choose k₁ : ℝ) := by gcongr
    _ = ∑ _j ∈ Finset.Icc k₁ k₀, (m.choose k₁ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Icc k₁ k₀, (m.choose j : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            exact_mod_cast choose_mono_le_half hj.1 (hj.2.trans hk₀_le_b)
    _ ≤ ∑ j ∈ Finset.range (k₀ + 1), (m.choose j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun _ _ _ ↦ Nat.cast_nonneg _)

end BinomialTails

end Nat

/-! ### 4. Sharpness Witnesses -/

namespace ZMod

/-- Sumset of two closed Hamming balls in `Fin m → ZMod 2` is the closed Hamming ball of the sum
of radii, witnessing equality in `ZMod.sum_choose_add_le_card_add_hammingBall`. -/
@[simp]
theorem hammingBall_add_hammingBall (m q k : ℕ) :
    hammingBall m q + hammingBall m k = hammingBall m (q + k) := by
  ext z
  simp only [Finset.mem_add, mem_hammingBall_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact (hammingWeight_add_le x y).trans (Nat.add_le_add hx hy)
  · set S := supportEquivFinset m z
    have hcardS : #S ≤ q + k := by simpa [S] using hz
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ :=
      Finset.exists_subset_card_eq (min_le_left #S q : min #S q ≤ #S)
    let S₂ := S \ S₁
    refine ⟨(supportEquivFinset m).symm S₁, ?_, (supportEquivFinset m).symm S₂, ?_, ?_⟩
    · rw [← card_supportEquivFinset, Equiv.apply_symm_apply, hS₁_card]
      exact min_le_right #S q
    · rw [← card_supportEquivFinset, Equiv.apply_symm_apply, Finset.card_sdiff_of_subset hS₁_sub,
        hS₁_card]
      omega
    · apply (supportEquivFinset m).injective
      rw [supportEquivFinset_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      ext i
      change i ∈ S₁ ∆ S₂ ↔ i ∈ S
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff, S₂]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ hS₁_sub h1.1) fun h2 ↦ h2.1.1,
        fun hiS ↦ by by_cases hi1 : i ∈ S₁ <;> simp [hiS, hi1]⟩

end ZMod

namespace Finset

section Sharpness

/-- **Hamming-Ball Attainment Witness**: the family of subsets of `Fin m` of size at most `q` has
cardinality $\sum_{j = 0}^q \binom{m}{j}$ and `k`-step closed Hamming neighborhood of exact
cardinality $\sum_{j = 0}^{q + k} \binom{m}{j}$. -/
theorem card_iterate_closedHammingNbr_filter_card_le (m q k : ℕ) :
    #(univ.filter fun s : Finset (Fin m) ↦ #s ≤ q) = ∑ j ∈ range (q + 1), m.choose j ∧
      #((closedHammingNbr)^[k] (univ.filter fun s : Finset (Fin m) ↦ #s ≤ q)) =
        ∑ j ∈ range (q + k + 1), m.choose j := by
  rw [← ZMod.map_supportEquivFinset_hammingBall, card_map,
    ← ZMod.card_add_hammingBall_eq_card_iterate_closedHammingNbr,
    ZMod.hammingBall_add_hammingBall, ZMod.card_hammingBall, ZMod.card_hammingBall]
  exact ⟨rfl, rfl⟩

/-- One-step Hamming-ball equality attainment in
`Finset.sum_choose_succ_le_card_closedHammingNbr`. -/
theorem card_closedHammingNbr_filter_card_le (m q : ℕ) :
    #(closedHammingNbr (univ.filter fun s : Finset (Fin m) ↦ #s ≤ q)) =
      ∑ j ∈ range (q + 2), m.choose j :=
  (card_iterate_closedHammingNbr_filter_card_le m q 1).2

/-- **Punctured Hamming-Ball Sharpness Witness**: for every `1 ≤ q` with `q < m`, removing the
`q + 1` subsets of size `q` inside a fixed `(q + 1)`-subset of `Fin m` produces a nonempty family
`𝒜` of cardinality $(\sum_{j = 0}^q \binom{m}{j}) - (q + 1)$ whose closed Hamming neighborhood has
exact cardinality $(\sum_{j = 0}^{q + 1} \binom{m}{j}) - 1$. -/
theorem exists_card_closedHammingNbr_eq_sum_choose_sub_one {m q : ℕ} (hq1 : 1 ≤ q) (hqm : q < m) :
    ∃ 𝒜 : Finset (Finset (Fin m)),
      #𝒜 + (q + 1) = ∑ j ∈ range (q + 1), m.choose j ∧
      #(closedHammingNbr 𝒜) + 1 = ∑ j ∈ range (q + 2), m.choose j := by
  obtain ⟨T, -, hTcard⟩ := exists_subset_card_eq
    (by simp [Fintype.card_fin]; omega : q + 1 ≤ #(univ : Finset (Fin m)))
  let Bq : Finset (Finset (Fin m)) := univ.filter fun s ↦ #s ≤ q
  let Bq1 : Finset (Finset (Fin m)) := univ.filter fun t ↦ #t ≤ q + 1
  let 𝒜 : Finset (Finset (Fin m)) := Bq \ powersetCard q T
  have hsub : powersetCard q T ⊆ Bq := fun s hs ↦
    mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hs).2.le⟩
  have hcard_pow : #(powersetCard q T) = q + 1 := by
    rw [card_powersetCard, hTcard, Nat.choose_succ_self_right]
  have hcardBq : #Bq = ∑ j ∈ range (q + 1), m.choose j :=
    (card_iterate_closedHammingNbr_filter_card_le m q 0).1
  have hcardBq1 : #Bq1 = ∑ j ∈ range (q + 2), m.choose j :=
    (card_iterate_closedHammingNbr_filter_card_le m (q + 1) 0).1
  have hcard𝒜 : #𝒜 + (q + 1) = ∑ j ∈ range (q + 1), m.choose j := by
    rw [← hcardBq, ← hcard_pow]; exact card_sdiff_add_card_eq_card hsub
  have hnbr_eq : closedHammingNbr 𝒜 = Bq1.erase T := by
    ext t
    rw [mem_closedHammingNbr_iff, mem_erase]
    refine ⟨fun ⟨s, hs, hst⟩ ↦ ?_, fun ⟨ht_ne, ht_mem⟩ ↦ ?_⟩
    · obtain ⟨hsBq, hs_not⟩ := mem_sdiff.mp hs
      have hs_le : #s ≤ q := (mem_filter.mp hsBq).2
      have hsub_t : t ⊆ s ∪ s ∆ t := fun x hxt ↦ by
        by_cases hxs : x ∈ s
        · exact mem_union_left _ hxs
        · exact mem_union_right _ (mem_symmDiff.mpr (Or.inr ⟨hxt, hxs⟩))
      have ht_le : #t ≤ q + 1 := ((card_le_card hsub_t).trans (card_union_le _ _)).trans (by omega)
      refine ⟨?_, mem_filter.mpr ⟨mem_univ _, ht_le⟩⟩
      rintro rfl
      apply hs_not
      rw [mem_powersetCard]
      have hs_sub_T : s ⊆ t := by
        intro x hxs; by_contra hxt
        have hx_diff : x ∈ s ∆ t := mem_symmDiff.mpr (Or.inl ⟨hxs, hxt⟩)
        have hdiff_eq : s ∆ t = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx_diff, fun y hy ↦ by
          obtain ⟨z, hz⟩ := card_eq_one.mp (le_antisymm hst (card_pos.mpr ⟨x, hx_diff⟩))
          rw [hz] at hx_diff hy
          exact (mem_singleton.mp hy).trans (mem_singleton.mp hx_diff).symm⟩
        have ht_sub_s : t ⊆ s := fun y hyt ↦ by
          by_contra hys
          have hy_diff : y ∈ s ∆ t := mem_symmDiff.mpr (Or.inr ⟨hyt, hys⟩)
          rw [hdiff_eq, mem_singleton] at hy_diff
          exact hxt (hy_diff ▸ hyt)
        have := card_le_card ht_sub_s; omega
      have hle := (card_le_card hsub_t).trans (card_union_le _ _)
      exact ⟨hs_sub_T, by omega⟩
    · have ht_le : #t ≤ q + 1 := (mem_filter.mp ht_mem).2
      rcases Nat.lt_or_eq_of_le ht_le with ht_lt | ht_eq
      · by_cases ht_pow : t ∈ powersetCard q T
        · have ht_card : #t = q := (mem_powersetCard.mp ht_pow).2
          obtain ⟨x, hxt⟩ := card_pos.mp (by omega : 0 < #t)
          refine ⟨t.erase x, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [card_erase_of_mem hxt]; omega
          · rw [mem_powersetCard, card_erase_of_mem hxt]; intro h; omega
          · rw [← symmDiff_singleton_eq_erase hxt, symmDiff_singleton_cancel, card_singleton]
        · exact ⟨t, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ ht_lt⟩, ht_pow⟩,
            by simp⟩
      · have hnot_sub : ¬ t ⊆ T := fun hsub_t ↦ ht_ne (eq_of_subset_of_card_le hsub_t (by omega))
        obtain ⟨x, hxt, hxT⟩ := not_subset.mp hnot_sub
        by_cases hsub_er : t.erase x ⊆ T
        · have hcard_er : #(t.erase x) = q := by rw [card_erase_of_mem hxt]; omega
          obtain ⟨y, hye⟩ := card_pos.mp (by omega : 0 < #(t.erase x))
          have hyt : y ∈ t := mem_of_mem_erase hye
          have hyx : y ≠ x := ne_of_mem_erase hye
          refine ⟨t.erase y, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [card_erase_of_mem hyt]; omega
          · rw [mem_powersetCard]
            rintro ⟨hsub_y, -⟩
            exact hxT (hsub_y (mem_erase.mpr ⟨hyx.symm, hxt⟩))
          · rw [← symmDiff_singleton_eq_erase hyt, symmDiff_singleton_cancel, card_singleton]
        · refine ⟨t.erase x, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [card_erase_of_mem hxt]; omega
          · rw [mem_powersetCard]; exact fun ⟨h, _⟩ ↦ hsub_er h
          · rw [← symmDiff_singleton_eq_erase hxt, symmDiff_singleton_cancel, card_singleton]
  have hT_mem : T ∈ Bq1 := mem_filter.mpr ⟨mem_univ _, hTcard.le⟩
  refine ⟨𝒜, hcard𝒜, ?_⟩
  rw [hnbr_eq, card_erase_add_one hT_mem, hcardBq1]

/-- **`- 1` Counterexample to Weakening Harper's Threshold**: replacing the hypothesis
$\sum_{j = 0}^q \binom{m}{j} \le |\mathcal{A}|$ by
$(\sum_{j = 0}^q \binom{m}{j}) - 1 \le |\mathcal{A}|$ fails to imply
$\sum_{j = 0}^{q + 1} \binom{m}{j} \le |\Gamma_+(\mathcal{A})|$. -/
theorem not_forall_sum_choose_sub_one_imp_le_card_closedHammingNbr :
    ¬ ∀ (m q : ℕ) (𝒜 : Finset (Finset (Fin m))),
      (∑ j ∈ range (q + 1), m.choose j) - 1 ≤ #𝒜 →
        ∑ j ∈ range (q + 2), m.choose j ≤ #(closedHammingNbr 𝒜) := by
  intro H
  have h := H 2 0 ∅ (by simp)
  simp [Finset.sum_range_succ] at h

end Sharpness

end Finset
