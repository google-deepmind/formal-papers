module

public import PaperLib.Analysis.FiniteFieldRestriction.Bilinear

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Three-Dimensional Dyadic Decomposition, Master Bound, and Vinh Slice Estimate

Three-dimensional dyadic horizontal-slice and common-regularity decomposition for finite subsets
$G \subseteq F^2 \times F$, the five-term general-field master bound for
$\|\widehat{g}\|_{L^2(P_3, d\sigma)}$, and the unconditional Vinh slice-rectangle estimate
yielding $|F|^{3/16} |G|^{5/8}$ in the regime $|G| \le |F|^{5/2}$ over any finite field of odd
characteristic in which $-1$ is not a square.

## Main declarations

* `FiniteFieldRestriction.nonemptySlices`,
  `FiniteFieldRestriction.HasComparableSliceSizes`,
  `FiniteFieldRestriction.HasCommonRegularity`: predicates capturing uniform dyadic horizontal
  slice cardinalities and common regularity (either all slices $c$-irregular or all slices
  $(k, c)$-regular at a common scale $k > 0$) for subsets $G \subseteq (Fin 2 \to F) \times F$.
* `FiniteFieldRestriction.exists_dyadic_regular_irregular_decomposition`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_of_dyadic_pieces`,
  `FiniteFieldRestriction.nat_log_two_sq_add_two_cube_le_rpow`: partition of any three-dimensional
  support $G$ into at most $(\log_2(|F|^2) + 2)^3$ pairwise disjoint nonempty pieces with comparable
  slice sizes and common $4$-regularity, the resulting triangle-inequality reduction, and
  absorption of the polylogarithmic piece count into $|F|^\varepsilon$.
* `FiniteFieldRestriction.masterBoundRHS`,
  `FiniteFieldRestriction.bilinearConfigBound_le_of_commonRegularity`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_masterBound`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_masterBound_general`: the five-term
  general-field master bound both for a single dyadically reduced piece (without logarithmic loss)
  and for arbitrary supports $G$.
* `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_vinh_slice_bound`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_vinh_rpow_five_eighths`: unconditional
  Vinh slice-rectangle restriction inequality giving $O(|F|^{3/16} |G|^{5/8})$ for all
  $|G| \le |F|^{5/2}$ without dyadic decomposition.
* `FiniteFieldRestriction.witness_zmod3_slice_predicates`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_zmod3_vinh`: nontrivial witnesses over
  $\mathbb{F}_3$ certifying non-vacuity and positivity/negativity of the slice predicates.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open Finset FiniteFieldIncidence

namespace FiniteFieldRestriction

/-! ### 1. Nonempty Horizontal Slices, Comparable Slice Sizes, and Common Regularity -/

section SlicePredicates

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The finite set of heights `z ∈ F` at which the planar horizontal slice support `G_z` of `G`
is nonempty. -/
def nonemptySlices (G : Finset ((Fin 2 → F) × F)) : Finset F :=
  Finset.univ.filter fun z ↦ (planarSliceSupport G z).Nonempty

theorem nonemptySlices_def (G : Finset ((Fin 2 → F) × F)) :
    nonemptySlices G = Finset.univ.filter fun z ↦ (planarSliceSupport G z).Nonempty := rfl

@[simp, grind =]
theorem mem_nonemptySlices_iff {G : Finset ((Fin 2 → F) × F)} {z : F} :
    z ∈ nonemptySlices G ↔ (planarSliceSupport G z).Nonempty := by
  simp [nonemptySlices_def]

@[simp]
theorem nonemptySlices_empty : nonemptySlices (∅ : Finset ((Fin 2 → F) × F)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rcases mem_nonemptySlices_iff.mp hz with ⟨p, hp⟩
  rw [mem_planarSliceSupport_iff] at hp
  exact Finset.notMem_empty _ hp

/-- The number of nonempty horizontal slices of `G` is at most `|F|`. -/
theorem card_nonemptySlices_le (G : Finset ((Fin 2 → F) × F)) :
    (nonemptySlices G).card ≤ Fintype.card F :=
  (Finset.card_le_univ _).trans_eq rfl

/-- `G` is nonempty if and only if it has at least one nonempty horizontal slice. -/
theorem nonemptySlices_nonempty_iff {G : Finset ((Fin 2 → F) × F)} :
    (nonemptySlices G).Nonempty ↔ G.Nonempty := by
  constructor
  · rintro ⟨z, hz⟩
    rcases mem_nonemptySlices_iff.mp hz with ⟨p, hp⟩
    exact ⟨((fin2EquivProd F).symm p, z), mem_planarSliceSupport_iff.mp hp⟩
  · rintro ⟨x, hx⟩
    refine ⟨x.2, mem_nonemptySlices_iff.mpr ⟨fin2EquivProd F x.1, ?_⟩⟩
    rwa [mem_planarSliceSupport_iff, Equiv.symm_apply_apply]

/-- Summing slice cardinalities over the nonempty slices of `G` recovers `|G|`. -/
theorem sum_card_planarSliceSupport_nonemptySlices (G : Finset ((Fin 2 → F) × F)) :
    ∑ z ∈ nonemptySlices G, (planarSliceSupport G z).card = G.card := by
  rw [← sum_card_planarSliceSupport G, nonemptySlices_def]
  exact Finset.sum_filter_of_ne fun z _ hz ↦ Finset.card_ne_zero.mp hz

/-- A three-dimensional support `G ⊆ (Fin 2 → F) × F` has comparable horizontal slice sizes
`(w, m)` if it has exactly `w` nonempty slices and every nonempty slice has cardinality in
`[m, 2 * m]`. -/
def HasComparableSliceSizes (G : Finset ((Fin 2 → F) × F)) (w : ℕ) (m : ℝ) : Prop :=
  (nonemptySlices G).card = w ∧
    ∀ z ∈ nonemptySlices G,
      m ≤ ((planarSliceSupport G z).card : ℝ) ∧
        ((planarSliceSupport G z).card : ℝ) ≤ 2 * m

theorem hasComparableSliceSizes_iff (G : Finset ((Fin 2 → F) × F)) (w : ℕ) (m : ℝ) :
    HasComparableSliceSizes G w m ↔
      (nonemptySlices G).card = w ∧
        ∀ z ∈ nonemptySlices G,
          m ≤ ((planarSliceSupport G z).card : ℝ) ∧
            ((planarSliceSupport G z).card : ℝ) ≤ 2 * m := Iff.rfl

/-- Number of nonempty horizontal slices under `HasComparableSliceSizes`. -/
theorem HasComparableSliceSizes.card_nonemptySlices {G : Finset ((Fin 2 → F) × F)} {w : ℕ}
    {m : ℝ} (h : HasComparableSliceSizes G w m) : (nonemptySlices G).card = w := h.1

/-- Lower bound on the cardinality of a nonempty slice under `HasComparableSliceSizes`. -/
theorem HasComparableSliceSizes.le_card_slice {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m : ℝ}
    (h : HasComparableSliceSizes G w m) {z : F} (hz : z ∈ nonemptySlices G) :
    m ≤ ((planarSliceSupport G z).card : ℝ) := (h.2 z hz).1

/-- Upper bound on the cardinality of any horizontal slice under `HasComparableSliceSizes`. -/
theorem HasComparableSliceSizes.card_slice_le {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m : ℝ}
    (h : HasComparableSliceSizes G w m) (hm : 0 ≤ m) (z : F) :
    ((planarSliceSupport G z).card : ℝ) ≤ 2 * m := by
  by_cases hz : z ∈ nonemptySlices G
  · exact (h.2 z hz).2
  · have hemp : planarSliceSupport G z = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (mem_nonemptySlices_iff.not.mp hz)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Lower cardinality bound `w * m ≤ |G|` for comparable slice sizes. -/
theorem HasComparableSliceSizes.mul_le_card {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m : ℝ}
    (h : HasComparableSliceSizes G w m) : (w : ℝ) * m ≤ (G.card : ℝ) := by
  rw [← sum_card_planarSliceSupport_nonemptySlices G, Nat.cast_sum, ← h.1]
  calc
    ((nonemptySlices G).card : ℝ) * m
      = ∑ _z ∈ nonemptySlices G, m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ nonemptySlices G, ((planarSliceSupport G z).card : ℝ) :=
        Finset.sum_le_sum fun z hz ↦ (h.2 z hz).1

/-- Upper cardinality bound `|G| ≤ 2 * w * m` for comparable slice sizes. -/
theorem HasComparableSliceSizes.card_le_two_mul {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m : ℝ}
    (h : HasComparableSliceSizes G w m) : (G.card : ℝ) ≤ 2 * (w : ℝ) * m := by
  rw [← sum_card_planarSliceSupport_nonemptySlices G, Nat.cast_sum, ← h.1]
  calc
    ∑ z ∈ nonemptySlices G, ((planarSliceSupport G z).card : ℝ)
      ≤ ∑ _z ∈ nonemptySlices G, 2 * m := Finset.sum_le_sum fun z hz ↦ (h.2 z hz).2
    _ = 2 * ((nonemptySlices G).card : ℝ) * m := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The number of nonempty slices satisfies `w ≤ |F|`. -/
theorem HasComparableSliceSizes.le_card_field {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m : ℝ}
    (h : HasComparableSliceSizes G w m) : w ≤ Fintype.card F :=
  h.1 ▸ card_nonemptySlices_le G

/-- When `w > 0`, the average slice size `|G| / w` lies in `[m, 2 * m]`. -/
theorem HasComparableSliceSizes.avg_bounds {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m : ℝ}
    (h : HasComparableSliceSizes G w m) (hw : 0 < w) :
    m ≤ (G.card : ℝ) / (w : ℝ) ∧ (G.card : ℝ) / (w : ℝ) ≤ 2 * m := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  refine ⟨(le_div_iff₀ hw_pos).mpr ?_, (div_le_iff₀ hw_pos).mpr ?_⟩
  · simpa [mul_comm] using h.mul_le_card
  · simpa [mul_assoc, mul_comm, mul_left_comm] using h.card_le_two_mul

/-- When `w > 0` and `0 ≤ m`, every horizontal slice satisfies `|G_z| ≤ 2 * (|G| / w)`. -/
theorem HasComparableSliceSizes.card_slice_le_two_mul_avg {G : Finset ((Fin 2 → F) × F)} {w : ℕ}
    {m : ℝ} (h : HasComparableSliceSizes G w m) (hw : 0 < w) (hm : 0 ≤ m) (z : F) :
    ((planarSliceSupport G z).card : ℝ) ≤ 2 * ((G.card : ℝ) / (w : ℝ)) :=
  (h.card_slice_le hm z).trans (by linarith [(h.avg_bounds hw).1])

end SlicePredicates

section CommonRegularity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A three-dimensional support `G ⊆ (Fin 2 → F) × F` has common `c`-regularity if either every
nonempty planar horizontal slice is `c`-irregular, or there exists a single positive scale `k : ℕ`
such that every nonempty planar horizontal slice is `(k, c)`-regular. -/
def HasCommonRegularity (G : Finset ((Fin 2 → F) × F)) (c : ℝ) : Prop :=
  (∀ z ∈ nonemptySlices G, IsIrregularWithConst (planarSliceSupport G z) c) ∨
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ nonemptySlices G, IsRegularWithConst (planarSliceSupport G z) k c

theorem hasCommonRegularity_iff (G : Finset ((Fin 2 → F) × F)) (c : ℝ) :
    HasCommonRegularity G c ↔
      (∀ z ∈ nonemptySlices G, IsIrregularWithConst (planarSliceSupport G z) c) ∨
        ∃ k : ℕ, 0 < k ∧
          ∀ z ∈ nonemptySlices G, IsRegularWithConst (planarSliceSupport G z) k c := Iff.rfl

/-- Increasing the regularity constant preserves `HasCommonRegularity`. -/
theorem HasCommonRegularity.mono_const {G : Finset ((Fin 2 → F) × F)} {c₁ c₂ : ℝ}
    (h : HasCommonRegularity G c₁) (hc : c₁ ≤ c₂) : HasCommonRegularity G c₂ := by
  rcases h with hirr | ⟨k, hk, hreg⟩
  · exact Or.inl fun z hz ↦ (hirr z hz).mono_const hc
  · exact Or.inr ⟨k, hk, fun z hz ↦ (hreg z hz).mono_const hc⟩

end CommonRegularity

/-! ### 2. Three-Dimensional Dyadic Decomposition and Logarithmic Absorption -/

private lemma planarSliceSupport_filter {F : Type*} [DecidableEq F]
    (G : Finset ((Fin 2 → F) × F)) (H : F → Finset (F × F))
    (hH : ∀ z, H z ⊆ planarSliceSupport G z) (z : F) :
    planarSliceSupport (G.filter fun x ↦ fin2EquivProd F x.1 ∈ H x.2) z = H z := by
  ext p
  simp only [mem_planarSliceSupport_iff, Finset.mem_filter, Equiv.apply_symm_apply,
    and_iff_right_iff_imp]
  exact fun hp ↦ mem_planarSliceSupport_iff.mp (hH z hp)

private lemma nat_log_two_le_sq_card (q : ℕ) : Nat.log 2 q ≤ Nat.log 2 (q ^ 2) :=
  Nat.log_mono_right (by rw [sq]; exact Nat.le_mul_self q)

private lemma card_planar_le_sq {F : Type*} [Fintype F] (A : Finset (F × F)) :
    A.card ≤ Fintype.card F ^ 2 := by
  simpa [sq, Fintype.card_prod] using A.card_le_univ

section DyadicDecomposition

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma pow_nat_log_two_le_real {n : ℕ} (hn : 0 < n) :
    ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)

private lemma le_two_mul_pow_nat_log_two_real (n : ℕ) :
    (n : ℝ) ≤ 2 * ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by
  have hlt : n ≤ 2 * 2 ^ Nat.log 2 n := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ'] at h1
    exact h1.le
  exact_mod_cast hlt

/-- **Three-dimensional dyadic slice-size and common-regularity decomposition**: any support
`G ⊆ (Fin 2 → F) × F` and function `g` supported on `G` with `‖g x‖ ≤ M` decompose into at most
`(Nat.log 2 (|F|^2) + 2)^3` pairwise disjoint nonempty pieces `H ⊆ G`, each having comparable
horizontal slice sizes `(w, m)` (`0 < w`, `1 ≤ m`) and common `4`-regularity, such that `g` is
the pointwise sum of its restrictions `g · 1_H`. -/
theorem exists_dyadic_regular_irregular_decomposition
    (G : Finset ((Fin 2 → F) × F)) {M : ℝ} {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    ∃ pieces : Finset (Finset ((Fin 2 → F) × F)),
      pieces.card ≤ (Nat.log 2 (Fintype.card F ^ 2) + 2) ^ 3 ∧
      (pieces : Set (Finset ((Fin 2 → F) × F))).PairwiseDisjoint id ∧
      pieces.biUnion id = G ∧
      (∀ H ∈ pieces, H ⊆ G ∧ H.Nonempty ∧
        ∃ (w : ℕ) (m : ℝ), 0 < w ∧ 1 ≤ m ∧
          HasComparableSliceSizes H w m ∧ HasCommonRegularity H 4) ∧
      g = ∑ H ∈ pieces, fun x ↦ if x ∈ H then g x else 0 := by
  set L₁ : ℕ := Nat.log 2 (Fintype.card F)
  set L₂ : ℕ := Nat.log 2 (Fintype.card F ^ 2)
  choose A_irr P h_irr hP_disj h_disj_irr h_union hP_card hP_reg using
    fun z : F ↦ exists_regular_irregular_decomposition (planarSliceSupport G z)
  let B_reg : F → ℕ → Finset (F × F) := fun z r ↦
    if hr : r < (P z).card then ((P z).equivFin.symm ⟨r, hr⟩).val else ∅
  have hB_mem : ∀ z r (hr : r < (P z).card), B_reg z r ∈ P z := fun z r hr ↦ by
    simp only [B_reg, hr, ↓reduceDIte]
    exact ((P z).equivFin.symm ⟨r, hr⟩).property
  have hs_ex : ∀ z r, ∃ s : ℕ, (B_reg z r).Nonempty →
      s ≤ L₁ ∧ IsRegularWithConst (B_reg z r) (2 ^ s) 4 := fun z r ↦ by
    by_cases hr : r < (P z).card
    · rcases (hP_reg z _ (hB_mem z r hr)).2 with ⟨s, hs, hreg⟩
      exact ⟨s, fun _ ↦ ⟨hs, hreg⟩⟩
    · refine ⟨0, fun hne ↦ ?_⟩
      simp only [B_reg, hr, ↓reduceDIte] at hne
      exact (Finset.not_nonempty_empty hne).elim
  choose s_fn hs_spec using hs_ex
  let Idx := ℕ ⊕ ((ℕ × ℕ) × ℕ)
  let I_irr : Finset Idx := (Finset.range (L₂ + 1)).image Sum.inl
  let I_reg : Finset Idx :=
    ((Finset.range (L₂ + 2) ×ˢ Finset.range (L₁ + 1)) ×ˢ Finset.range (L₂ + 1)).image Sum.inr
  let I : Finset Idx := I_irr ∪ I_reg
  let sliceSub : Idx → F → Finset (F × F)
    | Sum.inl j, z =>
        if (A_irr z).Nonempty ∧ Nat.log 2 (A_irr z).card = j then A_irr z else ∅
    | Sum.inr ((r, s), j), z =>
        if (B_reg z r).Nonempty ∧ s_fn z r = s ∧ Nat.log 2 (B_reg z r).card = j then
          B_reg z r
        else ∅
  have hsub : ∀ idx z, sliceSub idx z ⊆ planarSliceSupport G z := by
    intro idx z
    rcases idx with j | ⟨⟨r, s⟩, j⟩
    · dsimp only [sliceSub]
      split_ifs
      · rw [← h_union z]; exact Finset.subset_union_left
      · exact Finset.empty_subset _
    · dsimp only [sliceSub]
      split_ifs with hcond
      · have hr : r < (P z).card := by
          by_contra hnr
          have hemp : B_reg z r = ∅ := by simp [B_reg, hnr]
          exact Finset.not_nonempty_empty (hemp ▸ hcond.1)
        rw [← h_union z]
        exact (Finset.subset_biUnion_of_mem id (hB_mem z r hr)).trans Finset.subset_union_right
      · exact Finset.empty_subset _
  have hslice_disj : ∀ z (i₁ i₂ : Idx), i₁ ≠ i₂ → Disjoint (sliceSub i₁ z) (sliceSub i₂ z) := by
    intro z i₁ i₂ hne
    rcases i₁ with j₁ | ⟨⟨r₁, s₁⟩, j₁⟩ <;> rcases i₂ with j₂ | ⟨⟨r₂, s₂⟩, j₂⟩
    · dsimp only [sliceSub]
      split_ifs with h1 h2
      · exact (hne (congrArg Sum.inl (h1.2.symm.trans h2.2))).elim
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    · dsimp only [sliceSub]
      split_ifs with h1 h2
      · have hr₂ : r₂ < (P z).card := by
          by_contra hnr
          exact Finset.not_nonempty_empty ((by simp [B_reg, hnr] : B_reg z r₂ = ∅) ▸ h2.1)
        exact h_disj_irr z _ (hB_mem z r₂ hr₂)
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    · dsimp only [sliceSub]
      split_ifs with h1 h2
      · have hr₁ : r₁ < (P z).card := by
          by_contra hnr
          exact Finset.not_nonempty_empty ((by simp [B_reg, hnr] : B_reg z r₁ = ∅) ▸ h1.1)
        exact (h_disj_irr z _ (hB_mem z r₁ hr₁)).symm
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    · dsimp only [sliceSub]
      split_ifs with h1 h2
      · by_cases hr : r₁ = r₂
        · subst hr
          have hs : s₁ = s₂ := h1.2.1.symm.trans h2.2.1
          have hj : j₁ = j₂ := h1.2.2.symm.trans h2.2.2
          subst hs; subst hj; exact (hne rfl).elim
        · have hr₁ : r₁ < (P z).card := by
            by_contra hnr
            exact Finset.not_nonempty_empty ((by simp [B_reg, hnr] : B_reg z r₁ = ∅) ▸ h1.1)
          have hr₂ : r₂ < (P z).card := by
            by_contra hnr
            exact Finset.not_nonempty_empty ((by simp [B_reg, hnr] : B_reg z r₂ = ∅) ▸ h2.1)
          have hBne : B_reg z r₁ ≠ B_reg z r₂ := by
            intro heq
            simp only [B_reg, hr₁, hr₂, ↓reduceDIte] at heq
            have hsub_eq : (P z).equivFin.symm ⟨r₁, hr₁⟩ = (P z).equivFin.symm ⟨r₂, hr₂⟩ :=
              Subtype.ext heq
            exact hr (congrArg Fin.val ((P z).equivFin.symm.injective hsub_eq))
          exact hP_disj z (hB_mem z r₁ hr₁) (hB_mem z r₂ hr₂) hBne
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
  let G_piece : Idx → Finset ((Fin 2 → F) × F) := fun idx ↦
    G.filter fun x ↦ fin2EquivProd F x.1 ∈ sliceSub idx x.2
  have hG_disj : ∀ i₁ i₂ : Idx, i₁ ≠ i₂ → Disjoint (G_piece i₁) (G_piece i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (hslice_disj x.2 i₁ i₂ hne)
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hcov : ∀ x ∈ G, ∃ idx ∈ I, x ∈ G_piece idx := by
    intro x hx
    have hp_mem : fin2EquivProd F x.1 ∈ planarSliceSupport G x.2 := by
      rw [mem_planarSliceSupport_iff, Equiv.symm_apply_apply]; exact hx
    rw [← h_union x.2, Finset.mem_union] at hp_mem
    rcases hp_mem with hp_irr | hp_reg
    · refine ⟨Sum.inl (Nat.log 2 (A_irr x.2).card), Finset.mem_union_left _ ?_, ?_⟩
      · exact Finset.mem_image_of_mem _
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (card_planar_le_sq _))))
      · rw [Finset.mem_filter]
        refine ⟨hx, ?_⟩
        dsimp only [sliceSub]
        have hne : (A_irr x.2).Nonempty := ⟨_, hp_irr⟩
        simp only [hne, and_self, ↓reduceIte]; exact hp_irr
    · rcases Finset.mem_biUnion.mp hp_reg with ⟨B, hB, hpB⟩
      let idx_r := (P x.2).equivFin ⟨B, hB⟩
      have hBeq : B_reg x.2 idx_r.val = B := by
        simp only [B_reg, idx_r.isLt, ↓reduceDIte]
        exact congrArg Subtype.val ((P x.2).equivFin.symm_apply_apply ⟨B, hB⟩)
      have hBne : (B_reg x.2 idx_r.val).Nonempty := hBeq ▸ ⟨_, hpB⟩
      have hs_le : s_fn x.2 idx_r.val ≤ L₁ := (hs_spec x.2 idx_r.val hBne).1
      refine ⟨Sum.inr ((idx_r.val, s_fn x.2 idx_r.val), Nat.log 2 (B_reg x.2 idx_r.val).card),
        Finset.mem_union_right _ ?_, ?_⟩
      · refine Finset.mem_image_of_mem _
          (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
        · exact Finset.mem_range.mpr (idx_r.isLt.trans_le (hP_card x.2))
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le)
        · dsimp only
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.log_mono_right (card_planar_le_sq (B_reg x.2 idx_r.val))))
      · rw [Finset.mem_filter]
        refine ⟨hx, ?_⟩
        dsimp only [sliceSub]
        simp only [hBne, and_self, ↓reduceIte]
        rw [hBeq]
        exact hpB
  let pieces : Finset (Finset ((Fin 2 → F) × F)) := (I.image G_piece).filter Finset.Nonempty
  have hpieces_pw : (pieces : Set (Finset ((Fin 2 → F) × F))).PairwiseDisjoint id := by
    intro H₁ hH₁ H₂ hH₂ hne
    simp only [pieces, Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hH₁ hH₂
    rcases hH₁.1 with ⟨i₁, _, rfl⟩; rcases hH₂.1 with ⟨i₂, _, rfl⟩
    exact hG_disj i₁ i₂ fun heq ↦ hne (congrArg G_piece heq)
  have hpieces_union : pieces.biUnion id = G := by
    ext x
    simp only [pieces, Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨H, ⟨⟨idx, _, rfl⟩, _⟩, hxH⟩
      exact (Finset.mem_filter.mp hxH).1
    · intro hx
      rcases hcov x hx with ⟨idx, hidx, hxG⟩
      exact ⟨G_piece idx, ⟨⟨idx, hidx, rfl⟩, ⟨x, hxG⟩⟩, hxG⟩
  refine ⟨pieces, ?_, hpieces_pw, hpieces_union, ?_, ?_⟩
  · have hI_card : I.card ≤ (L₂ + 2) ^ 3 := by
      have hL12 : L₁ ≤ L₂ := nat_log_two_le_sq_card (Fintype.card F)
      have h1 : I_irr.card ≤ L₂ + 1 :=
        Finset.card_image_le.trans_eq (Finset.card_range _)
      have h2 : I_reg.card ≤ (L₂ + 2) * (L₁ + 1) * (L₂ + 1) := by
        refine Finset.card_image_le.trans_eq ?_
        simp only [Finset.card_product, Finset.card_range]
      have hstep : I.card ≤ (L₂ + 1) + (L₂ + 2) * (L₁ + 1) * (L₂ + 1) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
      have hmul : (L₂ + 2) * (L₁ + 1) * (L₂ + 1) ≤ (L₂ + 2) * (L₂ + 1) * (L₂ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hL12 1))
      nlinarith
    exact ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans hI_card
  · intro H hH
    simp only [pieces, Finset.mem_filter, Finset.mem_image] at hH
    rcases hH with ⟨⟨idx, _, rfl⟩, hne⟩
    refine ⟨Finset.filter_subset _ _, hne, ?_⟩
    have hw_pos : 0 < (nonemptySlices (G_piece idx)).card :=
      Finset.card_pos.mpr (nonemptySlices_nonempty_iff.mpr hne)
    rcases idx with j | ⟨⟨r, s⟩, j⟩
    · refine ⟨(nonemptySlices (G_piece (Sum.inl j))).card, ((2 ^ j : ℕ) : ℝ), hw_pos,
        by exact_mod_cast Nat.one_le_two_pow, ⟨rfl, fun z hz ↦ ?_⟩, Or.inl fun z hz ↦ ?_⟩
      · have hslice := planarSliceSupport_filter G (sliceSub (Sum.inl j)) (hsub (Sum.inl j)) z
        rw [mem_nonemptySlices_iff, hslice] at hz
        rw [hslice]
        dsimp only [sliceSub] at hz ⊢
        split_ifs at hz ⊢ with hcond
        · exact ⟨hcond.2 ▸ pow_nat_log_two_le_real (Finset.card_pos.mpr hz),
            hcond.2 ▸ le_two_mul_pow_nat_log_two_real _⟩
        · exact (Finset.not_nonempty_empty hz).elim
      · have hslice := planarSliceSupport_filter G (sliceSub (Sum.inl j)) (hsub (Sum.inl j)) z
        rw [mem_nonemptySlices_iff, hslice] at hz
        rw [hslice]
        dsimp only [sliceSub] at hz ⊢
        split_ifs at hz ⊢ with hcond
        · exact (h_irr z).mono_const (by norm_num)
        · exact (Finset.not_nonempty_empty hz).elim
    · refine ⟨(nonemptySlices (G_piece (Sum.inr ((r, s), j)))).card, ((2 ^ j : ℕ) : ℝ), hw_pos,
        by exact_mod_cast Nat.one_le_two_pow, ⟨rfl, fun z hz ↦ ?_⟩,
        Or.inr ⟨2 ^ s, pow_pos zero_lt_two s, fun z hz ↦ ?_⟩⟩
      · have hslice := planarSliceSupport_filter G (sliceSub (Sum.inr ((r, s), j)))
          (hsub (Sum.inr ((r, s), j))) z
        rw [mem_nonemptySlices_iff, hslice] at hz
        rw [hslice]
        dsimp only [sliceSub] at hz ⊢
        split_ifs at hz ⊢ with hcond
        · exact ⟨hcond.2.2 ▸ pow_nat_log_two_le_real (Finset.card_pos.mpr hz),
            hcond.2.2 ▸ le_two_mul_pow_nat_log_two_real _⟩
        · exact (Finset.not_nonempty_empty hz).elim
      · have hslice := planarSliceSupport_filter G (sliceSub (Sum.inr ((r, s), j)))
          (hsub (Sum.inr ((r, s), j))) z
        rw [mem_nonemptySlices_iff, hslice] at hz
        rw [hslice]
        dsimp only [sliceSub] at hz ⊢
        split_ifs at hz ⊢ with hcond
        · exact hcond.2.1 ▸ (hs_spec z r hcond.1).2
        · exact (Finset.not_nonempty_empty hz).elim
  · ext x
    rw [Finset.sum_apply]
    by_cases hxG : x ∈ G
    · rw [← hpieces_union, Finset.mem_biUnion] at hxG
      rcases hxG with ⟨H₀, hH₀, hxH₀⟩
      dsimp only [id_eq] at hxH₀
      rw [Finset.sum_eq_single H₀]
      · simp [hxH₀]
      · intro H hH hne
        have hnot : x ∉ H := fun hxH ↦
          Finset.disjoint_left.mp (hpieces_pw hH₀ hH hne.symm) hxH₀ hxH
        simp [hnot]
      · intro hnot; exact (hnot hH₀).elim
    · have hgx : g x = 0 := by
        have h1 := hg x
        simp only [hxG, ↓reduceIte] at h1
        exact norm_le_zero_iff.mp h1
      rw [hgx]; symm
      refine Finset.sum_eq_zero fun H hH ↦ ?_
      have hnot : x ∉ H := fun hxH ↦
        hxG (hpieces_union ▸ Finset.mem_biUnion.mpr ⟨H, hH, hxH⟩)
      simp [hnot]

/-- Triangle-inequality reduction from an arbitrary support `G` to dyadically reduced pieces
`H ⊆ G` with comparable horizontal slice sizes and common `4`-regularity. -/
theorem paraboloidLpNorm_two_ffFourier_le_of_dyadic_pieces
    (e : AddChar F ℂ) {G : Finset ((Fin 2 → F) × F)} {M : ℝ}
    {g : (Fin 2 → F) × F → ℂ} (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hpiece : ∀ (H : Finset ((Fin 2 → F) × F)) (w : ℕ) (m : ℝ),
      H ⊆ G → H.Nonempty → 0 < w → 1 ≤ m →
      HasComparableSliceSizes H w m → HasCommonRegularity H 4 →
      ∀ h : (Fin 2 → F) × F → ℂ, (∀ x, ‖h x‖ ≤ if x ∈ H then M else 0) →
      paraboloidLpNorm 2 (ffFourier e h) ≤ B) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      ((Nat.log 2 (Fintype.card F ^ 2) + 2 : ℕ) : ℝ) ^ 3 * B := by
  rcases exists_dyadic_regular_irregular_decomposition G hg with
    ⟨pieces, hcard, _, _, hprop, hg_sum⟩
  have hff_sum : ffFourier e g =
      ∑ H ∈ pieces, ffFourier e (fun x ↦ if x ∈ H then g x else 0) := by
    ext ξ; rw [Finset.sum_apply, ← ffFourier_sum, ← hg_sum]
  calc
    paraboloidLpNorm 2 (ffFourier e g)
      ≤ ∑ H ∈ pieces, paraboloidLpNorm 2 (ffFourier e (fun x ↦ if x ∈ H then g x else 0)) := by
        rw [hff_sum]; exact paraboloidLpNorm_two_sum_le pieces _
    _ ≤ ∑ _H ∈ pieces, B := by
        refine Finset.sum_le_sum fun H hH ↦ ?_
        rcases hprop H hH with ⟨hHG, hne, w, m, hw, hm, hcomp, hreg⟩
        refine hpiece H w m hHG hne hw hm hcomp hreg _ fun x ↦ ?_
        by_cases hxH : x ∈ H
        · simpa [hxH, hHG hxH] using hg x
        · simp [hxH]
    _ = (pieces.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.log 2 (Fintype.card F ^ 2) + 2 : ℕ) : ℝ) ^ 3 * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast hcard

end DyadicDecomposition

/-- Logarithmic-to-power absorption bound: for every positive integer `q` and every `ε > 0`,
`(Nat.log 2 (q ^ 2) + 2)^3 ≤ (12 / ε + 2)^3 * q^ε`. -/
theorem nat_log_two_sq_add_two_cube_le_rpow {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ((Nat.log 2 (q ^ 2) + 2 : ℕ) : ℝ) ^ 3 ≤ (12 / ε + 2) ^ 3 * (q : ℝ) ^ ε := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hbase : ((Nat.log 2 (q ^ 2) + 2 : ℕ) : ℝ) ≤ (12 / ε + 2) * (q : ℝ) ^ (ε / 3) := by
    have hpow : 2 ^ Nat.log 2 (q ^ 2) ≤ q ^ 2 := Nat.pow_log_le_self 2 (pow_pos hq 2).ne'
    have hpowR : (2 : ℝ) ^ Nat.log 2 (q ^ 2) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hpow
    have hlogR := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlogR
    push_cast at hlogR
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2⁻¹)
      rw [Real.log_inv] at h
      linarith
    have h_log_bound : (Nat.log 2 (q ^ 2) : ℝ) ≤ 4 * Real.log q := by nlinarith
    have h_u := Real.add_one_le_exp (ε / 3 * Real.log q)
    have hexp3 : Real.exp (ε / 3 * Real.log q) = (q : ℝ) ^ (ε / 3) := by
      rw [Real.rpow_def_of_pos hqR, mul_comm]
    rw [hexp3] at h_u
    have h_log_rpow : 4 * Real.log q ≤ (12 / ε) * (q : ℝ) ^ (ε / 3) := by
      have h := mul_le_mul_of_nonneg_left h_u (by positivity : (0 : ℝ) ≤ 12 / ε)
      have h12 : (12 / ε) * (ε / 3) = 4 := by field_simp; ring
      have h12_nn : 0 ≤ 12 / ε := by positivity
      nlinarith
    have h_rpow_ge1 : 1 ≤ (q : ℝ) ^ (ε / 3) := Real.one_le_rpow hq1 (by positivity)
    push_cast
    linarith
  calc
    ((Nat.log 2 (q ^ 2) + 2 : ℕ) : ℝ) ^ 3
      ≤ ((12 / ε + 2) * (q : ℝ) ^ (ε / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) hbase 3
    _ = (12 / ε + 2) ^ 3 * ((q : ℝ) ^ (ε / 3)) ^ (3 : ℕ) := by ring
    _ = (12 / ε + 2) ^ 3 * (q : ℝ) ^ ε := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ (ε / 3)) 3, ← Real.rpow_mul hqR.le]
        ring_nf

/-! ### 3. Five-Term General-Field Master Bound -/

section MasterBound

/-- The five-term general-field master bound expression
`N^(1/2) + N^(11/16) q^(-1/8) + q^(-3/16) N^(13/16) + N^(17/24) + q^(1/8) N^(5/8)`. -/
noncomputable def masterBoundRHS (q N : ℝ) : ℝ :=
  N ^ (1 / 2 : ℝ) +
    N ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ) +
    q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ) +
    N ^ (17 / 24 : ℝ) +
    q ^ (1 / 8 : ℝ) * N ^ (5 / 8 : ℝ)

theorem masterBoundRHS_def (q N : ℝ) :
    masterBoundRHS q N =
      N ^ (1 / 2 : ℝ) +
        N ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ) +
        q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ) +
        N ^ (17 / 24 : ℝ) +
        q ^ (1 / 8 : ℝ) * N ^ (5 / 8 : ℝ) := rfl

/-- Nonnegativity of `masterBoundRHS q N` when `0 ≤ q` and `0 ≤ N`. -/
theorem masterBoundRHS_nonneg {q N : ℝ} (hq : 0 ≤ q) (hN : 0 ≤ N) :
    0 ≤ masterBoundRHS q N := by
  rw [masterBoundRHS_def]; positivity

/-- Monotonicity of `masterBoundRHS` in the support cardinality `N`. -/
theorem masterBoundRHS_mono_card {q N₁ N₂ : ℝ} (hq : 0 ≤ q) (hN₁ : 0 ≤ N₁) (hle : N₁ ≤ N₂) :
    masterBoundRHS q N₁ ≤ masterBoundRHS q N₂ := by
  rw [masterBoundRHS_def, masterBoundRHS_def]
  have h1 : N₁ ^ (1 / 2 : ℝ) ≤ N₂ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hN₁ hle (by positivity)
  have h2 : N₁ ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ) ≤ N₂ ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hN₁ hle (by positivity)) (by positivity)
  have h3 : q ^ (-3 / 16 : ℝ) * N₁ ^ (13 / 16 : ℝ) ≤ q ^ (-3 / 16 : ℝ) * N₂ ^ (13 / 16 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN₁ hle (by positivity)) (by positivity)
  have h4 : N₁ ^ (17 / 24 : ℝ) ≤ N₂ ^ (17 / 24 : ℝ) := Real.rpow_le_rpow hN₁ hle (by positivity)
  have h5 : q ^ (1 / 8 : ℝ) * N₁ ^ (5 / 8 : ℝ) ≤ q ^ (1 / 8 : ℝ) * N₂ ^ (5 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN₁ hle (by positivity)) (by positivity)
  linarith

private lemma rpow_half_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma rpow_one_fourth_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 4 : ℝ) ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by
  have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
  rw [h14, Real.rpow_mul (add_nonneg ha hb), Real.rpow_mul ha, Real.rpow_mul hb]
  exact (Real.rpow_le_rpow (by positivity) (rpow_half_add_le ha hb) (by positivity)).trans
    (rpow_half_add_le (by positivity) (by positivity))

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma bilinearConfigBound_empty_left (B : Finset (F × F)) :
    bilinearConfigBound ∅ B = 0 :=
  le_antisymm ((bilinearConfigBound_le_trapezoidCount ∅ B).trans (by simp))
    (bilinearConfigBound_nonneg ∅ B)

private lemma bilinearConfigBound_empty_right (A : Finset (F × F)) :
    bilinearConfigBound A ∅ = 0 :=
  le_antisymm ((bilinearConfigBound_le_trapezoidCount A ∅).trans (by simp))
    (bilinearConfigBound_nonneg A ∅)

/-- Linear slice rectangle sum bound: over a finite field where `-1` is not a square,
`∑ z, R(G_z)^(1/2) ≤ 2 |G|^(5/4)`. -/
theorem sum_rectangleCount_planarSliceSupport_rpow_half_le (hns : ¬ IsSquare (-1 : F))
    (G : Finset ((Fin 2 → F) × F)) :
    ∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) ≤
      2 * (G.card : ℝ) ^ (5 / 4 : ℝ) := by
  have hterm : ∀ z : F,
      (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ) ≤
        2 * ((planarSliceSupport G z).card : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) := fun z ↦ by
    have hcs := rectangleCount_le_cs hns (planarSliceSupport G z)
    have hleG : ((planarSliceSupport G z).card : ℝ) ≤ (G.card : ℝ) :=
      Nat.cast_le.mpr (card_planarSliceSupport_le_card G z)
    calc
      (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)
        ≤ (4 * ((planarSliceSupport G z).card : ℝ) ^ (5 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcs (by positivity)
      _ = 2 * ((planarSliceSupport G z).card : ℝ) ^ (5 / 4 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by norm_num, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ = 2 * (((planarSliceSupport G z).card : ℝ) ^ (1 : ℝ) *
            ((planarSliceSupport G z).card : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
      _ ≤ 2 * (((planarSliceSupport G z).card : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hleG (by positivity))
              (Nat.cast_nonneg _)) (by positivity)
      _ = 2 * ((planarSliceSupport G z).card : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) := by ring
  calc
    ∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)
      ≤ ∑ z : F, 2 * ((planarSliceSupport G z).card : ℝ) * (G.card : ℝ) ^ (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun z _ ↦ hterm z
    _ = 2 * (∑ z : F, ((planarSliceSupport G z).card : ℝ)) * (G.card : ℝ) ^ (1 / 4 : ℝ) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 2 * (G.card : ℝ) ^ (5 / 4 : ℝ) := by
        rw [← Nat.cast_sum, sum_card_planarSliceSupport, mul_assoc]
        congr 1
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
          Real.rpow_add' (Nat.cast_nonneg _) (by norm_num), Real.rpow_one]

/-- Pairwise bilinear configuration bound for any two nonempty slices of a three-dimensional support
with comparable slice sizes `(w, m)` and common `c`-regularity (`1 ≤ c`, `-1` not a square):
`B(G_z, G_{z'}) ≤ 80 c^6 (m^(8/3) |F|^(2/3) + m^(7/2))`. -/
theorem bilinearConfigBound_le_of_commonRegularity (hns : ¬ IsSquare (-1 : F))
    {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m c : ℝ} (hm : 0 ≤ m) (hc : 1 ≤ c)
    (hcomp : HasComparableSliceSizes G w m) (hreg : HasCommonRegularity G c)
    {z z' : F} (hz : z ∈ nonemptySlices G) (hz' : z' ∈ nonemptySlices G) :
    bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ≤
      80 * c ^ 6 * (m ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) + m ^ (7 / 2 : ℝ)) := by
  set A := planarSliceSupport G z
  set B := planarSliceSupport G z'
  set M_nat : ℕ := max A.card B.card
  have hM_le : (M_nat : ℝ) ≤ 2 * m := by
    rw [Nat.cast_max]
    exact max_le (hcomp.2 z hz).2 (hcomp.2 z' hz').2
  have h2_83 : (2 : ℝ) ^ (8 / 3 : ℝ) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (8 / 3 : ℝ) ≤ 4)).trans_eq
      (by norm_num)
  have h2_72 : (2 : ℝ) ^ (7 / 2 : ℝ) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (7 / 2 : ℝ) ≤ 4)).trans_eq
      (by norm_num)
  have hM_83 : (M_nat : ℝ) ^ (8 / 3 : ℝ) ≤ 16 * m ^ (8 / 3 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by positivity)).trans <| by
      rw [Real.mul_rpow (by positivity) hm]
      exact mul_le_mul_of_nonneg_right h2_83 (by positivity)
  have hM_72 : (M_nat : ℝ) ^ (7 / 2 : ℝ) ≤ 16 * m ^ (7 / 2 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by positivity)).trans <| by
      rw [Real.mul_rpow (by positivity) hm]
      exact mul_le_mul_of_nonneg_right h2_72 (by positivity)
  rcases hreg with hirr | ⟨k, _, hreg_all⟩
  · have hb := bilinearConfigBound_le_of_irregular (by linarith) (hirr z hz) (hirr z' hz')
      (le_max_left A.card B.card) (le_max_right A.card B.card)
    have hc_le : c ≤ 5 * c ^ 6 := by
      have : c ≤ c ^ 6 := le_self_pow₀ hc (by norm_num)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ c by linarith) 6]
    calc
      bilinearConfigBound A B ≤ c * (M_nat : ℝ) ^ (7 / 2 : ℝ) := hb
      _ ≤ c * (16 * m ^ (7 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hM_72 (by linarith)
      _ ≤ (5 * c ^ 6) * (16 * m ^ (7 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = 80 * c ^ 6 * m ^ (7 / 2 : ℝ) := by ring
      _ ≤ 80 * c ^ 6 *
            (m ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) + m ^ (7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · rcases hreg_all z hz with ⟨L_A, hA⟩
    rcases hreg_all z' hz' with ⟨L_B, hB⟩
    have hb := bilinearConfigBound_le_of_regularOnFrame hns hc hA hB
      (le_max_left A.card B.card) (le_max_right A.card B.card)
    calc
      bilinearConfigBound A B
        ≤ 5 * c ^ 6 *
            ((M_nat : ℝ) ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) +
              (M_nat : ℝ) ^ (7 / 2 : ℝ)) := hb
      _ ≤ 5 * c ^ 6 *
            ((16 * m ^ (8 / 3 : ℝ)) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) +
              16 * m ^ (7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hM_83 (by positivity)) hM_72) (by positivity)
      _ = 80 * c ^ 6 *
            (m ^ (8 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (2 / 3 : ℝ) + m ^ (7 / 2 : ℝ)) := by ring

private lemma offDiag_bilinearConfigBound_rpow_half_sum_le
    (hns : ¬ IsSquare (-1 : F)) {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m c : ℝ}
    (hm : 0 ≤ m) (hc : 1 ≤ c)
    (hcomp : HasComparableSliceSizes G w m) (hreg : HasCommonRegularity G c) :
    (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) *
      (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
        bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ)) ≤
      (80 * c ^ 6) ^ (1 / 2 : ℝ) *
        ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (G.card : ℝ) ^ (4 / 3 : ℝ) +
          (Fintype.card F : ℝ) ^ (-1 / 4 : ℝ) * (G.card : ℝ) ^ (7 / 4 : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hw_le_q : (w : ℝ) ≤ q := Nat.cast_le.mpr hcomp.le_card_field
  have hwm_le : (w : ℝ) * m ≤ cG := hcomp.mul_le_card
  set Bval : ℝ := (80 * c ^ 6) ^ (1 / 2 : ℝ) * (m ^ (4 / 3 : ℝ) * q ^ (1 / 3 : ℝ) + m ^ (7 / 4 : ℝ))
  have hBval_nn : 0 ≤ Bval := by positivity
  have hpair_le : ∀ z z' : F,
      bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ) ≤
        if z ∈ nonemptySlices G ∧ z' ∈ nonemptySlices G then Bval else 0 := fun z z' ↦ by
    split_ifs with hzz'
    · have hb := bilinearConfigBound_le_of_commonRegularity hns hm hc hcomp hreg hzz'.1 hzz'.2
      calc
        bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ)
          ≤ (80 * c ^ 6 * (m ^ (8 / 3 : ℝ) * q ^ (2 / 3 : ℝ) + m ^ (7 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (bilinearConfigBound_nonneg _ _) hb (by positivity)
        _ = (80 * c ^ 6) ^ (1 / 2 : ℝ) *
              (m ^ (8 / 3 : ℝ) * q ^ (2 / 3 : ℝ) + m ^ (7 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (80 * c ^ 6) ^ (1 / 2 : ℝ) *
              ((m ^ (8 / 3 : ℝ) * q ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) +
                (m ^ (7 / 2 : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_half_add_le (by positivity) (by positivity))
              (by positivity)
        _ = Bval := by
            dsimp only [Bval]
            congr 1
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm,
              ← Real.rpow_mul hq.le, ← Real.rpow_mul hm]
            norm_num
    · rw [not_and_or] at hzz'
      rcases hzz' with hz | hz'
      · have hemp : planarSliceSupport G z = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (mem_nonemptySlices_iff.not.mp hz)
        rw [hemp, bilinearConfigBound_empty_left, Real.zero_rpow (by norm_num)]
      · have hemp : planarSliceSupport G z' = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (mem_nonemptySlices_iff.not.mp hz')
        rw [hemp, bilinearConfigBound_empty_right, Real.zero_rpow (by norm_num)]
  have hsum_w2 :
      ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
          bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ) ≤
        (w : ℝ) ^ 2 * Bval := by
    calc
      ∑ z : F, ∑ z' ∈ Finset.univ.erase z,
          bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ)
        ≤ ∑ z : F, ∑ z' : F,
            if z ∈ nonemptySlices G ∧ z' ∈ nonemptySlices G then Bval else 0 := by
          refine Finset.sum_le_sum fun z _ ↦ (Finset.sum_le_sum fun z' _ ↦ hpair_le z z').trans ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> positivity
      _ = ∑ z : F, if z ∈ nonemptySlices G then (w : ℝ) * Bval else 0 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : z ∈ nonemptySlices G
          · simp only [hz, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, hcomp.1]
          · simp only [hz, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = (w : ℝ) ^ 2 * Bval := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcomp.1]
          ring
  have hterm1 :
      q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ 2 * (m ^ (4 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) ≤
        q ^ (1 / 2 : ℝ) * cG ^ (4 / 3 : ℝ) := by
    have hw2 : (w : ℝ) ^ 2 * m ^ (4 / 3 : ℝ) =
        (w : ℝ) ^ (2 / 3 : ℝ) * ((w : ℝ) * m) ^ (4 / 3 : ℝ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg w) hm, ← mul_assoc,
        ← Real.rpow_add' (Nat.cast_nonneg w) (by norm_num),
        show (2 / 3 : ℝ) + 4 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ 2 * (m ^ (4 / 3 : ℝ) * q ^ (1 / 3 : ℝ)))
        = q ^ (-1 / 2 : ℝ) * q ^ (1 / 3 : ℝ) * ((w : ℝ) ^ 2 * m ^ (4 / 3 : ℝ)) := by ring
      _ = q ^ (-1 / 6 : ℝ) * ((w : ℝ) ^ (2 / 3 : ℝ) * ((w : ℝ) * m) ^ (4 / 3 : ℝ)) := by
          rw [← Real.rpow_add hq, show (-1 / 2 : ℝ) + 1 / 3 = -1 / 6 by norm_num, hw2]
      _ ≤ q ^ (-1 / 6 : ℝ) * (q ^ (2 / 3 : ℝ) * cG ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg w) hw_le_q (by positivity))
              (Real.rpow_le_rpow (by positivity) hwm_le (by positivity)) (by positivity)
              (by positivity)) (by positivity)
      _ = q ^ (1 / 2 : ℝ) * cG ^ (4 / 3 : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hq]; norm_num
  have hterm2 :
      q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ 2 * m ^ (7 / 4 : ℝ)) ≤
        q ^ (-1 / 4 : ℝ) * cG ^ (7 / 4 : ℝ) := by
    have hw2 : (w : ℝ) ^ 2 * m ^ (7 / 4 : ℝ) =
        (w : ℝ) ^ (1 / 4 : ℝ) * ((w : ℝ) * m) ^ (7 / 4 : ℝ) := by
      rw [Real.mul_rpow (Nat.cast_nonneg w) hm, ← mul_assoc,
        ← Real.rpow_add' (Nat.cast_nonneg w) (by norm_num),
        show (1 / 4 : ℝ) + 7 / 4 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ 2 * m ^ (7 / 4 : ℝ))
        = q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ (1 / 4 : ℝ) * ((w : ℝ) * m) ^ (7 / 4 : ℝ)) := by rw [hw2]
      _ ≤ q ^ (-1 / 2 : ℝ) * (q ^ (1 / 4 : ℝ) * cG ^ (7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg w) hw_le_q (by positivity))
              (Real.rpow_le_rpow (by positivity) hwm_le (by positivity)) (by positivity)
              (by positivity)) (by positivity)
      _ = q ^ (-1 / 4 : ℝ) * cG ^ (7 / 4 : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hq]; norm_num
  calc
    q ^ (-1 / 2 : ℝ) *
        (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
          bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ))
      ≤ q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ 2 * Bval) :=
        mul_le_mul_of_nonneg_left hsum_w2 (by positivity)
    _ = (80 * c ^ 6) ^ (1 / 2 : ℝ) *
          (q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ 2 * (m ^ (4 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) +
            q ^ (-1 / 2 : ℝ) * ((w : ℝ) ^ 2 * m ^ (7 / 4 : ℝ))) := by
        dsimp only [Bval]; ring
    _ ≤ (80 * c ^ 6) ^ (1 / 2 : ℝ) *
          (q ^ (1 / 2 : ℝ) * cG ^ (4 / 3 : ℝ) + q ^ (-1 / 4 : ℝ) * cG ^ (7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)

/-- **Five-term general-field master bound** for a single dyadically reduced support `G` with
comparable slice sizes `(w, m)` and common `c`-regularity (`1 ≤ c`, `-1` not a square):
`‖ĝ‖_{L^2(P_3, dσ)} ≤ 2 c M · masterBoundRHS(|F|, |G|)`. -/
theorem paraboloidLpNorm_two_ffFourier_le_masterBound
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m c M : ℝ}
    (hm : 0 ≤ m) (hc : 1 ≤ c) (hM : 0 ≤ M)
    (hcomp : HasComparableSliceSizes G w m) (hreg : HasCommonRegularity G c)
    {g : (Fin 2 → F) × F → ℂ} (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      2 * c * M * masterBoundRHS (Fintype.card F) G.card := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hcG : 0 ≤ cG := Nat.cast_nonneg _
  have hred := paraboloidLpNorm_two_ffFourier_le_reduced_bilinear hF he hM hg
  have hdiag := sum_rectangleCount_planarSliceSupport_rpow_half_le hns G
  have hoff_sum := offDiag_bilinearConfigBound_rpow_half_sum_le hns hm hc hcomp hreg
  have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) (by norm_num : (2 : ℝ) ≤ 2 ^ (4 : ℕ))
      (by positivity)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have h80_18 : (80 * c ^ 6) ^ (1 / 8 : ℝ) ≤ 2 * c := by
    have hle : 80 * c ^ 6 ≤ (2 * c) ^ (8 : ℕ) := by
      have hc68 : c ^ 6 ≤ c ^ 8 := pow_le_pow_right₀ hc (by norm_num)
      rw [mul_pow]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ c by linarith) 6]
    exact (Real.rpow_le_rpow (by positivity) hle (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have hbracket :
      ((∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)) +
          q ^ (-1 / 2 : ℝ) *
            (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
              bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^
                (1 / 2 : ℝ)) +
          q * cG) ^ (1 / 4 : ℝ) ≤
        2 * cG ^ (5 / 16 : ℝ) +
          2 * c * (q ^ (1 / 8 : ℝ) * cG ^ (1 / 3 : ℝ) + q ^ (-1 / 16 : ℝ) * cG ^ (7 / 16 : ℝ)) +
          q ^ (1 / 4 : ℝ) * cG ^ (1 / 4 : ℝ) := by
    have hr1 : (2 * cG ^ (5 / 4 : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * cG ^ (5 / 16 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hcG,
        show (5 / 4 : ℝ) * (1 / 4) = 5 / 16 by norm_num]
      exact mul_le_mul_of_nonneg_right h2_14 (by positivity)
    have hr2 :
        ((80 * c ^ 6) ^ (1 / 2 : ℝ) *
          (q ^ (1 / 2 : ℝ) * cG ^ (4 / 3 : ℝ) + q ^ (-1 / 4 : ℝ) * cG ^ (7 / 4 : ℝ))) ^
          (1 / 4 : ℝ) ≤
          2 * c * (q ^ (1 / 8 : ℝ) * cG ^ (1 / 3 : ℝ) +
            q ^ (-1 / 16 : ℝ) * cG ^ (7 / 16 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num]
      refine mul_le_mul h80_18 ?_ (by positivity) (by positivity)
      refine (rpow_one_fourth_add_le (by positivity) (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq.le, ← Real.rpow_mul hcG,
        ← Real.rpow_mul hq.le, ← Real.rpow_mul hcG]; norm_num
    have hr3 : (q * cG) ^ (1 / 4 : ℝ) = q ^ (1 / 4 : ℝ) * cG ^ (1 / 4 : ℝ) :=
      Real.mul_rpow hq.le hcG
    have hnn : 0 ≤ (∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 2 : ℝ)) +
        q ^ (-1 / 2 : ℝ) *
          (∑ z : F, ∑ z' ∈ Finset.univ.erase z,
            bilinearConfigBound (planarSliceSupport G z) (planarSliceSupport G z') ^ (1 / 2 : ℝ)) +
        q * cG :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (bilinearConfigBound_nonneg _ _) _))) (by positivity)
    exact (Real.rpow_le_rpow hnn (add_le_add_left (add_le_add hdiag hoff_sum) _)
      (by positivity)).trans ((rpow_one_fourth_add_le (by positivity) (by positivity)).trans
        (add_le_add ((rpow_one_fourth_add_le (by positivity) (by positivity)).trans
          (add_le_add hr1 hr2)) hr3.le))
  have hexp :
      M * cG ^ (3 / 8 : ℝ) * q ^ (-1 / 8 : ℝ) *
        (2 * cG ^ (5 / 16 : ℝ) +
          2 * c * (q ^ (1 / 8 : ℝ) * cG ^ (1 / 3 : ℝ) + q ^ (-1 / 16 : ℝ) * cG ^ (7 / 16 : ℝ)) +
          q ^ (1 / 4 : ℝ) * cG ^ (1 / 4 : ℝ)) =
        2 * M * (cG ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ)) +
          2 * c * M * cG ^ (17 / 24 : ℝ) +
          2 * c * M * (q ^ (-3 / 16 : ℝ) * cG ^ (13 / 16 : ℝ)) +
          M * (q ^ (1 / 8 : ℝ) * cG ^ (5 / 8 : ℝ)) := by
    have ht1 : cG ^ (3 / 8 : ℝ) * cG ^ (5 / 16 : ℝ) = cG ^ (11 / 16 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    have ht2 : cG ^ (3 / 8 : ℝ) * cG ^ (1 / 3 : ℝ) = cG ^ (17 / 24 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    have ht3 : cG ^ (3 / 8 : ℝ) * cG ^ (7 / 16 : ℝ) = cG ^ (13 / 16 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    have ht4 : cG ^ (3 / 8 : ℝ) * cG ^ (1 / 4 : ℝ) = cG ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    have hq1 : q ^ (-1 / 8 : ℝ) * q ^ (1 / 8 : ℝ) = 1 := by
      rw [← Real.rpow_add hq, show (-1 / 8 : ℝ) + 1 / 8 = 0 by norm_num, Real.rpow_zero]
    have hq2 : q ^ (-1 / 8 : ℝ) * q ^ (-1 / 16 : ℝ) = q ^ (-3 / 16 : ℝ) := by
      rw [← Real.rpow_add hq]; norm_num
    have hq3 : q ^ (-1 / 8 : ℝ) * q ^ (1 / 4 : ℝ) = q ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hq]; norm_num
    calc
      M * cG ^ (3 / 8 : ℝ) * q ^ (-1 / 8 : ℝ) *
          (2 * cG ^ (5 / 16 : ℝ) +
            2 * c * (q ^ (1 / 8 : ℝ) * cG ^ (1 / 3 : ℝ) +
              q ^ (-1 / 16 : ℝ) * cG ^ (7 / 16 : ℝ)) +
            q ^ (1 / 4 : ℝ) * cG ^ (1 / 4 : ℝ))
        = 2 * M * ((cG ^ (3 / 8 : ℝ) * cG ^ (5 / 16 : ℝ)) * q ^ (-1 / 8 : ℝ)) +
            2 * c * M * ((q ^ (-1 / 8 : ℝ) * q ^ (1 / 8 : ℝ)) *
              (cG ^ (3 / 8 : ℝ) * cG ^ (1 / 3 : ℝ))) +
            2 * c * M * ((q ^ (-1 / 8 : ℝ) * q ^ (-1 / 16 : ℝ)) *
              (cG ^ (3 / 8 : ℝ) * cG ^ (7 / 16 : ℝ))) +
            M * ((q ^ (-1 / 8 : ℝ) * q ^ (1 / 4 : ℝ)) *
              (cG ^ (3 / 8 : ℝ) * cG ^ (1 / 4 : ℝ))) := by ring
      _ = _ := by rw [ht1, ht2, ht3, ht4, hq1, hq2, hq3]; ring
  have hmul := mul_le_mul_of_nonneg_left hbracket
    (by positivity : 0 ≤ M * cG ^ (3 / 8 : ℝ) * q ^ (-1 / 8 : ℝ))
  rw [hexp] at hmul
  rw [masterBoundRHS_def]
  have hM_le : M ≤ 2 * c * M := by nlinarith
  have h2M_le : 2 * M ≤ 2 * c * M := by nlinarith
  nlinarith [hred.trans (add_le_add_right hmul _),
    show 0 ≤ cG ^ (1 / 2 : ℝ) by positivity,
    show 0 ≤ cG ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ) by positivity,
    show 0 ≤ q ^ (1 / 8 : ℝ) * cG ^ (5 / 8 : ℝ) by positivity]

/-- **General-support five-term master bound**: for any finite field `F` of odd characteristic
where `-1` is not a square and any `g` supported on `G` with `‖g x‖ ≤ M`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ 8 M (Nat.log 2 (|F|^2) + 2)^3 · masterBoundRHS(|F|, |G|)`. -/
theorem paraboloidLpNorm_two_ffFourier_le_masterBound_general
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      8 * M * ((Nat.log 2 (Fintype.card F ^ 2) + 2 : ℕ) : ℝ) ^ 3 *
        masterBoundRHS (Fintype.card F) G.card := by
  have h := paraboloidLpNorm_two_ffFourier_le_of_dyadic_pieces e hg
    (B := 8 * M * masterBoundRHS (Fintype.card F) G.card)
    (mul_nonneg (by positivity) (masterBoundRHS_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    fun H w m hHG _ _ hm hcomp hreg h hh ↦ by
      have hmb := paraboloidLpNorm_two_ffFourier_le_masterBound hF hns he
        (by linarith) (by norm_num) hM hcomp hreg hh
      have hmono := masterBoundRHS_mono_card (q := (Fintype.card F : ℝ)) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hHG))
      exact hmb.trans (by
        rw [show (2 : ℝ) * 4 * M = 8 * M by ring]
        exact mul_le_mul_of_nonneg_left hmono (by positivity))
  exact h.trans_eq (by ring)

end MasterBound

/-! ### 4. Unconditional Vinh Slice-Rectangle Bound and `q^{3/16} |G|^{5/8}` Estimate -/

section VinhSliceBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Unconditional Vinh slice-rectangle bound over any finite field of odd characteristic where
`-1` is not a square: for any `G` and `g` with `‖g x‖ ≤ M · 1_G(x)`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ M |G|^(1/2) + 2 M |F|^(-1/8) |G|^(3/4) + 5 M |F|^(3/16) |G|^(5/8)`. -/
theorem paraboloidLpNorm_two_ffFourier_le_vinh_slice_bound
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        2 * M * ((Fintype.card F : ℝ) ^ (-1 / 8 : ℝ) * (G.card : ℝ) ^ (3 / 4 : ℝ)) +
        5 * M * ((Fintype.card F : ℝ) ^ (3 / 16 : ℝ) * (G.card : ℝ) ^ (5 / 8 : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hcG : 0 ≤ cG := Nat.cast_nonneg _
  have hbase := paraboloidLpNorm_two_ffFourier_le_sum_rectangleCount_rpow_one_fourth hF he hM hg
  have h3_14 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) (by norm_num : (3 : ℝ) ≤ 2 ^ (4 : ℕ))
      (by positivity)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have hslice : ∀ z : F,
      (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ) ≤
        q ^ (-1 / 4 : ℝ) * ((planarSliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ) +
          2 * (q ^ (1 / 8 : ℝ) * ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ)) := fun z ↦ by
    have hv := rectangleCount_le_vinh hns (planarSliceSupport G z)
    set cz : ℝ := ((planarSliceSupport G z).card : ℝ)
    have hcz : 0 ≤ cz := Nat.cast_nonneg _
    calc
      (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)
        ≤ (q⁻¹ * cz ^ 3 + 3 * q ^ (1 / 2 : ℝ) * cz ^ 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hv (by positivity)
      _ ≤ (q⁻¹ * cz ^ 3) ^ (1 / 4 : ℝ) + (3 * q ^ (1 / 2 : ℝ) * cz ^ 2) ^ (1 / 4 : ℝ) :=
          rpow_one_fourth_add_le (by positivity) (by positivity)
      _ = q ^ (-1 / 4 : ℝ) * cz ^ (3 / 4 : ℝ) +
            (3 : ℝ) ^ (1 / 4 : ℝ) * (q ^ (1 / 8 : ℝ) * cz ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_neg_one q, ← Real.rpow_mul hq.le,
            ← Real.rpow_natCast cz 3, ← Real.rpow_mul hcz,
            ← Real.rpow_mul hq.le, ← Real.rpow_natCast cz 2, ← Real.rpow_mul hcz]
          norm_num; ring
      _ ≤ q ^ (-1 / 4 : ℝ) * cz ^ (3 / 4 : ℝ) + 2 * (q ^ (1 / 8 : ℝ) * cz ^ (1 / 2 : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right h3_14 (by positivity))
  have hsum_vinh :
      ∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ) ≤
        cG ^ (3 / 4 : ℝ) + 2 * (q ^ (5 / 8 : ℝ) * cG ^ (1 / 2 : ℝ)) := by
    have h34 := sum_rpow_card_planarSliceSupport_le (r := 3 / 4) (by norm_num) (by norm_num) G
    have h12 := sum_rpow_card_planarSliceSupport_le (r := 1 / 2) (by norm_num) (by norm_num) G
    calc
      ∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)
        ≤ ∑ z : F, (q ^ (-1 / 4 : ℝ) * ((planarSliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ) +
            2 * (q ^ (1 / 8 : ℝ) * ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ))) :=
          Finset.sum_le_sum fun z _ ↦ hslice z
      _ = q ^ (-1 / 4 : ℝ) * (∑ z : F, ((planarSliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ)) +
            2 * (q ^ (1 / 8 : ℝ) *
              (∑ z : F, ((planarSliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ q ^ (-1 / 4 : ℝ) * (q ^ (1 - 3 / 4 : ℝ) * cG ^ (3 / 4 : ℝ)) +
            2 * (q ^ (1 / 8 : ℝ) * (q ^ (1 - 1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left h34 (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (by positivity))
              (by positivity))
      _ = cG ^ (3 / 4 : ℝ) + 2 * (q ^ (5 / 8 : ℝ) * cG ^ (1 / 2 : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_add hq, show (-1 / 4 : ℝ) + (1 - 3 / 4) = 0 by norm_num,
            Real.rpow_zero, one_mul, ← mul_assoc (q ^ (1 / 8 : ℝ)), ← Real.rpow_add hq,
            show (1 / 8 : ℝ) + (1 - 1 / 2) = 5 / 8 by norm_num]
  have h2_12 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow (by positivity) (by norm_num : (2 : ℝ) ≤ 2 ^ (2 : ℕ))
      (by positivity)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have hsqrt :
      (∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) ≤
        cG ^ (3 / 8 : ℝ) + 2 * (q ^ (5 / 16 : ℝ) * cG ^ (1 / 4 : ℝ)) := by
    calc
      (∑ z : F, (rectangleCount (planarSliceSupport G z) : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (cG ^ (3 / 4 : ℝ) + 2 * (q ^ (5 / 8 : ℝ) * cG ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_vinh (by positivity)
      _ ≤ (cG ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) +
            (2 * (q ^ (5 / 8 : ℝ) * cG ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
          rpow_half_add_le (by positivity) (by positivity)
      _ = cG ^ (3 / 8 : ℝ) + (2 : ℝ) ^ (1 / 2 : ℝ) * (q ^ (5 / 16 : ℝ) * cG ^ (1 / 4 : ℝ)) := by
          rw [← Real.rpow_mul hcG, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq.le,
            ← Real.rpow_mul hcG]; norm_num
      _ ≤ cG ^ (3 / 8 : ℝ) + 2 * (q ^ (5 / 16 : ℝ) * cG ^ (1 / 4 : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right h2_12 (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hsqrt
    (by positivity : 0 ≤ 2 * M * cG ^ (3 / 8 : ℝ) * q ^ (-1 / 8 : ℝ))
  have hexp :
      2 * M * cG ^ (3 / 8 : ℝ) * q ^ (-1 / 8 : ℝ) *
        (cG ^ (3 / 8 : ℝ) + 2 * (q ^ (5 / 16 : ℝ) * cG ^ (1 / 4 : ℝ))) =
        2 * M * (q ^ (-1 / 8 : ℝ) * cG ^ (3 / 4 : ℝ)) +
          4 * M * (q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ)) := by
    have hc1 : cG ^ (3 / 8 : ℝ) * cG ^ (3 / 8 : ℝ) = cG ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    have hc2 : cG ^ (3 / 8 : ℝ) * cG ^ (1 / 4 : ℝ) = cG ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_add' hcG (by norm_num)]; norm_num
    have hq2 : q ^ (-1 / 8 : ℝ) * q ^ (5 / 16 : ℝ) = q ^ (3 / 16 : ℝ) := by
      rw [← Real.rpow_add hq]; norm_num
    calc
      2 * M * cG ^ (3 / 8 : ℝ) * q ^ (-1 / 8 : ℝ) *
          (cG ^ (3 / 8 : ℝ) + 2 * (q ^ (5 / 16 : ℝ) * cG ^ (1 / 4 : ℝ)))
        = 2 * M * (q ^ (-1 / 8 : ℝ) * (cG ^ (3 / 8 : ℝ) * cG ^ (3 / 8 : ℝ))) +
            4 * M * ((q ^ (-1 / 8 : ℝ) * q ^ (5 / 16 : ℝ)) *
              (cG ^ (3 / 8 : ℝ) * cG ^ (1 / 4 : ℝ))) := by ring
      _ = _ := by rw [hc1, hc2, hq2]
  rw [hexp] at hmul
  have hq_18 :
      M * q ^ (1 / 8 : ℝ) * cG ^ (5 / 8 : ℝ) ≤ M * (q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num))
        (by positivity)) hM
  linarith

/-- Unconditional `|F|^{3/16} |G|^{5/8}` restriction bound valid for every support `G` with
`|G| ≤ |F|^{5/2}` over any finite field of odd characteristic where `-1` is not a square
(requires no dyadic decomposition). -/
theorem paraboloidLpNorm_two_ffFourier_le_vinh_rpow_five_eighths
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0)
    (hupp : (G.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (5 / 2 : ℝ)) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      8 * M * ((Fintype.card F : ℝ) ^ (3 / 16 : ℝ) * (G.card : ℝ) ^ (5 / 8 : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hcG : 0 ≤ cG := Nat.cast_nonneg _
  have hvinh := paraboloidLpNorm_two_ffFourier_le_vinh_slice_bound hF hns he hM hg
  have ht1 : cG ^ (1 / 2 : ℝ) ≤ q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ) := by
    rcases eq_or_lt_of_le (Nat.zero_le G.card) with hG0 | hG_pos
    · have hcG0 : cG = 0 := by simp [cG, ← hG0]
      rw [hcG0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
    · have hcG1 : 1 ≤ cG := Nat.one_le_cast.mpr hG_pos
      simpa using mul_le_mul (Real.one_le_rpow hq1 (by positivity : (0 : ℝ) ≤ 3 / 16))
        (Real.rpow_le_rpow_of_exponent_le hcG1 (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8))
        (by positivity) (by positivity)
  have ht2 : q ^ (-1 / 8 : ℝ) * cG ^ (3 / 4 : ℝ) ≤ q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ) := by
    have hcG_18 : cG ^ (1 / 8 : ℝ) ≤ q ^ (5 / 16 : ℝ) :=
      (Real.rpow_le_rpow hcG hupp (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hq.le]; norm_num)
    calc
      q ^ (-1 / 8 : ℝ) * cG ^ (3 / 4 : ℝ)
        = q ^ (-1 / 8 : ℝ) * cG ^ (1 / 8 : ℝ) * cG ^ (5 / 8 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add' hcG (by norm_num)]; norm_num
      _ ≤ q ^ (-1 / 8 : ℝ) * q ^ (5 / 16 : ℝ) * cG ^ (5 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcG_18 (by positivity))
            (by positivity)
      _ = q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hq]; norm_num
  nlinarith

end VinhSliceBound

/-! ### 5. Nontrivial Witnesses over `ZMod 3` -/

section Witnesses

/-- Active positive and negative witnesses for `HasComparableSliceSizes` and `HasCommonRegularity`
on nontrivial supports in `(Fin 2 → ZMod 3) × ZMod 3`. -/
theorem witness_zmod3_slice_predicates :
    let G₁ : Finset ((Fin 2 → ZMod 3) × ZMod 3) := {(0, 0)}
    let G₂ : Finset ((Fin 2 → ZMod 3) × ZMod 3) :=
      {(0, 0), (![1, 0], 1), (![0, 1], 1), (![1, 1], 1)}
    HasComparableSliceSizes G₁ 1 1 ∧ ¬ HasComparableSliceSizes G₂ 2 1 ∧
    HasCommonRegularity G₁ 1 ∧ ¬ HasCommonRegularity G₁ 0 := by
  intro G₁ G₂
  have hvec0 : (fin2EquivProd (ZMod 3)).symm (0, 0) = 0 := by ext i; fin_cases i <;> rfl
  have hne1 : nonemptySlices G₁ = {0} := by
    ext z
    simp only [mem_nonemptySlices_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp⟩
      rw [mem_planarSliceSupport_iff] at hp
      exact congrArg Prod.snd (Finset.mem_singleton.mp hp)
    · rintro rfl
      refine ⟨(0, 0), mem_planarSliceSupport_iff.mpr ?_⟩
      rw [hvec0]; exact Finset.mem_singleton_self _
  have hslice1 : planarSliceSupport G₁ 0 = {(0, 0)} := by
    ext p
    simp only [mem_planarSliceSupport_iff, Finset.mem_singleton, G₁, Prod.mk.injEq, and_true]
    exact ⟨fun h ↦ (Equiv.apply_symm_apply (fin2EquivProd (ZMod 3)) p).symm.trans
        ((congrArg (fin2EquivProd (ZMod 3)) h).trans (by rw [← hvec0, Equiv.apply_symm_apply])),
      fun h ↦ by subst h; exact hvec0⟩
  refine ⟨⟨by simp [hne1], fun z hz ↦ ?_⟩, ?_, Or.inl fun z hz ↦ ?_, ?_⟩
  · have hz0 : z = 0 := by simpa [hne1] using hz
    subst hz0; rw [hslice1]; norm_num
  · intro hcomp
    have hmem1 : (1 : ZMod 3) ∈ nonemptySlices G₂ :=
      mem_nonemptySlices_iff.mpr ⟨(1, 0), mem_planarSliceSupport_iff.mpr (by
        have hvec : (fin2EquivProd (ZMod 3)).symm (1, 0) = ![1, 0] := by
          ext i; fin_cases i <;> rfl
        rw [hvec]; simp [G₂])⟩
    have h3 : (3 : ℕ) ≤ (planarSliceSupport G₂ 1).card := by
      have hsub : ({(1, 0), (0, 1), (1, 1)} : Finset (ZMod 3 × ZMod 3)) ⊆
          planarSliceSupport G₂ 1 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> rw [mem_planarSliceSupport_iff]
        · have : (fin2EquivProd (ZMod 3)).symm (1, 0) = ![1, 0] := by ext i; fin_cases i <;> rfl
          rw [this]; simp [G₂]
        · have : (fin2EquivProd (ZMod 3)).symm (0, 1) = ![0, 1] := by ext i; fin_cases i <;> rfl
          rw [this]; simp [G₂]
        · have : (fin2EquivProd (ZMod 3)).symm (1, 1) = ![1, 1] := by ext i; fin_cases i <;> rfl
          rw [this]; simp [G₂]
      calc
        (3 : ℕ) = ({(1, 0), (0, 1), (1, 1)} : Finset (ZMod 3 × ZMod 3)).card := by decide
        _ ≤ (planarSliceSupport G₂ 1).card := Finset.card_le_card hsub
    have hle2 := (hcomp.2 1 hmem1).2
    have h3r : (3 : ℝ) ≤ ((planarSliceSupport G₂ 1).card : ℝ) := by exact_mod_cast h3
    linarith
  · have hz0 : z = 0 := by simpa [hne1] using hz
    subst hz0; rw [hslice1, isIrregularWithConst_iff]
    intro ℓ
    have hle1 : (({((0 : ZMod 3), (0 : ZMod 3))} : Finset _) ∩ lineFinset ℓ).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton _)
    have hle1r : ((({((0 : ZMod 3), (0 : ZMod 3))} : Finset _) ∩ lineFinset ℓ).card : ℝ) ≤ 1 :=
      by exact_mod_cast hle1
    simpa using hle1r
  · rintro (hirr | ⟨k, _, hreg⟩)
    · have h0 := (isIrregularWithConst_iff _ _).mp
        (hirr 0 (hne1 ▸ Finset.mem_singleton_self 0)) (AffineLine.vertical 0)
      rw [hslice1, zero_mul] at h0
      have hpos : 0 < (({((0 : ZMod 3), (0 : ZMod 3))} : Finset _) ∩
          lineFinset (AffineLine.vertical 0)).card :=
        Finset.card_pos.mpr ⟨(0, 0), Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, by simp⟩⟩
      have hposr : (0 : ℝ) < (({((0 : ZMod 3), (0 : ZMod 3))} : Finset _) ∩
          lineFinset (AffineLine.vertical 0)).card := Nat.cast_pos.mpr hpos
      linarith
    · rcases (isRegularWithConst_iff _ _ _).mp
        (hreg 0 (hne1 ▸ Finset.mem_singleton_self 0)) with ⟨L, hL⟩
      rw [isRegularOnFrame_iff] at hL
      rcases hL with ⟨_, _, hL_card, _, _, hcov⟩
      rw [hslice1] at hcov
      rw [zero_mul] at hL_card
      have hL0 : L = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hL_card))
      subst hL0
      simpa using hcov (Finset.mem_singleton_self _)

/-- Active witness instantiating `paraboloidLpNorm_two_ffFourier_le_vinh_rpow_five_eighths` on
a two-point support in `(Fin 2 → ZMod 3) × ZMod 3`. -/
theorem paraboloidLpNorm_two_ffFourier_zmod3_vinh :
    let G : Finset ((Fin 2 → ZMod 3) × ZMod 3) := {(0, 0), (![1, 0], 1)}
    let g : (Fin 2 → ZMod 3) × ZMod 3 → ℂ := fun x ↦ if x ∈ G then 1 else 0
    paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) g) ≤
      8 * ((3 : ℝ) ^ (3 / 16 : ℝ) * (2 : ℝ) ^ (5 / 8 : ℝ)) := by
  intro G g
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hns : ¬ IsSquare (-1 : ZMod 3) := by
    rintro ⟨x, hx⟩
    revert hx; fin_cases x <;> decide
  have hcard : G.card = 2 := by decide
  have hupp : (G.card : ℝ) ≤ (Fintype.card (ZMod 3) : ℝ) ^ (5 / 2 : ℝ) := by
    rw [hcard, ZMod.card]
    calc
      (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (3 : ℝ) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hg : ∀ x, ‖g x‖ ≤ if x ∈ G then (1 : ℝ) else 0 := fun x ↦ by
    dsimp only [g]; split_ifs <;> simp
  have hb := paraboloidLpNorm_two_ffFourier_le_vinh_rpow_five_eighths hchar hns
    (ZMod.isPrimitive_stdAddChar 3) zero_le_one hg hupp
  simpa [hcard, ZMod.card] using hb

end Witnesses

end FiniteFieldRestriction
