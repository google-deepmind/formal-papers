module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Progression-Intersection Averaging Under Gap Conditions

This module develops finite `x`-progression decompositions and progression-intersection bounds
under small-step gap hypotheses, together with a general three-element Cauchy–Davenport averaging
engine used in both `ℤ` and `ZMod p`.

## Main declarations

* `Finset.exists_xProgressionDecomp`: maximal `x`-progression partition of any cycle-free finite
  set `U ⊆ G` into `#((U + {x}) \ U)` disjoint nonempty `x`-progressions.
* `Finset.card_add_xProgression_sdiff_le_two_mul`,
  `Finset.card_add_xProgression_self_sdiff_le`: boundary progression bounds for `A ∪ (A + {b})`
  and `A ∪ (A + {x})`.
* `Finset.card_inter_add_sdiff_le_of_gap`,
  `Finset.card_inter_add_union_translate_le_of_gap`,
  `Finset.card_inter_add_translate_le_of_gap`: progression-intersection upper bounds under an
  `x`-gap condition (Fox–Luo–Pham–Zhou Claims 3.9 and 3.10).
* `Finset.sum_sdiff_union_translate_eq`: double-counting identity for translate increments against
  a fixed target set.
* `Finset.exists_subset_card_le_three_card_add_ge_of_gap`: general three-element Cauchy–Davenport
  averaging engine under an `x`-gap condition and bounded progression density.

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace Finset

section ProgressionDecomp

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma card_union_add_singleton_eq {U : Finset G} {x : G} :
    #(U ∪ (U + {x})) = #U + #((U + {x}) \ U) := by
  have hdisj : Disjoint U ((U + {x}) \ U) := disjoint_sdiff_self_right
  have hunion : U ∪ (U + {x}) = U ∪ ((U + {x}) \ U) := by
    ext y; simp only [mem_union, mem_sdiff]; tauto
  rw [hunion, card_union_of_disjoint hdisj]

omit [DecidableEq G] in
private lemma add_nsmul_injOn_of_no_cycle {U : Finset G} {x : G}
    (hx : ∀ m : ℕ, 0 < m → m ≤ #U → m • x ≠ 0) (u₀ : G) :
    Set.InjOn (fun j : ℕ ↦ u₀ + j • x) {j : ℕ | j ≤ #U} := by
  intro i hi j hj hij
  change u₀ + i • x = u₀ + j • x at hij
  have hsmul : i • x = j • x := add_left_cancel hij
  rcases le_total i j with hij_le | hji_le
  · have hd : j - i ≤ #U := Nat.le_trans (Nat.sub_le j i) hj
    by_contra hne
    have hpos : 0 < j - i := Nat.sub_pos_of_lt (lt_of_le_of_ne hij_le hne)
    have hzero : (j - i) • x = 0 := by
      have hadd : (j - i) • x + i • x = 0 + i • x := by
        rw [← add_nsmul, Nat.sub_add_cancel hij_le, hsmul, zero_add]
      exact add_right_cancel hadd
    exact hx (j - i) hpos hd hzero
  · have hd : i - j ≤ #U := Nat.le_trans (Nat.sub_le i j) hi
    by_contra hne
    have hpos : 0 < i - j := Nat.sub_pos_of_lt (lt_of_le_of_ne hji_le (Ne.symm hne))
    have hzero : (i - j) • x = 0 := by
      have hadd : (i - j) • x + j • x = 0 + j • x := by
        rw [← add_nsmul, Nat.sub_add_cancel hji_le, hsmul, zero_add]
      exact add_right_cancel hadd
    exact hx (i - j) hpos hd hzero

/-- **Maximal `x`-progression decomposition**: if `U : Finset G` and `x : G` satisfy
`∀ m, 0 < m → m ≤ #U → m • x ≠ 0` (which holds whenever `IsAddTorsionFree G` and `x ≠ 0`, or when
`#U < addOrderOf x`), then `U` is partitioned into `m := #((U + {x}) \ U)` pairwise disjoint
nonempty `x`-progressions `{u₀ i + j • x | j < len i}`, with `∑ i, len i = #U`. -/
theorem exists_xProgressionDecomp {U : Finset G} {x : G}
    (hx : ∀ m : ℕ, 0 < m → m ≤ #U → m • x ≠ 0) :
    ∃ (m : ℕ) (u₀ : Fin m → G) (len : Fin m → ℕ),
      m = #((U + {x}) \ U) ∧
      (∀ i, 0 < len i) ∧
      (∑ i, len i) = #U ∧
      (∀ i (j : ℕ), j < len i → u₀ i + j • x ∈ U) ∧
      (∀ u ∈ U, ∃! ij : Σ i : Fin m, Fin (len i), u₀ ij.1 + (ij.2 : ℕ) • x = u) := by
  let S₀ : Finset G := {u ∈ U | u - x ∉ U}
  have hm_eq : #S₀ = #((U + {x}) \ U) := by
    have hS₀ : S₀ = U \ (U + {x}) := by
      ext u
      simp only [S₀, mem_filter, mem_sdiff, mem_add, mem_singleton]
      constructor
      · rintro ⟨hu, hux⟩
        refine ⟨hu, ?_⟩
        rintro ⟨v, hv, z, rfl, hvx⟩
        apply hux
        have hvu : v = u - z := by rw [← hvx]; abel
        rwa [← hvu]
      · rintro ⟨hu, hux⟩
        refine ⟨hu, ?_⟩
        intro hmem
        apply hux
        refine ⟨u - x, hmem, x, rfl, ?_⟩
        abel
    rw [hS₀]
    have hcard₁ := card_sdiff_add_card_inter U (U + {x})
    have hcard₂ := card_sdiff_add_card_inter (U + {x}) U
    rw [inter_comm] at hcard₂
    have hsame : #U = #(U + {x}) := (card_add_singleton U x).symm
    omega
  let e : Fin #S₀ ≃ ↥S₀ := (Finset.equivFin S₀).symm
  let u₀ : Fin #S₀ → G := fun i ↦ (e i : G)
  have hu₀_mem : ∀ i, u₀ i ∈ S₀ := fun i ↦ (e i).property
  have hu₀_inj : Function.Injective u₀ := fun i₁ i₂ h ↦ e.injective (Subtype.ext h)
  have hrun_len : ∀ i : Fin #S₀, ∃ L : ℕ, 0 < L ∧ L ≤ #U ∧
      (∀ j < L, u₀ i + j • x ∈ U) ∧ u₀ i + L • x ∉ U := by
    intro i
    by_contra hnone
    push Not at hnone
    have hstep : ∀ k : ℕ, k ≤ #U → (∀ j < k, u₀ i + j • x ∈ U) ∧ u₀ i + k • x ∈ U := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩
        simpa using (mem_filter.mp (hu₀_mem i)).1
      | succ k ih =>
        have hk' := ih (Nat.le_of_succ_le hk)
        have hprev : ∀ j < k + 1, u₀ i + j • x ∈ U := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hk'.1 j hlt
          · exact hk'.2
        exact ⟨hprev, hnone (k + 1) (Nat.succ_pos k) hk hprev⟩
    let f : Fin (#U + 1) → G := fun j ↦ u₀ i + (j : ℕ) • x
    have hf_mem : ∀ j : Fin (#U + 1), f j ∈ U := fun j ↦ (hstep j (Nat.le_of_lt_succ j.isLt)).2
    have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦ Fin.ext
      (add_nsmul_injOn_of_no_cycle hx (u₀ i) (Nat.le_of_lt_succ j₁.isLt)
        (Nat.le_of_lt_succ j₂.isLt) hj)
    have hcard : #U + 1 ≤ #U := by
      calc #U + 1 = #(Finset.univ : Finset (Fin (#U + 1))) := by simp
        _ = #((Finset.univ : Finset (Fin (#U + 1))).image f) :=
            (card_image_of_injective _ hf_inj).symm
        _ ≤ #U := card_le_card (image_subset_iff.mpr fun j _ ↦ hf_mem j)
    omega
  choose len hlen_pos hlen_le hlen_mem hlen_not using hrun_len
  have hexists_start : ∀ u ∈ U, ∃ t : ℕ, t ≤ #U ∧ u - t • x ∈ S₀ ∧
      ∀ j ≤ t, u - j • x ∈ U := by
    intro u hu
    by_contra hnone
    push Not at hnone
    have hall : ∀ k : ℕ, k ≤ #U → (∀ j ≤ k, u - j • x ∈ U) := by
      intro k hk
      induction k with
      | zero =>
        intro j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        simpa using hu
      | succ k ih =>
        have hk' := ih (Nat.le_of_succ_le hk)
        intro j hj
        rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hk' j (Nat.lt_succ_iff.mp hlt)
        · have hk_not := hnone k (Nat.le_of_succ_le hk)
          by_contra hnot
          have hsub : u - k • x ∈ S₀ := by
            refine mem_filter.mpr ⟨hk' k le_rfl, ?_⟩
            intro hmem
            apply hnot
            convert hmem using 1
            rw [succ_nsmul']
            abel
          rcases hk_not hsub with ⟨j', hj', hnot'⟩
          exact hnot' (hk' j' hj')
    let f : Fin (#U + 1) → G := fun j ↦ u + (j : ℕ) • (-x)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hj
      have hneg : ∀ m : ℕ, 0 < m → m ≤ #U → m • (-x) ≠ 0 := by
        intro m hm1 hm2 h0
        apply hx m hm1 hm2
        have hadd : m • x + m • (-x) = 0 := by rw [← nsmul_add, add_neg_cancel, nsmul_zero]
        rw [h0, add_zero] at hadd
        exact hadd
      exact Fin.ext (add_nsmul_injOn_of_no_cycle hneg u (Nat.le_of_lt_succ j₁.isLt)
        (Nat.le_of_lt_succ j₂.isLt) hj)
    have hf_mem : ∀ j : Fin (#U + 1), f j ∈ U := by
      intro j
      have h := hall (j : ℕ) (Nat.le_of_lt_succ j.isLt) j le_rfl
      have heq : u + (j : ℕ) • (-x) = u - (j : ℕ) • x := by
        have hadd : (j : ℕ) • x + (j : ℕ) • (-x) = 0 := by
          rw [← nsmul_add, add_neg_cancel, nsmul_zero]
        exact eq_sub_iff_add_eq.mpr (by rw [add_assoc, add_comm ((j : ℕ) • (-x)), hadd, add_zero])
      change u + (j : ℕ) • (-x) ∈ U
      rwa [heq]
    have hcard : #U + 1 ≤ #U := by
      calc #U + 1 = #(Finset.univ : Finset (Fin (#U + 1))) := by simp
        _ = #((Finset.univ : Finset (Fin (#U + 1))).image f) :=
            (card_image_of_injective _ hf_inj).symm
        _ ≤ #U := card_le_card (image_subset_iff.mpr fun j _ ↦ hf_mem j)
    omega
  have huniq : ∀ u ∈ U, ∃! ij : Σ i : Fin #S₀, Fin (len i),
      u₀ ij.1 + (ij.2 : ℕ) • x = u := by
    intro u hu
    rcases hexists_start u hu with ⟨t, ht_le, ht_S₀, ht_mem⟩
    let i0 : Fin #S₀ := e.symm ⟨u - t • x, ht_S₀⟩
    have hi0_eq : u₀ i0 = u - t • x := by
      change (e (e.symm ⟨u - t • x, ht_S₀⟩) : G) = _
      simp
    have ht_lt : t < len i0 := by
      by_contra hge
      have hle_t : len i0 ≤ t := Nat.le_of_not_lt hge
      have hnot_u : u₀ i0 + (len i0) • x ∉ U := hlen_not i0
      have heq_sub : u₀ i0 + (len i0) • x = u - (t - len i0) • x := by
        rw [hi0_eq]
        have hsum : (t - len i0) • x + (len i0) • x = t • x := by
          rw [← add_nsmul, Nat.sub_add_cancel hle_t]
        calc (u - t • x) + (len i0) • x
            = u - (t • x - (len i0) • x) := by abel
          _ = u - ((t - len i0) • x) := by congr 1; rw [← hsum]; abel
      rw [heq_sub] at hnot_u
      exact hnot_u (ht_mem (t - len i0) (Nat.sub_le t (len i0)))
    refine ⟨⟨i0, ⟨t, ht_lt⟩⟩, by dsimp; rw [hi0_eq]; abel, ?_⟩
    rintro ⟨i₁, ⟨j₁, hj₁⟩⟩ heq₁
    dsimp at heq₁
    have hij : i₁ = i0 ∧ j₁ = t := by
      rcases le_total j₁ t with hj₁t | htj₁
      · rcases Nat.eq_zero_or_pos (t - j₁) with hz | hpos
        · have hj_eq : j₁ = t := by omega
          subst hj_eq
          have hu_eq : u₀ i₁ = u₀ i0 := add_right_cancel
            (heq₁.trans (by rw [hi0_eq]; abel : u = u₀ i0 + j₁ • x))
          exact ⟨hu₀_inj hu_eq, rfl⟩
        · exfalso
          have hprev_in : u₀ i₁ - x ∈ U := by
            have hmem := ht_mem (j₁ + 1) (by omega)
            have heq_prev : u₀ i₁ - x = u - (j₁ + 1) • x := by
              have hu_eq : u₀ i₁ = u - j₁ • x := by rw [← heq₁]; abel
              rw [hu_eq, add_nsmul, one_nsmul]
              abel
            rwa [heq_prev]
          exact (mem_filter.mp (hu₀_mem i₁)).2 hprev_in
      · rcases Nat.eq_zero_or_pos (j₁ - t) with hz | hpos
        · have hj_eq : j₁ = t := by omega
          subst hj_eq
          have hu_eq : u₀ i₁ = u₀ i0 := add_right_cancel
            (heq₁.trans (by rw [hi0_eq]; abel : u = u₀ i0 + j₁ • x))
          exact ⟨hu₀_inj hu_eq, rfl⟩
        · exfalso
          have hprev_in : u₀ i0 - x ∈ U := by
            have hmem := hlen_mem i₁ (j₁ - t - 1) (by omega)
            have heq_prev : u₀ i0 - x = u₀ i₁ + (j₁ - t - 1) • x := by
              have h1 : (j₁ - t - 1) + (t + 1) = j₁ := by omega
              have hsum : (j₁ - t - 1) • x + t • x + x = j₁ • x := by
                have h2 : ((j₁ - t - 1) + (t + 1)) • x = j₁ • x := by rw [h1]
                rw [add_nsmul, add_nsmul, one_nsmul] at h2
                rw [← h2]; abel
              calc u₀ i0 - x = (u - t • x) - x := by rw [hi0_eq]
                _ = ((u₀ i₁ + j₁ • x) - t • x) - x := by rw [← heq₁]
                _ = u₀ i₁ + (j₁ • x - t • x - x) := by abel
                _ = u₀ i₁ + (j₁ - t - 1) • x := by congr 1; rw [← hsum]; abel
            rwa [heq_prev]
          exact (mem_filter.mp (hu₀_mem i0)).2 hprev_in
    rcases hij with ⟨rfl, rfl⟩
    rfl
  refine ⟨#S₀, u₀, len, hm_eq, hlen_pos, ?_, hlen_mem, huniq⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin #S₀))
      fun i ↦ (Finset.range (len i)).image fun j ↦ u₀ i + j • x := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro y hy₁ hy₂
    rcases mem_image.mp hy₁ with ⟨j₁, hj₁, rfl⟩
    rcases mem_image.mp hy₂ with ⟨j₂, hj₂, heq⟩
    have hj₁_lt : j₁ < len i₁ := mem_range.mp hj₁
    have hj₂_lt : j₂ < len i₂ := mem_range.mp hj₂
    obtain ⟨_, _, hij⟩ := huniq _ (hlen_mem i₁ j₁ hj₁_lt)
    have h1 := hij ⟨i₁, ⟨j₁, hj₁_lt⟩⟩ rfl
    have h2 := hij ⟨i₂, ⟨j₂, hj₂_lt⟩⟩ heq
    exact hne (congrArg Sigma.fst (h1.trans h2.symm))
  have hunion : (Finset.univ : Finset (Fin #S₀)).biUnion
      (fun i ↦ (Finset.range (len i)).image fun j ↦ u₀ i + j • x) = U := by
    ext y
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨i, j, hj, rfl⟩
      exact hlen_mem i j hj
    · intro hy
      obtain ⟨⟨i, ⟨j, hj⟩⟩, rfl, _⟩ := huniq y hy
      exact ⟨i, j, hj, rfl⟩
  rw [← hunion, card_biUnion hdisj]
  refine sum_congr rfl fun i _ ↦ ?_
  have hcard : #((Finset.range (len i)).image fun j ↦ u₀ i + j • x) = #(Finset.range (len i)) := by
    refine card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
    have hj₁_lt : j₁ < len i := mem_range.mp hj₁
    have hj₂_lt : j₂ < len i := mem_range.mp hj₂
    obtain ⟨_, _, hij⟩ := huniq _ (hlen_mem i j₁ hj₁_lt)
    have h1 := hij ⟨i, ⟨j₁, hj₁_lt⟩⟩ rfl
    have h2 := hij ⟨i, ⟨j₂, hj₂_lt⟩⟩ heq.symm
    exact congrArg (fun p : Σ i : Fin #S₀, Fin (len i) ↦ (p.2 : ℕ)) (h1.trans h2.symm)
  rw [hcard, card_range]

private lemma xProgression_add_sdiff_subset_union (A : Finset G) (x b : G) :
    ((A ∪ (A + {b})) + {x}) \ (A ∪ (A + {b})) ⊆
      ((A + {x}) \ A) ∪ (((A + {x}) \ A) + {b}) := by
  intro y hy
  rw [mem_sdiff] at hy
  rcases mem_add.mp hy.1 with ⟨u, hu, z, hz, rfl⟩
  rw [mem_singleton] at hz
  subst hz
  rcases mem_union.mp hu with hu | hu
  · refine mem_union_left _ (mem_sdiff.mpr ⟨add_mem_add hu (mem_singleton_self z), ?_⟩)
    exact fun hmem ↦ hy.2 (mem_union_left _ hmem)
  · rcases mem_add.mp hu with ⟨a, ha, w, hw, rfl⟩
    rw [mem_singleton] at hw
    subst hw
    refine mem_union_right _ ?_
    have heq : (a + w) + z = (a + z) + w := by abel
    rw [heq]
    refine add_mem_add (mem_sdiff.mpr ⟨add_mem_add ha (mem_singleton_self z), ?_⟩)
      (mem_singleton_self w)
    intro hmem
    apply hy.2
    refine mem_union_right _ ?_
    have hmem' : (a + z) + w ∈ A + {w} := add_mem_add hmem (mem_singleton_self w)
    simpa [heq] using hmem'

/-- Boundary-progression bound for `A ∪ (A + {b})`: the number of maximal `x`-progressions in
`A ∪ (A + {b})` is at most `2 * #((A + {x}) \ A)`. -/
theorem card_add_xProgression_sdiff_le_two_mul (A : Finset G) (x b : G) :
    #(((A ∪ (A + {b})) + {x}) \ (A ∪ (A + {b}))) ≤ 2 * #((A + {x}) \ A) := by
  calc #(((A ∪ (A + {b})) + {x}) \ (A ∪ (A + {b})))
      ≤ #(((A + {x}) \ A) ∪ (((A + {x}) \ A) + {b})) :=
        card_le_card (xProgression_add_sdiff_subset_union A x b)
    _ ≤ #((A + {x}) \ A) + #(((A + {x}) \ A) + {b}) := card_union_le _ _
    _ = 2 * #((A + {x}) \ A) := by rw [card_add_singleton, two_mul]

/-- Boundary-progression bound for `A ∪ (A + {x})`: the number of maximal `x`-progressions in
`A ∪ (A + {x})` is at most `#((A + {x}) \ A)`. -/
theorem card_add_xProgression_self_sdiff_le (A : Finset G) (x : G) :
    #(((A ∪ (A + {x})) + {x}) \ (A ∪ (A + {x}))) ≤ #((A + {x}) \ A) := by
  refine card_le_card_of_injOn (fun y ↦ y - x) ?_ ?_
  · intro y hy
    rw [mem_coe, mem_sdiff] at hy ⊢
    rcases mem_add.mp hy.1 with ⟨u, hu, z, hz, rfl⟩
    rw [mem_singleton] at hz
    subst hz
    have hsub : (fun y ↦ y - z) (u + z) = u := add_sub_cancel_right u z
    rw [hsub]
    rcases mem_union.mp hu with hu | hu
    · exact False.elim (hy.2 (mem_union_right _ (add_mem_add hu (mem_singleton_self z))))
    · rcases mem_add.mp hu with ⟨a, ha, w, hw, rfl⟩
      rw [mem_singleton] at hw
      subst hw
      refine ⟨add_mem_add ha (mem_singleton_self w), fun hmem ↦ ?_⟩
      exact hy.2 (mem_union_right _ (add_mem_add hmem (mem_singleton_self w)))
  · intro y₁ _ y₂ _ h
    exact sub_left_inj.mp h

private lemma sep_of_gap {B' : Finset G} {x : G} {s : ℕ}
    (hgap : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    {a u₀ : G} {j₁ j₂ : ℕ} (hlt : j₁ < j₂)
    (hj₁ : u₀ + j₁ • x ∈ ({a} + B')) (hj₂ : u₀ + j₂ • x ∈ ({a} + B')) :
    s < j₂ - j₁ := by
  rcases mem_add.mp hj₁ with ⟨a₁, ha₁, b₁, hb₁, h1⟩
  rcases mem_add.mp hj₂ with ⟨a₂, ha₂, b₂, hb₂, h2⟩
  rw [mem_singleton] at ha₁ ha₂
  have ha_eq : a₁ = a₂ := ha₁.trans ha₂.symm
  subst ha_eq
  by_contra hle
  have hle' : j₂ - j₁ ≤ s := Nat.le_of_not_lt hle
  have hdiff_pos : 1 ≤ ((j₂ - j₁ : ℕ) : ℤ) := by omega
  have hdiff_le : ((j₂ - j₁ : ℕ) : ℤ) ≤ (s : ℤ) := Int.ofNat_le.mpr hle'
  have heq_b : b₂ - b₁ = ((j₂ - j₁ : ℕ) : ℤ) • x := by
    have hb1 : b₁ = u₀ + j₁ • x - a₁ := by rw [← h1]; abel
    have hb2 : b₂ = u₀ + j₂ • x - a₁ := by rw [← h2]; abel
    have hj : j₁ + (j₂ - j₁) = j₂ := Nat.add_sub_cancel' hlt.le
    rw [hb2, hb1]
    calc (u₀ + j₂ • x - a₁) - (u₀ + j₁ • x - a₁)
        = j₂ • x - j₁ • x := by abel
      _ = (j₁ + (j₂ - j₁)) • x - j₁ • x := by rw [hj]
      _ = (j₂ - j₁) • x := by rw [add_nsmul]; abel
      _ = ((j₂ - j₁ : ℕ) : ℤ) • x := by rw [natCast_zsmul]
  have habs_eq : |((j₂ - j₁ : ℕ) : ℤ)| = ((j₂ - j₁ : ℕ) : ℤ) :=
    abs_of_nonneg (Int.natCast_nonneg _)
  exact hgap b₁ hb₁ b₂ hb₂ ((j₂ - j₁ : ℕ) : ℤ)
    (habs_eq.symm ▸ hdiff_pos) (habs_eq.symm ▸ hdiff_le) heq_b

private lemma card_inter_prog_le_of_gap {B' : Finset G} {x : G} {s : ℕ}
    (hs : 1 ≤ s)
    (hgap : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    (a u₀ : G) (L : ℕ) :
    #{j ∈ Finset.range L | u₀ + j • x ∈ ({a} + B')} ≤ (L - 1) / s + 1 := by
  let J : Finset ℕ := {j ∈ Finset.range L | u₀ + j • x ∈ ({a} + B')}
  by_cases hJ : J.Nonempty
  · have himg : J.image (· / s) ⊆ Finset.range ((L - 1) / s + 1) := by
      intro q hq
      rcases mem_image.mp hq with ⟨j, hj, rfl⟩
      have hjL : j < L := mem_range.mp (mem_filter.mp hj).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt hjL)))
    have hinj : Set.InjOn (· / s) (J : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ hq
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hgt_s : s < j₂ - j₁ := sep_of_gap hgap hlt
          (mem_filter.mp hj₁).2 (mem_filter.mp hj₂).2
        have hlt_q : j₁ / s < j₂ / s := by
          have hrem := Nat.div_add_mod j₁ s
          have hmod : j₁ % s < s := Nat.mod_lt j₁ hs
          have h1 : s * (j₁ / s) < j₂ - s := by omega
          have h2 : (j₁ / s + 1) * s ≤ j₂ := by
            calc (j₁ / s + 1) * s = s * (j₁ / s) + s := by ring
              _ ≤ j₂ := by omega
          exact Nat.lt_of_succ_le (Nat.le_div_iff_mul_le hs |>.mpr h2)
        exact absurd hq hlt_q.ne
      · rfl
      · have hgt_s : s < j₁ - j₂ := sep_of_gap hgap hgt
          (mem_filter.mp hj₂).2 (mem_filter.mp hj₁).2
        have hlt_q : j₂ / s < j₁ / s := by
          have hrem := Nat.div_add_mod j₂ s
          have hmod : j₂ % s < s := Nat.mod_lt j₂ hs
          have h1 : s * (j₂ / s) < j₁ - s := by omega
          have h2 : (j₂ / s + 1) * s ≤ j₁ := by
            calc (j₂ / s + 1) * s = s * (j₂ / s) + s := by ring
              _ ≤ j₁ := by omega
          exact Nat.lt_of_succ_le (Nat.le_div_iff_mul_le hs |>.mpr h2)
        exact absurd hq.symm hlt_q.ne
    calc #J = #(J.image (· / s)) := (card_image_of_injOn hinj).symm
      _ ≤ #(Finset.range ((L - 1) / s + 1)) := card_le_card himg
      _ = (L - 1) / s + 1 := card_range _
  · rw [not_nonempty_iff_eq_empty] at hJ
    change #J ≤ _
    rw [hJ, card_empty]
    exact Nat.zero_le _

private lemma card_inter_eq_sum_prog {U : Finset G} {x : G} {m : ℕ} {u₀ : Fin m → G}
    {len : Fin m → ℕ}
    (hmem : ∀ i (j : ℕ), j < len i → u₀ i + j • x ∈ U)
    (huniq : ∀ u ∈ U, ∃! ij : Σ i : Fin m, Fin (len i), u₀ ij.1 + (ij.2 : ℕ) • x = u)
    {E : Finset G} (hE : E ⊆ U) :
    #E = ∑ i : Fin m, #{j ∈ Finset.range (len i) | u₀ i + j • x ∈ E} := by
  let P : Fin m → Finset ℕ := fun i ↦ {j ∈ Finset.range (len i) | u₀ i + j • x ∈ E}
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      fun i ↦ (P i).image fun j ↦ u₀ i + j • x := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro y hy₁ hy₂
    rcases mem_image.mp hy₁ with ⟨j₁, hj₁, rfl⟩
    rcases mem_image.mp hy₂ with ⟨j₂, hj₂, heq⟩
    have hj₁_lt : j₁ < len i₁ := mem_range.mp (mem_filter.mp hj₁).1
    have hj₂_lt : j₂ < len i₂ := mem_range.mp (mem_filter.mp hj₂).1
    have hyU : u₀ i₁ + j₁ • x ∈ U := hmem i₁ j₁ hj₁_lt
    obtain ⟨ij, _, hij⟩ := huniq _ hyU
    have h1 := hij ⟨i₁, ⟨j₁, hj₁_lt⟩⟩ rfl
    have h2 := hij ⟨i₂, ⟨j₂, hj₂_lt⟩⟩ heq
    exact hne (congrArg Sigma.fst (h1.trans h2.symm))
  have hunion : E = (Finset.univ : Finset (Fin m)).biUnion
      (fun i ↦ (P i).image fun j ↦ u₀ i + j • x) := by
    ext y
    simp only [mem_biUnion, mem_univ, true_and, mem_image, P, mem_filter, mem_range]
    constructor
    · intro hy
      obtain ⟨⟨i, ⟨j, hj⟩⟩, rfl, _⟩ := huniq y (hE hy)
      exact ⟨i, j, ⟨hj, hy⟩, rfl⟩
    · rintro ⟨i, j, ⟨_, hy⟩, rfl⟩
      exact hy
  conv_lhs => rw [hunion]
  rw [card_biUnion hdisj]
  refine sum_congr rfl fun i _ ↦ ?_
  refine card_image_of_injOn (s := P i) (f := fun j ↦ u₀ i + j • x) fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
  have hj₁_lt : j₁ < len i := mem_range.mp (mem_filter.mp hj₁).1
  have hj₂_lt : j₂ < len i := mem_range.mp (mem_filter.mp hj₂).1
  have hyU : u₀ i + j₁ • x ∈ U := hmem i j₁ hj₁_lt
  obtain ⟨ij, _, hij⟩ := huniq _ hyU
  have h1 := hij ⟨i, ⟨j₁, hj₁_lt⟩⟩ rfl
  have h2 := hij ⟨i, ⟨j₂, hj₂_lt⟩⟩ heq.symm
  exact congrArg (fun p : Σ i : Fin m, Fin (len i) ↦ (p.2 : ℕ)) (h1.trans h2.symm)

/-- **Gap intersection bound for a general `x`-cycle-free set**: under the `x`-gap condition on
`B'`, `#(({a} + B') ∩ U) ≤ #((U + {x}) \ U) + (#U : ℝ) / s`. -/
theorem card_inter_add_sdiff_le_of_gap {B' U : Finset G} {x : G} {s : ℕ}
    (hs : 1 ≤ s)
    (hx : ∀ m : ℕ, 0 < m → m ≤ #U → m • x ≠ 0)
    (hgap : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    (a : G) :
    (#((({a} : Finset G) + B') ∩ U) : ℝ) ≤
      (#((U + ({x} : Finset G)) \ U) : ℝ) + (#U : ℝ) / (s : ℝ) := by
  obtain ⟨m, u₀, len, hm, _, hsum_len, hmem, huniq⟩ := exists_xProgressionDecomp hx
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  let P : Fin m → Finset ℕ :=
    fun i ↦ {j ∈ Finset.range (len i) | u₀ i + j • x ∈ ({a} : Finset G) + B'}
  have hcard_inter : #(((({a} : Finset G) + B') ∩ U)) = ∑ i : Fin m, #(P i) := by
    have h := card_inter_eq_sum_prog hmem huniq inter_subset_right
      (E := (({a} : Finset G) + B') ∩ U)
    rw [h]
    refine sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
    ext j
    simp only [P, mem_filter, mem_range, mem_inter]
    constructor
    · rintro ⟨hj, hmem'⟩
      exact ⟨hj, hmem'.1⟩
    · rintro ⟨hj, hmem'⟩
      exact ⟨hj, hmem', hmem i j hj⟩
  have hbound : ∀ i : Fin m, (#(P i) : ℝ) ≤ 1 + (len i : ℝ) / (s : ℝ) := by
    intro i
    have hnat := card_inter_prog_le_of_gap hs hgap a (u₀ i) (len i)
    have hdiv : (((len i - 1) / s : ℕ) : ℝ) ≤ (len i : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_pos]
      have h1 : (len i - 1) / s * s ≤ len i - 1 := Nat.div_mul_le_self (len i - 1) s
      have h2 := (Nat.cast_le (α := ℝ)).mpr (h1.trans (Nat.sub_le (len i) 1))
      rwa [Nat.cast_mul] at h2
    have hreal : (#(P i) : ℝ) ≤ (((len i - 1) / s : ℕ) : ℝ) + 1 := by
      have h2 := (Nat.cast_le (α := ℝ)).mpr hnat
      rwa [Nat.cast_add, Nat.cast_one] at h2
    linarith only [hreal, hdiv]
  have hcard_real : (#((({a} : Finset G) + B') ∩ U) : ℝ) = ∑ i : Fin m, (#(P i) : ℝ) := by
    have h2 := congrArg (Nat.cast : ℕ → ℝ) hcard_inter
    rwa [Nat.cast_sum] at h2
  have hsum_real : (∑ i : Fin m, (len i : ℝ)) = (#U : ℝ) := by
    have h2 := congrArg (Nat.cast : ℕ → ℝ) hsum_len
    rwa [Nat.cast_sum] at h2
  calc (#((({a} : Finset G) + B') ∩ U) : ℝ)
      = ∑ i : Fin m, (#(P i) : ℝ) := hcard_real
    _ ≤ ∑ i : Fin m, (1 + (len i : ℝ) / (s : ℝ)) := sum_le_sum fun i _ ↦ hbound i
    _ = (m : ℝ) + (∑ i : Fin m, (len i : ℝ)) / (s : ℝ) := by
        rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    _ = (#((U + ({x} : Finset G)) \ U) : ℝ) + (#U : ℝ) / (s : ℝ) := by
        rw [hsum_real, hm]

/-- **Claim 3.10**: under the `x`-gap condition on `B' = B.erase x` and no short `x`-cycles in
`A ∪ (A + {b})`, `#(({a} + B) ∩ (A ∪ (A + {b}))) ≤ 2 * #((A + {x}) \ A) + 2 * #A / s + 1`. -/
theorem card_inter_add_union_translate_le_of_gap {A B : Finset G} {x b : G} {s : ℕ}
    (hs : 1 ≤ s)
    (hx : ∀ m : ℕ, 0 < m → m ≤ #(A ∪ (A + ({b} : Finset G))) → m • x ≠ 0)
    (hgap : ∀ b₁ ∈ B.erase x, ∀ b₂ ∈ B.erase x,
      ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    (a : G) :
    (#((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) : ℝ) ≤
      2 * (#((A + ({x} : Finset G)) \ A) : ℝ) + 2 * (#A : ℝ) / (s : ℝ) + 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hinter_sub : (({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G))) ⊆
      insert (a + x) ((({a} : Finset G) + B.erase x) ∩ (A ∪ (A + ({b} : Finset G)))) := by
    intro y hy
    rw [mem_inter, mem_add] at hy
    rcases hy.1 with ⟨u, hu, z, hz, rfl⟩
    rw [mem_singleton] at hu
    subst hu
    by_cases hzx : z = x
    · subst hzx; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr
        ⟨add_mem_add (mem_singleton_self _) (mem_erase.mpr ⟨hzx, hz⟩), hy.2⟩)
  have hcard_ins : #((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) ≤
      #((({a} : Finset G) + B.erase x) ∩ (A ∪ (A + ({b} : Finset G)))) + 1 :=
    (card_le_card hinter_sub).trans (card_insert_le _ _)
  have hclaim := card_inter_add_sdiff_le_of_gap (B' := B.erase x)
    (U := A ∪ (A + ({b} : Finset G))) hs hx hgap a
  have hU_le : #(A ∪ (A + ({b} : Finset G))) ≤ 2 * #A := by
    calc #(A ∪ (A + ({b} : Finset G))) ≤ #A + #(A + ({b} : Finset G)) := card_union_le _ _
      _ = 2 * #A := by rw [card_add_singleton, two_mul]
  have hsdiff_le := card_add_xProgression_sdiff_le_two_mul A x b
  have h1 : (#((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) : ℝ) ≤
      (#((({a} : Finset G) + B.erase x) ∩ (A ∪ (A + ({b} : Finset G)))) : ℝ) + 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcard_ins
    rwa [Nat.cast_add, Nat.cast_one] at h
  have h2 : (#(((A ∪ (A + ({b} : Finset G))) + ({x} : Finset G)) \
      (A ∪ (A + ({b} : Finset G)))) : ℝ) ≤
      2 * (#((A + ({x} : Finset G)) \ A) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsdiff_le
    rwa [Nat.cast_mul, Nat.cast_ofNat] at h
  have h3 : (#(A ∪ (A + ({b} : Finset G))) : ℝ) / (s : ℝ) ≤ 2 * (#A : ℝ) / (s : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    have h := (Nat.cast_le (α := ℝ)).mpr hU_le
    rwa [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [hclaim, h1, h2, h3]

/-- **Claim 3.9 gap intersection bound**: if `4 * k' ≤ s` and every `x`-progression of length
`s` hits `A''` in at most `k'` elements, then
`#(({a} + B') ∩ (A ∪ (A + {x}))) ≤ #((A + {x}) \ A) + 4 * #(A \ A'') / s`. -/
theorem card_inter_add_translate_le_of_gap {A A'' B' : Finset G} {x : G} {s k' : ℕ}
    (hs : 1 ≤ s) (hk' : 4 * k' ≤ s)
    (hx : ∀ m : ℕ, 0 < m → m ≤ #(A ∪ (A + ({x} : Finset G))) → m • x ≠ 0)
    (hgap : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    (hdense : ∀ u₀ : G, #{j ∈ Finset.range s | u₀ + j • x ∈ A''} ≤ k')
    (a : G) :
    (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ) ≤
      (#((A + ({x} : Finset G)) \ A) : ℝ) + 4 * (#(A \ A'') : ℝ) / (s : ℝ) := by
  let U := A ∪ (A + ({x} : Finset G))
  obtain ⟨m, u₀, len, hm, _, _, hmem, huniq⟩ := exists_xProgressionDecomp hx
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  let P : Fin m → Finset ℕ :=
    fun i ↦ {j ∈ Finset.range (len i) | u₀ i + j • x ∈ ({a} : Finset G) + B'}
  let D : Fin m → Finset ℕ :=
    fun i ↦ {j ∈ Finset.range (len i) | u₀ i + j • x ∈ (A \ A'') ∪ ((A \ A'') + ({x} : Finset G))}
  have hcard_inter : #(((({a} : Finset G) + B') ∩ U)) = ∑ i : Fin m, #(P i) := by
    have h := card_inter_eq_sum_prog hmem huniq inter_subset_right
      (E := (({a} : Finset G) + B') ∩ U)
    rw [h]
    refine sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
    ext j
    simp only [P, mem_filter, mem_range, mem_inter]
    constructor
    · rintro ⟨hj, hmem'⟩
      exact ⟨hj, hmem'.1⟩
    · rintro ⟨hj, hmem'⟩
      exact ⟨hj, hmem', hmem i j hj⟩
  have hsum_D : ∑ i : Fin m, #(D i) ≤ 2 * #(A \ A'') := by
    let E := (A \ A'') ∪ ((A \ A'') + {x})
    have hE_sub : E ⊆ U := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · exact mem_union_left _ (sdiff_subset hy)
      · exact mem_union_right _ (add_subset_add_right sdiff_subset hy)
    have hE_card : #E ≤ 2 * #(A \ A'') := by
      calc #E ≤ #(A \ A'') + #((A \ A'') + {x}) := card_union_le _ _
        _ = 2 * #(A \ A'') := by rw [card_add_singleton, two_mul]
    rw [← card_inter_eq_sum_prog hmem huniq hE_sub]
    exact hE_card
  have hprog_bound : ∀ i : Fin m, (#(P i) : ℝ) ≤ 1 + 2 * (#(D i) : ℝ) / (s : ℝ) := by
    intro i
    by_cases hle : #(P i) ≤ 1
    · have h1 : (#(P i) : ℝ) ≤ 1 := by exact_mod_cast hle
      have h2 : 0 ≤ 2 * (#(D i) : ℝ) / (s : ℝ) := by positivity
      linarith
    · push Not at hle
      let r := #(P i)
      let seq : Fin r ≃o P i := (P i).orderIsoOfFin rfl
      have hstep_gap : ∀ t : Fin (r - 1),
          (seq ⟨t.val, by omega⟩ : ℕ) + s < (seq ⟨t.val + 1, by omega⟩ : ℕ) := by
        intro t
        have hlt : (seq ⟨t.val, by omega⟩ : ℕ) < (seq ⟨t.val + 1, by omega⟩ : ℕ) :=
          seq.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.val))
        have hs' := sep_of_gap hgap hlt (mem_filter.mp (seq ⟨t.val, by omega⟩).property).2
          (mem_filter.mp (seq ⟨t.val + 1, by omega⟩).property).2
        omega
      let blk : Fin (r - 1) → Finset ℕ := fun t ↦
        (Finset.range s).image fun d ↦ (seq ⟨t.val, by omega⟩ : ℕ) + d
      have hblk_sub : ∀ t : Fin (r - 1), blk t ⊆ Finset.range (len i) := by
        intro t j hj
        rcases mem_image.mp hj with ⟨d, hd, rfl⟩
        have hlt_last : (seq ⟨t.val + 1, by omega⟩ : ℕ) < len i :=
          mem_range.mp (mem_filter.mp (seq ⟨t.val + 1, by omega⟩).property).1
        have hd_lt : d < s := mem_range.mp hd
        have hgap_t := hstep_gap t
        exact mem_range.mpr (by omega)
      have hblk_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (r - 1))) blk := by
        intro t₁ _ t₂ _ hne
        change Disjoint (blk t₁) (blk t₂)
        rw [disjoint_left]
        intro j hj₁ hj₂
        rcases mem_image.mp hj₁ with ⟨d₁, hd₁, rfl⟩
        rcases mem_image.mp hj₂ with ⟨d₂, hd₂, heq⟩
        have hd₁_lt : d₁ < s := mem_range.mp hd₁
        have hd₂_lt : d₂ < s := mem_range.mp hd₂
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hle_step : (seq ⟨t₁.val + 1, by omega⟩ : ℕ) ≤ (seq ⟨t₂.val, by omega⟩ : ℕ) := by
            by_cases heq' : t₁.val + 1 = t₂.val
            · simp [heq']
            · exact (seq.strictMono (Fin.mk_lt_mk.mpr (by omega))).le
          have hgap_t := hstep_gap t₁
          omega
        · have hle_step : (seq ⟨t₂.val + 1, by omega⟩ : ℕ) ≤ (seq ⟨t₁.val, by omega⟩ : ℕ) := by
            by_cases heq' : t₂.val + 1 = t₁.val
            · simp [heq']
            · exact (seq.strictMono (Fin.mk_lt_mk.mpr (by omega))).le
          have hgap_t := hstep_gap t₂
          omega
      have hblk_nonD : ∀ t : Fin (r - 1), #(blk t \ D i) ≤ 2 * k' := by
        intro t
        let j₀ := (seq ⟨t.val, by omega⟩ : ℕ)
        let S₁ := ((Finset.range s).filter fun d ↦ (u₀ i + j₀ • x) + d • x ∈ A'').image (j₀ + ·)
        let S₂ := ((Finset.range s).filter fun d ↦
          (u₀ i + j₀ • x - x) + d • x ∈ A'').image (j₀ + ·)
        have hsub : blk t \ D i ⊆ S₁ ∪ S₂ := by
          intro j hj
          rw [mem_sdiff] at hj
          rcases mem_image.mp hj.1 with ⟨d, hd, rfl⟩
          have hj_range : j₀ + d ∈ Finset.range (len i) :=
            hblk_sub t (mem_image_of_mem _ hd)
          have hyU : u₀ i + (j₀ + d) • x ∈ U := hmem i (j₀ + d) (mem_range.mp hj_range)
          have hnotD : u₀ i + (j₀ + d) • x ∉ (A \ A'') ∪ ((A \ A'') + {x}) :=
            fun hmemD ↦ hj.2 (mem_filter.mpr ⟨hj_range, hmemD⟩)
          rw [mem_union]
          rcases mem_union.mp hyU with hyA | hyAx
          · refine Or.inl (mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, ?_⟩, rfl⟩)
            by_contra hnotA''
            apply hnotD
            refine mem_union_left _ (mem_sdiff.mpr ⟨hyA, fun hmemA'' ↦ hnotA'' ?_⟩)
            rwa [add_nsmul, ← add_assoc] at hmemA''
          · refine Or.inr (mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, ?_⟩, rfl⟩)
            rcases mem_add.mp hyAx with ⟨a', ha', z', hz', ha'z⟩
            rw [mem_singleton] at hz'
            subst hz'
            have ha'_eq : a' = (u₀ i + j₀ • z' - z') + d • z' := by
              have h1 : a' + z' = u₀ i + (j₀ + d) • z' := ha'z
              calc a' = (a' + z') - z' := (add_sub_cancel_right a' z').symm
                _ = (u₀ i + (j₀ + d) • z') - z' := by rw [h1]
                _ = (u₀ i + j₀ • z' - z') + d • z' := by rw [add_nsmul]; abel
            rw [← ha'_eq]
            by_contra hnotA''
            apply hnotD
            refine mem_union_right _ ?_
            rw [← ha'z]
            exact add_mem_add (mem_sdiff.mpr ⟨ha', hnotA''⟩) (mem_singleton_self z')
        have hS₁ : #S₁ ≤ k' := card_image_le.trans (hdense (u₀ i + j₀ • x))
        have hS₂ : #S₂ ≤ k' := card_image_le.trans (hdense (u₀ i + j₀ • x - x))
        calc #(blk t \ D i) ≤ #(S₁ ∪ S₂) := card_le_card hsub
          _ ≤ #S₁ + #S₂ := card_union_le _ _
          _ ≤ k' + k' := add_le_add hS₁ hS₂
          _ = 2 * k' := (two_mul k').symm
      have hblk_inter_D : ∀ t : Fin (r - 1), s ≤ 2 * #(blk t ∩ D i) := by
        intro t
        have hcard_blk : #(blk t) = s := by
          rw [card_image_of_injective _ (add_right_injective _), card_range]
        have hsplit := card_sdiff_add_card_inter (blk t) (D i)
        have hnonD := hblk_nonD t
        omega
      have hdisj_inter : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (r - 1)))
          (fun t ↦ blk t ∩ D i) :=
        fun t₁ h₁ t₂ h₂ hne ↦ (hblk_disj h₁ h₂ hne).mono inter_subset_left inter_subset_left
      have hunion_sub : (Finset.univ : Finset (Fin (r - 1))).biUnion (fun t ↦ blk t ∩ D i) ⊆ D i :=
        biUnion_subset.mpr fun _ _ ↦ inter_subset_right
      have hsum_le : (r - 1) * s ≤ 2 * #(D i) := by
        calc (r - 1) * s
            = ∑ _t : Fin (r - 1), s := by rw [sum_const, card_fin, smul_eq_mul]
          _ ≤ ∑ t : Fin (r - 1), (2 * #(blk t ∩ D i)) := sum_le_sum fun t _ ↦ hblk_inter_D t
          _ = 2 * ∑ t : Fin (r - 1), #(blk t ∩ D i) := by rw [mul_sum]
          _ = 2 * #((Finset.univ : Finset (Fin (r - 1))).biUnion fun t ↦ blk t ∩ D i) := by
              rw [card_biUnion hdisj_inter]
          _ ≤ 2 * #(D i) := Nat.mul_le_mul_left 2 (card_le_card hunion_sub)
      have hr_real : ((r : ℕ) : ℝ) - 1 ≤ 2 * (#(D i) : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ hs_pos]
        have hr1 : (((r - 1) * s : ℕ) : ℝ) ≤ ((2 * #(D i) : ℕ) : ℝ) :=
          (Nat.cast_le (α := ℝ)).mpr hsum_le
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one,
          Nat.cast_mul, Nat.cast_ofNat] at hr1
        exact hr1
      linarith only [hr_real]
  have hm_le := card_add_xProgression_self_sdiff_le A x
  have hm_real : (m : ℝ) ≤ (#((A + ({x} : Finset G)) \ A) : ℝ) := by
    rw [hm]
    exact (Nat.cast_le (α := ℝ)).mpr hm_le
  have hsum_D_real : ∑ i : Fin m, (#(D i) : ℝ) ≤ 2 * (#(A \ A'') : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum_D
    rwa [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at h
  have hcard_real : (#((({a} : Finset G) + B') ∩ U) : ℝ) = ∑ i : Fin m, (#(P i) : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hcard_inter
    rwa [Nat.cast_sum] at h
  calc (#((({a} : Finset G) + B') ∩ U) : ℝ)
      = ∑ i : Fin m, (#(P i) : ℝ) := hcard_real
    _ ≤ ∑ i : Fin m, (1 + 2 * (#(D i) : ℝ) / (s : ℝ)) := sum_le_sum fun i _ ↦ hprog_bound i
    _ = (m : ℝ) + 2 * (∑ i : Fin m, (#(D i) : ℝ)) / (s : ℝ) := by
        rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one]
        congr 1
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            2 * (#(D i) : ℝ) / (s : ℝ) = (2 * (#(D i) : ℝ)) / (s : ℝ) := fun _ _ ↦ rfl
        rw [sum_congr rfl h1, ← Finset.sum_div, ← mul_sum]
    _ ≤ (#((A + ({x} : Finset G)) \ A) : ℝ) + 4 * (#(A \ A'') : ℝ) / (s : ℝ) := by
        have hdiv : 2 * (∑ i : Fin m, (#(D i) : ℝ)) / (s : ℝ) ≤
            4 * (#(A \ A'') : ℝ) / (s : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hsum_D_real]) hs_pos.le
        linarith only [hm_real, hdiv]

/-- Double-counting identity for translate increments `(A + {b}) \ U` summed over `b ∈ B`. -/
theorem sum_sdiff_union_translate_eq (A B U : Finset G) :
    ∑ b ∈ B, #((A + {b}) \ U) = ∑ a ∈ A, (#B - #(({a} + B) ∩ U)) := by
  let pairs := B.biUnion fun b ↦ (A.filter fun a ↦ a + b ∉ U).image fun a ↦ (a, b)
  have hleft : ∑ b ∈ B, #((A + {b}) \ U) = #pairs := by
    rw [card_biUnion]
    · refine sum_congr rfl fun b _ ↦ ?_
      rw [card_image_of_injective _ (fun a₁ a₂ h ↦ (Prod.ext_iff.mp h).1)]
      refine card_nbij' (fun y ↦ y - b) (fun a ↦ a + b) ?_ ?_ ?_ ?_
      · intro y hy
        rw [mem_coe, mem_sdiff, mem_add] at hy
        rcases hy.1 with ⟨a, ha, z, hz, rfl⟩
        rw [mem_singleton] at hz
        subst hz
        rw [mem_coe, mem_filter]
        exact ⟨by simpa using ha, by simpa using hy.2⟩
      · intro a ha
        rw [mem_coe, mem_filter] at ha
        rw [mem_coe, mem_sdiff]
        exact ⟨add_mem_add ha.1 (mem_singleton_self b), ha.2⟩
      · intro y _; exact sub_add_cancel y b
      · intro a _; exact add_sub_cancel_right a b
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p hp₁ hp₂
      rw [mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h2⟩
      exact hne (Prod.ext_iff.mp h2).2.symm
  have hright : ∑ a ∈ A, (#B - #(({a} + B) ∩ U)) = #pairs := by
    have hpairs2 : pairs = A.biUnion fun a ↦
        (B.filter fun b ↦ a + b ∉ U).image fun b ↦ (a, b) := by
      ext ⟨a, b⟩
      simp only [pairs, mem_biUnion, mem_image, mem_filter, Prod.ext_iff]
      constructor
      · rintro ⟨b', hb', a', ⟨ha', hnot⟩, rfl, rfl⟩
        exact ⟨a', ha', b', ⟨hb', hnot⟩, rfl, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb', hnot⟩, rfl, rfl⟩
        exact ⟨b', hb', a', ⟨ha', hnot⟩, rfl, rfl⟩
    rw [hpairs2, card_biUnion]
    · refine sum_congr rfl fun a _ ↦ ?_
      rw [card_image_of_injective _ (fun b₁ b₂ h ↦ (Prod.ext_iff.mp h).2)]
      have hsplit := card_filter_add_card_filter_not (s := B) (p := fun b ↦ a + b ∉ U)
      have hcomp : #(B.filter fun b ↦ ¬(a + b ∉ U)) = #(({a} + B) ∩ U) := by
        refine card_nbij' (fun b ↦ a + b) (fun y ↦ y - a) ?_ ?_ ?_ ?_
        · intro b hb
          rw [mem_coe, mem_filter] at hb
          rw [mem_coe, mem_inter]
          exact ⟨add_mem_add (mem_singleton_self a) hb.1, not_not.mp hb.2⟩
        · intro y hy
          rw [mem_coe, mem_inter, mem_add] at hy
          rcases hy.1 with ⟨u, hu, b, hb, rfl⟩
          rw [mem_singleton] at hu
          subst hu
          rw [mem_coe, mem_filter]
          refine ⟨?_, not_not.mpr ?_⟩
          · simpa [add_sub_cancel_left] using hb
          · simpa [add_sub_cancel_left] using hy.2
        · intro b _
          exact add_sub_cancel_left a b
        · intro y _
          exact add_sub_cancel a y
      omega
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p hp₁ hp₂
      rw [mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h2⟩
      exact hne (Prod.ext_iff.mp h2).1.symm
  exact hleft.trans hright.symm

private lemma card_add_triple_split (A : Finset G) (x b : G) :
    #(A + ({0, x, b} : Finset G)) =
      #(A ∪ (A + {x})) + #((A + {b}) \ (A ∪ (A + {x}))) := by
  have hunion : A + ({0, x, b} : Finset G) = (A ∪ (A + {x})) ∪ (A + {b}) := by
    ext y
    simp only [mem_add, mem_insert, mem_singleton, mem_union]
    constructor
    · rintro ⟨a, ha, z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (Or.inl (by simpa using ha))
      · exact Or.inl (Or.inr ⟨a, ha, z, rfl, rfl⟩)
      · exact Or.inr ⟨a, ha, z, rfl, rfl⟩
    · rintro ((hy | ⟨a, ha, z, rfl, rfl⟩) | ⟨a, ha, z, rfl, rfl⟩)
      · exact ⟨y, hy, 0, Or.inl rfl, add_zero y⟩
      · exact ⟨a, ha, z, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨a, ha, z, Or.inr (Or.inr rfl), rfl⟩
  rw [hunion]
  have hunion2 : (A ∪ (A + {x})) ∪ (A + {b}) =
      (A ∪ (A + {x})) ∪ ((A + {b}) \ (A ∪ (A + {x}))) := by
    ext y; simp only [mem_union, mem_sdiff]; tauto
  rw [hunion2, card_union_of_disjoint disjoint_sdiff_self_right]

private lemma avg_case_one_gt {n ñ s c₂ m_out m_in : ℝ}
    (hn : 2 ≤ n) (hc₂_pos : 0 < c₂) (hs_pos : 0 < s) (hs_ge : 16 / c₂ ≤ s)
    (hñ : 3 * c₂ * (n - 1) ≤ ñ) (hñ_lt : ñ < n - 1)
    (hm_out : 0 ≤ m_out) (hm_sum : m_out + m_in = n) :
    (n - 1) * (2 * n - 2) <
      (n - 1) * (n + ñ) + m_out * ((n - 1) - c₂ * n) +
        m_in * ((n - 1) - ñ - 4 * m_out / s) := by
  have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'
  have hm_in_le : m_in ≤ n := by linarith
  have hdiv_s : 4 * m_in / s ≤ c₂ / 4 * n := by
    rw [div_le_iff₀ hs_pos]
    have h1 : c₂ / 4 * n * (16 / c₂) ≤ c₂ / 4 * n * s :=
      mul_le_mul_of_nonneg_left hs_ge (by positivity)
    have h2 : c₂ / 4 * n * (16 / c₂) = 4 * n := by
      have : c₂ * (16 / c₂) = 16 := mul_div_cancel₀ 16 hc₂_ne
      nlinarith
    linarith
  have hc₂_n : c₂ * n ≤ 2 * c₂ * (n - 1) := by nlinarith
  have hc₂_4 : c₂ / 4 * n ≤ c₂ / 2 * (n - 1) := by nlinarith
  have hgap_nonneg : 0 ≤ m_out * (ñ - c₂ * n - 4 * m_in / s) :=
    mul_nonneg hm_out (by linarith)
  have hid : (n - 1) * (n + ñ) + m_out * ((n - 1) - c₂ * n) +
        m_in * ((n - 1) - ñ - 4 * m_out / s) =
      (n - 1) * (2 * n - 2) + (2 * (n - 1) - ñ) +
        m_out * (ñ - c₂ * n - 4 * m_in / s) := by
    have hn_eq : n = m_out + m_in := hm_sum.symm
    subst hn_eq
    ring
  linarith

private lemma avg_case_two_gt {n ñ s c₂ : ℝ}
    (hn : 2 ≤ n) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ 1 / 100)
    (hs_pos : 0 < s) (hs_ge : 16 / c₂ ≤ s) (hñ : ñ < 3 * c₂ * (n - 1)) :
    (n * n) * (2 * n - 2) <
      n * n * n + 2 * (n * (n * (n - 2 * ñ - 2 * n / s - 1))) := by
  have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'
  have h2ns : 2 * n / s ≤ (c₂ / 8) * n := by
    rw [div_le_iff₀ hs_pos]
    have h1 : (c₂ / 8) * n * (16 / c₂) ≤ (c₂ / 8) * n * s :=
      mul_le_mul_of_nonneg_left hs_ge (by positivity)
    have h2 : (c₂ / 8) * n * (16 / c₂) = 2 * n := by
      have : c₂ * (16 / c₂) = 16 := mul_div_cancel₀ 16 hc₂_ne
      nlinarith
    linarith
  have hineq : (n - 2) / 2 < n - 2 * ñ - 2 * n / s - 1 := by nlinarith
  have hmul : (n * n) * ((n - 2) / 2) <
      (n * n) * (n - 2 * ñ - 2 * n / s - 1) :=
    mul_lt_mul_of_pos_left hineq (by positivity)
  linarith

/-- **Averaging three-element Cauchy–Davenport engine**: given nonempty `A B : Finset G` with
`#A = #B = n ≥ 2`, `0 ∈ B`, `x ∈ B` (`x ≠ 0`), `A'' ⊆ A`, gap parameter `s ≥ 1` on
`B' := B.erase x`, progression density bound `k'` (`4 * k' ≤ s`) for `A''`, and cycle-freeness up
to size `2 * n`, every `a ∈ A \ A''` having degree `≤ c₂ * n` in `A ∪ (A + {x})` implies the
existence of `B₃ ⊆ B` with `#B₃ ≤ 3` and `2 * n - 1 ≤ #(A + B₃)`. -/
theorem exists_subset_card_le_three_card_add_ge_of_gap {A A'' B : Finset G} {x : G}
    {s k' : ℕ} {c₂ : ℝ}
    (hAB : #A = #B) (hn : 2 ≤ #A)
    (h0B : (0 : G) ∈ B) (hxB : x ∈ B) (hx0 : x ≠ 0)
    (hA'' : A'' ⊆ A) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ 1 / 100)
    (hs : 1 ≤ s) (hk' : 4 * k' ≤ s) (hs_ge : 16 / c₂ ≤ (s : ℝ))
    (hx_ord : ∀ m : ℕ, 0 < m → m ≤ 2 * #A → m • x ≠ 0)
    (hgap : ∀ b₁ ∈ B.erase x, ∀ b₂ ∈ B.erase x,
      ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    (hdense : ∀ u₀ : G, #{j ∈ Finset.range s | u₀ + j • x ∈ A''} ≤ k')
    (hdeg_out : ∀ a ∈ A \ A'', (#(({a} + B.erase x) ∩ (A ∪ (A + {x}))) : ℝ) ≤ c₂ * (#A : ℝ)) :
    ∃ B₃ ⊆ B, #B₃ ≤ 3 ∧ 2 * #A - 1 ≤ #(A + B₃) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ #A := (Nat.ofNat_le_cast (α := ℝ)).mpr hn
  have hx_ord_U : ∀ m : ℕ, 0 < m → m ≤ #(A ∪ (A + ({x} : Finset G))) → m • x ≠ 0 := by
    intro m hm1 hm2
    refine hx_ord m hm1 (hm2.trans ?_)
    calc #(A ∪ (A + ({x} : Finset G))) ≤ #A + #(A + ({x} : Finset G)) := card_union_le _ _
      _ = 2 * #A := by rw [card_add_singleton, two_mul]
  by_cases hñ_big : #A - 1 ≤ #((A + ({x} : Finset G)) \ A)
  · refine ⟨({0, x} : Finset G), ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact h0B
      · rw [mem_singleton] at hz
        exact hz ▸ hxB
    · calc #({0, x} : Finset G) ≤ #({x} : Finset G) + 1 := card_insert_le _ _
        _ = 2 := by rw [card_singleton]
        _ ≤ 3 := by omega
    · have hunion : A + ({0, x} : Finset G) = A ∪ (A + ({x} : Finset G)) := by
        ext y
        simp only [mem_add, mem_insert, mem_singleton, mem_union]
        constructor
        · rintro ⟨a, ha, z, rfl | rfl, rfl⟩
          · exact Or.inl (by simpa using ha)
          · exact Or.inr ⟨a, ha, z, rfl, rfl⟩
        · rintro (hy | ⟨a, ha, z, rfl, rfl⟩)
          · exact ⟨y, hy, 0, Or.inl rfl, add_zero y⟩
          · exact ⟨a, ha, z, Or.inr rfl, rfl⟩
      rw [hunion, card_union_add_singleton_eq]
      omega
  · push Not at hñ_big
    by_cases hñ : 3 * c₂ * ((#A : ℝ) - 1) ≤ (#((A + ({x} : Finset G)) \ A) : ℝ)
    · set B' := B.erase x
      have hB'_card : #B' = #A - 1 := by rw [card_erase_of_mem hxB, ← hAB]
      have hB'r : (#B' : ℝ) = (#A : ℝ) - 1 := by
        rw [hB'_card, Nat.cast_sub (by omega : 1 ≤ #A), Nat.cast_one]
      have hdouble := sum_sdiff_union_translate_eq A B' (A ∪ (A + ({x} : Finset G)))
      have hS_card : #(A ∪ (A + ({x} : Finset G))) = #A + #((A + ({x} : Finset G)) \ A) :=
        card_union_add_singleton_eq
      have hsum_real : (#B' : ℝ) * (2 * (#A : ℝ) - 2) <
          ∑ b ∈ B', (#(A + ({0, x, b} : Finset G)) : ℝ) := by
        have hsum_eq : ∑ b ∈ B', (#(A + ({0, x, b} : Finset G)) : ℝ) =
            (#B' : ℝ) * ((#A : ℝ) + (#((A + ({x} : Finset G)) \ A) : ℝ)) +
              ∑ a ∈ A, ((#B' : ℝ) -
                (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) := by
          have h1 : ∀ b ∈ B', (#(A + ({0, x, b} : Finset G)) : ℝ) =
              ((#A : ℝ) + (#((A + ({x} : Finset G)) \ A) : ℝ)) +
                (#((A + ({b} : Finset G)) \ (A ∪ (A + ({x} : Finset G)))) : ℝ) := by
            intro b _
            have hnat : #(A + ({0, x, b} : Finset G)) =
                (#A + #((A + ({x} : Finset G)) \ A)) +
                  #((A + ({b} : Finset G)) \ (A ∪ (A + ({x} : Finset G)))) := by
              rw [card_add_triple_split, hS_card]
            have hr := congrArg (Nat.cast : ℕ → ℝ) hnat
            rwa [Nat.cast_add, Nat.cast_add] at hr
          rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul]
          congr 1
          have hd_real : (∑ b ∈ B',
              (#((A + ({b} : Finset G)) \ (A ∪ (A + ({x} : Finset G)))) : ℝ)) =
              ∑ a ∈ A, ((#B' -
                #((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℕ) : ℝ) := by
            have hr := congrArg (Nat.cast : ℕ → ℝ) hdouble
            rwa [Nat.cast_sum, Nat.cast_sum] at hr
          rw [hd_real]
          refine sum_congr rfl fun a _ ↦ ?_
          have hle : #((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) ≤ #B' :=
            (card_le_card inter_subset_left).trans_eq (card_singleton_add a B')
          rw [Nat.cast_sub hle]
        have hsplit_A : ∑ a ∈ A,
            ((#B' : ℝ) - (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) =
            ∑ a ∈ A \ A'',
              ((#B' : ℝ) - (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) +
              ∑ a ∈ A'',
                ((#B' : ℝ) - (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) := by
          rw [← sum_sdiff hA'', add_comm]
        have hlow1 : (#(A \ A'') : ℝ) * (((#A : ℝ) - 1) - c₂ * (#A : ℝ)) ≤
            ∑ a ∈ A \ A'',
              ((#B' : ℝ) - (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) := by
          calc (#(A \ A'') : ℝ) * (((#A : ℝ) - 1) - c₂ * (#A : ℝ))
              = ∑ _a ∈ A \ A'', (((#A : ℝ) - 1) - c₂ * (#A : ℝ)) := by
                  rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ a ∈ A \ A'', ((#B' : ℝ) -
                  (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) := by
                refine sum_le_sum fun a ha ↦ ?_
                have hd : (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ) ≤
                    c₂ * (#A : ℝ) := hdeg_out a ha
                linarith only [hd, hB'r]
        have hlow2 :
            (#A'' : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset G)) \ A) : ℝ) -
              4 * (#(A \ A'') : ℝ) / (s : ℝ)) ≤
              ∑ a ∈ A'',
                ((#B' : ℝ) - (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) := by
          calc (#A'' : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset G)) \ A) : ℝ) -
                4 * (#(A \ A'') : ℝ) / (s : ℝ))
              = ∑ _a ∈ A'', (((#A : ℝ) - 1) - (#((A + ({x} : Finset G)) \ A) : ℝ) -
                  4 * (#(A \ A'') : ℝ) / (s : ℝ)) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ a ∈ A'', ((#B' : ℝ) -
                  (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) := by
                refine sum_le_sum fun a _ ↦ ?_
                have hc := card_inter_add_translate_le_of_gap hs hk' hx_ord_U hgap hdense a
                linarith only [hc, hB'r]
        have hn_split : (#(A \ A'') : ℝ) + (#A'' : ℝ) = (#A : ℝ) := by
          have hr := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hA'')
          rwa [Nat.cast_add] at hr
        have hñ_lt : (#((A + ({x} : Finset G)) \ A) : ℝ) < (#A : ℝ) - 1 := by
          have : ((#((A + ({x} : Finset G)) \ A) : ℕ) : ℝ) < ((#A - 1 : ℕ) : ℝ) :=
            (Nat.cast_lt (α := ℝ)).mpr hñ_big
          rwa [Nat.cast_sub (by omega : 1 ≤ #A), Nat.cast_one] at this
        have halg := avg_case_one_gt (n := (#A : ℝ)) (ñ := (#((A + ({x} : Finset G)) \ A) : ℝ))
          (s := (s : ℝ)) (c₂ := c₂) (m_out := (#(A \ A'') : ℝ)) (m_in := (#A'' : ℝ))
          hn_ge2 hc₂_pos hs_pos hs_ge hñ hñ_lt (Nat.cast_nonneg #(A \ A'')) hn_split
        calc (#B' : ℝ) * (2 * (#A : ℝ) - 2)
            = ((#A : ℝ) - 1) * (2 * (#A : ℝ) - 2) := by rw [hB'r]
          _ < ((#A : ℝ) - 1) * ((#A : ℝ) + (#((A + ({x} : Finset G)) \ A) : ℝ)) +
                (#(A \ A'') : ℝ) * (((#A : ℝ) - 1) - c₂ * (#A : ℝ)) +
                (#A'' : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset G)) \ A) : ℝ) -
                  4 * (#(A \ A'') : ℝ) / (s : ℝ)) := halg
          _ = (#B' : ℝ) * ((#A : ℝ) + (#((A + ({x} : Finset G)) \ A) : ℝ)) +
                ((#(A \ A'') : ℝ) * (((#A : ℝ) - 1) - c₂ * (#A : ℝ)) +
                  (#A'' : ℝ) * (((#A : ℝ) - 1) - (#((A + ({x} : Finset G)) \ A) : ℝ) -
                    4 * (#(A \ A'') : ℝ) / (s : ℝ))) := by rw [hB'r, add_assoc]
          _ ≤ (#B' : ℝ) * ((#A : ℝ) + (#((A + ({x} : Finset G)) \ A) : ℝ)) +
                (∑ a ∈ A \ A'',
                  ((#B' : ℝ) - (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ)) +
                  ∑ a ∈ A'',
                    ((#B' : ℝ) -
                      (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ))) :=
              add_le_add_right (add_le_add hlow1 hlow2) _
          _ = ∑ b ∈ B', (#(A + ({0, x, b} : Finset G)) : ℝ) := by rw [← hsplit_A, ← hsum_eq]
      obtain ⟨b, hb, hb_gt⟩ : ∃ b ∈ B',
          (2 * (#A : ℝ) - 2) < (#(A + ({0, x, b} : Finset G)) : ℝ) := by
        by_contra hnone
        push Not at hnone
        have hle_sum : ∑ b ∈ B', (#(A + ({0, x, b} : Finset G)) : ℝ) ≤
            (#B' : ℝ) * (2 * (#A : ℝ) - 2) := by
          calc ∑ b ∈ B', (#(A + ({0, x, b} : Finset G)) : ℝ)
              ≤ ∑ _b ∈ B', (2 * (#A : ℝ) - 2) := sum_le_sum hnone
            _ = (#B' : ℝ) * (2 * (#A : ℝ) - 2) := by rw [sum_const, nsmul_eq_mul]
        exact absurd (hsum_real.trans_le hle_sum) (lt_irrefl _)
      refine ⟨({0, x, b} : Finset G), ?_, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact h0B
        · rcases mem_insert.mp hz with rfl | hz
          · exact hxB
          · rw [mem_singleton] at hz
            exact hz ▸ (mem_erase.mp hb).2
      · calc #({0, x, b} : Finset G)
            ≤ #({x, b} : Finset G) + 1 := card_insert_le _ _
          _ ≤ (#({b} : Finset G) + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ = 3 := by rw [card_singleton]
      · have hsub : ((2 * #A - 2 : ℕ) : ℝ) = 2 * (#A : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * #A), Nat.cast_mul, Nat.cast_ofNat]
        have hlt_r : ((2 * #A - 2 : ℕ) : ℝ) <
            (#(A + ({0, x, b} : Finset G)) : ℝ) :=
          hsub.symm ▸ hb_gt
        have hgt_nat : 2 * #A - 2 < #(A + ({0, x, b} : Finset G)) :=
          (Nat.cast_lt (α := ℝ)).mp hlt_r
        omega
    · push Not at hñ
      have hx_ord_Ub : ∀ b ∈ B, ∀ m : ℕ, 0 < m → m ≤ #(A ∪ (A + ({b} : Finset G))) → m • x ≠ 0 := by
        intro b _ m hm1 hm2
        refine hx_ord m hm1 (hm2.trans ?_)
        calc #(A ∪ (A + ({b} : Finset G))) ≤ #A + #(A + ({b} : Finset G)) := card_union_le _ _
          _ = 2 * #A := by rw [card_add_singleton, two_mul]
      have hstep2 : ∀ b b' : G,
          (#(A + ({0, b, b'} : Finset G)) : ℝ) =
            ((#A : ℝ) + (#((A + ({b} : Finset G)) \ A) : ℝ)) +
              (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ) := by
        intro b b'
        have hnat : #(A + ({0, b, b'} : Finset G)) =
            (#A + #((A + ({b} : Finset G)) \ A)) +
              #((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) := by
          rw [card_add_triple_split]
          have hunion1 : A ∪ (A + ({b} : Finset G)) =
              A ∪ ((A + ({b} : Finset G)) \ A) := by
            ext y; simp only [mem_union, mem_sdiff]; tauto
          rw [hunion1, card_union_of_disjoint disjoint_sdiff_self_right]
        have hr := congrArg (Nat.cast : ℕ → ℝ) hnat
        rwa [Nat.cast_add, Nat.cast_add] at hr
      have hBr : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
      have hsum_pair :
          ((#B : ℝ) * (#B : ℝ)) * (2 * (#A : ℝ) - 2) <
            ∑ b ∈ B, ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ) := by
        let K : ℝ := (#A : ℝ) * ((#A : ℝ) - 2 * (#((A + ({x} : Finset G)) \ A) : ℝ) -
          2 * (#A : ℝ) / (s : ℝ) - 1)
        have hterm_ge : ∀ b ∈ B, K ≤
            ∑ b' ∈ B, (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ) := by
          intro b hb
          have havg' : (∑ b' ∈ B,
              (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ)) =
              ∑ a ∈ A, ((#B : ℝ) -
                (#((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) : ℝ)) := by
            have h0r : (∑ b' ∈ B,
                (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ)) =
                ∑ a ∈ A, ((#B -
                  #((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) : ℕ) : ℝ) := by
              have hr := congrArg (Nat.cast : ℕ → ℝ)
                (sum_sdiff_union_translate_eq A B (A ∪ (A + ({b} : Finset G))))
              rwa [Nat.cast_sum, Nat.cast_sum] at hr
            rw [h0r]
            refine sum_congr rfl fun a _ ↦ ?_
            have hle : #((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) ≤ #B :=
              (card_le_card inter_subset_left).trans_eq (card_singleton_add a B)
            rw [Nat.cast_sub hle]
          rw [havg']
          calc K = ∑ _a ∈ A, ((#A : ℝ) - 2 * (#((A + ({x} : Finset G)) \ A) : ℝ) -
                  2 * (#A : ℝ) / (s : ℝ) - 1) := by
                  dsimp [K]; rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ a ∈ A, ((#B : ℝ) -
                  (#((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) : ℝ)) := by
                refine sum_le_sum fun a _ ↦ ?_
                have hc := card_inter_add_union_translate_le_of_gap hs (hx_ord_Ub b hb) hgap a
                linarith only [hc, hBr]
        have hfirst : K ≤ ∑ b ∈ B, (#((A + ({b} : Finset G)) \ A) : ℝ) := by
          calc K ≤ ∑ b ∈ B,
                (#((A + ({b} : Finset G)) \ (A ∪ (A + ({(0 : G)} : Finset G)))) : ℝ) :=
                  hterm_ge 0 h0B
            _ ≤ ∑ b ∈ B, (#((A + ({b} : Finset G)) \ A) : ℝ) := by
                refine sum_le_sum fun b _ ↦ ?_
                exact (Nat.cast_le (α := ℝ)).mpr
                  (card_le_card fun y hy ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
                    fun hyA ↦ (mem_sdiff.mp hy).2 (mem_union_left _ hyA)⟩)
        have hinner : ∀ b ∈ B, ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ) =
            (#B : ℝ) * ((#A : ℝ) + (#((A + ({b} : Finset G)) \ A) : ℝ)) +
              ∑ b' ∈ B, (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ) := by
          intro b _
          rw [sum_congr rfl fun b' _ ↦ hstep2 b b', sum_add_distrib, sum_const, nsmul_eq_mul]
        have hsum_eq :
            ∑ b ∈ B, ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ) =
              (#B : ℝ) * (#B : ℝ) * (#A : ℝ) +
                (#B : ℝ) * ∑ b ∈ B, (#((A + ({b} : Finset G)) \ A) : ℝ) +
                  ∑ b ∈ B, ∑ b' ∈ B,
                    (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ) := by
          rw [sum_congr rfl hinner, sum_add_distrib]
          congr 1
          have hmul_eq : ∀ b ∈ B,
              (#B : ℝ) * ((#A : ℝ) + (#((A + ({b} : Finset G)) \ A) : ℝ)) =
                (#B : ℝ) * (#A : ℝ) + (#B : ℝ) * (#((A + ({b} : Finset G)) \ A) : ℝ) :=
            fun b _ ↦ mul_add _ _ _
          rw [sum_congr rfl hmul_eq, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
            mul_assoc]
        have hsum2 : (#B : ℝ) * K ≤
            ∑ b ∈ B, ∑ b' ∈ B,
              (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ) := by
          calc (#B : ℝ) * K = ∑ _b ∈ B, K := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ b ∈ B, ∑ b' ∈ B,
                  (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ) :=
                sum_le_sum hterm_ge
        have hfirst' : (#B : ℝ) * K ≤ (#B : ℝ) * ∑ b ∈ B, (#((A + ({b} : Finset G)) \ A) : ℝ) :=
          mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg _)
        have halg := avg_case_two_gt (n := (#A : ℝ)) (ñ := (#((A + ({x} : Finset G)) \ A) : ℝ))
          (s := (s : ℝ)) (c₂ := c₂) hn_ge2 hc₂_pos hc₂_le hs_pos hs_ge hñ
        calc ((#B : ℝ) * (#B : ℝ)) * (2 * (#A : ℝ) - 2)
            = ((#A : ℝ) * (#A : ℝ)) * (2 * (#A : ℝ) - 2) := by rw [hBr]
          _ < (#A : ℝ) * (#A : ℝ) * (#A : ℝ) + 2 * ((#A : ℝ) * K) := halg
          _ = (#B : ℝ) * (#B : ℝ) * (#A : ℝ) + ((#B : ℝ) * K + (#B : ℝ) * K) := by
              rw [hBr]; ring
          _ ≤ (#B : ℝ) * (#B : ℝ) * (#A : ℝ) +
                ((#B : ℝ) * ∑ b ∈ B, (#((A + ({b} : Finset G)) \ A) : ℝ) +
                  ∑ b ∈ B, ∑ b' ∈ B,
                    (#((A + ({b'} : Finset G)) \ (A ∪ (A + ({b} : Finset G)))) : ℝ)) :=
              add_le_add_right (add_le_add hfirst' hsum2) _
          _ = ∑ b ∈ B, ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ) := by
              rw [← add_assoc, ← hsum_eq]
      obtain ⟨b, hb, hb_gt⟩ : ∃ b ∈ B,
          (#B : ℝ) * (2 * (#A : ℝ) - 2) <
            ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ) := by
        by_contra hnone
        push Not at hnone
        have hle_sum : ∑ b ∈ B, ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ) ≤
            ((#B : ℝ) * (#B : ℝ)) * (2 * (#A : ℝ) - 2) := by
          calc ∑ b ∈ B, ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ)
              ≤ ∑ _b ∈ B, ((#B : ℝ) * (2 * (#A : ℝ) - 2)) := sum_le_sum hnone
            _ = (#B : ℝ) * ((#B : ℝ) * (2 * (#A : ℝ) - 2)) := by rw [sum_const, nsmul_eq_mul]
            _ = ((#B : ℝ) * (#B : ℝ)) * (2 * (#A : ℝ) - 2) := by ring
        exact absurd (hsum_pair.trans_le hle_sum) (lt_irrefl _)
      obtain ⟨b', hb', hb'_gt⟩ : ∃ b' ∈ B,
          (2 * (#A : ℝ) - 2) < (#(A + ({0, b, b'} : Finset G)) : ℝ) := by
        by_contra hnone
        push Not at hnone
        have hle_sum : ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ) ≤
            (#B : ℝ) * (2 * (#A : ℝ) - 2) := by
          calc ∑ b' ∈ B, (#(A + ({0, b, b'} : Finset G)) : ℝ)
              ≤ ∑ _b' ∈ B, (2 * (#A : ℝ) - 2) := sum_le_sum hnone
            _ = (#B : ℝ) * (2 * (#A : ℝ) - 2) := by rw [sum_const, nsmul_eq_mul]
        exact absurd (hb_gt.trans_le hle_sum) (lt_irrefl _)
      refine ⟨({0, b, b'} : Finset G), ?_, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact h0B
        · rcases mem_insert.mp hz with rfl | hz
          · exact hb
          · rw [mem_singleton] at hz
            exact hz ▸ hb'
      · calc #({0, b, b'} : Finset G)
            ≤ #({b, b'} : Finset G) + 1 := card_insert_le _ _
          _ ≤ (#({b'} : Finset G) + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ = 3 := by rw [card_singleton]
      · have hsub : ((2 * #A - 2 : ℕ) : ℝ) = 2 * (#A : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * #A), Nat.cast_mul, Nat.cast_ofNat]
        have hlt_r : ((2 * #A - 2 : ℕ) : ℝ) <
            (#(A + ({0, b, b'} : Finset G)) : ℝ) :=
          hsub.symm ▸ hb'_gt
        have hgt_nat : 2 * #A - 2 < #(A + ({0, b, b'} : Finset G)) :=
          (Nat.cast_lt (α := ℝ)).mp hlt_r
        omega

end ProgressionDecomp

end Finset
