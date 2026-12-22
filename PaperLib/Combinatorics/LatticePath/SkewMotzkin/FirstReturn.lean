/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.SkewMotzkin.Basic

/-!
# Five-Way First-Return Decomposition of Skew Motzkin Paths

Arch constructors (`flatCons`, `archUD`, `archUL`, `archULF`), the five-way first-return
equivalence `firstReturnEquiv` (Lu 2017), structural induction `firstReturnInduction`, and
restricted first-return characterizations for `IsSkewDyck`, `IsMotzkin`, and `IsDyck`.

## Main declarations

- `Combinatorics.SkewMotzkinPath.flatCons`, `Combinatorics.SkewMotzkinPath.archUD`,
  `Combinatorics.SkewMotzkinPath.archUL`, `Combinatorics.SkewMotzkinPath.archULF`: first-return
  reassembly constructors on `SkewMotzkinPath`.
- `Combinatorics.SkewMotzkinPath.firstReturnEquiv`,
  `Combinatorics.SkewMotzkinPath.firstReturnCases`,
  `Combinatorics.SkewMotzkinPath.firstReturnInduction`: exact five-way first-return equivalence,
  case analysis, and well-founded induction along path length.
- `Combinatorics.SkewMotzkinPath.isSkewDyck_iff_firstReturn`,
  `Combinatorics.SkewMotzkinPath.isMotzkin_iff_firstReturn`,
  `Combinatorics.SkewMotzkinPath.isDyck_iff_firstReturn`: first-return subclass characterizations.

## References

* Jean-Luc Baril, Sergey Kirgizov, *Lattice paths with a first return decomposition constrained
  by the maximal height of a pattern*, arXiv:2110.02831 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

namespace SkewMotzkinPath

private lemma scanPoints_shift_props (P : SkewMotzkinPath) (δ : ℤ × ℤ) :
    (∀ pt ∈ SkewMotzkinStep.scanPoints δ P.toList, δ.2 ≤ pt.2 ∧
      δ.1 - δ.2 ≤ pt.1 - pt.2 ∧
      pt.1 - pt.2 ≤ δ.1 - δ.2 + (SkewMotzkinStep.endPoint (0, 0) P.toList).1) ∧
    SkewMotzkinStep.endPoint δ P.toList =
      ((SkewMotzkinStep.endPoint (0, 0) P.toList).1 + δ.1, δ.2) ∧
    Disjoint (SkewMotzkinStep.upSegments δ P.toList) (SkewMotzkinStep.leftSegments δ P.toList) := by
  have hδ : (0, 0) + δ = δ := zero_add δ
  refine ⟨fun pt hpt ↦ ?_, ?_,
    (SkewMotzkinStep.disjoint_upSegments_leftSegments_iff δ P.toList).mpr
      P.disjoint_upSegments_leftSegments⟩
  · rw [← hδ, SkewMotzkinStep.scanPoints_add] at hpt
    rcases List.mem_map.mp hpt with ⟨q, hq, rfl⟩
    have hq2 := P.snd_nonneg_of_mem_scanPoints hq
    have hlo := SkewMotzkinStep.sub_le_sub_of_mem_scanPoints hq
    have hhi := SkewMotzkinStep.sub_le_endPoint_sub_of_mem_scanPoints hq
    have hend2 := P.endPoint_snd
    exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · rw [← hδ, SkewMotzkinStep.endPoint_add]
    exact Prod.ext (by dsimp; omega) (by dsimp; rw [P.endPoint_snd, zero_add])

/-- Closure of `IsSkewMotzkinWord` under prepending a `flat` step. -/
theorem isSkewMotzkinWord_flatCons (γ : SkewMotzkinPath) :
    IsSkewMotzkinWord ([.flat] ++ γ.toList) := by
  rw [isSkewMotzkinWord_iff_snd_nonneg]
  rcases scanPoints_shift_props γ (1, 0) with ⟨hpts, hend, hdisj⟩
  refine ⟨fun pt hpt ↦ ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hpt with rfl | hpt'
    · omega
    · exact (hpts pt hpt').1
  · rw [List.singleton_append, SkewMotzkinStep.endPoint_cons]; exact congrArg Prod.snd hend
  · simpa [SkewMotzkinStep.upSegments_cons_ne_up, SkewMotzkinStep.leftSegments_cons_ne_left]
      using hdisj

/-- Prepend an initial `flat` step onto `γ` (`F γ`). -/
@[expose] def flatCons (γ : SkewMotzkinPath) : SkewMotzkinPath :=
  ⟨[.flat] ++ γ.toList, isSkewMotzkinWord_flatCons γ⟩

@[simp, grind =] theorem toList_flatCons (γ : SkewMotzkinPath) :
    (flatCons γ).toList = .flat :: γ.toList := rfl

@[simp, grind =] theorem length_flatCons (γ : SkewMotzkinPath) :
    (flatCons γ).length = γ.length + 1 := by simp [length_def]

@[simp, grind =] theorem semilength_flatCons (γ : SkewMotzkinPath) :
    (flatCons γ).semilength = γ.semilength := by simp [semilength_def]

@[simp] theorem flatCons_ne_zero (γ : SkewMotzkinPath) : flatCons γ ≠ 0 := by
  simp [← toList_ne_nil_iff]

/-- Closure of `IsSkewMotzkinWord` under the `U α D β` arch construction. -/
theorem isSkewMotzkinWord_archUD (α β : SkewMotzkinPath) :
    IsSkewMotzkinWord ([.up] ++ α.toList ++ [.down] ++ β.toList) := by
  rw [isSkewMotzkinWord_iff_snd_nonneg]
  set xα := (SkewMotzkinStep.endPoint (0, 0) α.toList).1
  have hxα : 0 ≤ xα := α.endPoint_fst_nonneg
  rcases scanPoints_shift_props α (1, 1) with ⟨hptsα, hendα, hdisjα⟩
  rcases scanPoints_shift_props β (xα + 2, 0) with ⟨hptsβ, hendβ, hdisjβ⟩
  have hmid : SkewMotzkinStep.endPoint (0, 0) ([.up] ++ α.toList) = (xα + 1, 1) := by
    simpa [SkewMotzkinStep.endPoint_cons] using hendα
  have hmid2 : SkewMotzkinStep.endPoint (0, 0) ([.up] ++ α.toList ++ [.down]) = (xα + 2, 0) := by
    rw [SkewMotzkinStep.endPoint_append, hmid]; simp; omega
  refine ⟨fun pt hpt ↦ ?_, ?_, ?_⟩
  · rw [SkewMotzkinStep.mem_scanPoints_append, hmid2,
      SkewMotzkinStep.mem_scanPoints_append, hmid] at hpt
    rcases hpt with (hpt | hpt) | hpt
    · rcases List.mem_cons.mp hpt with rfl | hpt'
      · omega
      · exact le_trans (by omega) (hptsα pt hpt').1
    · simp only [SkewMotzkinStep.scanPoints_cons, SkewMotzkinStep.scanPoints_nil,
        List.mem_cons] at hpt
      rcases hpt with rfl | hpt
      · omega
      · rcases hpt with rfl | hpt
        · simp [SkewMotzkinStep.dy_down]
        · cases hpt
    · exact (hptsβ pt hpt).1
  · rw [SkewMotzkinStep.endPoint_append, hmid2]; exact congrArg Prod.snd hendβ
  · rw [SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append, hmid2,
      SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append, hmid]
    have hdU : SkewMotzkinStep.upSegments (xα + 1, 1) [.down] = ∅ := rfl
    have hdL : SkewMotzkinStep.leftSegments (xα + 1, 1) [.down] = ∅ := rfl
    have hL0 : SkewMotzkinStep.leftSegments (0, 0) ([.up] ++ α.toList) =
        SkewMotzkinStep.leftSegments (1, 1) α.toList := by
      rw [List.singleton_append, SkewMotzkinStep.leftSegments_cons_ne_left _ (by decide)]; rfl
    have hU0 : SkewMotzkinStep.upSegments (0, 0) ([.up] ++ α.toList) =
        insert s((0, 0), (1, 1)) (SkewMotzkinStep.upSegments (1, 1) α.toList) := rfl
    rw [hdU, hdL, hL0, hU0, Finset.union_empty]
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_empty_right]
    refine ⟨⟨⟨Finset.disjoint_insert_left.mpr ⟨?_, hdisjα⟩,
        SkewMotzkinStep.disjoint_segments_of_ne_base fun p hp q hq heq ↦ by
          have hp' := (hptsβ p hp).2.1; have hq' := (hptsα q hq).2.2
          subst heq; dsimp at hp' hq'; omega⟩, trivial⟩,
      ⟨Finset.disjoint_insert_left.mpr ⟨?_, SkewMotzkinStep.disjoint_segments_of_ne_base
        fun p hp q hq heq ↦ by
          have hp' := (hptsα p hp).2.2; have hq' := (hptsβ q hq).2.1
          subst heq; dsimp at hp' hq'; omega⟩, hdisjβ⟩⟩
    · exact (SkewMotzkinStep.unitDiagSeg_notMem_segments fun h0 ↦ by
        have := (hptsα (0, 0) h0).1; omega).2
    · exact (SkewMotzkinStep.unitDiagSeg_notMem_segments fun h0 ↦ by
        have := (hptsβ (0, 0) h0).2.1; dsimp at this; omega).2

/-- Arch constructor `U α D β` joining two skew Motzkin paths across a `down` first return. -/
@[expose] def archUD (α β : SkewMotzkinPath) : SkewMotzkinPath :=
  ⟨[.up] ++ α.toList ++ [.down] ++ β.toList, isSkewMotzkinWord_archUD α β⟩

@[simp, grind =] theorem toList_archUD (α β : SkewMotzkinPath) :
    (archUD α β).toList = .up :: (α.toList ++ .down :: β.toList) := by simp [archUD]

@[simp, grind =] theorem length_archUD (α β : SkewMotzkinPath) :
    (archUD α β).length = α.length + β.length + 2 := by simp [length_def]; omega

@[simp, grind =] theorem semilength_archUD (α β : SkewMotzkinPath) :
    (archUD α β).semilength = α.semilength + β.semilength + 1 := by
  simp [semilength_def, List.count_append]

@[simp] theorem archUD_ne_zero (α β : SkewMotzkinPath) : archUD α β ≠ 0 := by
  simp [← toList_ne_nil_iff]

/-- Closure of `IsSkewMotzkinWord` under the `U α L` arch construction on nonempty `α`. -/
theorem isSkewMotzkinWord_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    IsSkewMotzkinWord ([.up] ++ α.toList ++ [.left]) := by
  rw [isSkewMotzkinWord_iff_snd_nonneg]
  set xα := (SkewMotzkinStep.endPoint (0, 0) α.toList).1
  have hxα : 1 ≤ xα := α.one_le_endPoint_fst_of_ne_zero hα
  rcases scanPoints_shift_props α (1, 1) with ⟨hptsα, hendα, hdisjα⟩
  have hmid : SkewMotzkinStep.endPoint (0, 0) ([.up] ++ α.toList) = (xα + 1, 1) := by
    simpa [SkewMotzkinStep.endPoint_cons] using hendα
  refine ⟨fun pt hpt ↦ ?_, by rw [SkewMotzkinStep.endPoint_append, hmid]; simp, ?_⟩
  · rw [SkewMotzkinStep.mem_scanPoints_append, hmid] at hpt
    rcases hpt with hpt | hpt
    · rcases List.mem_cons.mp hpt with rfl | hpt'
      · omega
      · exact le_trans (by omega) (hptsα pt hpt').1
    · simp only [SkewMotzkinStep.scanPoints_cons, SkewMotzkinStep.scanPoints_nil,
        List.mem_cons] at hpt
      rcases hpt with rfl | hpt
      · omega
      · rcases hpt with rfl | hpt
        · simp [SkewMotzkinStep.dy_left]
        · cases hpt
  · rw [SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append, hmid]
    have hlU : SkewMotzkinStep.upSegments (xα + 1, 1) [.left] = ∅ := rfl
    have hlL : SkewMotzkinStep.leftSegments (xα + 1, 1) [.left] = {s((xα, 0), (xα + 1, 1))} := by
      rw [SkewMotzkinStep.leftSegments_cons_left, SkewMotzkinStep.leftSegments_nil]
      have hq : (xα + 1 - 1, (1 : ℤ) - 1) = (xα, 0) := Prod.ext (by omega) rfl
      rw [hq, Sym2.eq_swap]; rfl
    have hneL : SkewMotzkinStep.leftSegments (0, 0) ([.up] ++ α.toList) =
        SkewMotzkinStep.leftSegments (1, 1) α.toList := by
      rw [List.singleton_append, SkewMotzkinStep.leftSegments_cons_ne_left _ (by decide)]; rfl
    have hU0 : SkewMotzkinStep.upSegments (0, 0) ([.up] ++ α.toList) =
        insert s((0, 0), (1, 1)) (SkewMotzkinStep.upSegments (1, 1) α.toList) := rfl
    rw [hlU, hlL, hneL, hU0, Finset.union_empty, Finset.disjoint_union_right,
      Finset.disjoint_insert_left, Finset.disjoint_singleton_right]
    refine ⟨⟨?_, hdisjα⟩, ?_⟩
    · exact (SkewMotzkinStep.unitDiagSeg_notMem_segments fun h0 ↦ by
        have := (hptsα (0, 0) h0).1; omega).2
    · rw [Finset.mem_insert, not_or]
      refine ⟨fun heq ↦ ?_, (SkewMotzkinStep.unitDiagSeg_notMem_segments fun hx ↦ by
          have := (hptsα (xα, 0) hx).1; omega).1⟩
      have h1 := congrArg Prod.fst (SkewMotzkinStep.unitDiagSeg_eq_iff.mp heq)
      dsimp at h1; omega

/-- Arch constructor `U α L` closing nonempty `α` with a terminal `left` step. -/
@[expose] def archUL (α : SkewMotzkinPath) (hα : α ≠ 0) : SkewMotzkinPath :=
  ⟨[.up] ++ α.toList ++ [.left], isSkewMotzkinWord_archUL α hα⟩

@[simp, grind =] theorem toList_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    (archUL α hα).toList = .up :: (α.toList ++ [.left]) := by simp [archUL]

@[simp, grind =] theorem length_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    (archUL α hα).length = α.length + 2 := by simp [length_def]

@[simp, grind =] theorem semilength_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    (archUL α hα).semilength = α.semilength + 1 := by simp [semilength_def, List.count_append]

@[simp] theorem archUL_ne_zero (α : SkewMotzkinPath) (hα : α ≠ 0) : archUL α hα ≠ 0 := by
  simp [← toList_ne_nil_iff]

/-- Closure of `IsSkewMotzkinWord` under the `U α L F γ` arch construction on nonempty `α`. -/
theorem isSkewMotzkinWord_archULF (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) :
    IsSkewMotzkinWord ([.up] ++ α.toList ++ [.left, .flat] ++ γ.toList) := by
  rw [isSkewMotzkinWord_iff_snd_nonneg]
  set xα := (SkewMotzkinStep.endPoint (0, 0) α.toList).1
  have hxα : 1 ≤ xα := α.one_le_endPoint_fst_of_ne_zero hα
  have hUL := isSkewMotzkinWord_archUL α hα
  rcases scanPoints_shift_props α (1, 1) with ⟨hptsα, hendα, _⟩
  rcases scanPoints_shift_props γ (xα + 1, 0) with ⟨hptsγ, hendγ, hdisjγ⟩
  have hw_eq : [.up] ++ α.toList ++ [.left, .flat] ++ γ.toList =
      ([.up] ++ α.toList ++ [.left]) ++ ([.flat] ++ γ.toList) := by simp [List.append_assoc]
  have hmid : SkewMotzkinStep.endPoint (0, 0) ([.up] ++ α.toList) = (xα + 1, 1) := by
    simpa [SkewMotzkinStep.endPoint_cons] using hendα
  have hendUL : SkewMotzkinStep.endPoint (0, 0) ([.up] ++ α.toList ++ [.left]) = (xα, 0) := by
    rw [SkewMotzkinStep.endPoint_append, hmid]; simp
  rw [hw_eq]
  refine ⟨fun pt hpt ↦ ?_, ?_, ?_⟩
  · rw [SkewMotzkinStep.mem_scanPoints_append, hendUL] at hpt
    rcases hpt with hpt | hpt
    · exact (hUL.1 pt hpt).2
    · rcases List.mem_cons.mp hpt with rfl | hpt'
      · omega
      · exact (hptsγ pt hpt').1
  · rw [SkewMotzkinStep.endPoint_append, hendUL, List.singleton_append,
      SkewMotzkinStep.endPoint_cons]
    exact congrArg Prod.snd hendγ
  · have heU0 : SkewMotzkinStep.upSegments (xα, 0) ([.flat] ++ γ.toList) =
        SkewMotzkinStep.upSegments (xα + 1, 0) γ.toList := by
      rw [List.singleton_append, SkewMotzkinStep.upSegments_cons_ne_up _ (by decide)]; rfl
    have heL0 : SkewMotzkinStep.leftSegments (xα, 0) ([.flat] ++ γ.toList) =
        SkewMotzkinStep.leftSegments (xα + 1, 0) γ.toList := by
      rw [List.singleton_append, SkewMotzkinStep.leftSegments_cons_ne_left _ (by decide)]; rfl
    rw [SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append, hendUL,
      heU0, heL0, Finset.disjoint_union_left, Finset.disjoint_union_right]
    refine ⟨⟨hUL.2.2, ?_⟩, Finset.disjoint_union_right.mpr ⟨?_, hdisjγ⟩⟩
    · refine Finset.disjoint_left.mpr fun e heU heL ↦ ?_
      rw [SkewMotzkinStep.upSegments_append, hmid] at heU
      have hlU : SkewMotzkinStep.upSegments (xα + 1, 1) [.left] = ∅ := rfl
      have hU0 : SkewMotzkinStep.upSegments (0, 0) ([.up] ++ α.toList) =
          insert s((0, 0), (1, 1)) (SkewMotzkinStep.upSegments (1, 1) α.toList) := rfl
      rw [hlU, Finset.union_empty, hU0, Finset.mem_insert] at heU
      rcases SkewMotzkinStep.exists_base_of_mem_segments (Or.inr heL) with ⟨q, hq, rfl⟩
      have hq' := (hptsγ q hq).2.1
      rcases heU with heq | heU'
      · have := SkewMotzkinStep.unitDiagSeg_eq_iff.mp heq; subst this; dsimp at hq'; omega
      · rcases SkewMotzkinStep.exists_base_of_mem_segments (Or.inl heU') with ⟨p, hp, heq⟩
        have hp' := (hptsα p hp).2.2
        have := SkewMotzkinStep.unitDiagSeg_eq_iff.mp heq; subst this; dsimp at hp' hq'; omega
    · refine Finset.disjoint_left.mpr fun e heU heL ↦ ?_
      have hneL : SkewMotzkinStep.leftSegments (0, 0) ([.up] ++ α.toList) =
          SkewMotzkinStep.leftSegments (1, 1) α.toList := by
        rw [List.singleton_append, SkewMotzkinStep.leftSegments_cons_ne_left _ (by decide)]; rfl
      rw [SkewMotzkinStep.leftSegments_append, hmid, hneL,
        SkewMotzkinStep.leftSegments_cons_left, SkewMotzkinStep.leftSegments_nil] at heL
      rcases SkewMotzkinStep.exists_base_of_mem_segments (Or.inl heU) with ⟨p, hp, rfl⟩
      have hp' := (hptsγ p hp).2.1
      rcases Finset.mem_union.mp heL with heL' | heL'
      · rcases SkewMotzkinStep.exists_base_of_mem_segments (Or.inr heL') with ⟨q, hq, heq⟩
        have hq' := (hptsα q hq).2.2
        have := SkewMotzkinStep.unitDiagSeg_eq_iff.mp heq; subst this; dsimp at hp' hq'; omega
      · rcases Finset.mem_insert.mp heL' with heq | he0
        · have hswap : s((xα + 1, (1 : ℤ)), ((xα + 1, (1 : ℤ)).1 - 1, (xα + 1, (1 : ℤ)).2 - 1)) =
              s((xα, (0 : ℤ)), ((xα, (0 : ℤ)).1 + 1, (xα, (0 : ℤ)).2 + 1)) := by
            have hq : ((xα + 1, (1 : ℤ)).1 - 1, (xα + 1, (1 : ℤ)).2 - 1) = (xα, 0) :=
              Prod.ext (by omega) rfl
            rw [hq, Sym2.eq_swap]; rfl
          have h1 := SkewMotzkinStep.unitDiagSeg_eq_iff.mp (heq.trans hswap)
          have := (hptsγ (xα, 0) (h1 ▸ hp)).2.1; dsimp at this; omega
        · cases Finset.notMem_empty _ he0

/-- Arch constructor `U α L F γ` closing nonempty `α` with `left, flat` and tail `γ`. -/
@[expose]
def archULF (α : SkewMotzkinPath) (hα : α ≠ 0) (γ : SkewMotzkinPath) : SkewMotzkinPath :=
  ⟨[.up] ++ α.toList ++ [.left, .flat] ++ γ.toList, isSkewMotzkinWord_archULF α hα γ⟩

@[simp, grind =] theorem toList_archULF (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) :
    (archULF α hα γ).toList = .up :: (α.toList ++ .left :: .flat :: γ.toList) := by simp [archULF]

@[simp, grind =] theorem length_archULF (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) :
    (archULF α hα γ).length = α.length + γ.length + 3 := by simp [length_def]; omega

@[simp, grind =] theorem semilength_archULF (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) :
    (archULF α hα γ).semilength = α.semilength + γ.semilength + 1 := by
  simp [semilength_def, List.count_append]

@[simp] theorem archULF_ne_zero (α : SkewMotzkinPath) (hα : α ≠ 0) (γ : SkewMotzkinPath) :
    archULF α hα γ ≠ 0 := by simp [← toList_ne_nil_iff]

private lemma subword_isSkewMotzkinWord {p₀ : ℤ × ℤ} {w : List SkewMotzkinStep}
    (hpts : ∀ pt ∈ SkewMotzkinStep.scanPoints p₀ w, p₀.2 ≤ pt.2)
    (hend : (SkewMotzkinStep.endPoint p₀ w).2 = p₀.2)
    (hdisj : Disjoint (SkewMotzkinStep.upSegments p₀ w) (SkewMotzkinStep.leftSegments p₀ w)) :
    IsSkewMotzkinWord w := by
  rw [isSkewMotzkinWord_iff_snd_nonneg]
  have h0 : (0, 0) + p₀ = p₀ := zero_add p₀
  refine ⟨fun q hq ↦ ?_, ?_, (SkewMotzkinStep.disjoint_upSegments_leftSegments_iff p₀ w).mp hdisj⟩
  · have hmem : q + p₀ ∈ SkewMotzkinStep.scanPoints p₀ w := by
      rw [← h0, SkewMotzkinStep.scanPoints_add]; exact List.mem_map.mpr ⟨q, hq, by rw [h0]⟩
    have := hpts (q + p₀) hmem; dsimp at this; omega
  · rw [← h0, SkewMotzkinStep.endPoint_add] at hend; dsimp at hend; omega

/-- Extraction of the elevated arch and remainder at the first return to ordinate `0` after an
initial `up` step. -/
theorem up_arch_extract (tail : List SkewMotzkinStep)
    (hw : IsSkewMotzkinWord (.up :: tail)) :
    let m := (SkewMotzkinStep.scanPoints (1, 1) tail).findIdx fun pt ↦ decide (pt.2 = 0)
    let k := m - 1
    ∃ (hk : k < tail.length),
      IsSkewMotzkinWord (tail.take k) ∧
      ((tail[k]'hk = .down ∧ IsSkewMotzkinWord (tail.drop (k + 1))) ∨
        (tail[k]'hk = .left ∧ tail.take k ≠ [] ∧
          (tail.drop (k + 1) = [] ∨
            ∃ γ, tail.drop (k + 1) = .flat :: γ ∧ IsSkewMotzkinWord γ))) := by
  intro m k
  set pts := SkewMotzkinStep.scanPoints (1, 1) tail
  have hpts_nonneg : ∀ pt ∈ pts, 0 ≤ pt.2 := fun pt hpt ↦
    (hw.1 pt (List.mem_cons_of_mem _ hpt)).2
  have hend0 : (SkewMotzkinStep.endPoint (1, 1) tail).2 = 0 := hw.2.1
  have hm_lt : m < pts.length := List.findIdx_lt_length_of_exists
    ⟨SkewMotzkinStep.endPoint (1, 1) tail, SkewMotzkinStep.endPoint_mem_scanPoints _ _,
      by simp [hend0]⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0 : decide (pts[m].2 = 0) = true := List.findIdx_getElem (w := hm_lt)
    have hm0' : pts[0].2 = 0 := by
      have : pts[0] = pts[m] := by congr 1; exact hm_eq.symm
      rw [this]; simpa using h0
    rw [SkewMotzkinStep.getElem_scanPoints_zero] at hm0'; simp at hm0'
  have hk_eq : k + 1 = m := by omega
  have hk : k < tail.length := by simp only [pts, SkewMotzkinStep.length_scanPoints] at hm_lt; omega
  have hsplit : tail = tail.take k ++ tail[k] :: tail.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k tail, List.drop_eq_getElem_cons hk]
  have hlen_take : (tail.take k).length = k := List.length_take_of_le hk.le
  have hall1 : ∀ j (hj : j ≤ k), 1 ≤ (pts[j]'(by simp [pts]; omega)).2 := fun j hj ↦ by
    have hne : decide (pts[j].2 = 0) = false := List.not_of_lt_findIdx (by omega : j < m)
    have hnn := hpts_nonneg pts[j] (List.getElem_mem _)
    simp only [decide_eq_false_iff_not] at hne; omega
  have hm_zero : (pts[k + 1]'(by simp [pts]; omega)).2 = 0 := by
    have h0 : decide (pts[m].2 = 0) = true := List.findIdx_getElem (w := hm_lt)
    have : pts[k + 1].2 = pts[m].2 := congrArg Prod.snd (by congr 1)
    simp only [decide_eq_true_eq] at h0; omega
  have hstep := SkewMotzkinStep.getElem_scanPoints_succ (1, 1) tail hk
  have hpk1 : (pts[k]'(by simp [pts]; omega)).2 = 1 := by
    have h1 := hall1 k le_rfl
    have hdy : -1 ≤ (tail[k]'hk).dy := by cases tail[k]'hk <;> decide
    have h2 := congrArg Prod.snd hstep
    change (pts[k + 1]'(by simp [pts]; omega)).2 =
      (pts[k]'(by simp [pts]; omega)).2 + (tail[k]'hk).dy at h2
    omega
  have hsk_dy : (tail[k]'hk).dy = -1 := by
    have h2 := congrArg Prod.snd hstep
    change (pts[k + 1]'(by simp [pts]; omega)).2 =
      (pts[k]'(by simp [pts]; omega)).2 + (tail[k]'hk).dy at h2
    omega
  refine ⟨hk, ?_, ?_⟩
  · refine subword_isSkewMotzkinWord (p₀ := (1, 1)) (fun pt hpt ↦ ?_) ?_ ?_
    · rcases List.mem_iff_getElem.mp hpt with ⟨j, hj, rfl⟩
      simp only [SkewMotzkinStep.length_scanPoints, hlen_take] at hj
      have heq := SkewMotzkinStep.getElem_scanPoints_append_left (1, 1) (tail.take k)
        (tail[k] :: tail.drop (k + 1)) (i := j) (by omega)
      simp_rw [← hsplit] at heq; rw [← heq]; exact hall1 j (by omega)
    · have heq := SkewMotzkinStep.getElem_scanPoints_append_left (1, 1) (tail.take k)
        (tail[k] :: tail.drop (k + 1)) (i := (tail.take k).length) le_rfl
      simp_rw [← hsplit] at heq; rw [SkewMotzkinStep.getElem_scanPoints_length] at heq
      rw [← heq]; simp_rw [hlen_take]; exact hpk1
    · have hdisj := hw.2.2
      rw [SkewMotzkinStep.upSegments_cons_up, SkewMotzkinStep.leftSegments_cons_ne_left _
        (by decide)] at hdisj
      conv_lhs at hdisj => rhs; rw [hsplit]
      conv_rhs at hdisj => rw [hsplit]
      rw [SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append] at hdisj
      exact hdisj.mono (Finset.subset_union_left.trans (Finset.subset_insert _ _))
        Finset.subset_union_left
  · set prem := SkewMotzkinStep.endPoint (1, 1) (tail.take k ++ [tail[k]'hk])
    have hsplit2 : tail = (tail.take k ++ [tail[k]'hk]) ++ tail.drop (k + 1) := by
      have := hsplit; simpa only [List.cons_append, List.nil_append, List.append_assoc] using this
    have hprem2 : prem.2 = 0 := by
      have heq := SkewMotzkinStep.getElem_scanPoints_append_right (1, 1)
        (tail.take k ++ [tail[k]'hk]) (tail.drop (k + 1)) (j := 0) (Nat.zero_le _)
      simp_rw [← hsplit2] at heq; rw [SkewMotzkinStep.getElem_scanPoints_zero] at heq
      have hlen2 : (tail.take k ++ [tail[k]'hk]).length = k + 1 := by
        rw [List.length_append, List.length_singleton, hlen_take]
      have heq' : (SkewMotzkinStep.scanPoints (1, 1) tail)[k + 1]'(by
          simp only [SkewMotzkinStep.length_scanPoints]; omega) = prem := by
        calc (SkewMotzkinStep.scanPoints (1, 1) tail)[k + 1]'(by
                simp only [SkewMotzkinStep.length_scanPoints]; omega)
            = (SkewMotzkinStep.scanPoints (1, 1) tail)[(tail.take k ++ [tail[k]'hk]).length + 0]'(by
                rw [hlen2]; simp only [SkewMotzkinStep.length_scanPoints]; omega) := by
              congr 1; omega
          _ = prem := heq
      exact (congrArg Prod.snd heq').symm.trans hm_zero
    have hrem_sm : IsSkewMotzkinWord (tail.drop (k + 1)) := by
      refine subword_isSkewMotzkinWord (p₀ := prem) (fun pt hpt ↦ ?_) ?_ ?_
      · rw [hprem2]; refine hpts_nonneg pt ?_
        change pt ∈ SkewMotzkinStep.scanPoints (1, 1) tail
        rw [hsplit2, SkewMotzkinStep.mem_scanPoints_append]; exact Or.inr hpt
      · rw [hprem2, ← hend0]; conv_rhs => rw [hsplit2]; rw [SkewMotzkinStep.endPoint_append]
      · have hdisj := hw.2.2
        rw [SkewMotzkinStep.upSegments_cons_up, SkewMotzkinStep.leftSegments_cons_ne_left _
          (by decide)] at hdisj
        conv_lhs at hdisj => rhs; rw [hsplit2]
        conv_rhs at hdisj => rw [hsplit2]
        rw [SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append] at hdisj
        exact hdisj.mono (Finset.subset_union_right.trans (Finset.subset_insert _ _))
          Finset.subset_union_right
    rcases (SkewMotzkinStep.dy_eq_neg_one_iff (tail[k]'hk)).mp hsk_dy with hdown | hleft
    · exact Or.inl ⟨hdown, hrem_sm⟩
    · refine Or.inr ⟨hleft, fun hnil ↦ ?_, ?_⟩
      · have hk0 : k = 0 := by have := congrArg List.length hnil; rwa [hlen_take] at this
        have hdisj := hw.2.2
        rw [SkewMotzkinStep.upSegments_cons_up, SkewMotzkinStep.leftSegments_cons_ne_left _
          (by decide)] at hdisj
        have hsplit0 : tail = tail[0] :: tail.drop 1 := by simpa [hk0] using hsplit
        conv_rhs at hdisj => rw [hsplit0]
        have hleft0 : tail[0]'(by omega) = .left := by simp [← hk0, hleft]
        rw [hleft0, SkewMotzkinStep.leftSegments_cons_left] at hdisj
        have hswap : s(((1 : ℤ), (1 : ℤ)), (1 - 1, 1 - 1)) = s((0, 0), (1, 1)) := by
          rw [show ((1 : ℤ) - 1, (1 : ℤ) - 1) = (0, 0) from rfl, Sym2.eq_swap]
        exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
          (hswap ▸ Finset.mem_insert_self _ _)
      · rcases hrem : tail.drop (k + 1) with _ | ⟨t₀, γ⟩
        · exact Or.inl rfl
        · right
          cases t₀ with
          | flat =>
            refine ⟨γ, rfl, subword_isSkewMotzkinWord (p₀ := (1, 0)) (fun pt hpt ↦ ?_) ?_ ?_⟩
            · rw [hrem] at hrem_sm; exact (hrem_sm.1 pt (List.mem_cons_of_mem _ hpt)).2
            · rw [hrem] at hrem_sm; exact hrem_sm.2.1
            · rw [hrem] at hrem_sm
              simpa [SkewMotzkinStep.upSegments_cons_ne_up,
                SkewMotzkinStep.leftSegments_cons_ne_left] using hrem_sm.2.2
          | down =>
            rw [hrem] at hrem_sm
            have := (hrem_sm.1 (1, -1)
              (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))).2; omega
          | left =>
            rw [hrem] at hrem_sm
            have := (hrem_sm.1 (-1, -1)
              (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))).2; omega
          | up =>
            exfalso
            have hdisj := hw.2.2
            conv_lhs at hdisj => rhs; rw [hsplit]
            conv_rhs at hdisj => rhs; rw [hsplit]
            rw [hleft, hrem] at hdisj
            set q := SkewMotzkinStep.endPoint (1, 1) (tail.take k)
            have hLU : SkewMotzkinStep.up :: (tail.take k ++ .left :: .up :: γ) =
                (.up :: tail.take k) ++ (.left :: .up :: γ) := rfl
            rw [hLU, SkewMotzkinStep.upSegments_append, SkewMotzkinStep.leftSegments_append]
              at hdisj
            have hq_eq : SkewMotzkinStep.endPoint (0, 0) (.up :: tail.take k) = q := rfl
            rw [hq_eq, SkewMotzkinStep.upSegments_cons_up,
              SkewMotzkinStep.leftSegments_cons_left] at hdisj
            have hswap : s((q.1 + -1, q.2 + -1), (q.1 + -1 + 1, q.2 + -1 + 1)) =
                s(q, (q.1 - 1, q.2 - 1)) := by
              have h1 : (q.1 + -1 + 1, q.2 + -1 + 1) = q := Prod.ext (by omega) (by omega)
              have h2 : (q.1 + -1, q.2 + -1) = (q.1 - 1, q.2 - 1) := Prod.ext (by omega) (by omega)
              rw [h1, h2, Sym2.eq_swap]
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_union_right _ (hswap ▸ Finset.mem_insert_self _ _))
              (Finset.mem_union_right _ (Finset.mem_insert_self _ _))

private lemma findIdx_arch_tail (α : SkewMotzkinPath) (s : SkewMotzkinStep)
    (hs : s.dy = -1) (rem : List SkewMotzkinStep) :
    (SkewMotzkinStep.scanPoints (1, 1) (α.toList ++ s :: rem)).findIdx
      (fun pt ↦ decide (pt.2 = 0)) = α.length + 1 := by
  rcases scanPoints_shift_props α (1, 1) with ⟨hptsα, hendα, _⟩
  rw [List.findIdx_eq (by simp [length_def])]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have heq := SkewMotzkinStep.getElem_scanPoints_append_right (1, 1) α.toList (s :: rem)
      (j := 1) (by simp)
    simp only [SkewMotzkinStep.scanPoints_cons, List.getElem_cons_succ,
      SkewMotzkinStep.getElem_scanPoints_zero, hendα] at heq
    have hlen : α.toList.length + 1 = α.length + 1 := rfl
    simp_rw [← hlen]; rw [heq]; simp [hs]
  · have heq := SkewMotzkinStep.getElem_scanPoints_append_left (1, 1) α.toList (s :: rem)
      (i := j) (by rw [← length_def]; omega)
    rw [heq]
    have hmem : (SkewMotzkinStep.scanPoints (1, 1) α.toList)[j]'(by
        simp only [SkewMotzkinStep.length_scanPoints]; rw [← length_def]; omega) ∈
        SkewMotzkinStep.scanPoints (1, 1) α.toList := List.getElem_mem _
    have h1 := (hptsα _ hmem).1; simp only [decide_eq_false_iff_not]; omega

/-- Abbreviated codomain of the five-way first-return decomposition equivalence. -/
abbrev FirstReturnSum : Type :=
  Unit ⊕ SkewMotzkinPath ⊕ (SkewMotzkinPath × SkewMotzkinPath) ⊕
    {α : SkewMotzkinPath // α ≠ 0} ⊕ ({α : SkewMotzkinPath // α ≠ 0} × SkewMotzkinPath)

/-- Computable forward decomposition of a skew Motzkin path into its five first-return cases. -/
def firstReturnSplit (P : SkewMotzkinPath) : FirstReturnSum :=
  match hlist : P.toList with
  | [] => Sum.inl ()
  | .flat :: tail =>
    Sum.inr (Sum.inl ⟨tail, by
      have hw := hlist ▸ P.isSkewMotzkin
      exact subword_isSkewMotzkinWord (p₀ := (1, 0))
        (fun pt hpt ↦ (hw.1 pt (List.mem_cons_of_mem _ hpt)).2) hw.2.1
        (by simpa [SkewMotzkinStep.upSegments_cons_ne_up, SkewMotzkinStep.leftSegments_cons_ne_left]
          using hw.2.2)⟩)
  | .down :: _ =>
    False.elim (by
      have hw := hlist ▸ P.isSkewMotzkin
      have := (hw.1 (1, -1) (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))).2
      omega)
  | .left :: _ =>
    False.elim (by
      have hw := hlist ▸ P.isSkewMotzkin
      have := (hw.1 (-1, -1) (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))).2
      omega)
  | .up :: tail =>
    let m := (SkewMotzkinStep.scanPoints (1, 1) tail).findIdx fun pt ↦ decide (pt.2 = 0)
    let k := m - 1
    have hex := up_arch_extract tail (hlist ▸ P.isSkewMotzkin)
    let α : SkewMotzkinPath := ⟨tail.take k, hex.2.1⟩
    match hs : tail[k]'hex.1 with
    | .down =>
      have hβ : IsSkewMotzkinWord (tail.drop (k + 1)) := by
        rcases hex.2.2 with ⟨_, hb⟩ | ⟨hl, _⟩
        · exact hb
        · rw [hs] at hl; cases hl
      Sum.inr (Sum.inr (Sum.inl (α, ⟨tail.drop (k + 1), hβ⟩)))
    | .left =>
      have hα : α ≠ 0 := by
        rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, hne, _⟩
        · rw [hs] at hd; cases hd
        · exact (toList_ne_nil_iff α).mp hne
      match hrem : tail.drop (k + 1) with
      | [] => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨α, hα⟩)))
      | .flat :: γ_list =>
        have hγ : IsSkewMotzkinWord γ_list := by
          rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, _, hnil | ⟨γ', hγ_eq, hγ_sm⟩⟩
          · rw [hs] at hd; cases hd
          · rw [hrem] at hnil; simp at hnil
          · rw [hrem] at hγ_eq; injection hγ_eq with _ htl; exact htl ▸ hγ_sm
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨α, hα⟩, ⟨γ_list, hγ⟩))))
      | .up :: _ => False.elim (by
          rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, _, hnil | ⟨_, hγ_eq, _⟩⟩
          · rw [hs] at hd; cases hd
          · rw [hrem] at hnil; simp at hnil
          · rw [hrem] at hγ_eq; simp at hγ_eq)
      | .down :: _ => False.elim (by
          rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, _, hnil | ⟨_, hγ_eq, _⟩⟩
          · rw [hs] at hd; cases hd
          · rw [hrem] at hnil; simp at hnil
          · rw [hrem] at hγ_eq; simp at hγ_eq)
      | .left :: _ => False.elim (by
          rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, _, hnil | ⟨_, hγ_eq, _⟩⟩
          · rw [hs] at hd; cases hd
          · rw [hrem] at hnil; simp at hnil
          · rw [hrem] at hγ_eq; simp at hγ_eq)
    | .up => False.elim (by
        rcases hex.2.2 with ⟨hd, _⟩ | ⟨hl, _⟩
        · rw [hs] at hd; cases hd
        · rw [hs] at hl; cases hl)
    | .flat => False.elim (by
        rcases hex.2.2 with ⟨hd, _⟩ | ⟨hl, _⟩
        · rw [hs] at hd; cases hd
        · rw [hs] at hl; cases hl)

/-- Inverse reassembly map for the five-way first-return decomposition. -/
@[expose] def firstReturnJoin : FirstReturnSum → SkewMotzkinPath
  | Sum.inl () => 0
  | Sum.inr (Sum.inl γ) => flatCons γ
  | Sum.inr (Sum.inr (Sum.inl (α, β))) => archUD α β
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl α))) => archUL α.val α.property
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ)))) => archULF α.val α.property γ

private lemma firstReturnSplit_arch_down {tail : List SkewMotzkinStep}
    (hw : IsSkewMotzkinWord (.up :: tail)) {k : ℕ}
    (hk : (SkewMotzkinStep.scanPoints (1, 1) tail).findIdx
      (fun pt ↦ decide (pt.2 = 0)) - 1 = k)
    (hk_lt : k < tail.length) (hgk : tail[k]'hk_lt = .down) :
    ∃ hα hβ, firstReturnSplit ⟨.up :: tail, hw⟩ =
      Sum.inr (Sum.inr (Sum.inl (⟨tail.take k, hα⟩, ⟨tail.drop (k + 1), hβ⟩))) := by
  have hex := up_arch_extract tail hw
  have hβ : IsSkewMotzkinWord (tail.drop (k + 1)) := by
    rcases hex.2.2 with ⟨_, hb⟩ | ⟨hl, _⟩
    · simpa only [hk] using hb
    · simp only [hk] at hl; rw [hgk] at hl; cases hl
  refine ⟨hk ▸ hex.2.1, hβ, ?_⟩
  rw [firstReturnSplit]; dsimp only
  split <;> rename_i hs
  · simp only [hk]
  all_goals simp only [hk] at hs; rw [hgk] at hs; cases hs

private lemma firstReturnSplit_arch_left_nil {tail : List SkewMotzkinStep}
    (hw : IsSkewMotzkinWord (.up :: tail)) {k : ℕ}
    (hk : (SkewMotzkinStep.scanPoints (1, 1) tail).findIdx
      (fun pt ↦ decide (pt.2 = 0)) - 1 = k)
    (hk_lt : k < tail.length) (hgk : tail[k]'hk_lt = .left) (hdrop : tail.drop (k + 1) = []) :
    ∃ (hα : IsSkewMotzkinWord (tail.take k)) (hne : (⟨tail.take k, hα⟩ : SkewMotzkinPath) ≠ 0),
      firstReturnSplit ⟨.up :: tail, hw⟩ = Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, hne⟩))) := by
  have hex := up_arch_extract tail hw
  have hne : (⟨tail.take k, hk ▸ hex.2.1⟩ : SkewMotzkinPath) ≠ 0 := by
    rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, hne', _⟩
    · simp only [hk] at hd; rw [hgk] at hd; cases hd
    · exact (toList_ne_nil_iff _).mp (hk ▸ hne')
  refine ⟨hk ▸ hex.2.1, hne, ?_⟩
  rw [firstReturnSplit]; dsimp only
  split <;> rename_i hs
  · simp only [hk] at hs; rw [hgk] at hs; cases hs
  · split <;> rename_i hrem
    · simp only [hk]
    all_goals simp only [hk, hdrop] at hrem; cases hrem
  all_goals simp only [hk] at hs; rw [hgk] at hs; cases hs

private lemma firstReturnSplit_arch_left_flat {tail : List SkewMotzkinStep}
    (hw : IsSkewMotzkinWord (.up :: tail)) {k : ℕ}
    (hk : (SkewMotzkinStep.scanPoints (1, 1) tail).findIdx
      (fun pt ↦ decide (pt.2 = 0)) - 1 = k)
    (hk_lt : k < tail.length) (hgk : tail[k]'hk_lt = .left)
    {γ : List SkewMotzkinStep} (hdrop : tail.drop (k + 1) = .flat :: γ) :
    ∃ (hα : IsSkewMotzkinWord (tail.take k))
      (hne : (⟨tail.take k, hα⟩ : SkewMotzkinPath) ≠ 0) (hγ : IsSkewMotzkinWord γ),
      firstReturnSplit ⟨.up :: tail, hw⟩ =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨_, hne⟩, ⟨γ, hγ⟩)))) := by
  have hex := up_arch_extract tail hw
  have hne : (⟨tail.take k, hk ▸ hex.2.1⟩ : SkewMotzkinPath) ≠ 0 := by
    rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, hne', _⟩
    · simp only [hk] at hd; rw [hgk] at hd; cases hd
    · exact (toList_ne_nil_iff _).mp (hk ▸ hne')
  have hγ : IsSkewMotzkinWord γ := by
    rcases hex.2.2 with ⟨hd, _⟩ | ⟨_, _, hnil | ⟨γ', hγ_eq, hγ_sm⟩⟩
    · simp only [hk] at hd; rw [hgk] at hd; cases hd
    · rw [hk, hdrop] at hnil; cases hnil
    · rw [hk, hdrop] at hγ_eq; injection hγ_eq with _ htl; exact htl ▸ hγ_sm
  refine ⟨hk ▸ hex.2.1, hne, hγ, ?_⟩
  rw [firstReturnSplit]; dsimp only
  split <;> rename_i hs
  · simp only [hk] at hs; rw [hgk] at hs; cases hs
  · split <;> rename_i hrem
    · simp only [hk, hdrop] at hrem; cases hrem
    · simp only [hk, hdrop] at hrem; injection hrem with _ htl; simp only [hk, htl]
    all_goals simp only [hk, hdrop] at hrem; cases hrem
  all_goals simp only [hk] at hs; rw [hgk] at hs; cases hs

/-- Left-inverse identity for `firstReturnSplit` and `firstReturnJoin`. -/
theorem firstReturnJoin_split (P : SkewMotzkinPath) :
    firstReturnJoin (firstReturnSplit P) = P := by
  ext1
  have haux : ∀ (w : List SkewMotzkinStep) (hw : IsSkewMotzkinWord w),
      (firstReturnJoin (firstReturnSplit ⟨w, hw⟩)).toList = w := by
    intro w hw; cases w with
    | nil => simp [firstReturnSplit, firstReturnJoin]
    | cons s₀ tail =>
      cases s₀ with
      | flat => simp [firstReturnSplit, firstReturnJoin]
      | down =>
        have := (hw.1 (1, -1) (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))).2
        omega
      | left =>
        have := (hw.1 (-1, -1) (List.mem_cons_of_mem _ (SkewMotzkinStep.self_mem_scanPoints _ _))).2
        omega
      | up =>
        set m := (SkewMotzkinStep.scanPoints (1, 1) tail).findIdx fun pt ↦ decide (pt.2 = 0)
        set k := m - 1
        have hex := up_arch_extract tail hw
        have hsplit : tail.take k ++ tail[k]'hex.1 :: tail.drop (k + 1) = tail := by
          rw [← List.drop_eq_getElem_cons hex.1, List.take_append_drop]
        rcases hex.2.2 with ⟨hd, _⟩ | ⟨hl, _, hrem_cases⟩
        · rcases firstReturnSplit_arch_down hw rfl hex.1 hd with ⟨hα', hβ', hres⟩
          rw [hres, firstReturnJoin, toList_archUD]; congr 1; conv_rhs => rw [← hsplit, hd]
        · rcases hrem_cases with hnil | ⟨γ_l, hγ_eq, _⟩
          · rcases firstReturnSplit_arch_left_nil hw rfl hex.1 hl hnil with ⟨hα', hne', hres⟩
            rw [hres, firstReturnJoin, toList_archUL]
            congr 1; conv_rhs => rw [← hsplit, hl, hnil]
          · rcases firstReturnSplit_arch_left_flat hw rfl hex.1 hl hγ_eq with
              ⟨hα', hne', hγ', hres⟩
            rw [hres, firstReturnJoin, toList_archULF]
            congr 1; conv_rhs => rw [← hsplit, hl, hγ_eq]
  exact haux P.toList P.isSkewMotzkin

/-- Right-inverse identity for `firstReturnSplit` and `firstReturnJoin`. -/
theorem firstReturnSplit_join (x : FirstReturnSum) :
    firstReturnSplit (firstReturnJoin x) = x := by
  rcases x with u | γ | ⟨α, β⟩ | ⟨α, hα⟩ | ⟨⟨α, hα⟩, γ⟩
  · cases u; decide
  · simp [firstReturnJoin, firstReturnSplit]
  · have hidx := findIdx_arch_tail α .down rfl β.toList
    have hk : (SkewMotzkinStep.scanPoints (1, 1) (α.toList ++ .down :: β.toList)).findIdx
        (fun pt ↦ decide (pt.2 = 0)) - 1 = α.length := by rw [hidx]; rfl
    have heq : (archUD α β : SkewMotzkinPath) =
        ⟨.up :: (α.toList ++ .down :: β.toList), by simpa using (archUD α β).isSkewMotzkin⟩ := by
      ext1; simp
    rcases firstReturnSplit_arch_down (by simpa using (archUD α β).isSkewMotzkin) hk
        (by simp [length_def]) (by simp [length_def]) with ⟨hα', hβ', hres⟩
    rw [firstReturnJoin, heq, hres]
    have hd : (α.toList ++ .down :: β.toList).drop (α.toList.length + 1) = β.toList := by
      have : α.toList ++ .down :: β.toList = (α.toList ++ [.down]) ++ β.toList := by simp
      rw [this, List.drop_left' (by simp)]
    simp only [length_def, List.take_left]
    exact congrArg (fun p ↦ Sum.inr (Sum.inr (Sum.inl p))) (Prod.ext rfl (SkewMotzkinPath.ext hd))
  · have hidx := findIdx_arch_tail α .left rfl []
    have hk : (SkewMotzkinStep.scanPoints (1, 1) (α.toList ++ [.left])).findIdx
        (fun pt ↦ decide (pt.2 = 0)) - 1 = α.length := by rw [hidx]; rfl
    have heq : (archUL α hα : SkewMotzkinPath) =
        ⟨.up :: (α.toList ++ [.left]), by simpa using (archUL α hα).isSkewMotzkin⟩ := by
      ext1; simp
    rcases firstReturnSplit_arch_left_nil (by simpa using (archUL α hα).isSkewMotzkin) hk
        (by simp [length_def]) (by simp [length_def]) (by simp [length_def]) with ⟨_, _, hres⟩
    rw [firstReturnJoin, heq, hres]; simp only [length_def, List.take_left]
  · have hidx := findIdx_arch_tail α .left rfl (.flat :: γ.toList)
    have hk : (SkewMotzkinStep.scanPoints (1, 1) (α.toList ++ .left :: .flat :: γ.toList)).findIdx
        (fun pt ↦ decide (pt.2 = 0)) - 1 = α.length := by rw [hidx]; rfl
    have heq : (archULF α hα γ : SkewMotzkinPath) =
        ⟨.up :: (α.toList ++ .left :: .flat :: γ.toList),
          by simpa using (archULF α hα γ).isSkewMotzkin⟩ := by ext1; simp
    have hd : (α.toList ++ .left :: .flat :: γ.toList).drop (α.toList.length + 1) =
        .flat :: γ.toList := by
      have : α.toList ++ .left :: .flat :: γ.toList =
          (α.toList ++ [.left]) ++ (.flat :: γ.toList) := by simp
      rw [this, List.drop_left' (by simp)]
    rcases firstReturnSplit_arch_left_flat (by simpa using (archULF α hα γ).isSkewMotzkin) hk
        (by simp [length_def]) (by simp [length_def]) hd with ⟨_, _, _, hres⟩
    rw [firstReturnJoin, heq, hres]; simp only [length_def, List.take_left]

/-- **Five-way first-return decomposition equivalence** (Lu 2017): every quarter-plane skew
Motzkin path is uniquely `0`, `flatCons γ`, `archUD α β`, `archUL α hα`, or `archULF α hα γ`. -/
@[expose] def firstReturnEquiv : SkewMotzkinPath ≃ FirstReturnSum where
  toFun := firstReturnSplit
  invFun := firstReturnJoin
  left_inv := firstReturnJoin_split
  right_inv := firstReturnSplit_join

@[simp, grind =] theorem firstReturnEquiv_symm_inl :
    firstReturnEquiv.symm (Sum.inl ()) = 0 := rfl

@[simp, grind =] theorem firstReturnEquiv_symm_flatCons (γ : SkewMotzkinPath) :
    firstReturnEquiv.symm (Sum.inr (Sum.inl γ)) = flatCons γ := rfl

@[simp, grind =] theorem firstReturnEquiv_symm_archUD (α β : SkewMotzkinPath) :
    firstReturnEquiv.symm (Sum.inr (Sum.inr (Sum.inl (α, β)))) = archUD α β := rfl

@[simp, grind =] theorem firstReturnEquiv_symm_archUL (α : {α : SkewMotzkinPath // α ≠ 0}) :
    firstReturnEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl α)))) =
      archUL α.val α.property := rfl

@[simp, grind =] theorem firstReturnEquiv_symm_archULF
    (α : {α : SkewMotzkinPath // α ≠ 0}) (γ : SkewMotzkinPath) :
    firstReturnEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ))))) =
      archULF α.val α.property γ := rfl

@[simp, grind =] theorem firstReturnEquiv_zero :
    firstReturnEquiv 0 = Sum.inl () := (firstReturnEquiv.eq_symm_apply).mp rfl

@[simp, grind =] theorem firstReturnEquiv_flatCons (γ : SkewMotzkinPath) :
    firstReturnEquiv (flatCons γ) = Sum.inr (Sum.inl γ) :=
  (firstReturnEquiv.eq_symm_apply).mp rfl

@[simp, grind =] theorem firstReturnEquiv_archUD (α β : SkewMotzkinPath) :
    firstReturnEquiv (archUD α β) = Sum.inr (Sum.inr (Sum.inl (α, β))) :=
  (firstReturnEquiv.eq_symm_apply).mp rfl

@[simp, grind =] theorem firstReturnEquiv_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    firstReturnEquiv (archUL α hα) = Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨α, hα⟩))) :=
  (firstReturnEquiv.eq_symm_apply).mp rfl

@[simp, grind =] theorem firstReturnEquiv_archULF (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) :
    firstReturnEquiv (archULF α hα γ) = Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨α, hα⟩, γ)))) :=
  (firstReturnEquiv.eq_symm_apply).mp rfl

/-- Five-way case analysis on `SkewMotzkinPath` via its first return to ordinate `0`. -/
@[expose] def firstReturnCases {motive : SkewMotzkinPath → Sort*}
    (zero : motive 0)
    (flat : ∀ γ, motive (flatCons γ))
    (ud : ∀ α β, motive (archUD α β))
    (ul : ∀ α (hα : α ≠ 0), motive (archUL α hα))
    (ulf : ∀ α (hα : α ≠ 0) γ, motive (archULF α hα γ))
    (P : SkewMotzkinPath) : motive P :=
  firstReturnEquiv.symm_apply_apply P ▸
    match firstReturnEquiv P with
    | Sum.inl () => zero
    | Sum.inr (Sum.inl γ) => flat γ
    | Sum.inr (Sum.inr (Sum.inl (α, β))) => ud α β
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl α))) => ul α.val α.property
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ)))) => ulf α.val α.property γ

/-- Structural induction on `SkewMotzkinPath` along the five-way first-return decomposition. -/
@[expose] def firstReturnInduction {motive : SkewMotzkinPath → Sort*}
    (zero : motive 0)
    (flat : ∀ γ, motive γ → motive (flatCons γ))
    (ud : ∀ α β, motive α → motive β → motive (archUD α β))
    (ul : ∀ α (hα : α ≠ 0), motive α → motive (archUL α hα))
    (ulf : ∀ α (hα : α ≠ 0) γ, motive α → motive γ → motive (archULF α hα γ))
    (P : SkewMotzkinPath) : motive P :=
  let hEq := firstReturnEquiv.symm_apply_apply P
  match hx : firstReturnEquiv P with
  | Sum.inl () =>
    have hP : P = 0 := by rw [← hEq, hx, firstReturnEquiv_symm_inl]
    hP ▸ zero
  | Sum.inr (Sum.inl γ) =>
    have hP : P = flatCons γ := by rw [← hEq, hx, firstReturnEquiv_symm_flatCons]
    have hlt : γ.length < P.length := by rw [hP, length_flatCons]; omega
    hP ▸ flat γ (firstReturnInduction zero flat ud ul ulf γ)
  | Sum.inr (Sum.inr (Sum.inl (α, β))) =>
    have hP : P = archUD α β := by rw [← hEq, hx, firstReturnEquiv_symm_archUD]
    have hlt₁ : α.length < P.length := by rw [hP, length_archUD]; omega
    have hlt₂ : β.length < P.length := by rw [hP, length_archUD]; omega
    hP ▸ ud α β (firstReturnInduction zero flat ud ul ulf α)
      (firstReturnInduction zero flat ud ul ulf β)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl α))) =>
    have hP : P = archUL α.val α.property := by rw [← hEq, hx, firstReturnEquiv_symm_archUL]
    have hlt : α.val.length < P.length := by rw [hP, length_archUL]; omega
    hP ▸ ul α.val α.property (firstReturnInduction zero flat ud ul ulf α.val)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (α, γ)))) =>
    have hP : P = archULF α.val α.property γ := by rw [← hEq, hx, firstReturnEquiv_symm_archULF]
    have hlt₁ : α.val.length < P.length := by rw [hP, length_archULF]; omega
    have hlt₂ : γ.length < P.length := by rw [hP, length_archULF]; omega
    hP ▸ ulf α.val α.property γ (firstReturnInduction zero flat ud ul ulf α.val)
      (firstReturnInduction zero flat ud ul ulf γ)
termination_by P.length

@[simp, grind =] theorem isSkewDyck_flatCons_iff (γ : SkewMotzkinPath) :
    (flatCons γ).IsSkewDyck ↔ False := iff_false_intro fun h ↦ h .flat List.mem_cons_self rfl

@[simp, grind =] theorem isSkewDyck_archUD (α β : SkewMotzkinPath) :
    (archUD α β).IsSkewDyck ↔ α.IsSkewDyck ∧ β.IsSkewDyck := by
  simp [isSkewDyck_iff, or_imp, forall_and]

@[simp, grind =] theorem isSkewDyck_archUL (α : SkewMotzkinPath) (hα : α ≠ 0) :
    (archUL α hα).IsSkewDyck ↔ α.IsSkewDyck := by
  simp only [isSkewDyck_iff, toList_archUL, List.mem_cons, List.mem_append]
  exact ⟨fun h s hs ↦ h s (Or.inr (Or.inl hs)), fun h s hs ↦ by
    rcases hs with rfl | (hs | hmem)
    · decide
    · exact h s hs
    · rcases hmem with rfl | hmem <;> [decide; cases hmem]⟩

@[simp, grind =] theorem isSkewDyck_archULF_iff (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) : (archULF α hα γ).IsSkewDyck ↔ False :=
  iff_false_intro fun h ↦ h .flat (by simp) rfl

@[simp, grind =] theorem isMotzkin_flatCons (γ : SkewMotzkinPath) :
    (flatCons γ).IsMotzkin ↔ γ.IsMotzkin := by simp [isMotzkin_iff]

@[simp, grind =] theorem isMotzkin_archUD (α β : SkewMotzkinPath) :
    (archUD α β).IsMotzkin ↔ α.IsMotzkin ∧ β.IsMotzkin := by
  simp [isMotzkin_iff, or_imp, forall_and]

@[simp, grind =] theorem isMotzkin_archUL_iff (α : SkewMotzkinPath) (hα : α ≠ 0) :
    (archUL α hα).IsMotzkin ↔ False := iff_false_intro fun h ↦ h .left (by simp) rfl

@[simp, grind =] theorem isMotzkin_archULF_iff (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) : (archULF α hα γ).IsMotzkin ↔ False :=
  iff_false_intro fun h ↦ h .left (by simp) rfl

@[simp, grind =] theorem isDyck_flatCons_iff (γ : SkewMotzkinPath) :
    (flatCons γ).IsDyck ↔ False :=
  iff_false_intro fun h ↦ (isSkewDyck_flatCons_iff γ).mp h.isSkewDyck

@[simp, grind =] theorem isDyck_archUD (α β : SkewMotzkinPath) :
    (archUD α β).IsDyck ↔ α.IsDyck ∧ β.IsDyck := by
  simp only [isDyck_iff_isMotzkin_and_isSkewDyck, isMotzkin_archUD, isSkewDyck_archUD]; tauto

@[simp, grind =] theorem isDyck_archUL_iff (α : SkewMotzkinPath) (hα : α ≠ 0) :
    (archUL α hα).IsDyck ↔ False :=
  iff_false_intro fun h ↦ (isMotzkin_archUL_iff α hα).mp h.isMotzkin

@[simp, grind =] theorem isDyck_archULF_iff (α : SkewMotzkinPath) (hα : α ≠ 0)
    (γ : SkewMotzkinPath) : (archULF α hα γ).IsDyck ↔ False :=
  iff_false_intro fun h ↦ (isMotzkin_archULF_iff α hα γ).mp h.isMotzkin

/-- Three-way first-return characterization of skew Dyck paths (`0`, `archUD`, `archUL`). -/
theorem isSkewDyck_iff_firstReturn (P : SkewMotzkinPath) :
    P.IsSkewDyck ↔
      P = 0 ∨
        (∃ α β, α.IsSkewDyck ∧ β.IsSkewDyck ∧ P = archUD α β) ∨
        (∃ (α : SkewMotzkinPath) (hα : α ≠ 0), α.IsSkewDyck ∧ P = archUL α hα) := by
  refine firstReturnCases (motive := fun P ↦ P.IsSkewDyck ↔ P = 0 ∨
      (∃ α β, α.IsSkewDyck ∧ β.IsSkewDyck ∧ P = archUD α β) ∨
      (∃ (α : SkewMotzkinPath) (hα : α ≠ 0), α.IsSkewDyck ∧ P = archUL α hα))
    ?_ ?_ ?_ ?_ ?_ P
  · simp
  · intro γ; simp only [isSkewDyck_flatCons_iff, false_iff]
    rintro (h0 | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, heq⟩)
    · exact flatCons_ne_zero γ h0
    · have := congrArg firstReturnEquiv heq; simp at this
    · have := congrArg firstReturnEquiv heq; simp at this
  · intro α β; simp only [isSkewDyck_archUD]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr (Or.inl ⟨α, β, h1, h2, rfl⟩), ?_⟩
    rintro (h0 | ⟨α', β', h1, h2, heq⟩ | ⟨_, _, _, heq⟩)
    · exact absurd h0 (archUD_ne_zero α β)
    · have hinj := congrArg firstReturnEquiv heq
      simp only [firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hinj
      rcases hinj with ⟨rfl, rfl⟩; exact ⟨h1, h2⟩
    · have := congrArg firstReturnEquiv heq; simp at this
  · intro α hα; simp only [isSkewDyck_archUL]
    refine ⟨fun h1 ↦ Or.inr (Or.inr ⟨α, hα, h1, rfl⟩), ?_⟩
    rintro (h0 | ⟨_, _, _, _, heq⟩ | ⟨α', hα', h1, heq⟩)
    · exact absurd h0 (archUL_ne_zero α hα)
    · have := congrArg firstReturnEquiv heq; simp at this
    · have hinj := congrArg firstReturnEquiv heq
      simp only [firstReturnEquiv_archUL, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hinj
      subst hinj; exact h1
  · intro α hα γ; simp only [isSkewDyck_archULF_iff, false_iff]
    rintro (h0 | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, heq⟩)
    · exact archULF_ne_zero α hα γ h0
    · have := congrArg firstReturnEquiv heq; simp at this
    · have := congrArg firstReturnEquiv heq; simp at this

/-- Three-way first-return characterization of Motzkin paths (`0`, `flatCons`, `archUD`). -/
theorem isMotzkin_iff_firstReturn (P : SkewMotzkinPath) :
    P.IsMotzkin ↔
      P = 0 ∨
        (∃ γ, γ.IsMotzkin ∧ P = flatCons γ) ∨
        (∃ α β, α.IsMotzkin ∧ β.IsMotzkin ∧ P = archUD α β) := by
  refine firstReturnCases (motive := fun P ↦ P.IsMotzkin ↔ P = 0 ∨
      (∃ γ, γ.IsMotzkin ∧ P = flatCons γ) ∨
      (∃ α β, α.IsMotzkin ∧ β.IsMotzkin ∧ P = archUD α β))
    ?_ ?_ ?_ ?_ ?_ P
  · simp
  · intro γ; simp only [isMotzkin_flatCons]
    refine ⟨fun h1 ↦ Or.inr (Or.inl ⟨γ, h1, rfl⟩), ?_⟩
    rintro (h0 | ⟨γ', h1, heq⟩ | ⟨_, _, _, _, heq⟩)
    · exact absurd h0 (flatCons_ne_zero γ)
    · have hinj := congrArg firstReturnEquiv heq
      simp only [firstReturnEquiv_flatCons, Sum.inr.injEq, Sum.inl.injEq] at hinj
      subst hinj; exact h1
    · have := congrArg firstReturnEquiv heq; simp at this
  · intro α β; simp only [isMotzkin_archUD]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨α, β, h1, h2, rfl⟩), ?_⟩
    rintro (h0 | ⟨_, _, heq⟩ | ⟨α', β', h1, h2, heq⟩)
    · exact absurd h0 (archUD_ne_zero α β)
    · have := congrArg firstReturnEquiv heq; simp at this
    · have hinj := congrArg firstReturnEquiv heq
      simp only [firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hinj
      rcases hinj with ⟨rfl, rfl⟩; exact ⟨h1, h2⟩
  · intro α hα; simp only [isMotzkin_archUL_iff, false_iff]
    rintro (h0 | ⟨_, _, heq⟩ | ⟨_, _, _, _, heq⟩)
    · exact archUL_ne_zero α hα h0
    · have := congrArg firstReturnEquiv heq; simp at this
    · have := congrArg firstReturnEquiv heq; simp at this
  · intro α hα γ; simp only [isMotzkin_archULF_iff, false_iff]
    rintro (h0 | ⟨_, _, heq⟩ | ⟨_, _, _, _, heq⟩)
    · exact archULF_ne_zero α hα γ h0
    · have := congrArg firstReturnEquiv heq; simp at this
    · have := congrArg firstReturnEquiv heq; simp at this

/-- Two-way first-return characterization of Dyck paths (`0`, `archUD`). -/
theorem isDyck_iff_firstReturn (P : SkewMotzkinPath) :
    P.IsDyck ↔ P = 0 ∨ ∃ α β, α.IsDyck ∧ β.IsDyck ∧ P = archUD α β := by
  refine firstReturnCases (motive := fun P ↦
      P.IsDyck ↔ P = 0 ∨ ∃ α β, α.IsDyck ∧ β.IsDyck ∧ P = archUD α β)
    ?_ ?_ ?_ ?_ ?_ P
  · simp
  · intro γ; simp only [isDyck_flatCons_iff, false_iff]
    rintro (h0 | ⟨_, _, _, _, heq⟩)
    · exact flatCons_ne_zero γ h0
    · have := congrArg firstReturnEquiv heq; simp at this
  · intro α β; simp only [isDyck_archUD]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨α, β, h1, h2, rfl⟩, ?_⟩
    rintro (h0 | ⟨α', β', h1, h2, heq⟩)
    · exact absurd h0 (archUD_ne_zero α β)
    · have hinj := congrArg firstReturnEquiv heq
      simp only [firstReturnEquiv_archUD, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hinj
      rcases hinj with ⟨rfl, rfl⟩; exact ⟨h1, h2⟩
  · intro α hα; simp only [isDyck_archUL_iff, false_iff]
    rintro (h0 | ⟨_, _, _, _, heq⟩)
    · exact archUL_ne_zero α hα h0
    · have := congrArg firstReturnEquiv heq; simp at this
  · intro α hα γ; simp only [isDyck_archULF_iff, false_iff]
    rintro (h0 | ⟨_, _, _, _, heq⟩)
    · exact archULF_ne_zero α hα γ h0
    · have := congrArg firstReturnEquiv heq; simp at this

end SkewMotzkinPath

end Combinatorics
