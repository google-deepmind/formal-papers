/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.PairwiseGroupDivisible

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue-Class Interval Partitions and Component-Wise Cyclic Shifts

Residue-class interval partitions of `Fin v`, their exact group-size multisets and cross-group
pair counts, component-wise cyclic shift permutations on contiguous intervals, and alignment
conditions ensuring that cyclic shifts preserve and reflect group membership.

## Main declarations

- **Residue-class interval partitions (`BlockDesign`)**:
  - `BlockDesign.resIntervalTotal`, `BlockDesign.resIntervalGroupAux`,
    `BlockDesign.resIntervalGroup`, `BlockDesign.resIntervalValid`,
    `BlockDesign.resIntervalTypeSpec`, `BlockDesign.resIntervalSqSum`,
    `BlockDesign.resIntervalGroups`, `BlockDesign.isGroupPartition_resIntervalGroups`,
    `BlockDesign.sameGroup_resIntervalGroups_iff`,
    `BlockDesign.resIntervalGroups_map_card`,
    `BlockDesign.two_mul_card_crossGroupPairs_resIntervalGroups`.
- **Component-wise cyclic shifts (`BlockDesign`)**:
  - `BlockDesign.shiftTotal`, `BlockDesign.shiftCompsValid`, `BlockDesign.cyclicShiftNatAux`,
    `BlockDesign.cyclicShiftNat`, `BlockDesign.cyclicShiftNat_lt`,
    `BlockDesign.cyclicShiftNat_zero`, `BlockDesign.cyclicShiftNat_add`,
    `BlockDesign.cyclicShiftNat_inj`, `BlockDesign.cyclicShiftEquiv`,
    `BlockDesign.cyclicShiftEquiv_apply_val`.
- **Offset spans and partition alignment (`BlockDesign`)**:
  - `BlockDesign.withOffsets`, `BlockDesign.shiftAlignsPartition`,
    `BlockDesign.mem_withOffsets_exists`, `BlockDesign.cyclicShiftNatAux_of_mem_withOffsets`,
    `BlockDesign.sameGroup_cyclicShiftNat_iff`.

## References

* Anthony D. Forbes, *Group divisible designs with block size five: direct constructions*,
  arXiv:2211.14124 (2022) (source licensed under CC BY 4.0).
-/

open Finset

namespace BlockDesign

/-! ### Computable Partition and Shift Specifications -/

@[expose] public section

/-- Total number of points in a residue-class interval partition specification `P`. -/
def resIntervalTotal (P : List (ℕ × ℕ)) : ℕ :=
  (P.map Prod.fst).sum

/-- Auxiliary interval/residue group assignment starting at interval index `idx`. -/
def resIntervalGroupAux : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], idx, _ => (idx, 0)
  | (l, m) :: rest, idx, x =>
    if x < l then (idx, x % m)
    else resIntervalGroupAux rest (idx + 1) (x - l)

/-- Canonical group label `(intervalIdx, residue)` of `x` under residue-class partition `P`. -/
def resIntervalGroup (P : List (ℕ × ℕ)) (x : ℕ) : ℕ × ℕ :=
  resIntervalGroupAux P 0 x

/-- Boolean validity check for a residue-class partition specification `P`: every interval `(l, m)`
satisfies `0 < l`, `0 < m`, and `m ∣ l`. -/
def resIntervalValid (P : List (ℕ × ℕ)) : Bool :=
  P.all fun p ↦ decide (0 < p.1 ∧ 0 < p.2 ∧ p.1 % p.2 = 0)

/-- Type specification `[(l_i / m_i, m_i)]` induced by a residue-class interval partition `P`. -/
def resIntervalTypeSpec (P : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  P.map fun p ↦ (p.1 / p.2, p.2)

/-- Sum of squared group cardinalities `∑ m_i * (l_i / m_i)^2` of partition `P`. -/
def resIntervalSqSum (P : List (ℕ × ℕ)) : ℕ :=
  (P.map fun p ↦ p.2 * (p.1 / p.2) ^ 2).sum

/-- Total number of points covered by a cyclic shift component list `C`. -/
def shiftTotal (C : List (ℕ × ℕ)) : ℕ :=
  (C.map Prod.fst).sum

/-- Boolean validity check for a shift component list `C`: every component `(n, s)` satisfies
`0 < n` and `0 < s`. -/
def shiftCompsValid (C : List (ℕ × ℕ)) : Bool :=
  C.all fun p ↦ decide (0 < p.1 ∧ 0 < p.2)

/-- Auxiliary component-wise cyclic shift starting at offset `off`. -/
def cyclicShiftNatAux : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, x => x
  | (n, s) :: rest, off, j, x =>
    if x < off + n then off + (x - off + s * j) % n
    else cyclicShiftNatAux rest (off + n) j x

/-- Component-wise cyclic shift `σ_C^j(x)` on `{0, ..., shiftTotal C - 1}`. -/
def cyclicShiftNat (C : List (ℕ × ℕ)) (j x : ℕ) : ℕ :=
  cyclicShiftNatAux C 0 j x

/-- Annotate a list of `(length, param)` pairs with cumulative start offsets. -/
def withOffsets : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | (a, b) :: rest, off => (off, a, b) :: withOffsets rest (off + a)

/-- Boolean check that every shift component of `C` aligns with an interval of partition `P`
(either lying inside a singleton-group or single-group interval, or matching a residue-class
interval with `m ∣ n`). -/
def shiftAlignsPartition (P C : List (ℕ × ℕ)) : Bool :=
  let pSpans := withOffsets P 0
  let cSpans := withOffsets C 0
  cSpans.all fun c ↦
    let co := c.1
    let n := c.2.1
    pSpans.any fun p ↦
      let io := p.1
      let l := p.2.1
      let m := p.2.2
      decide (io ≤ co ∧ co + n ≤ io + l ∧ (m = 1 ∨ m = l ∨ (co = io ∧ n = l ∧ n % m = 0)))

end

/-! ### Partition Properties, Shift Bijectivity, and Alignment -/

public section

section ResidueIntervalPartition

/-- The finite group partition of `Fin (resIntervalTotal P)` determined by the residue-class
interval specification `P`. -/
def resIntervalGroups (P : List (ℕ × ℕ)) : Finset (Finset (Fin (resIntervalTotal P))) :=
  ((Finset.univ : Finset (Fin (resIntervalTotal P))).image fun x ↦ resIntervalGroup P x.val).image
    fun g ↦ Finset.univ.filter fun x ↦ resIntervalGroup P x.val = g

lemma resIntervalGroups_def (P : List (ℕ × ℕ)) :
    resIntervalGroups P =
      ((Finset.univ : Finset (Fin (resIntervalTotal P))).image fun x ↦
        resIntervalGroup P x.val).image fun g ↦
          Finset.univ.filter fun x ↦ resIntervalGroup P x.val = g := by
  rfl

lemma resIntervalTotal_nil : resIntervalTotal [] = 0 := rfl

lemma resIntervalTotal_cons (l m : ℕ) (rest : List (ℕ × ℕ)) :
    resIntervalTotal ((l, m) :: rest) = l + resIntervalTotal rest := rfl

lemma resIntervalTypeSpec_nil : resIntervalTypeSpec [] = [] := rfl

lemma resIntervalTypeSpec_cons (l m : ℕ) (rest : List (ℕ × ℕ)) :
    resIntervalTypeSpec ((l, m) :: rest) = (l / m, m) :: resIntervalTypeSpec rest := rfl

lemma resIntervalSqSum_nil : resIntervalSqSum [] = 0 := rfl

lemma resIntervalSqSum_cons (l m : ℕ) (rest : List (ℕ × ℕ)) :
    resIntervalSqSum ((l, m) :: rest) = m * (l / m) ^ 2 + resIntervalSqSum rest := rfl

private lemma resIntervalGroupAux_add_idx (P : List (ℕ × ℕ)) (idx k x : ℕ) :
    resIntervalGroupAux P (idx + k) x =
      ((resIntervalGroupAux P idx x).1 + k, (resIntervalGroupAux P idx x).2) := by
  induction P generalizing idx x with
  | nil => simp [resIntervalGroupAux]
  | cons p rest ih =>
    rcases p with ⟨l, m⟩
    simp only [resIntervalGroupAux]
    split_ifs with h
    · rfl
    · have h1 : idx + k + 1 = (idx + 1) + k := by omega
      rw [h1, ih (idx + 1) (x - l)]

/-- Every residue-class interval partition `resIntervalGroups P` is a valid group partition of
`Fin (resIntervalTotal P)`. -/
theorem isGroupPartition_resIntervalGroups (P : List (ℕ × ℕ)) :
    IsGroupPartition (resIntervalGroups P) := by
  rw [isGroupPartition_iff]
  refine ⟨?_, ?_⟩
  · intro H hH
    rw [resIntervalGroups_def, mem_image] at hH
    rcases hH with ⟨g, hg, rfl⟩
    rcases mem_image.mp hg with ⟨x, _, rfl⟩
    exact ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩
  · intro x
    refine ⟨Finset.univ.filter (fun y : Fin (resIntervalTotal P) ↦
        resIntervalGroup P y.val = resIntervalGroup P x.val), ⟨?_, ?_⟩, ?_⟩
    · rw [resIntervalGroups_def]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
    · exact mem_filter.mpr ⟨mem_univ x, rfl⟩
    · rintro H ⟨hH, hxH⟩
      rw [resIntervalGroups_def, mem_image] at hH
      rcases hH with ⟨g, _, rfl⟩
      have hgx : resIntervalGroup P x.val = g := (mem_filter.mp hxH).2
      rw [hgx]

/-- Two points of `Fin (resIntervalTotal P)` lie in the same group of `resIntervalGroups P` if and
only if they share the same `resIntervalGroup P` label. -/
@[simp, grind =]
theorem sameGroup_resIntervalGroups_iff (P : List (ℕ × ℕ)) (x y : Fin (resIntervalTotal P)) :
    sameGroup (resIntervalGroups P) x y ↔ resIntervalGroup P x.val = resIntervalGroup P y.val := by
  constructor
  · rintro ⟨H, hH, hxH, hyH⟩
    rw [resIntervalGroups_def, mem_image] at hH
    rcases hH with ⟨g, _, rfl⟩
    exact (mem_filter.mp hxH).2.trans (mem_filter.mp hyH).2.symm
  · intro hxy
    refine ⟨Finset.univ.filter (fun z : Fin (resIntervalTotal P) ↦
        resIntervalGroup P z.val = resIntervalGroup P x.val), ?_, ?_, ?_⟩
    · rw [resIntervalGroups_def]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
    · exact mem_filter.mpr ⟨mem_univ x, rfl⟩
    · exact mem_filter.mpr ⟨mem_univ y, hxy.symm⟩

private lemma resIntervalGroups_map_card_eq_labels (P : List (ℕ × ℕ)) :
    (resIntervalGroups P).val.map Finset.card =
      ((Finset.univ : Finset (Fin (resIntervalTotal P))).image
        fun x ↦ resIntervalGroup P x.val).val.map
          fun g ↦ #(Finset.univ.filter fun x : Fin (resIntervalTotal P) ↦
            resIntervalGroup P x.val = g) := by
  rw [resIntervalGroups_def]
  set labels := (Finset.univ : Finset (Fin (resIntervalTotal P))).image
    fun x ↦ resIntervalGroup P x.val
  have hinj : Set.InjOn (fun g : ℕ × ℕ ↦
      Finset.univ.filter fun x : Fin (resIntervalTotal P) ↦ resIntervalGroup P x.val =
          g) labels := by
    intro g₁ hg₁ g₂ hg₂ heq
    rcases mem_image.mp hg₁ with ⟨x, _, rfl⟩
    have hx₁ : x ∈ Finset.univ.filter
        (fun y : Fin (resIntervalTotal P) ↦ resIntervalGroup P y.val = resIntervalGroup P x.val) :=
      mem_filter.mpr ⟨mem_univ x, rfl⟩
    have hx₂ : x ∈ Finset.univ.filter
        (fun y : Fin (resIntervalTotal P) ↦ resIntervalGroup P y.val = g₂) := by
      dsimp only at heq
      rw [← heq]
      exact hx₁
    exact (mem_filter.mp hx₂).2
  rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
  rfl

/-- The group-size multiset of `resIntervalGroups P` equals `gddType (resIntervalTypeSpec P)` for
every valid residue-class interval specification `P`. -/
theorem resIntervalGroups_map_card (P : List (ℕ × ℕ)) (hP : resIntervalValid P = true) :
    (resIntervalGroups P).val.map Finset.card = gddType (resIntervalTypeSpec P) := by
  induction P with
  | nil =>
    have hempty : (Finset.univ : Finset (Fin (resIntervalTotal []))) = ∅ := by
      ext x; exact Fin.elim0 x
    simp [resIntervalGroups_def, hempty, resIntervalTypeSpec_nil]
  | cons p rest ih =>
    rcases p with ⟨l, m⟩
    simp only [resIntervalValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨⟨hl, hm, hmod⟩, hrest⟩ := hP
    have hdiv : m * (l / m) = l := by
      have h1 := Nat.div_add_mod l m
      rw [hmod, add_zero] at h1
      exact h1
    have hml : m ≤ l := Nat.le_of_dvd hl (Nat.dvd_of_mod_eq_zero hmod)
    rw [resIntervalGroups_map_card_eq_labels, resIntervalTypeSpec_cons, gddType_cons, ← ih hrest,
      resIntervalGroups_map_card_eq_labels]
    set v := resIntervalTotal ((l, m) :: rest)
    set v' := resIntervalTotal rest
    have hv : v = l + v' := rfl
    set labels := (Finset.univ : Finset (Fin v)).image fun x ↦ resIntervalGroup
        ((l, m) :: rest) x.val
    set headLabels : Finset (ℕ × ℕ) := (Finset.range m).image (0, ·)
    set tailLabels : Finset (ℕ × ℕ) :=
      ((Finset.univ : Finset (Fin v')).image fun x ↦ resIntervalGroup rest x.val).image
        fun g ↦ (g.1 + 1, g.2)
    have hres_cons : ∀ x : ℕ, resIntervalGroup ((l, m) :: rest) x =
        if x < l then (0, x % m)
        else ((resIntervalGroup rest (x - l)).1 + 1, (resIntervalGroup rest (x - l)).2) := by
      intro x
      simp only [resIntervalGroup, resIntervalGroupAux]
      split_ifs with hx
      · rfl
      · simpa using resIntervalGroupAux_add_idx rest 0 1 (x - l)
    have hdisj : Disjoint headLabels tailLabels := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases mem_image.mp hg1 with ⟨r, _, rfl⟩
      rcases mem_image.mp hg2 with ⟨g', _, heq⟩
      have := congrArg Prod.fst heq
      omega
    have hlabels_eq : labels = headLabels.disjUnion tailLabels hdisj := by
      ext ⟨a, r⟩
      simp only [labels, headLabels, tailLabels, mem_disjUnion, mem_image, mem_univ, true_and,
        mem_range]
      constructor
      · rintro ⟨x, hx⟩
        rw [hres_cons] at hx
        split_ifs at hx with hxl
        · left
          refine ⟨x.val % m, Nat.mod_lt _ hm, hx⟩
        · right
          have hlt : x.val - l < v' := by have := x.isLt; omega
          refine ⟨resIntervalGroup rest (x.val - l), ⟨⟨x.val - l, hlt⟩, rfl⟩, hx⟩
      · rintro (⟨r', hr', heq⟩ | ⟨g, ⟨y, rfl⟩, heq⟩)
        · have hrl : r' < v := by omega
          refine ⟨⟨r', hrl⟩, ?_⟩
          have hr_lt : r' < l := by omega
          simp only [hres_cons, hr_lt, ↓reduceIte, Nat.mod_eq_of_lt hr']
          exact heq
        · have hyl : l + y.val < v := by have := y.isLt; omega
          refine ⟨⟨l + y.val, hyl⟩, ?_⟩
          have hnot : ¬ l + y.val < l := by omega
          simp only [hres_cons, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
          exact heq
    rw [hlabels_eq, Finset.disjUnion_val, Multiset.map_add]
    congr 1
    · have hhead_card : ∀ g ∈ headLabels,
          #(Finset.univ.filter fun x : Fin v ↦ resIntervalGroup ((l, m) :: rest) x.val = g) =
            l / m := by
        intro g hg
        rcases mem_image.mp hg with ⟨r, hr, rfl⟩
        rw [mem_range] at hr
        rw [← Fintype.card_fin (l / m)]
        refine Finset.card_bij
          (fun x hx ↦ (⟨x.val / m, ?_⟩ : Fin (l / m))) ?_ ?_ ?_
        · have hgx := (mem_filter.mp hx).2
          rw [hres_cons] at hgx
          split_ifs at hgx with hxl
          · exact Nat.div_lt_of_lt_mul (by rwa [hdiv])
          · exfalso; have := congrArg Prod.fst hgx; omega
        · intro _ _; exact mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (mem_filter.mp hx₁).2
          have h2 := (mem_filter.mp hx₂).2
          rw [hres_cons] at h1 h2
          split_ifs at h1 with hxl1
          · split_ifs at h2 with hxl2
            · have hr1 : x₁.val % m = r := congrArg Prod.snd h1
              have hr2 : x₂.val % m = r := congrArg Prod.snd h2
              have hq : x₁.val / m = x₂.val / m := congrArg Fin.val heq
              ext
              have hd1 := Nat.div_add_mod x₁.val m
              have hd2 := Nat.div_add_mod x₂.val m
              rw [hq, hr1] at hd1
              rw [hr2] at hd2
              omega
            · exfalso; have := congrArg Prod.fst h2; omega
          · exfalso; have := congrArg Prod.fst h1; omega
        · intro q _
          have hlt_l : m * q.val + r < l := by
            calc m * q.val + r < m * q.val + m := by omega
              _ = m * (q.val + 1) := by ring
              _ ≤ m * (l / m) := Nat.mul_le_mul_left m q.isLt
              _ = l := hdiv
          refine ⟨⟨m * q.val + r, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · simp only [hres_cons, hlt_l, ↓reduceIte]
            congr 1
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          · ext
            simp [Nat.mul_add_div hm, Nat.div_eq_of_lt hr]
      have hmap_const : headLabels.val.map
          (fun g ↦ #(Finset.univ.filter fun x : Fin v ↦
            resIntervalGroup ((l, m) :: rest) x.val = g)) =
          headLabels.val.map (fun _ ↦ l / m) :=
        Multiset.map_congr rfl fun g hg ↦ hhead_card g hg
      have hhead_len : #headLabels = m := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h), Finset.card_range]
      rw [hmap_const, Multiset.map_const', Finset.card_val, hhead_len]
    · set baseLabels := (Finset.univ : Finset (Fin v')).image fun x ↦ resIntervalGroup rest x.val
      have hinj_shift : Set.InjOn (fun g : ℕ × ℕ ↦ (g.1 + 1, g.2)) baseLabels := by
        intro g₁ _ g₂ _ h
        dsimp only at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (by omega) h2
      rw [Finset.image_val_of_injOn hinj_shift, Multiset.map_map]
      refine Multiset.map_congr rfl fun g _ ↦ ?_
      dsimp only [Function.comp_apply]
      refine Finset.card_bij (fun x hx ↦ (⟨x.val - l, ?_⟩ : Fin v')) ?_ ?_ ?_
      · have hgx := (mem_filter.mp hx).2
        rw [hres_cons] at hgx
        split_ifs at hgx with hxl
        · exfalso; have := congrArg Prod.fst hgx; omega
        · have := x.isLt; omega
      · intro x hx
        have hgx := (mem_filter.mp hx).2
        rw [hres_cons] at hgx
        split_ifs at hgx with hxl
        · exfalso; have := congrArg Prod.fst hgx; omega
        · rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rcases Prod.mk.inj hgx with ⟨h1, h2⟩
          dsimp only
          exact Prod.ext (by omega) h2
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (mem_filter.mp hx₁).2
        have h2 := (mem_filter.mp hx₂).2
        rw [hres_cons] at h1 h2
        split_ifs at h1 with hxl1
        · exfalso; have := congrArg Prod.fst h1; omega
        · split_ifs at h2 with hxl2
          · exfalso; have := congrArg Prod.fst h2; omega
          · have hsub : x₁.val - l = x₂.val - l := congrArg Fin.val heq
            ext; omega
      · intro y hy
        have hgy := (mem_filter.mp hy).2
        have hlt : l + y.val < v := by have := y.isLt; omega
        refine ⟨⟨l + y.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · have hnot : ¬ l + y.val < l := by omega
          simp only [hres_cons, hnot, ↓reduceIte, Nat.add_sub_cancel_left, hgy]
        · ext; simp

private lemma gddType_resIntervalTypeSpec_sq_sum (P : List (ℕ × ℕ)) :
    ((gddType (resIntervalTypeSpec P)).map (· ^ 2)).sum = resIntervalSqSum P := by
  induction P with
  | nil => simp [resIntervalTypeSpec_nil, resIntervalSqSum_nil]
  | cons p rest ih =>
    rcases p with ⟨l, m⟩
    simp [resIntervalTypeSpec_cons, resIntervalSqSum_cons, ih]

/-- Twice the number of cross-group pairs of `resIntervalGroups P` equals
`(resIntervalTotal P)^2 - resIntervalSqSum P`. -/
theorem two_mul_card_crossGroupPairs_resIntervalGroups (P : List (ℕ × ℕ))
    (hP : resIntervalValid P = true) :
    2 * #(crossGroupPairs (resIntervalGroups P)) =
      (resIntervalTotal P) ^ 2 - resIntervalSqSum P := by
  have h1 := (isGroupPartition_resIntervalGroups P).two_mul_card_crossGroupPairs
  rw [Fintype.card_fin] at h1
  have hsum : ∑ H ∈ resIntervalGroups P, (#H) ^ 2 = resIntervalSqSum P := by
    have h2 : ∑ H ∈ resIntervalGroups P, (#H) ^ 2 =
        (((resIntervalGroups P).val.map Finset.card).map (· ^ 2)).sum := by
      rw [Multiset.map_map]
      rfl
    rw [h2, resIntervalGroups_map_card P hP, gddType_resIntervalTypeSpec_sq_sum]
  rw [h1, hsum]

end ResidueIntervalPartition

section CyclicShiftPermutations

lemma shiftTotal_def (C : List (ℕ × ℕ)) :
    shiftTotal C = (C.map Prod.fst).sum := by rfl

@[simp]
lemma shiftTotal_nil : shiftTotal [] = 0 := by rfl

@[simp]
lemma shiftTotal_cons (n s : ℕ) (rest : List (ℕ × ℕ)) :
    shiftTotal ((n, s) :: rest) = n + shiftTotal rest := by rfl

@[simp]
lemma withOffsets_nil (off : ℕ) : withOffsets [] off = [] := by rfl

@[simp]
lemma withOffsets_cons (a b : ℕ) (rest : List (ℕ × ℕ)) (off : ℕ) :
    withOffsets ((a, b) :: rest) off = (off, a, b) :: withOffsets rest (off + a) := by rfl

lemma shiftCompsValid_iff {C : List (ℕ × ℕ)} :
    shiftCompsValid C = true ↔ ∀ p ∈ C, 0 < p.1 ∧ 0 < p.2 := by
  simp [shiftCompsValid]

/-- Bounds for `cyclicShiftNatAux`: shifting inside `[off, off + shiftTotal C)` preserves the
interval `[off, off + shiftTotal C)`. -/
lemma cyclicShiftNatAux_bounds (C : List (ℕ × ℕ))
    (hC : ∀ p ∈ C, 0 < p.1) (off j x : ℕ)
    (hlo : off ≤ x) (hhi : x < off + shiftTotal C) :
    off ≤ cyclicShiftNatAux C off j x ∧ cyclicShiftNatAux C off j x < off + shiftTotal C := by
  induction C generalizing off with
  | nil => simp [shiftTotal] at hhi; omega
  | cons p rest ih =>
    rcases p with ⟨n, s⟩
    have hn : 0 < n := hC (n, s) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 := fun q hq ↦ hC q (by simp [hq])
    rw [shiftTotal_cons] at hhi ⊢
    simp only [cyclicShiftNatAux]
    split_ifs with hx
    · have hmod := Nat.mod_lt (x - off + s * j) hn
      omega
    · have hrec := ih hrest (off + n) (by omega) (by omega)
      omega

/-- Shifting any point `x < shiftTotal C` stays below `shiftTotal C`. -/
lemma cyclicShiftNat_lt {C : List (ℕ × ℕ)} (hC : shiftCompsValid C = true) (j : ℕ)
    {x : ℕ} (hx : x < shiftTotal C) : cyclicShiftNat C j x < shiftTotal C := by
  have hpos : ∀ p ∈ C, 0 < p.1 := fun p hp ↦ by
    simp only [shiftCompsValid, List.all_eq_true, decide_eq_true_eq] at hC
    exact (hC p hp).1
  simpa [cyclicShiftNat] using
    (cyclicShiftNatAux_bounds C hpos 0 j x (Nat.zero_le x) (by simpa using hx)).2

private lemma cyclicShiftNatAux_zero (C : List (ℕ × ℕ)) (off x : ℕ)
    (hlo : off ≤ x) : cyclicShiftNatAux C off 0 x = x := by
  induction C generalizing off with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, s⟩
    simp only [cyclicShiftNatAux, mul_zero, add_zero]
    split_ifs with hx
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · exact ih (off + n) (by omega)

/-- Shifting by `0` is the identity on all natural numbers. -/
@[simp]
lemma cyclicShiftNat_zero (C : List (ℕ × ℕ)) (x : ℕ) : cyclicShiftNat C 0 x = x :=
  cyclicShiftNatAux_zero C 0 x (Nat.zero_le x)

/-- Points at or above `off + shiftTotal L` are fixed by `cyclicShiftNatAux L off j`. -/
lemma cyclicShiftNatAux_eq_self_of_le (L : List (ℕ × ℕ)) (off j x : ℕ)
    (hx : off + shiftTotal L ≤ x) : cyclicShiftNatAux L off j x = x := by
  induction L generalizing off with
  | nil => rfl
  | cons q tl ihL =>
    rcases q with ⟨n, s⟩
    rw [shiftTotal_cons] at hx
    have hnot : ¬ x < off + n := by omega
    simp only [cyclicShiftNatAux, hnot, ↓reduceIte]
    exact ihL (off + n) (by omega)

private lemma cyclicShiftNatAux_add (C : List (ℕ × ℕ))
    (hC : ∀ p ∈ C, 0 < p.1) (off j₁ j₂ x : ℕ) (hlo : off ≤ x) :
    cyclicShiftNatAux C off (j₁ + j₂) x =
      cyclicShiftNatAux C off j₁ (cyclicShiftNatAux C off j₂ x) := by
  induction C generalizing off with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨n, s⟩
    have hn : 0 < n := hC (n, s) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 := fun q hq ↦ hC q (by simp [hq])
    by_cases hx : x < off + n
    · have hlt : off + (x - off + s * j₂) % n < off + n := by
        have := Nat.mod_lt (x - off + s * j₂) hn; omega
      simp only [cyclicShiftNatAux, hx, hlt, ↓reduceIte, Nat.add_sub_cancel_left]
      congr 1
      rw [Nat.mod_add_mod, mul_add]
      congr 1; ring
    · have hge : ¬ cyclicShiftNatAux rest (off + n) j₂ x < off + n := by
        by_cases hhi : x < off + n + shiftTotal rest
        · have hb := (cyclicShiftNatAux_bounds rest hrest (off + n) j₂ x (by omega) hhi).1
          omega
        · rw [cyclicShiftNatAux_eq_self_of_le rest (off + n) j₂ x (by omega)]
          omega
      simp only [cyclicShiftNatAux, hx, hge, ↓reduceIte]
      exact ih hrest (off + n) (by omega)

/-- Component-wise cyclic shifts compose additively in the shift count. -/
lemma cyclicShiftNat_add {C : List (ℕ × ℕ)} (hC : shiftCompsValid C = true)
    (j₁ j₂ x : ℕ) :
    cyclicShiftNat C (j₁ + j₂) x = cyclicShiftNat C j₁ (cyclicShiftNat C j₂ x) := by
  have hpos : ∀ p ∈ C, 0 < p.1 := fun p hp ↦ by
    simp only [shiftCompsValid, List.all_eq_true, decide_eq_true_eq] at hC
    exact (hC p hp).1
  exact cyclicShiftNatAux_add C hpos 0 j₁ j₂ x (Nat.zero_le x)

private lemma mod_cancel_add_right {a b c m : ℕ} (hm : 0 < m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  have hcancel : ∀ z, ((z + c) % m + (m - c % m)) % m = z % m := fun z ↦ by
    rw [Nat.mod_add_mod]
    have hle : c % m ≤ m := le_of_lt (Nat.mod_lt c hm)
    have hdiv := Nat.div_add_mod c m
    have hsum : z + c + (m - c % m) = z + (c / m + 1) * m := by
      have h1 : m * (c / m) + c % m = c := hdiv
      have h2 : (c / m + 1) * m = m * (c / m) + m := by ring
      omega
    rw [hsum, Nat.add_mul_mod_self_right]
  rw [← hcancel a, h, hcancel b]

private lemma cyclicShiftNatAux_inj (C : List (ℕ × ℕ))
    (hC : ∀ p ∈ C, 0 < p.1) (off j x y : ℕ)
    (hxlo : off ≤ x) (hxhi : x < off + shiftTotal C)
    (hylo : off ≤ y) (hyhi : y < off + shiftTotal C)
    (heq : cyclicShiftNatAux C off j x = cyclicShiftNatAux C off j y) : x = y := by
  induction C generalizing off with
  | nil => simp [shiftTotal] at hxhi; omega
  | cons p rest ih =>
    rcases p with ⟨n, s⟩
    have hn : 0 < n := hC (n, s) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 := fun q hq ↦ hC q (by simp [hq])
    rw [shiftTotal_cons] at hxhi hyhi
    simp only [cyclicShiftNatAux] at heq
    split_ifs at heq with hx hy
    · have hmod : (x - off + s * j) % n = (y - off + s * j) % n := by omega
      have hsub := mod_cancel_add_right hn hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub
      omega
    · have h1 := Nat.mod_lt (x - off + s * j) hn
      have h2 := (cyclicShiftNatAux_bounds rest hrest (off + n) j y (by omega) (by omega)).1
      omega
    · have h1 := Nat.mod_lt (y - off + s * j) hn
      have h2 := (cyclicShiftNatAux_bounds rest hrest (off + n) j x (by omega) (by omega)).1
      omega
    · exact ih hrest (off + n) (by omega) (by omega) (by omega) (by omega) heq

/-- Component-wise cyclic shift `cyclicShiftNat C j` is injective on
`{0, ..., shiftTotal C - 1}`. -/
lemma cyclicShiftNat_inj {C : List (ℕ × ℕ)} (hC : shiftCompsValid C = true) (j : ℕ)
    {x y : ℕ} (hx : x < shiftTotal C) (hy : y < shiftTotal C)
    (heq : cyclicShiftNat C j x = cyclicShiftNat C j y) : x = y := by
  have hpos : ∀ p ∈ C, 0 < p.1 := fun p hp ↦ by
    simp only [shiftCompsValid, List.all_eq_true, decide_eq_true_eq] at hC
    exact (hC p hp).1
  exact cyclicShiftNatAux_inj C hpos 0 j x y (Nat.zero_le x) (by simpa using hx)
    (Nat.zero_le y) (by simpa using hy) heq

/-- The bijection `Fin v ≃ Fin v` induced by `cyclicShiftNat C j` when `shiftTotal C = v`. -/
noncomputable def cyclicShiftEquiv (C : List (ℕ × ℕ)) (hC : shiftCompsValid C = true)
    (v : ℕ) (hv : shiftTotal C = v) (j : ℕ) : Fin v ≃ Fin v :=
  Equiv.ofBijective
    (fun x : Fin v ↦ ⟨cyclicShiftNat C j x.val, by
      have hlt := cyclicShiftNat_lt hC j (show x.val < shiftTotal C by have := x.isLt; omega)
      omega⟩)
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ Fin.ext <|
      cyclicShiftNat_inj hC j (show x.val < shiftTotal C by have := x.isLt; omega)
        (show y.val < shiftTotal C by have := y.isLt; omega) (congrArg Fin.val hxy))

@[simp]
lemma cyclicShiftEquiv_apply_val (C : List (ℕ × ℕ)) (hC : shiftCompsValid C = true)
    (v : ℕ) (hv : shiftTotal C = v) (j : ℕ) (x : Fin v) :
    (cyclicShiftEquiv C hC v hv j x).val = cyclicShiftNat C j x.val := by
  rfl

/-- Every point `x` in `[off, off + ∑ a_i)` lies in some offset-annotated span of `withOffsets`. -/
lemma mem_withOffsets_exists (L : List (ℕ × ℕ)) (off x : ℕ)
    (hlo : off ≤ x) (hhi : x < off + (L.map Prod.fst).sum) :
    ∃ a b c, (a, b, c) ∈ withOffsets L off ∧ a ≤ x ∧ x < a + b := by
  induction L generalizing off with
  | nil => simp at hhi; omega
  | cons p rest ih =>
    rcases p with ⟨n, s⟩
    simp only [List.map_cons, List.sum_cons] at hhi
    by_cases hx : x < off + n
    · exact ⟨off, n, s, by simp [withOffsets], hlo, hx⟩
    · obtain ⟨a, b, c, hmem, ha, hb⟩ := ih (off + n) (by omega) (by omega)
      exact ⟨a, b, c, by simp [withOffsets, hmem], ha, hb⟩

/-- Evaluation of `cyclicShiftNatAux` on a point inside an offset-annotated shift component. -/
lemma cyclicShiftNatAux_of_mem_withOffsets (C : List (ℕ × ℕ))
    (off j x a n s : ℕ) (hmem : (a, n, s) ∈ withOffsets C off) (ha : a ≤ x) (hb : x < a + n) :
    cyclicShiftNatAux C off j x = a + (x - a + s * j) % n := by
  induction C generalizing off with
  | nil => simp [withOffsets] at hmem
  | cons p rest ih =>
    rcases p with ⟨n₀, s₀⟩
    simp only [withOffsets, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, hns⟩
      rcases Prod.mk.inj hns with ⟨rfl, rfl⟩
      simp [cyclicShiftNatAux, hb]
    · have hge : off + n₀ ≤ a := by
        have haux : ∀ (L : List (ℕ × ℕ)) (o : ℕ), (a, n, s) ∈ withOffsets L o → o ≤ a := by
          intro L
          induction L with
          | nil => intro o h; simp [withOffsets] at h
          | cons q tl ihL =>
            intro o h
            simp only [withOffsets, List.mem_cons] at h
            rcases h with h1 | h2
            · have := congrArg Prod.fst h1; omega
            · have := ihL (o + q.1) h2; omega
        exact haux rest (off + n₀) htail
      simp only [cyclicShiftNatAux]
      have hnot : ¬ x < off + n₀ := by omega
      simp only [hnot, ↓reduceIte]
      exact ih (off + n₀) htail

private lemma resIntervalGroupAux_of_mem_withOffsets (P : List (ℕ × ℕ))
    (off idx x io l m : ℕ) (hmem : (io, l, m) ∈ withOffsets P off)
    (hlo : io ≤ x) (hhi : x < io + l) :
    ∃ i, resIntervalGroupAux P idx (x - off) = (i, (x - io) % m) ∧
      (∀ y, io ≤ y → y < io + l → resIntervalGroupAux P idx (y - off) = (i, (y - io) % m)) ∧
      (∀ y, off ≤ y → (resIntervalGroupAux P idx (y - off)).1 = i → io ≤ y ∧ y < io + l) := by
  induction P generalizing off idx with
  | nil => simp [withOffsets] at hmem
  | cons p rest ih =>
    rcases p with ⟨l₀, m₀⟩
    simp only [withOffsets, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, hlm⟩
      rcases Prod.mk.inj hlm with ⟨rfl, rfl⟩
      refine ⟨idx, ?_, ?_, ?_⟩
      · simp [resIntervalGroupAux, show x - io < l by omega]
      · intro y hy1 hy2
        simp [resIntervalGroupAux, show y - io < l by omega]
      · intro y hy1 hidx
        simp only [resIntervalGroupAux] at hidx
        split_ifs at hidx with hy2
        · omega
        · have hge : idx + 1 ≤ (resIntervalGroupAux rest (idx + 1) (y - io - l)).1 := by
            have := congrArg Prod.fst (resIntervalGroupAux_add_idx rest 0 (idx + 1) (y - io - l))
            simp only [zero_add] at this; omega
          omega
    · have hge : off + l₀ ≤ io := by
        have haux : ∀ (L : List (ℕ × ℕ)) (o : ℕ), (io, l, m) ∈ withOffsets L o → o ≤ io := by
          intro L
          induction L with
          | nil => intro o h; simp [withOffsets] at h
          | cons q tl ihL =>
            intro o h
            simp only [withOffsets, List.mem_cons] at h
            rcases h with h1 | h2
            · have := congrArg Prod.fst h1; omega
            · have := ihL (o + q.1) h2; omega
        exact haux rest (off + l₀) htail
      obtain ⟨i, hx_eq, hall, hback⟩ := ih (off + l₀) (idx + 1) htail
      have hsub : ∀ z, off + l₀ ≤ z → z - off - l₀ = z - (off + l₀) := fun z _ ↦ by omega
      refine ⟨i, ?_, ?_, ?_⟩
      · simp only [resIntervalGroupAux]
        have hnot : ¬ x - off < l₀ := by omega
        simp only [hnot, ↓reduceIte, hsub x (by omega)]
        exact hx_eq
      · intro y hy1 hy2
        simp only [resIntervalGroupAux]
        have hnot : ¬ y - off < l₀ := by omega
        simp only [hnot, ↓reduceIte, hsub y (by omega)]
        exact hall y hy1 hy2
      · intro y hy1 hidx
        simp only [resIntervalGroupAux] at hidx
        split_ifs at hidx with hy2
        · exfalso
          have hige : idx + 1 ≤ i := by
            have hadd :=
              congrArg Prod.fst (resIntervalGroupAux_add_idx rest 0 (idx + 1) (x - (off + l₀)))
            rw [zero_add] at hadd
            have := congrArg Prod.fst hx_eq
            omega
          omega
        · rw [hsub y (by omega)] at hidx
          exact hback y (by omega) hidx

/-- When shift component list `C` aligns with partition `P`, `cyclicShiftNat C j` preserves and
reflects group membership in `resIntervalGroups P`. -/
theorem sameGroup_cyclicShiftNat_iff {P C : List (ℕ × ℕ)}
    (hP : resIntervalValid P = true) (hC : shiftCompsValid C = true)
    (hv : shiftTotal C = resIntervalTotal P) (halign : shiftAlignsPartition P C = true)
    (j : ℕ) {x y : ℕ} (hx : x < resIntervalTotal P) (hy : y < resIntervalTotal P) :
    resIntervalGroup P (cyclicShiftNat C j x) = resIntervalGroup P (cyclicShiftNat C j y) ↔
      resIntervalGroup P x = resIntervalGroup P y := by
  have hxC : x < shiftTotal C := hv.symm ▸ hx
  have hyC : y < shiftTotal C := hv.symm ▸ hy
  obtain ⟨cox, nx, sx, hcx_mem, hcx_lo, hcx_hi⟩ :=
    mem_withOffsets_exists C 0 x (Nat.zero_le x) (by simpa [shiftTotal] using hxC)
  obtain ⟨coy, ny, sy, hcy_mem, hcy_lo, hcy_hi⟩ :=
    mem_withOffsets_exists C 0 y (Nat.zero_le y) (by simpa [shiftTotal] using hyC)
  have halign' : ∀ c ∈ withOffsets C 0, ∃ p ∈ withOffsets P 0,
      p.1 ≤ c.1 ∧ c.1 + c.2.1 ≤ p.1 + p.2.1 ∧
        (p.2.2 = 1 ∨ p.2.2 = p.2.1 ∨ (c.1 = p.1 ∧ c.2.1 = p.2.1 ∧ c.2.1 % p.2.2 = 0)) := by
    simp only [shiftAlignsPartition, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at halign
    exact halign
  obtain ⟨⟨iox, lx, mx⟩, hpx_mem, hpx_lo, hpx_hi, hpx_case⟩ := halign' (cox, nx, sx) hcx_mem
  obtain ⟨⟨ioy, ly, my⟩, hpy_mem, hpy_lo, hpy_hi, _⟩ := halign' (coy, ny, sy) hcy_mem
  dsimp only at hpx_lo hpx_hi hpx_case hpy_lo hpy_hi
  have hpos_fst : ∀ {L : List (ℕ × ℕ)} {a b c : ℕ}, (∀ q ∈ L, 0 < q.1) →
      (a, b, c) ∈ withOffsets L 0 → 0 < b := by
    intro L a b c hq hmem
    have haux : ∀ (M : List (ℕ × ℕ)) (o : ℕ), (∀ q ∈ M, 0 < q.1) →
        (a, b, c) ∈ withOffsets M o → 0 < b := by
      intro M
      induction M with
      | nil => intro o _ h; simp [withOffsets] at h
      | cons q tl ihM =>
        intro o hq' h
        simp only [withOffsets, List.mem_cons] at h
        rcases h with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨_, h2'⟩
          rcases Prod.mk.inj h2' with ⟨rfl, _⟩
          exact hq' q (by simp)
        · exact ihM (o + q.1) (fun r hr ↦ hq' r (by simp [hr])) h2
    exact haux L 0 hq hmem
  have hC_pos : ∀ q ∈ C, 0 < q.1 := fun q hq ↦ by
    simp only [shiftCompsValid, List.all_eq_true, decide_eq_true_eq] at hC
    exact (hC q hq).1
  have hnx : 0 < nx := hpos_fst hC_pos hcx_mem
  have hny : 0 < ny := hpos_fst hC_pos hcy_mem
  have hsx_eq : cyclicShiftNat C j x = cox + (x - cox + sx * j) % nx :=
    cyclicShiftNatAux_of_mem_withOffsets C 0 j x cox nx sx hcx_mem hcx_lo hcx_hi
  have hsy_eq : cyclicShiftNat C j y = coy + (y - coy + sy * j) % ny :=
    cyclicShiftNatAux_of_mem_withOffsets C 0 j y coy ny sy hcy_mem hcy_lo hcy_hi
  have hsx_in : iox ≤ cyclicShiftNat C j x ∧ cyclicShiftNat C j x < iox + lx := by
    have := Nat.mod_lt (x - cox + sx * j) hnx; omega
  have hsy_in : ioy ≤ cyclicShiftNat C j y ∧ cyclicShiftNat C j y < ioy + ly := by
    have := Nat.mod_lt (y - coy + sy * j) hny; omega
  obtain ⟨ix, hgx, hgx_all, hgx_back⟩ :=
    resIntervalGroupAux_of_mem_withOffsets P 0 0 x iox lx mx hpx_mem (by omega) (by omega)
  obtain ⟨iy, hgy, hgy_all, _⟩ :=
    resIntervalGroupAux_of_mem_withOffsets P 0 0 y ioy ly my hpy_mem (by omega) (by omega)
  have hgx' : resIntervalGroup P x = (ix, (x - iox) % mx) := by simpa [resIntervalGroup] using hgx
  have hgy' : resIntervalGroup P y = (iy, (y - ioy) % my) := by simpa [resIntervalGroup] using hgy
  have hgsx' : resIntervalGroup P (cyclicShiftNat C j x) =
      (ix, (cyclicShiftNat C j x - iox) % mx) := by
    simpa [resIntervalGroup] using hgx_all (cyclicShiftNat C j x) hsx_in.1 hsx_in.2
  have hgsy' : resIntervalGroup P (cyclicShiftNat C j y) =
      (iy, (cyclicShiftNat C j y - ioy) % my) := by
    simpa [resIntervalGroup] using hgy_all (cyclicShiftNat C j y) hsy_in.1 hsy_in.2
  rw [hgsx', hgsy', hgx', hgy']
  by_cases hixy : ix = iy
  · subst hixy
    have hy_in_x : iox ≤ y ∧ y < iox + lx := by
      have h1 : (resIntervalGroupAux P 0 (y - 0)).1 = ix := by
        simpa [resIntervalGroup] using congrArg Prod.fst hgy'
      exact hgx_back y (Nat.zero_le y) h1
    have hsy_in_x : iox ≤ cyclicShiftNat C j y ∧ cyclicShiftNat C j y < iox + lx := by
      have h1 : (resIntervalGroupAux P 0 (cyclicShiftNat C j y - 0)).1 = ix := by
        simpa [resIntervalGroup] using congrArg Prod.fst hgsy'
      exact hgx_back (cyclicShiftNat C j y) (Nat.zero_le _) h1
    have hgy_x : resIntervalGroup P y = (ix, (y - iox) % mx) := by
      simpa [resIntervalGroup] using hgx_all y hy_in_x.1 hy_in_x.2
    have hgsy_x : resIntervalGroup P (cyclicShiftNat C j y) =
        (ix, (cyclicShiftNat C j y - iox) % mx) := by
      simpa [resIntervalGroup] using hgx_all (cyclicShiftNat C j y) hsy_in_x.1 hsy_in_x.2
    have hgy_mod : (y - ioy) % my = (y - iox) % mx := by
      have := hgy'.symm.trans hgy_x; exact congrArg Prod.snd this
    have hgsy_mod : (cyclicShiftNat C j y - ioy) % my = (cyclicShiftNat C j y - iox) % mx := by
      have := hgsy'.symm.trans hgsy_x; exact congrArg Prod.snd this
    rw [hgy_mod, hgsy_mod]
    simp only [Prod.mk.injEq, true_and]
    rcases hpx_case with hmx1 | hmxl | ⟨hco_eq, hnl_eq, hmod_eq⟩
    · simp [hmx1, Nat.mod_one]
    · rw [hmxl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      constructor
      · intro h
        have heq : cyclicShiftNat C j x = cyclicShiftNat C j y := by omega
        have := cyclicShiftNat_inj hC j hxC hyC heq
        omega
      · intro h
        have heq : x = y := by omega
        rw [heq]
    · subst hco_eq
      subst hnl_eq
      have hsy_same : cyclicShiftNat C j y = cox + (y - cox + sx * j) % nx :=
        cyclicShiftNatAux_of_mem_withOffsets C 0 j y cox nx sx hcx_mem hy_in_x.1 hy_in_x.2
      rw [hsx_eq, hsy_same, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      have hmx_pos : 0 < mx := by
        have haux : ∀ (L : List (ℕ × ℕ)) (o : ℕ), (∀ q ∈ L, 0 < q.2) →
            (cox, nx, mx) ∈ withOffsets L o → 0 < mx := by
          intro L
          induction L with
          | nil => intro o _ h; simp [withOffsets] at h
          | cons q tl ihL =>
            intro o hq h
            simp only [withOffsets, List.mem_cons] at h
            rcases h with h1 | h2
            · rcases Prod.mk.inj h1 with ⟨_, h2'⟩
              rcases Prod.mk.inj h2' with ⟨_, rfl⟩
              exact hq q (by simp)
            · exact ihL (o + q.1) (fun r hr ↦ hq r (by simp [hr])) h2
        simp only [resIntervalValid, List.all_eq_true, decide_eq_true_eq] at hP
        exact haux P 0 (fun q hq ↦ (hP q hq).2.1) hpx_mem
      have hdvd : mx ∣ nx := Nat.dvd_of_mod_eq_zero hmod_eq
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
      constructor
      · exact mod_cancel_add_right hmx_pos
      · intro h
        rw [Nat.add_mod, h, ← Nat.add_mod]
  · simp [hixy]

end CyclicShiftPermutations

end

end BlockDesign
