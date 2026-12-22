module

public import PaperLib.Combinatorics.PermutationPattern.CycleAvoidance
public import PaperLib.Combinatorics.PermutationPattern.SchroderOrbit
public import PaperLib.Combinatorics.PermutationPattern.SkewSum

/-!
# Intervals, Simple Permutations, Indecomposable Factorizations, and Forced Subpatterns

Develops contiguous intervals of finite permutations, the Albert–Atkinson interval closure laws
(overlapping intersection, overlapping union, and proper-overlap set differences), simple
permutations and their full dihedral invariance and small-size classification, prefix-cut criteria
and left/right cancellation and unique factorizations for `PatternPerm.IsSumIrreducible` and
`PatternPerm.IsSkewIrreducible`, block-containment equivalences across `⊕` and `⊖`, and forced
length-`3` and length-`4` subpatterns of simple permutations under standard Lean axioms.

## Main declarations

- **Remaining canonical small patterns and `41352`**: `PatternPerm.perm1342`,
  `PatternPerm.perm3214`, `PatternPerm.perm4231`, `PatternPerm.perm41352`,
  `PatternPerm.permsOfSize_two_eq`, `PatternPerm.eq_of_size_eq_two`,
  `PatternPerm.permsOfSize_four_eq`, `PatternPerm.perm4231_le_iff`, and
  `PatternPerm.avoids_perm4231_iff`.
- **Contiguous intervals and closure laws**: `Equiv.Perm.IsInterval`, `PatternPerm.IsInterval`,
  `Decidable` instances, value-span criteria (`PatternPerm.isInterval_iff_max'_sub_min'`,
  `PatternPerm.isInterval_iff_exists_nat_span`, `PatternPerm.card_image_Icc_of_isInterval`), and
  closure under overlapping intersection, union, and set differences (`IsInterval.inter`,
  `IsInterval.union`, `IsInterval.sdiff_left`, `IsInterval.sdiff_right`).
- **Simple permutations**: `Equiv.Perm.IsSimplePerm`, `PatternPerm.IsSimplePerm`, `Decidable`
  instances, dihedral invariance (`isSimplePerm_reverse`, `isSimplePerm_complement`,
  `isSimplePerm_revComplement`, `isSimplePerm_inv`), and small-size classification
  (`isSimplePerm_of_size_le_two`, `not_isSimplePerm_of_size_eq_three`,
  `isSimplePerm_iff_of_size_eq_four`, `isSimplePerm_perm2413`, `isSimplePerm_perm3142`,
  `isSimplePerm_perm41352`).
- **Irreducibility cuts, unique decompositions, block avoidance, and forced subpatterns**:
  `PatternPerm.isSumReducible_iff_exists_cut`, `PatternPerm.isSkewReducible_iff_exists_cut`,
  `PatternPerm.IsSimplePerm.isSumIrreducible`, `PatternPerm.IsSimplePerm.isSkewIrreducible`,
  `PatternPerm.directSum_inj_of_size_eq`, `PatternPerm.skewSum_inj_of_size_eq`,
  `PatternPerm.directSum_inj_of_isSumIrreducible_left`,
  `PatternPerm.directSum_inj_of_isSumIrreducible_right`,
  `PatternPerm.skewSum_inj_of_isSkewIrreducible_left`,
  `PatternPerm.skewSum_inj_of_isSkewIrreducible_right`,
  `PatternPerm.existsUnique_directSum_right_irreducible`,
  `PatternPerm.existsUnique_skewSum_left_irreducible`,
  `PatternPerm.existsUnique_skewSum_right_irreducible`,
  `PatternPerm.le_directSum_iff_of_isSumIrreducible`,
  `PatternPerm.avoids_directSum_iff_of_isSumIrreducible`,
  `PatternPerm.le_skewSum_iff_of_isSkewIrreducible`,
  `PatternPerm.avoids_skewSum_iff_of_isSkewIrreducible`,
  `PatternPerm.not_inductivelySeparable_of_isSimplePerm_of_three_le`,
  `PatternPerm.IsSimplePerm.perm2413_le_or_perm3142_le`, and
  `PatternPerm.IsSimplePerm.length_three_patterns_le`.

## References

* Kai Ting Keshia Yap, David Wehlau, Imed Zaguia, *Permutations Avoiding Certain
  Partially-ordered Patterns*, arXiv:2101.12061 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Remaining canonical length-4 patterns and `perm41352` -/

namespace PatternPerm

section CanonicalSmallPatterns

/-- The length-4 pattern `1342` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1`). -/
@[expose] def perm1342 : PatternPerm := ofList [1, 3, 4, 2] (by decide) (by decide) (by decide)

/-- The length-4 pattern `3214` (`0 ↦ 2, 1 ↦ 1, 2 ↦ 0, 3 ↦ 3`). -/
@[expose] def perm3214 : PatternPerm := ofList [3, 2, 1, 4] (by decide) (by decide) (by decide)

/-- The length-4 pattern `4231` (`0 ↦ 3, 1 ↦ 1, 2 ↦ 2, 3 ↦ 0`). -/
@[expose] def perm4231 : PatternPerm := ofList [4, 2, 3, 1] (by decide) (by decide) (by decide)

/-- The simple length-5 pattern `41352` (`0 ↦ 3, 1 ↦ 0, 2 ↦ 2, 3 ↦ 4, 4 ↦ 1`). -/
@[expose] def perm41352 : PatternPerm := ofList [4, 1, 3, 5, 2] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm1342 : perm1342.size = 4 := rfl

@[simp, grind =] theorem size_perm3214 : perm3214.size = 4 := rfl

@[simp, grind =] theorem size_perm4231 : perm4231.size = 4 := rfl

@[simp, grind =] theorem size_perm41352 : perm41352.size = 5 := rfl

/-- Entry values of the pattern `perm1342`. -/
theorem val_perm_perm1342 (i : Fin 4) :
    (perm1342.perm i).val = ([0, 2, 3, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm3214`. -/
theorem val_perm_perm3214 (i : Fin 4) :
    (perm3214.perm i).val = ([2, 1, 0, 3] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm4231`. -/
theorem val_perm_perm4231 (i : Fin 4) :
    (perm4231.perm i).val = ([3, 1, 2, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm41352`. -/
theorem val_perm_perm41352 (i : Fin 5) :
    (perm41352.perm i).val = ([3, 0, 2, 4, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- The two canonical length-2 patterns exhaust `permsOfSize 2`. -/
theorem permsOfSize_two_eq : permsOfSize 2 = {perm12, perm21} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_permsOfSize]; decide)
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact mem_permsOfSize.mpr rfl

/-- Every permutation of size `2` is either `12` or `21`. -/
theorem eq_of_size_eq_two {π : PatternPerm} (h : π.size = 2) : π = perm12 ∨ π = perm21 := by
  have hmem : π ∈ permsOfSize 2 := mem_permsOfSize.mpr h
  rw [permsOfSize_two_eq] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- The `24` canonical named length-4 patterns exhaust `permsOfSize 4`. -/
theorem permsOfSize_four_eq :
    permsOfSize 4 =
      {perm1234, perm1243, perm1324, perm1342, perm1423, perm1432,
       perm2134, perm2143, perm2314, perm2341, perm2413, perm2431,
       perm3124, perm3142, perm3214, perm3241, perm3412, perm3421,
       perm4123, perm4132, perm4213, perm4231, perm4312, perm4321} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_permsOfSize]; decide)
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_permsOfSize.mpr rfl

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0) (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm (pos4 i j k l a) < π.perm (pos4 i j k l b) ∧
        π.perm (pos4 i j k l b) < π.perm (pos4 i j k l c) ∧
        π.perm (pos4 i j k l c) < π.perm (pos4 i j k l d) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha; have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc; have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 4, pos4 (f 0) (f 1) (f 2) (f 3) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hab, hbc, hcd⟩
      have hsm : StrictMono (fun x : Fin 4 ↦ π.perm (pos4 i j k l (p.symm x))) :=
        (strictMono_fin4_iff _).mpr
          ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos4 i j k l)
          ((strictMono_fin4_iff (pos4 i j k l)).mpr ⟨hij, hjk, hkl⟩),
        (isOrderIsomorphic_def _ _).mpr fun u v ↦ ?_⟩⟩
      simpa only [OrderEmbedding.coe_ofStrictMono, Equiv.symm_apply_apply] using
        hsm.lt_iff_lt (a := p u) (b := p v)

/-- `4231` is contained in `π` iff there exist `i < j < k < l` with `π(l) < π(j) < π(k) < π(i)`. -/
theorem perm4231_le_iff (π : PatternPerm) :
    perm4231 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm l < π.perm j ∧ π.perm j < π.perm k ∧ π.perm k < π.perm i :=
  le_iff_quad size_perm4231 3 1 2 0
    (val_perm_perm4231 3) (val_perm_perm4231 1) (val_perm_perm4231 2) (val_perm_perm4231 0)

/-- `π` avoids `4231` iff no `i < j < k < l` satisfies `π(l) < π(j) < π(k) < π(i)`. -/
theorem avoids_perm4231_iff (π : PatternPerm) :
    π.Avoids perm4231 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm l < π.perm j ∧ π.perm j < π.perm k ∧ π.perm k < π.perm i) :=
  (avoids_iff.trans (perm4231_le_iff π).not).trans not_exists_quad

end CanonicalSmallPatterns

end PatternPerm

namespace Equiv.Perm

/-! ### 2. Contiguous intervals and simple permutations -/

section IntervalsAndSimple

private lemma map_val_Icc_fin {n : ℕ} (a b : Fin n) :
    (Finset.Icc a b).map Fin.valEmbedding = Finset.Icc a.val b.val := by
  ext m
  simp only [Finset.mem_map, Finset.mem_Icc, Fin.valEmbedding_apply, Fin.le_def]
  exact ⟨fun ⟨x, ⟨ha, hb⟩, hxm⟩ ↦ ⟨hxm ▸ ha, hxm ▸ hb⟩,
    fun ⟨ha, hb⟩ ↦ ⟨⟨m, lt_of_le_of_lt hb b.isLt⟩, ⟨ha, hb⟩, rfl⟩⟩

private lemma card_Icc_fin {n : ℕ} (a b : Fin n) :
    (Finset.Icc a b).card = b.val + 1 - a.val := by
  have h := congrArg Finset.card (map_val_Icc_fin a b)
  rwa [Finset.card_map, Nat.card_Icc] at h

private lemma mem_image_perm {n : ℕ} (σ : Perm (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    σ x ∈ S.image σ ↔ x ∈ S :=
  ⟨fun h ↦ by rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩; exact σ.injective hyx ▸ hy,
   Finset.mem_image_of_mem σ⟩

private lemma Icc_inter_Icc_fin {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n) :
    Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂ = Finset.Icc (max a₁ a₂) (min b₁ b₂) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_Icc, max_le_iff, le_min_iff]; tauto

private lemma Icc_union_Icc_of_overlap {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (hov : max a₁ a₂ ≤ min b₁ b₂) :
    Finset.Icc a₁ b₁ ∪ Finset.Icc a₂ b₂ = Finset.Icc (min a₁ a₂) (max b₁ b₂) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc, Fin.le_def, Fin.val_min, Fin.val_max,
    min_le_iff, le_max_iff] at hov ⊢
  omega

private lemma exists_Icc_eq_sdiff_Icc {n : ℕ} {c₁ d₁ c₂ d₂ x₁ x₂ x₀ : Fin n}
    (hx₀ : x₀ ∈ Finset.Icc c₁ d₁ ∧ x₀ ∈ Finset.Icc c₂ d₂)
    (hx₁ : x₁ ∈ Finset.Icc c₁ d₁ ∧ x₁ ∉ Finset.Icc c₂ d₂)
    (hx₂ : x₂ ∈ Finset.Icc c₂ d₂ ∧ x₂ ∉ Finset.Icc c₁ d₁) :
    ∃ c d : Fin n, c ≤ d ∧ Finset.Icc c₁ d₁ \ Finset.Icc c₂ d₂ = Finset.Icc c d := by
  simp only [Finset.mem_Icc, Fin.le_def] at hx₀ hx₁ hx₂
  by_cases hlt : c₁.val < c₂.val
  · refine ⟨c₁, ⟨c₂.val - 1, by omega⟩, Fin.le_def.mpr (by simp only; omega), ?_⟩
    ext y; simp only [Finset.mem_sdiff, Finset.mem_Icc, Fin.le_def]; omega
  · refine ⟨⟨d₂.val + 1, by omega⟩, d₁, Fin.le_def.mpr (by simp only; omega), ?_⟩
    ext y; simp only [Finset.mem_sdiff, Finset.mem_Icc, Fin.le_def]; omega

private lemma image_revPerm_Icc {n : ℕ} (a b : Fin n) :
    (Finset.Icc a b).image Fin.revPerm = Finset.Icc b.rev a.rev := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Fin.revPerm_apply]
  refine ⟨fun ⟨y, ⟨ha, hb⟩, hyx⟩ ↦ ?_, fun ⟨hb, ha⟩ ↦ ⟨x.rev, ?_, x.rev_rev⟩⟩
  · subst hyx; exact ⟨Fin.rev_le_rev.mpr hb, Fin.rev_le_rev.mpr ha⟩
  · exact ⟨Fin.le_rev_iff.mp ha, Fin.rev_le_iff.mp hb⟩

/-- A pair `(a, b)` in `Fin n` is a contiguous *interval* of `σ : Perm (Fin n)` when `a ≤ b` and
the image `(Finset.Icc a b).image σ` is a contiguous interval `Finset.Icc c d` with `c ≤ d`. -/
def IsInterval {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) : Prop :=
  a ≤ b ∧ ∃ c d : Fin n, c ≤ d ∧ (Finset.Icc a b).image σ = Finset.Icc c d

/-- Definitional unfolding of `Equiv.Perm.IsInterval`. -/
theorem isInterval_def {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    σ.IsInterval a b ↔
      a ≤ b ∧ ∃ c d : Fin n, c ≤ d ∧ (Finset.Icc a b).image σ = Finset.Icc c d := by rfl

/-- Characterization of `Equiv.Perm.IsInterval` in terms of `Finset.Icc` images. -/
theorem isInterval_iff {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    σ.IsInterval a b ↔
      a ≤ b ∧ ∃ c d : Fin n, c ≤ d ∧ (Finset.Icc a b).image σ = Finset.Icc c d := by rfl

/-- Every interval `(a, b)` of `σ` satisfies `a ≤ b`. -/
theorem IsInterval.le {n : ℕ} {σ : Perm (Fin n)} {a b : Fin n} (h : σ.IsInterval a b) : a ≤ b :=
  h.1

/-- Every singleton `(a, a)` is a trivial interval of `σ`. -/
@[simp, grind .] theorem isInterval_refl {n : ℕ} (σ : Perm (Fin n)) (a : Fin n) :
    σ.IsInterval a a := ⟨le_rfl, σ a, σ a, le_rfl, by simp⟩

/-- The full domain `(0, Fin.last n)` is a trivial interval of `σ : Perm (Fin (n + 1))`. -/
@[simp, grind .] theorem isInterval_zero_last {n : ℕ} (σ : Perm (Fin (n + 1))) :
    σ.IsInterval 0 (Fin.last n) := by
  refine ⟨Fin.zero_le _, 0, Fin.last n, Fin.zero_le _, ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc, Fin.zero_le, Fin.le_last, and_self, true_and,
    iff_true]
  exact ⟨σ.symm y, σ.apply_symm_apply y⟩

/-- The image of an interval `(a, b)` under `σ` has cardinality `b.val + 1 - a.val`. -/
theorem card_image_Icc_of_isInterval {n : ℕ} {σ : Perm (Fin n)} {a b : Fin n}
    (_h : σ.IsInterval a b) :
    ((Finset.Icc a b).image σ).card = b.val + 1 - a.val := by
  rw [Finset.card_image_of_injective _ σ.injective, card_Icc_fin a b]

/-- For `a ≤ b`, `(a, b)` is an interval of `σ` iff the difference between the maximum and minimum
values of `σ` on `Finset.Icc a b` equals `b.val - a.val`. -/
theorem isInterval_iff_max'_sub_min' {n : ℕ} (σ : Perm (Fin n)) {a b : Fin n} (hab : a ≤ b) :
    σ.IsInterval a b ↔
      let S := (Finset.Icc a b).image σ
      let hS : S.Nonempty := ⟨σ a, Finset.mem_image_of_mem σ (Finset.left_mem_Icc.mpr hab)⟩
      (S.max' hS).val - (S.min' hS).val = b.val - a.val := by
  dsimp only
  let S := (Finset.Icc a b).image σ
  have hS : S.Nonempty := ⟨σ a, Finset.mem_image_of_mem σ (Finset.left_mem_Icc.mpr hab)⟩
  have hcardS : S.card = b.val + 1 - a.val := by
    rw [Finset.card_image_of_injective _ σ.injective, card_Icc_fin a b]
  let c₀ := S.min' hS; let d₀ := S.max' hS
  have hc₀d₀ : c₀ ≤ d₀ := Finset.min'_le S d₀ (Finset.max'_mem S hS)
  have hsub : S ⊆ Finset.Icc c₀ d₀ := fun v hv ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le S v hv, Finset.le_max' S v hv⟩
  rw [isInterval_iff]
  constructor
  · rintro ⟨_, c, d, hcd, heq⟩
    have hc_mem : c ∈ S := by change c ∈ (Finset.Icc a b).image σ; rw [heq]; simp [hcd]
    have hd_mem : d ∈ S := by change d ∈ (Finset.Icc a b).image σ; rw [heq]; simp [hcd]
    have hc₀_mem : c₀ ∈ Finset.Icc c d := heq ▸ Finset.min'_mem S hS
    have hd₀_mem : d₀ ∈ Finset.Icc c d := heq ▸ Finset.max'_mem S hS
    have hc : c₀ = c := le_antisymm (Finset.min'_le S c hc_mem) (Finset.mem_Icc.mp hc₀_mem).1
    have hd : d₀ = d := le_antisymm (Finset.mem_Icc.mp hd₀_mem).2 (Finset.le_max' S d hd_mem)
    have hcard_eq : S.card = (Finset.Icc c d).card := congrArg Finset.card heq
    rw [hcardS, card_Icc_fin c d] at hcard_eq
    have hab' : a.val ≤ b.val := hab; have hcd' : c.val ≤ d.val := hcd
    change d₀.val - c₀.val = b.val - a.val; rw [hc, hd]; omega
  · intro hspan
    refine ⟨hab, c₀, d₀, hc₀d₀, Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [card_Icc_fin c₀ d₀, hcardS]
    have hab' : a.val ≤ b.val := hab; have hc₀d₀' : c₀.val ≤ d₀.val := hc₀d₀
    change d₀.val - c₀.val = b.val - a.val at hspan; omega

/-- Computable decidability of `Equiv.Perm.IsInterval`. -/
instance instDecidableIsInterval {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    Decidable (σ.IsInterval a b) :=
  if hab : a ≤ b then decidable_of_iff _ (isInterval_iff_max'_sub_min' σ hab).symm
  else isFalse fun h ↦ hab h.le

/-- Value-span characterization of `Equiv.Perm.IsInterval` in `ℕ`. -/
theorem isInterval_iff_exists_nat_span {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    σ.IsInterval a b ↔
      a ≤ b ∧ ∃ c : ℕ, ∀ i : Fin n,
        a ≤ i ∧ i ≤ b ↔ c ≤ (σ i).val ∧ (σ i).val ≤ c + (b.val - a.val) := by
  rw [isInterval_iff]
  constructor
  · rintro ⟨hab, c, d, hcd, heq⟩
    have hcard : ((Finset.Icc a b).image σ).card = (Finset.Icc c d).card :=
      congrArg Finset.card heq
    rw [Finset.card_image_of_injective _ σ.injective, card_Icc_fin a b, card_Icc_fin c d] at hcard
    have hab' : a.val ≤ b.val := hab; have hcd' : c.val ≤ d.val := hcd
    have hdval : d.val = c.val + (b.val - a.val) := by omega
    refine ⟨hab, c.val, fun i ↦ ?_⟩
    have hmem : σ i ∈ Finset.Icc c d ↔ i ∈ Finset.Icc a b := by rw [← heq, mem_image_perm]
    simpa only [Finset.mem_Icc, Fin.le_def, hdval] using hmem.symm
  · rintro ⟨hab, c, hspan⟩
    have hab' : a.val ≤ b.val := hab
    have hsub : ((Finset.Icc a b).image σ).map Fin.valEmbedding ⊆
        Finset.Icc c (c + (b.val - a.val)) := by
      intro m hm
      rcases Finset.mem_map.mp hm with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact Finset.mem_Icc.mpr ((hspan i).mp (Finset.mem_Icc.mp hi))
    have heq_nat : ((Finset.Icc a b).image σ).map Fin.valEmbedding =
        Finset.Icc c (c + (b.val - a.val)) := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_map, Finset.card_image_of_injective _ σ.injective,
        card_Icc_fin a b, Nat.card_Icc]
      omega
    have hd_mem : c + (b.val - a.val) ∈ ((Finset.Icc a b).image σ).map Fin.valEmbedding := by
      rw [heq_nat, Finset.mem_Icc]; omega
    rcases Finset.mem_map.mp hd_mem with ⟨dmax, _, hdmax_eq⟩
    have hd_lt : c + (b.val - a.val) < n := hdmax_eq ▸ dmax.isLt
    let c' : Fin n := ⟨c, by omega⟩; let d' : Fin n := ⟨c + (b.val - a.val), hd_lt⟩
    refine ⟨hab, c', d', Fin.le_def.mpr (by dsimp [c', d']; omega), ?_⟩
    ext v; simp only [Finset.mem_image, Finset.mem_Icc, Fin.le_def]
    refine ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ (hspan i).mp hi, fun hv ↦ ?_⟩
    exact ⟨σ.symm v, (hspan (σ.symm v)).mpr (by simpa [c', d'] using hv), σ.apply_symm_apply v⟩

/-- The intersection of two overlapping intervals of `σ` is an interval of `σ`. -/
theorem IsInterval.inter {n : ℕ} {σ : Perm (Fin n)} {a₁ b₁ a₂ b₂ : Fin n}
    (h₁ : σ.IsInterval a₁ b₁) (h₂ : σ.IsInterval a₂ b₂) (hov : max a₁ a₂ ≤ min b₁ b₂) :
    σ.IsInterval (max a₁ a₂) (min b₁ b₂) := by
  rcases h₁ with ⟨_, c₁, d₁, _, heq₁⟩; rcases h₂ with ⟨_, c₂, d₂, _, heq₂⟩
  have hx₀ : σ (max a₁ a₂) ∈ Finset.Icc c₁ d₁ ∩ Finset.Icc c₂ d₂ := by
    rw [← heq₁, ← heq₂, ← Finset.image_inter _ _ σ.injective, Icc_inter_Icc_fin]
    exact Finset.mem_image_of_mem σ (Finset.left_mem_Icc.mpr hov)
  rw [Icc_inter_Icc_fin, Finset.mem_Icc] at hx₀
  refine ⟨hov, max c₁ c₂, min d₁ d₂, hx₀.1.trans hx₀.2, ?_⟩
  rw [← Icc_inter_Icc_fin, Finset.image_inter _ _ σ.injective, heq₁, heq₂, Icc_inter_Icc_fin]

/-- The union of two overlapping intervals of `σ` is an interval of `σ`. -/
theorem IsInterval.union {n : ℕ} {σ : Perm (Fin n)} {a₁ b₁ a₂ b₂ : Fin n}
    (h₁ : σ.IsInterval a₁ b₁) (h₂ : σ.IsInterval a₂ b₂) (hov : max a₁ a₂ ≤ min b₁ b₂) :
    σ.IsInterval (min a₁ a₂) (max b₁ b₂) := by
  rcases h₁ with ⟨ha₁, c₁, d₁, hc₁, heq₁⟩; rcases h₂ with ⟨_, c₂, d₂, _, heq₂⟩
  have hx₀ : σ (max a₁ a₂) ∈ Finset.Icc c₁ d₁ ∩ Finset.Icc c₂ d₂ := by
    rw [← heq₁, ← heq₂, ← Finset.image_inter _ _ σ.injective, Icc_inter_Icc_fin]
    exact Finset.mem_image_of_mem σ (Finset.left_mem_Icc.mpr hov)
  rw [Icc_inter_Icc_fin, Finset.mem_Icc] at hx₀
  refine ⟨(min_le_left _ _).trans (ha₁.trans (le_max_left _ _)), min c₁ c₂, max d₁ d₂,
    (min_le_left _ _).trans (hc₁.trans (le_max_left _ _)), ?_⟩
  rw [← Icc_union_Icc_of_overlap hov, Finset.image_union, heq₁, heq₂,
    Icc_union_Icc_of_overlap (hx₀.1.trans hx₀.2)]

private lemma overlap_image_witnesses {n : ℕ} {σ : Perm (Fin n)} {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : Fin n}
    (heq₁ : (Finset.Icc a₁ b₁).image σ = Finset.Icc c₁ d₁)
    (heq₂ : (Finset.Icc a₂ b₂).image σ = Finset.Icc c₂ d₂)
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (hb : b₁ < b₂) :
    (σ a₂ ∈ Finset.Icc c₁ d₁ ∧ σ a₂ ∈ Finset.Icc c₂ d₂) ∧
      (σ a₁ ∈ Finset.Icc c₁ d₁ ∧ σ a₁ ∉ Finset.Icc c₂ d₂) ∧
      (σ b₂ ∈ Finset.Icc c₂ d₂ ∧ σ b₂ ∉ Finset.Icc c₁ d₁) := by
  rw [← heq₁, ← heq₂]; simp only [mem_image_perm, Finset.mem_Icc]
  exact ⟨⟨⟨ha.le, hab⟩, ⟨le_rfl, hab.trans hb.le⟩⟩,
    ⟨⟨le_rfl, ha.le.trans hab⟩, fun h ↦ ha.not_ge h.1⟩,
    ⟨⟨hab.trans hb.le, le_rfl⟩, fun h ↦ hb.not_ge h.2⟩⟩

/-- Left set difference of two properly overlapping intervals `a₁ < a₂ ≤ b₁ < b₂` of `σ`. -/
theorem IsInterval.sdiff_left {n : ℕ} {σ : Perm (Fin n)} {a₁ b₁ a₂ b₂ : Fin n}
    (h₁ : σ.IsInterval a₁ b₁) (h₂ : σ.IsInterval a₂ b₂)
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (hb : b₁ < b₂) :
    σ.IsInterval a₁ ⟨a₂.val - 1, by omega⟩ := by
  rcases h₁ with ⟨_, c₁, d₁, _, heq₁⟩; rcases h₂ with ⟨_, c₂, d₂, _, heq₂⟩
  obtain ⟨hx₀, hx₁, hx₂⟩ := overlap_image_witnesses heq₁ heq₂ ha hab hb
  obtain ⟨c, d, hcd, hcd_eq⟩ := exists_Icc_eq_sdiff_Icc hx₀ hx₁ hx₂
  have hsdiff : Finset.Icc a₁ ⟨a₂.val - 1, by omega⟩ = Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_sdiff, Fin.le_def] at ha hab hb ⊢; omega
  refine ⟨Fin.le_def.mpr (by simp only; omega), c, d, hcd, ?_⟩
  rw [hsdiff, Finset.image_sdiff _ _ σ.injective, heq₁, heq₂, hcd_eq]

/-- Right set difference of two properly overlapping intervals `a₁ < a₂ ≤ b₁ < b₂` of `σ`. -/
theorem IsInterval.sdiff_right {n : ℕ} {σ : Perm (Fin n)} {a₁ b₁ a₂ b₂ : Fin n}
    (h₁ : σ.IsInterval a₁ b₁) (h₂ : σ.IsInterval a₂ b₂)
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (hb : b₁ < b₂) :
    σ.IsInterval ⟨b₁.val + 1, lt_of_le_of_lt hb b₂.isLt⟩ b₂ := by
  rcases h₁ with ⟨_, c₁, d₁, _, heq₁⟩; rcases h₂ with ⟨_, c₂, d₂, _, heq₂⟩
  obtain ⟨hx₀, hx₁, hx₂⟩ := overlap_image_witnesses heq₁ heq₂ ha hab hb
  obtain ⟨c, d, hcd, hcd_eq⟩ := exists_Icc_eq_sdiff_Icc ⟨hx₀.2, hx₀.1⟩ hx₂ hx₁
  have hsdiff : Finset.Icc ⟨b₁.val + 1, lt_of_le_of_lt hb b₂.isLt⟩ b₂ =
      Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_sdiff, Fin.le_def] at ha hab hb ⊢; omega
  refine ⟨Fin.le_def.mpr (by simp only; omega), c, d, hcd, ?_⟩
  rw [hsdiff, Finset.image_sdiff _ _ σ.injective, heq₂, heq₁, hcd_eq]

private lemma isInterval_revPerm_trans {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    IsInterval (Fin.revPerm.trans σ) a b ↔ σ.IsInterval b.rev a.rev := by
  rw [isInterval_iff, isInterval_iff]
  have himg : (Finset.Icc a b).image (Fin.revPerm.trans σ) =
      (Finset.Icc b.rev a.rev).image σ := by rw [← image_revPerm_Icc, Finset.image_image]; rfl
  rw [himg, Fin.rev_le_rev]

private lemma isInterval_trans_revPerm {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    IsInterval (σ.trans Fin.revPerm) a b ↔ σ.IsInterval a b := by
  have himp : ∀ τ : Perm (Fin n), τ.IsInterval a b → IsInterval (τ.trans Fin.revPerm) a b := by
    rintro τ ⟨hab, c, d, hcd, heq⟩
    refine ⟨hab, d.rev, c.rev, Fin.rev_le_rev.mpr hcd, ?_⟩
    have hcomp : (Finset.Icc a b).image (τ.trans Fin.revPerm) =
        ((Finset.Icc a b).image τ).image Fin.revPerm := by rw [Finset.image_image]; rfl
    rw [hcomp, heq, image_revPerm_Icc]
  refine ⟨fun h ↦ ?_, himp σ⟩
  have h' := himp (σ.trans Fin.revPerm) h
  have hinv : (σ.trans Fin.revPerm).trans Fin.revPerm = σ := by ext x; simp [Fin.revPerm_apply]
  rwa [hinv] at h'

/-- A permutation `σ : Perm (Fin n)` is *simple* if every interval `(a, b)` of `σ` is either a
singleton (`a = b`) or the entire domain (`a.val = 0 ∧ b.val + 1 = n`). -/
def IsSimplePerm {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, σ.IsInterval a b → a = b ∨ (a.val = 0 ∧ b.val + 1 = n)

/-- Definitional unfolding of `Equiv.Perm.IsSimplePerm`. -/
theorem isSimplePerm_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSimplePerm ↔
      ∀ a b : Fin n, σ.IsInterval a b → a = b ∨ (a.val = 0 ∧ b.val + 1 = n) := by rfl

/-- Characterization of `Equiv.Perm.IsSimplePerm` in terms of `Equiv.Perm.IsInterval`. -/
theorem isSimplePerm_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSimplePerm ↔
      ∀ a b : Fin n, σ.IsInterval a b → a = b ∨ (a.val = 0 ∧ b.val + 1 = n) := by rfl

/-- Computable decidability of `Equiv.Perm.IsSimplePerm`. -/
instance instDecidableIsSimplePerm {n : ℕ} (σ : Perm (Fin n)) : Decidable σ.IsSimplePerm :=
  decidable_of_iff
    (∀ a b : Fin n, σ.IsInterval a b → a = b ∨ (a.val = 0 ∧ b.val + 1 = n))
    (isSimplePerm_iff σ).symm

/-- Simplicity on `Perm (Fin n)` is preserved under precomposition by `Fin.revPerm`. -/
theorem isSimplePerm_revPerm_trans {n : ℕ} (σ : Perm (Fin n)) :
    IsSimplePerm (Fin.revPerm.trans σ) ↔ σ.IsSimplePerm := by
  have himp : ∀ τ : Perm (Fin n), τ.IsSimplePerm → IsSimplePerm (Fin.revPerm.trans τ) := by
    intro τ hτ a b hab
    rw [isInterval_revPerm_trans] at hab
    rcases (isSimplePerm_iff τ).mp hτ b.rev a.rev hab with heq | ⟨hb0, ha1⟩
    · exact Or.inl (Fin.rev_inj.mp heq).symm
    · rw [Fin.val_rev] at hb0 ha1; exact Or.inr ⟨by omega, by omega⟩
  refine ⟨fun h ↦ ?_, himp σ⟩
  have h' := himp (Fin.revPerm.trans σ) h
  have hinv : Fin.revPerm.trans (Fin.revPerm.trans σ) = σ := by ext x; simp [Fin.revPerm_apply]
  rwa [hinv] at h'

/-- Simplicity on `Perm (Fin n)` is preserved under postcomposition by `Fin.revPerm`. -/
theorem isSimplePerm_trans_revPerm {n : ℕ} (σ : Perm (Fin n)) :
    IsSimplePerm (σ.trans Fin.revPerm) ↔ σ.IsSimplePerm := by
  rw [isSimplePerm_iff, isSimplePerm_iff]; simp only [isInterval_trans_revPerm]

/-- Simplicity on `Perm (Fin n)` is preserved under group inversion. -/
theorem IsSimplePerm.symm {n : ℕ} {σ : Perm (Fin n)} (h : σ.IsSimplePerm) :
    IsSimplePerm σ.symm := by
  rw [isSimplePerm_iff] at h ⊢
  intro c d hcd
  rcases (isInterval_iff σ.symm c d).mp hcd with ⟨hcd_le, a, b, hab_le, heq⟩
  have heq' : (Finset.Icc a b).image σ = Finset.Icc c d := by
    rw [← heq, Finset.image_image]; simp [Function.comp_def]
  have hcard : (Finset.Icc c d).card = ((Finset.Icc a b).image σ).card :=
    (congrArg Finset.card heq').symm
  rw [Finset.card_image_of_injective _ σ.injective, card_Icc_fin c d, card_Icc_fin a b] at hcard
  have hcd_val : c.val ≤ d.val := hcd_le; have hab_val : a.val ≤ b.val := hab_le
  rcases h a b ((isInterval_iff σ a b).mpr ⟨hab_le, c, d, hcd_le, heq'⟩) with rfl | ⟨ha0, hb1⟩
  · exact Or.inl (Fin.ext (by omega))
  · exact Or.inr ⟨by omega, by omega⟩

/-- A permutation `σ : Perm (Fin n)` is simple iff its inverse `σ.symm` is simple. -/
@[simp, grind =] theorem isSimplePerm_symm {n : ℕ} (σ : Perm (Fin n)) :
    IsSimplePerm σ.symm ↔ σ.IsSimplePerm := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end IntervalsAndSimple

end Equiv.Perm

namespace PatternPerm

section IntervalsAndSimple

/-- A pair `(a, b)` in `Fin π.size` is a contiguous *interval* of `π : PatternPerm` when it is an
interval of the underlying bijection `π.perm`. -/
def IsInterval (π : PatternPerm) (a b : Fin π.size) : Prop := π.perm.IsInterval a b

/-- Definitional unfolding of `PatternPerm.IsInterval` to `Equiv.Perm.IsInterval`. -/
theorem isInterval_def (π : PatternPerm) (a b : Fin π.size) :
    π.IsInterval a b ↔ π.perm.IsInterval a b := by rfl

/-- Equivalence between `PatternPerm.IsInterval` and `Equiv.Perm.IsInterval`. -/
theorem isInterval_iff_perm (π : PatternPerm) (a b : Fin π.size) :
    π.IsInterval a b ↔ π.perm.IsInterval a b := by rfl

/-- Characterization of `PatternPerm.IsInterval` in terms of `Finset.Icc` images. -/
theorem isInterval_iff (π : PatternPerm) (a b : Fin π.size) :
    π.IsInterval a b ↔
      a ≤ b ∧ ∃ c d : Fin π.size, c ≤ d ∧ (Finset.Icc a b).image π.perm = Finset.Icc c d :=
  Equiv.Perm.isInterval_iff π.perm a b

/-- Computable decidability of `PatternPerm.IsInterval`. -/
instance instDecidableIsInterval (π : PatternPerm) (a b : Fin π.size) :
    Decidable (π.IsInterval a b) :=
  decidable_of_iff (π.perm.IsInterval a b) (isInterval_iff_perm π a b).symm

/-- Every interval `(a, b)` of `π` satisfies `a ≤ b`. -/
theorem IsInterval.le {π : PatternPerm} {a b : Fin π.size} (h : π.IsInterval a b) : a ≤ b :=
  Equiv.Perm.IsInterval.le h

/-- Every singleton `(a, a)` is a trivial interval of `π`. -/
@[simp, grind .] theorem isInterval_refl (π : PatternPerm) (a : Fin π.size) : π.IsInterval a a :=
  Equiv.Perm.isInterval_refl π.perm a

/-- The full range `(0, π.size - 1)` is a trivial interval of `π`. -/
@[grind .] theorem isInterval_zero_last (π : PatternPerm) :
    π.IsInterval ⟨0, π.size_pos⟩ ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩ := by
  rw [isInterval_iff]
  refine ⟨Fin.le_def.mpr (Nat.zero_le _), ⟨0, π.size_pos⟩,
    ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩, Fin.le_def.mpr (Nat.zero_le _), ?_⟩
  ext y; have hy : y.val ≤ π.size - 1 := by omega
  simp only [Finset.mem_image, Finset.mem_Icc, Fin.le_def, zero_le, true_and, hy, iff_true]
  exact ⟨π.perm.symm y, by have := (π.perm.symm y).isLt; omega, π.perm.apply_symm_apply y⟩

/-- The image of an interval `(a, b)` of `π` has cardinality `b.val + 1 - a.val`. -/
theorem card_image_Icc_of_isInterval {π : PatternPerm} {a b : Fin π.size} (h : π.IsInterval a b) :
    ((Finset.Icc a b).image π.perm).card = b.val + 1 - a.val :=
  Equiv.Perm.card_image_Icc_of_isInterval h

/-- Max-minus-min characterization of `PatternPerm.IsInterval`. -/
theorem isInterval_iff_max'_sub_min' (π : PatternPerm) {a b : Fin π.size} (hab : a ≤ b) :
    π.IsInterval a b ↔
      let S := (Finset.Icc a b).image π.perm
      let hS : S.Nonempty :=
        ⟨π.perm a, Finset.mem_image_of_mem π.perm (Finset.left_mem_Icc.mpr hab)⟩
      (S.max' hS).val - (S.min' hS).val = b.val - a.val :=
  Equiv.Perm.isInterval_iff_max'_sub_min' π.perm hab

/-- Value-span equivalence for `PatternPerm.IsInterval` over `ℕ`. -/
theorem isInterval_iff_exists_nat_span (π : PatternPerm) (a b : Fin π.size) :
    π.IsInterval a b ↔
      a ≤ b ∧ ∃ c : ℕ, ∀ i : Fin π.size,
        a ≤ i ∧ i ≤ b ↔ c ≤ (π.perm i).val ∧ (π.perm i).val ≤ c + (b.val - a.val) :=
  Equiv.Perm.isInterval_iff_exists_nat_span π.perm a b

/-- The intersection of two overlapping intervals of `π` is an interval of `π`. -/
theorem IsInterval.inter {π : PatternPerm} {a₁ b₁ a₂ b₂ : Fin π.size}
    (h₁ : π.IsInterval a₁ b₁) (h₂ : π.IsInterval a₂ b₂) (hov : max a₁ a₂ ≤ min b₁ b₂) :
    π.IsInterval (max a₁ a₂) (min b₁ b₂) := Equiv.Perm.IsInterval.inter h₁ h₂ hov

/-- The union of two overlapping intervals of `π` is an interval of `π`. -/
theorem IsInterval.union {π : PatternPerm} {a₁ b₁ a₂ b₂ : Fin π.size}
    (h₁ : π.IsInterval a₁ b₁) (h₂ : π.IsInterval a₂ b₂) (hov : max a₁ a₂ ≤ min b₁ b₂) :
    π.IsInterval (min a₁ a₂) (max b₁ b₂) := Equiv.Perm.IsInterval.union h₁ h₂ hov

/-- Left set difference `(a₁, a₂ - 1)` of properly overlapping intervals `a₁ < a₂ ≤ b₁ < b₂`. -/
theorem IsInterval.sdiff_left {π : PatternPerm} {a₁ b₁ a₂ b₂ : Fin π.size}
    (h₁ : π.IsInterval a₁ b₁) (h₂ : π.IsInterval a₂ b₂)
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (hb : b₁ < b₂) :
    π.IsInterval a₁ ⟨a₂.val - 1, by omega⟩ := Equiv.Perm.IsInterval.sdiff_left h₁ h₂ ha hab hb

/-- Right set difference `(b₁ + 1, b₂)` of properly overlapping intervals `a₁ < a₂ ≤ b₁ < b₂`. -/
theorem IsInterval.sdiff_right {π : PatternPerm} {a₁ b₁ a₂ b₂ : Fin π.size}
    (h₁ : π.IsInterval a₁ b₁) (h₂ : π.IsInterval a₂ b₂)
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (hb : b₁ < b₂) :
    π.IsInterval ⟨b₁.val + 1, lt_of_le_of_lt hb b₂.isLt⟩ b₂ :=
  Equiv.Perm.IsInterval.sdiff_right h₁ h₂ ha hab hb

/-- A `PatternPerm` `π` is *simple* if it has no proper nontrivial intervals: every interval
`(a, b)` of `π` satisfies either `a = b` or `a.val = 0 ∧ b.val + 1 = π.size`. -/
def IsSimplePerm (π : PatternPerm) : Prop := π.perm.IsSimplePerm

/-- Definitional unfolding of `PatternPerm.IsSimplePerm`. -/
theorem isSimplePerm_def (π : PatternPerm) : π.IsSimplePerm ↔ π.perm.IsSimplePerm := by rfl

/-- Equivalence between `PatternPerm.IsSimplePerm` and `Equiv.Perm.IsSimplePerm`. -/
theorem isSimplePerm_iff_perm (π : PatternPerm) : π.IsSimplePerm ↔ π.perm.IsSimplePerm := by rfl

/-- Characterization of `PatternPerm.IsSimplePerm` in terms of `PatternPerm.IsInterval`. -/
theorem isSimplePerm_iff (π : PatternPerm) :
    π.IsSimplePerm ↔
      ∀ a b : Fin π.size, π.IsInterval a b → a = b ∨ (a.val = 0 ∧ b.val + 1 = π.size) := by rfl

/-- Computable decidability of `PatternPerm.IsSimplePerm`. -/
instance instDecidableIsSimplePerm (π : PatternPerm) : Decidable π.IsSimplePerm :=
  decidable_of_iff π.perm.IsSimplePerm (isSimplePerm_iff_perm π).symm

/-- Reversal preserves simplicity of permutations. -/
@[simp, grind =] theorem isSimplePerm_reverse (π : PatternPerm) :
    π.reverse.IsSimplePerm ↔ π.IsSimplePerm := Equiv.Perm.isSimplePerm_revPerm_trans π.perm

/-- Complement preserves simplicity of permutations. -/
@[simp, grind =] theorem isSimplePerm_complement (π : PatternPerm) :
    π.complement.IsSimplePerm ↔ π.IsSimplePerm := Equiv.Perm.isSimplePerm_trans_revPerm π.perm

/-- Reverse-complement preserves simplicity of permutations. -/
@[simp, grind =] theorem isSimplePerm_revComplement (π : PatternPerm) :
    π.revComplement.IsSimplePerm ↔ π.IsSimplePerm := by
  rw [revComplement_def, isSimplePerm_complement, isSimplePerm_reverse]

/-- Inversion preserves simplicity of permutations. -/
@[simp, grind =] theorem isSimplePerm_inv (π : PatternPerm) :
    π.inv.IsSimplePerm ↔ π.IsSimplePerm := Equiv.Perm.isSimplePerm_symm π.perm

/-- Every permutation of size at most `2` is simple. -/
theorem isSimplePerm_of_size_le_two {π : PatternPerm} (h : π.size ≤ 2) : π.IsSimplePerm := by
  rw [isSimplePerm_iff]; intro a b hab
  have hle : a.val ≤ b.val := hab.le; have hlt : b.val < π.size := b.isLt
  by_cases heq : a.val = b.val
  · exact Or.inl (Fin.ext heq)
  · exact Or.inr ⟨by omega, by omega⟩

/-- The permutation `1` of size `1` is simple. -/
@[simp, grind .] theorem isSimplePerm_perm1 : perm1.IsSimplePerm :=
  isSimplePerm_of_size_le_two (by decide)

/-- The permutation `12` of size `2` is simple. -/
@[simp, grind .] theorem isSimplePerm_perm12 : perm12.IsSimplePerm :=
  isSimplePerm_of_size_le_two (by decide)

/-- The permutation `21` of size `2` is simple. -/
@[simp, grind .] theorem isSimplePerm_perm21 : perm21.IsSimplePerm :=
  isSimplePerm_of_size_le_two (by decide)

/-- No permutation of size `3` is simple. -/
theorem not_isSimplePerm_of_size_eq_three {π : PatternPerm} (h : π.size = 3) :
    ¬ π.IsSimplePerm := by
  rcases eq_of_size_eq_three h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `2413` is simple. -/
@[simp, grind .] theorem isSimplePerm_perm2413 : perm2413.IsSimplePerm := by decide

/-- `3142` is simple. -/
@[simp, grind .] theorem isSimplePerm_perm3142 : perm3142.IsSimplePerm := by decide

/-- `41352` is simple. -/
@[simp, grind .] theorem isSimplePerm_perm41352 : perm41352.IsSimplePerm := by decide

/-- Among permutations of size `4`, the simple permutations are precisely `2413` and `3142`. -/
theorem isSimplePerm_iff_of_size_eq_four {π : PatternPerm} (h : π.size = 4) :
    π.IsSimplePerm ↔ π = perm2413 ∨ π = perm3142 := by
  cases π with
  | mk m hm p =>
    dsimp only at h; subst h
    have hm' : hm = (by decide : 0 < 4) := Subsingleton.elim _ _; subst hm'
    change p.IsSimplePerm ↔
      ofPerm (by decide : 0 < 4) p = perm2413 ∨ ofPerm (by decide : 0 < 4) p = perm3142
    revert p; decide

end IntervalsAndSimple

/-! ### 3. Prefix-cut criteria, irreducibility, cancellation, unique splits, and block avoidance -/

section IrreducibilityAndAvoidance

private lemma revComplement_directSum_eq (σ τ : PatternPerm) :
    (σ.directSum τ).revComplement = τ.revComplement.directSum σ.revComplement := by
  rw [revComplement_def, reverse_directSum, complement_skewSum, ← revComplement_def,
    ← revComplement_def]

private lemma image_prefix_eq_of_cut {π : PatternPerm} {k : ℕ} (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k) :
    (Finset.Icc ⟨0, π.size_pos⟩ ⟨k - 1, by omega⟩).image π.perm =
      Finset.Icc ⟨0, π.size_pos⟩ ⟨k - 1, by omega⟩ := by
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
    (by rw [Finset.card_image_of_injective _ π.perm.injective])
  rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
  simp only [Finset.mem_Icc, Fin.le_def] at hi ⊢
  have := hcut i (by omega); omega

private lemma ge_of_cut {π : PatternPerm} {k : ℕ} (hk0 : 0 < k) (hkn : k < π.size)
    (hcut : ∀ i : Fin π.size, i.val < k → (π.perm i).val < k)
    (j : Fin π.size) (hj : k ≤ j.val) : k ≤ (π.perm j).val := by
  by_contra hlt
  have hmem : π.perm j ∈ Finset.Icc (⟨0, π.size_pos⟩ : Fin π.size) ⟨k - 1, by omega⟩ := by
    simp only [Finset.mem_Icc, Fin.le_def]; omega
  rw [← image_prefix_eq_of_cut hk0 hkn hcut, Equiv.Perm.mem_image_perm] at hmem
  simp only [Finset.mem_Icc, Fin.le_def] at hmem; omega

/-- Prefix-cut criterion for sum reducibility: `π` is sum reducible iff there exists a cut
`0 < k < π.size` mapping the prefix `{0, ..., k - 1}` into `{0, ..., k - 1}`. -/
theorem isSumReducible_iff_exists_cut (π : PatternPerm) :
    π.IsSumReducible ↔
      ∃ k : ℕ, 0 < k ∧ k < π.size ∧ ∀ i : Fin π.size, i.val < k → (π.perm i).val < k := by
  rw [isSumReducible_iff]
  refine ⟨fun ⟨k, hk0, hkn, hlt⟩ ↦ ⟨k, hk0, hkn, fun i hi ↦ ?_⟩,
    fun ⟨k, hk0, hkn, hcut⟩ ↦ ⟨k, hk0, hkn, fun i j hi hj ↦ ?_⟩⟩
  · by_contra hge
    let R : Finset (Fin π.size) := Finset.Icc ⟨k, hkn⟩ ⟨π.size - 1, by omega⟩
    let U : Finset (Fin π.size) :=
      if hk1 : k + 1 < π.size then Finset.Icc ⟨k + 1, hk1⟩ ⟨π.size - 1, by omega⟩ else ∅
    have hsub : R.image π.perm ⊆ U := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hj_ge : k ≤ j.val := (Finset.mem_Icc.mp hj).1
      have hij : (π.perm i).val < (π.perm j).val := hlt i j hi hj_ge
      have hjp : k + 1 ≤ (π.perm j).val := by omega
      have hk1 : k + 1 < π.size := lt_of_le_of_lt hjp (π.perm j).isLt
      dsimp only [U]; split_ifs
      exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr hjp,
        Fin.le_def.mpr (Nat.le_sub_one_of_lt (π.perm j).isLt)⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ π.perm.injective, Equiv.Perm.card_Icc_fin] at hcard
    simp only [U] at hcard
    split_ifs at hcard with hk1
    · rw [Equiv.Perm.card_Icc_fin] at hcard; simp only at hcard; omega
    · simp only [Finset.card_empty] at hcard; omega
  · exact Fin.lt_def.mpr (lt_of_lt_of_le (hcut i hi) (ge_of_cut hk0 hkn hcut j hj))

/-- Prefix-cut criterion for skew reducibility: `π` is skew reducible iff there exists a cut
`0 < k < π.size` mapping `{0, ..., k - 1}` into `{π.size - k, ..., π.size - 1}`. -/
theorem isSkewReducible_iff_exists_cut (π : PatternPerm) :
    π.IsSkewReducible ↔
      ∃ k : ℕ, 0 < k ∧ k < π.size ∧
        ∀ i : Fin π.size, i.val < k → π.size - k ≤ (π.perm i).val := by
  rw [isSkewReducible_iff_complement_isSumReducible, isSumReducible_iff_exists_cut]
  constructor
  · rintro ⟨k, hk0, hkn, h⟩
    refine ⟨k, hk0, hkn, fun i hi ↦ ?_⟩
    have hci : (π.complement.perm i).val < k := h i hi
    rw [perm_complement_apply, Fin.val_rev] at hci; have := (π.perm i).isLt; omega
  · rintro ⟨k, hk0, hkn, h⟩
    refine ⟨k, hk0, hkn, fun i hi ↦ ?_⟩
    let i' : Fin π.size := i
    have hpi : π.size - k ≤ (π.perm i').val := h i' hi
    change (π.complement.perm i').val < k
    rw [perm_complement_apply, Fin.val_rev]; have := (π.perm i').isLt; omega

/-- Every simple permutation of size at least `3` is sum irreducible. -/
theorem IsSimplePerm.isSumIrreducible {π : PatternPerm} (h : π.IsSimplePerm)
    (hsz : 3 ≤ π.size) : π.IsSumIrreducible := by
  rw [isSumIrreducible_iff]; intro hsum
  rcases (isSumReducible_iff_exists_cut π).mp hsum with ⟨k, hk0, hkn, hcut⟩
  by_cases hk2 : 2 ≤ k
  · have hint : π.IsInterval ⟨0, π.size_pos⟩ ⟨k - 1, by omega⟩ :=
      (isInterval_iff π _ _).mpr ⟨Fin.le_def.mpr (Nat.zero_le _), ⟨0, π.size_pos⟩,
        ⟨k - 1, by omega⟩, Fin.le_def.mpr (Nat.zero_le _), image_prefix_eq_of_cut hk0 hkn hcut⟩
    rcases (isSimplePerm_iff π).mp h _ _ hint with heq | ⟨_, hk_eq⟩
    · have : 0 = k - 1 := congrArg Fin.val heq; omega
    · simp only at hk_eq; omega
  · have hk1 : k = 1 := by omega
    rw [hk1] at hkn hcut
    have hint : π.IsInterval ⟨1, by omega⟩ ⟨π.size - 1, by omega⟩ := by
      rw [isInterval_iff]
      refine ⟨Fin.le_def.mpr (by simp only; omega), ⟨1, by omega⟩,
        ⟨π.size - 1, by omega⟩, Fin.le_def.mpr (by simp only; omega), ?_⟩
      refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
        (by rw [Finset.card_image_of_injective _ π.perm.injective])
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      simp only [Finset.mem_Icc, Fin.le_def] at hj ⊢
      exact ⟨ge_of_cut (π := π) Nat.one_pos hkn hcut j hj.1, by have := (π.perm j).isLt; omega⟩
    rcases (isSimplePerm_iff π).mp h _ _ hint with heq | ⟨ha0, _⟩
    · have : 1 = π.size - 1 := congrArg Fin.val heq; omega
    · simp only at ha0; omega

/-- Every simple permutation of size at least `3` is skew irreducible. -/
theorem IsSimplePerm.isSkewIrreducible {π : PatternPerm} (h : π.IsSimplePerm)
    (hsz : 3 ≤ π.size) : π.IsSkewIrreducible := by
  rw [isSkewIrreducible_iff, isSkewReducible_iff_complement_isSumReducible]
  exact ((isSimplePerm_complement π).mpr h).isSumIrreducible (by simp [hsz])

/-- The decreasing permutation `21` is sum irreducible. -/
@[simp, grind .] theorem isSumIrreducible_perm21 : perm21.IsSumIrreducible := by decide

/-- The increasing permutation `12` is skew irreducible. -/
@[simp, grind .] theorem isSkewIrreducible_perm12 : perm12.IsSkewIrreducible := by decide

/-- The increasing permutation `12` is sum reducible (`1 ⊕ 1`). -/
@[simp, grind .] theorem isSumReducible_perm12 : perm12.IsSumReducible := by decide

/-- The decreasing permutation `21` is skew reducible (`1 ⊖ 1`). -/
@[simp, grind .] theorem isSkewReducible_perm21 : perm21.IsSkewReducible := by decide

/-- Direct sum cancels both factors whenever the left factors have equal size. -/
theorem directSum_inj_of_size_eq {α₁ α₂ β₁ β₂ : PatternPerm} (hsz : α₁.size = α₂.size)
    (heq : α₁.directSum β₁ = α₂.directSum β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  obtain ⟨hsz_tot, hval⟩ := ext_iff.mp heq
  have hsz_β : β₁.size = β₂.size := by simp only [size_directSum] at hsz_tot; omega
  refine ⟨eq_of_size_eq hsz fun i ↦ ?_, eq_of_size_eq hsz_β fun j ↦ ?_⟩
  · have hx := hval (Fin.castAdd β₁.size i)
    have hcast : (Fin.castAdd β₁.size i : Fin (α₁.directSum β₁).size).cast hsz_tot =
        Fin.castAdd β₂.size (i.cast hsz) := Fin.ext rfl
    rw [perm_directSum_castAdd, Fin.val_castAdd, hcast, perm_directSum_castAdd,
      Fin.val_castAdd] at hx
    exact hx
  · have hx := hval (Fin.natAdd α₁.size j)
    have hcast : (Fin.natAdd α₁.size j : Fin (α₁.directSum β₁).size).cast hsz_tot =
        Fin.natAdd α₂.size (j.cast hsz_β) :=
      Fin.ext (by change α₁.size + j.val = α₂.size + j.val; rw [hsz])
    rw [perm_directSum_natAdd, Fin.val_natAdd, hcast, perm_directSum_natAdd, Fin.val_natAdd] at hx
    omega

/-- Skew sum cancels both factors whenever the left factors have equal size. -/
theorem skewSum_inj_of_size_eq {α₁ α₂ β₁ β₂ : PatternPerm} (hsz : α₁.size = α₂.size)
    (heq : α₁.skewSum β₁ = α₂.skewSum β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  have hc : α₁.complement.directSum β₁.complement = α₂.complement.directSum β₂.complement := by
    rw [← complement_skewSum, ← complement_skewSum, heq]
  obtain ⟨hα, hβ⟩ := directSum_inj_of_size_eq (by simpa using hsz) hc
  exact ⟨by rw [← complement_complement α₁, hα, complement_complement],
    by rw [← complement_complement β₁, hβ, complement_complement]⟩

private lemma size_le_of_directSum_eq_of_isSumIrreducible {α₁ α₂ β₁ β₂ : PatternPerm}
    (h₂ : α₂.IsSumIrreducible) (heq : α₁.directSum β₁ = α₂.directSum β₂) :
    α₂.size ≤ α₁.size := by
  by_contra hlt
  have hk : α₁.size < α₂.size := by omega
  obtain ⟨hsz_tot, hval⟩ := ext_iff.mp heq
  refine (isSumIrreducible_iff α₂).mp h₂
    ((isSumReducible_iff_exists_cut α₂).mpr ⟨α₁.size, α₁.size_pos, hk, fun i hi ↦ ?_⟩)
  let i₁ : Fin α₁.size := ⟨i.val, hi⟩
  have hx := hval (Fin.castAdd β₁.size i₁)
  rw [perm_directSum_castAdd, Fin.val_castAdd, val_perm_directSum] at hx
  have hlt2 : ((Fin.castAdd β₁.size i₁).cast hsz_tot).val < α₂.size := i.isLt
  rw [dite_eq_left_of_eq_true (eq_true hlt2)] at hx
  have hi_eq : (⟨((Fin.castAdd β₁.size i₁).cast hsz_tot).val, hlt2⟩ : Fin α₂.size) = i :=
    Fin.ext rfl
  rw [hi_eq] at hx
  exact hx ▸ (α₁.perm i₁).isLt

/-- Left-irreducible cancellation for `directSum`: if `α₁ ⊕ β₁ = α₂ ⊕ β₂` with `α₁` and `α₂`
sum irreducible, then `α₁ = α₂` and `β₁ = β₂`. -/
theorem directSum_inj_of_isSumIrreducible_left {α₁ α₂ β₁ β₂ : PatternPerm}
    (h₁ : α₁.IsSumIrreducible) (h₂ : α₂.IsSumIrreducible)
    (heq : α₁.directSum β₁ = α₂.directSum β₂) : α₁ = α₂ ∧ β₁ = β₂ :=
  directSum_inj_of_size_eq
    (le_antisymm
      (size_le_of_directSum_eq_of_isSumIrreducible h₁ heq.symm)
      (size_le_of_directSum_eq_of_isSumIrreducible h₂ heq))
    heq

/-- Right-irreducible cancellation for `directSum`: if `α₁ ⊕ β₁ = α₂ ⊕ β₂` with `β₁` and `β₂`
sum irreducible, then `α₁ = α₂` and `β₁ = β₂`. -/
theorem directSum_inj_of_isSumIrreducible_right {α₁ α₂ β₁ β₂ : PatternPerm}
    (h₁ : β₁.IsSumIrreducible) (h₂ : β₂.IsSumIrreducible)
    (heq : α₁.directSum β₁ = α₂.directSum β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  have hrc : β₁.revComplement.directSum α₁.revComplement =
      β₂.revComplement.directSum α₂.revComplement := by
    rw [← revComplement_directSum_eq, ← revComplement_directSum_eq, heq]
  obtain ⟨hβ, hα⟩ := directSum_inj_of_isSumIrreducible_left
    ((isSumIrreducible_revComplement_iff β₁).mpr h₁)
    ((isSumIrreducible_revComplement_iff β₂).mpr h₂) hrc
  exact ⟨by rw [← revComplement_revComplement α₁, hα, revComplement_revComplement],
    by rw [← revComplement_revComplement β₁, hβ, revComplement_revComplement]⟩

/-- Left-irreducible cancellation for `skewSum`: if `α₁ ⊖ β₁ = α₂ ⊖ β₂` with `α₁, α₂` skew
irreducible, then `α₁ = α₂` and `β₁ = β₂`. -/
theorem skewSum_inj_of_isSkewIrreducible_left {α₁ α₂ β₁ β₂ : PatternPerm}
    (h₁ : α₁.IsSkewIrreducible) (h₂ : α₂.IsSkewIrreducible)
    (heq : α₁.skewSum β₁ = α₂.skewSum β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  have hc : α₁.complement.directSum β₁.complement = α₂.complement.directSum β₂.complement := by
    rw [← complement_skewSum, ← complement_skewSum, heq]
  obtain ⟨hα, hβ⟩ := directSum_inj_of_isSumIrreducible_left
    ((isSkewIrreducible_complement_iff α₁.complement).mp (by simpa using h₁))
    ((isSkewIrreducible_complement_iff α₂.complement).mp (by simpa using h₂)) hc
  exact ⟨by rw [← complement_complement α₁, hα, complement_complement],
    by rw [← complement_complement β₁, hβ, complement_complement]⟩

/-- Right-irreducible cancellation for `skewSum`: if `α₁ ⊖ β₁ = α₂ ⊖ β₂` with `β₁, β₂` skew
irreducible, then `α₁ = α₂` and `β₁ = β₂`. -/
theorem skewSum_inj_of_isSkewIrreducible_right {α₁ α₂ β₁ β₂ : PatternPerm}
    (h₁ : β₁.IsSkewIrreducible) (h₂ : β₂.IsSkewIrreducible)
    (heq : α₁.skewSum β₁ = α₂.skewSum β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  have hc : α₁.complement.directSum β₁.complement = α₂.complement.directSum β₂.complement := by
    rw [← complement_skewSum, ← complement_skewSum, heq]
  obtain ⟨hα, hβ⟩ := directSum_inj_of_isSumIrreducible_right
    ((isSkewIrreducible_complement_iff β₁.complement).mp (by simpa using h₁))
    ((isSkewIrreducible_complement_iff β₂.complement).mp (by simpa using h₂)) hc
  exact ⟨by rw [← complement_complement α₁, hα, complement_complement],
    by rw [← complement_complement β₁, hβ, complement_complement]⟩

/-- Every sum-reducible permutation `π` admits a unique factorization `π = α ⊕ β` with `β` sum
irreducible. -/
theorem existsUnique_directSum_right_irreducible {π : PatternPerm} (h : π.IsSumReducible) :
    ∃! p : PatternPerm × PatternPerm, p.2.IsSumIrreducible ∧ π = p.1.directSum p.2 := by
  let x : {ρ : PatternPerm // ρ.IsSumReducible} := ⟨π, h⟩
  refine ⟨(sumLastSplitEquiv x).val,
    ⟨(sumLastSplitEquiv x).property, (directSum_sumLastSplitEquiv x).symm⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := directSum_inj_of_isSumIrreducible_right hq1 (sumLastSplitEquiv x).property
    (hq2.symm.trans (directSum_sumLastSplitEquiv x).symm)
  exact Prod.ext h1 h2

/-- Every skew-reducible permutation `π` admits a unique factorization `π = α ⊖ β` with `α` skew
irreducible. -/
theorem existsUnique_skewSum_left_irreducible {π : PatternPerm} (h : π.IsSkewReducible) :
    ∃! p : PatternPerm × PatternPerm, p.1.IsSkewIrreducible ∧ π = p.1.skewSum p.2 := by
  let x : {ρ : PatternPerm // ρ.IsSkewReducible} := ⟨π, h⟩
  refine ⟨(skewFirstSplitEquiv x).val,
    ⟨(skewFirstSplitEquiv x).property, (skewSum_skewFirstSplitEquiv x).symm⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := skewSum_inj_of_isSkewIrreducible_left hq1 (skewFirstSplitEquiv x).property
    (hq2.symm.trans (skewSum_skewFirstSplitEquiv x).symm)
  exact Prod.ext h1 h2

/-- Every skew-reducible permutation `π` admits a unique factorization `π = α ⊖ β` with `β` skew
irreducible. -/
theorem existsUnique_skewSum_right_irreducible {π : PatternPerm} (h : π.IsSkewReducible) :
    ∃! p : PatternPerm × PatternPerm, p.2.IsSkewIrreducible ∧ π = p.1.skewSum p.2 := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ :=
    existsUnique_directSum_right_irreducible ((isSumReducible_complement_iff π).mpr h)
  have hp1' : p.2.complement.IsSkewIrreducible := (isSkewIrreducible_complement_iff p.2).mpr hp1
  have hπ : π = p.1.complement.skewSum p.2.complement := by
    rw [← complement_directSum, ← hp2, complement_complement]
  refine ⟨(p.1.complement, p.2.complement), ⟨hp1', hπ⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := skewSum_inj_of_isSkewIrreducible_right hq1 hp1' (hq2.symm.trans hπ)
  exact Prod.ext h1 h2

/-- A sum-irreducible pattern `σ` embeds into `α ⊕ β` iff it embeds into `α` or into `β`. -/
theorem le_directSum_iff_of_isSumIrreducible {σ : PatternPerm} (hσ : σ.IsSumIrreducible)
    (α β : PatternPerm) : σ ≤ α.directSum β ↔ σ ≤ α ∨ σ ≤ β := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h.elim (fun hα ↦ hα.trans (le_directSum_left α β))
    (fun hβ ↦ hβ.trans (le_directSum_right α β))⟩
  rcases le_iff_nonempty_embedding.mp hle with ⟨f⟩
  by_cases hallL : ∀ i : Fin σ.size, (f i).val < α.size
  · refine Or.inl (le_iff_nonempty_embedding.mpr ⟨⟨OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(f i).val, hallL i⟩) (fun _ _ hij ↦ Fin.lt_def.mpr (f.strictMono hij)),
      (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_⟩⟩)
    have hval : ∀ k : Fin σ.size,
        ((α.directSum β).perm (f k)).val = (α.perm ⟨(f k).val, hallL k⟩).val := fun k ↦ by
      rw [val_perm_directSum, dite_eq_left_of_eq_true (eq_true (hallL k))]
    have hlt := f.perm_apply_lt_iff i j
    rw [Fin.lt_def, hval i, hval j, ← Fin.lt_def] at hlt
    exact hlt
  · by_cases hallR : ∀ i : Fin σ.size, α.size ≤ (f i).val
    · have hsub_lt : ∀ i : Fin σ.size, (f i).val - α.size < β.size := fun i ↦ by
        have := hallR i
        have : (f i).val < α.size + β.size := (f i).isLt
        omega
      refine Or.inr (le_iff_nonempty_embedding.mpr ⟨⟨OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(f i).val - α.size, hsub_lt i⟩) (fun i j hij ↦ by
          have := hallR i; have := hallR j
          have : (f i).val < (f j).val := f.strictMono hij
          exact Fin.lt_def.mpr (by simp only; omega)),
        (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_⟩⟩)
      change β.perm ⟨(f i).val - α.size, hsub_lt i⟩ <
          β.perm ⟨(f j).val - α.size, hsub_lt j⟩ ↔ σ.perm i < σ.perm j
      have hval : ∀ k : Fin σ.size, ((α.directSum β).perm (f k)).val =
          α.size + (β.perm ⟨(f k).val - α.size, hsub_lt k⟩).val := fun k ↦ by
        rw [val_perm_directSum,
          dite_eq_right_of_eq_false (eq_false (by have := hallR k; omega))]
      have hlt := f.perm_apply_lt_iff i j
      rw [Fin.lt_def, hval i, hval j] at hlt
      exact ⟨fun h ↦ hlt.mp (by have : (β.perm _).val < (β.perm _).val := h; omega),
        fun h ↦ Fin.lt_def.mpr (by have := hlt.mpr h; omega)⟩
    · exfalso
      push Not at hallL hallR
      rcases hallL with ⟨i₁, hi₁⟩; rcases hallR with ⟨i₀, hi₀⟩
      let T : Finset (Fin σ.size) := Finset.univ.filter fun j ↦ α.size ≤ (f j).val
      have hT : T.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
      let r : Fin σ.size := T.min' hT
      have hr_ge : α.size ≤ (f r).val := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
      have hr_pos : 0 < r.val := by
        by_contra hr0
        have hr_le : r ≤ i₀ := Fin.le_def.mpr (by omega)
        have : (f r).val ≤ (f i₀).val := f.strictMono.monotone hr_le
        omega
      refine (isSumIrreducible_iff σ).mp hσ
        ((isSumReducible_iff σ).mpr ⟨r.val, hr_pos, r.isLt, fun i j hi hj ↦ ?_⟩)
      have hi_lt : (f i).val < α.size := by
        by_contra hi_ge
        have : r ≤ i := Finset.min'_le T i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.le_of_not_lt hi_ge⟩)
        exact absurd (show r.val ≤ i.val from this) (by omega)
      have hj_ge : α.size ≤ (f j).val :=
        hr_ge.trans (f.strictMono.monotone (Fin.le_def.mpr hj))
      refine (f.perm_apply_lt_iff i j).mp (Fin.lt_def.mpr ?_)
      rw [val_perm_directSum, val_perm_directSum, dite_eq_left_of_eq_true (eq_true hi_lt),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬ (f j).val < α.size))]
      have := (α.perm ⟨(f i).val, hi_lt⟩).isLt
      omega

/-- A direct sum `α ⊕ β` avoids a sum-irreducible pattern `σ` iff both `α` and `β` avoid `σ`. -/
theorem avoids_directSum_iff_of_isSumIrreducible {σ : PatternPerm} (hσ : σ.IsSumIrreducible)
    (α β : PatternPerm) : (α.directSum β).Avoids σ ↔ α.Avoids σ ∧ β.Avoids σ := by
  rw [avoids_iff, avoids_iff, avoids_iff, le_directSum_iff_of_isSumIrreducible hσ, not_or]

/-- A skew-irreducible pattern `σ` embeds into `α ⊖ β` iff it embeds into `α` or `β`. -/
theorem le_skewSum_iff_of_isSkewIrreducible {σ : PatternPerm} (hσ : σ.IsSkewIrreducible)
    (α β : PatternPerm) : σ ≤ α.skewSum β ↔ σ ≤ α ∨ σ ≤ β := by
  have hc : σ.complement ≤ (α.skewSum β).complement ↔
      σ.complement ≤ α.complement ∨ σ.complement ≤ β.complement := by
    rw [complement_skewSum]
    exact le_directSum_iff_of_isSumIrreducible
      ((isSkewIrreducible_complement_iff σ.complement).mp (by simpa using hσ)) _ _
  simpa only [← complementOrderIso_apply, OrderIso.le_iff_le] using hc

/-- A skew sum `α ⊖ β` avoids a skew-irreducible pattern `σ` iff both `α` and `β` avoid `σ`. -/
theorem avoids_skewSum_iff_of_isSkewIrreducible {σ : PatternPerm} (hσ : σ.IsSkewIrreducible)
    (α β : PatternPerm) : (α.skewSum β).Avoids σ ↔ α.Avoids σ ∧ β.Avoids σ := by
  rw [avoids_iff, avoids_iff, avoids_iff, le_skewSum_iff_of_isSkewIrreducible hσ, not_or]

end IrreducibilityAndAvoidance

/-! ### 4. Forced subpatterns of simple permutations and concrete witnesses -/

section ForcedSubpatternsAndWitnesses

/-- No simple permutation of size at least `3` is inductively separable. -/
theorem not_inductivelySeparable_of_isSimplePerm_of_three_le {π : PatternPerm}
    (h : π.IsSimplePerm) (h3 : 3 ≤ π.size) : ¬ π.InductivelySeparable := by
  intro hgen
  cases hgen with
  | perm1 => simp at h3
  | directSum _ _ =>
      exact (h.isSumIrreducible h3) (isSumReducible_directSum _ _)
  | skewSum _ _ =>
      exact (h.isSkewIrreducible h3) (isSkewReducible_skewSum _ _)

/-- No simple permutation of size at least `4` is inductively separable. -/
theorem not_inductivelySeparable_of_isSimplePerm_of_four_le {π : PatternPerm}
    (h : π.IsSimplePerm) (h4 : 4 ≤ π.size) : ¬ π.InductivelySeparable :=
  not_inductivelySeparable_of_isSimplePerm_of_three_le h (by omega)

/-- Every simple permutation of size at least `4` contains `2413` or `3142`. -/
theorem IsSimplePerm.perm2413_le_or_perm3142_le {π : PatternPerm} (h : π.IsSimplePerm)
    (h4 : 4 ≤ π.size) : perm2413 ≤ π ∨ perm3142 ≤ π := by
  have hnot : ¬ (π.Avoids perm2413 ∧ π.Avoids perm3142) := by
    rw [← isSeparablePerm_iff, ← inductivelySeparable_iff_isSeparablePerm]
    exact not_inductivelySeparable_of_isSimplePerm_of_four_le h h4
  rw [avoids_iff, avoids_iff] at hnot
  by_cases h1 : perm2413 ≤ π
  · exact Or.inl h1
  · exact Or.inr (Decidable.of_not_not fun h2 ↦ hnot ⟨h1, h2⟩)

/-- Every simple permutation of size at least `4` contains `132`. -/
theorem IsSimplePerm.perm132_le {π : PatternPerm} (h : π.IsSimplePerm) (h4 : 4 ≤ π.size) :
    perm132 ≤ π := by
  rcases h.perm2413_le_or_perm3142_le h4 with hle | hle
  · exact (show perm132 ≤ perm2413 by decide).trans hle
  · exact (show perm132 ≤ perm3142 by decide).trans hle

/-- Every simple permutation of size at least `4` contains `213`. -/
theorem IsSimplePerm.perm213_le {π : PatternPerm} (h : π.IsSimplePerm) (h4 : 4 ≤ π.size) :
    perm213 ≤ π := by
  rcases h.perm2413_le_or_perm3142_le h4 with hle | hle
  · exact (show perm213 ≤ perm2413 by decide).trans hle
  · exact (show perm213 ≤ perm3142 by decide).trans hle

/-- Every simple permutation of size at least `4` contains `231`. -/
theorem IsSimplePerm.perm231_le {π : PatternPerm} (h : π.IsSimplePerm) (h4 : 4 ≤ π.size) :
    perm231 ≤ π := by
  rcases h.perm2413_le_or_perm3142_le h4 with hle | hle
  · exact (show perm231 ≤ perm2413 by decide).trans hle
  · exact (show perm231 ≤ perm3142 by decide).trans hle

/-- Every simple permutation of size at least `4` contains `312`. -/
theorem IsSimplePerm.perm312_le {π : PatternPerm} (h : π.IsSimplePerm) (h4 : 4 ≤ π.size) :
    perm312 ≤ π := by
  rcases h.perm2413_le_or_perm3142_le h4 with hle | hle
  · exact (show perm312 ≤ perm2413 by decide).trans hle
  · exact (show perm312 ≤ perm3142 by decide).trans hle

/-- Every simple permutation of size at least `4` contains all four non-monotone length-`3`
patterns `132`, `213`, `231`, and `312`. -/
theorem IsSimplePerm.length_three_patterns_le {π : PatternPerm} (h : π.IsSimplePerm)
    (h4 : 4 ≤ π.size) :
    perm132 ≤ π ∧ perm213 ≤ π ∧ perm231 ≤ π ∧ perm312 ≤ π :=
  ⟨h.perm132_le h4, h.perm213_le h4, h.perm231_le h4, h.perm312_le h4⟩

/-- Concrete witnesses for non-separable simple patterns (`2413`, `3142`, `41352`) and sharpness
of `4 ≤ π.size` on `perm12`. -/
theorem simple_subpattern_witnesses :
    perm3412 = perm12.skewSum perm12 ∧
      ¬ perm2413.IsSeparablePerm ∧
      ¬ perm3142.IsSeparablePerm ∧
      perm41352.IsSimplePerm ∧
      perm12.IsSimplePerm ∧
      perm12.Avoids perm132 ∧ perm12.Avoids perm213 ∧
      perm12.Avoids perm231 ∧ perm12.Avoids perm312 := by
  exact ⟨by decide, by decide, by decide, isSimplePerm_perm41352, isSimplePerm_perm12,
    by decide, by decide, by decide, by decide⟩

end ForcedSubpatternsAndWitnesses

end PatternPerm
