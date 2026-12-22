module

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.PermutationPattern.Basic

/-!
# Permutation Record Statistics, Dihedral Symmetries, and Direct Sum Laws

Classical left-to-right and right-to-left maximum and minimum record statistics (`lmax`, `rmax`,
`lmin`, `rmin`) on `Equiv.Perm (Fin n)` and nonempty finite permutations `PatternPerm`, together
with the complementary ascent statistic (`PatternPerm.ascentSet`, `PatternPerm.asc`), boundary
memberships and sharp range bounds, complete dihedral transformation laws under reversal,
complement, reverse-complement, and group inversion, direct-sum and top-adjunction formulas, and
computable benchmark evaluations.

## Main declarations

- `Equiv.Perm.IsLeftToRightMaxAt`, `Equiv.Perm.IsRightToLeftMaxAt`,
  `Equiv.Perm.IsLeftToRightMinAt`, `Equiv.Perm.IsRightToLeftMinAt`: record position predicates on
  `Equiv.Perm (Fin n)` with computable `Decidable` instances.
- `Equiv.Perm.lmaxSet`, `Equiv.Perm.rmaxSet`, `Equiv.Perm.lminSet`, `Equiv.Perm.rminSet`,
  `Equiv.Perm.lmax`, `Equiv.Perm.rmax`, `Equiv.Perm.lmin`, `Equiv.Perm.rmin`: record position
  finsets and counts on `Equiv.Perm (Fin n)`, boundary index and global-extremum memberships,
  sharp range bounds `1 ≤ st σ ∧ st σ ≤ n` for `0 < n`, and
  `Equiv.Perm.ascentCount_add_descentCount`.
- `PatternPerm.ascentSet`, `PatternPerm.asc`, `PatternPerm.asc_add_des`,
  `PatternPerm.lmaxSet`, `PatternPerm.rmaxSet`, `PatternPerm.lminSet`, `PatternPerm.rminSet`,
  `PatternPerm.lmax`, `PatternPerm.rmax`, `PatternPerm.lmin`, `PatternPerm.rmin`: ascent and record
  statistics on `PatternPerm` with `ofPerm` bridges, `perm1` evaluations, and `1 ≤ st π ≤ π.size`
  bounds.
- Dihedral transformation laws on `Equiv.Perm (Fin n)` (`*_mul_revPerm`, `*_revPerm_mul`,
  `*_revPerm_mul_revPerm`, `*_inv`) and `PatternPerm` (`*_reverse`, `des_reverse_eq_asc`,
  `*_complement`, `des_complement_eq_asc`, `*_revComplement`, `*_inv`).
- Direct-sum and top-adjunction formulas (`PatternPerm.revComplement_directSum`,
  `PatternPerm.asc_directSum`, `PatternPerm.lmax_directSum`, `PatternPerm.rmax_directSum`,
  `PatternPerm.lmin_directSum`, `PatternPerm.rmin_directSum`, and `*_appendTop` specializations),
  alongside computable benchmark evaluations on `PatternPerm.ofList`.

## References

* Joanna N. Chen, Sergey Kitaev, Philip B. Zhang, *Distributions of statistics on separable
  permutations*, arXiv:2404.18517 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Record statistics and dihedral symmetries on `Equiv.Perm (Fin n)` -/

namespace Equiv.Perm

section DefinitionsAndBounds

variable {n : ℕ}

/-- Position `i : Fin n` is a left-to-right maximum of `σ : Perm (Fin n)` if every strictly earlier
position `j < i` has a strictly smaller value `σ j < σ i`. -/
def IsLeftToRightMaxAt (σ : Perm (Fin n)) (i : Fin n) : Prop := ∀ j : Fin n, j < i → σ j < σ i

/-- Position `i : Fin n` is a right-to-left maximum of `σ : Perm (Fin n)` if every strictly later
position `i < j` has a strictly smaller value `σ j < σ i`. -/
def IsRightToLeftMaxAt (σ : Perm (Fin n)) (i : Fin n) : Prop := ∀ j : Fin n, i < j → σ j < σ i

/-- Position `i : Fin n` is a left-to-right minimum of `σ : Perm (Fin n)` if every strictly earlier
position `j < i` has a strictly larger value `σ i < σ j`. -/
def IsLeftToRightMinAt (σ : Perm (Fin n)) (i : Fin n) : Prop := ∀ j : Fin n, j < i → σ i < σ j

/-- Position `i : Fin n` is a right-to-left minimum of `σ : Perm (Fin n)` if every strictly later
position `i < j` has a strictly larger value `σ i < σ j`. -/
def IsRightToLeftMinAt (σ : Perm (Fin n)) (i : Fin n) : Prop := ∀ j : Fin n, i < j → σ i < σ j

theorem isLeftToRightMaxAt_def (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsLeftToRightMaxAt i ↔ ∀ j : Fin n, j < i → σ j < σ i := Iff.rfl

theorem isRightToLeftMaxAt_def (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRightToLeftMaxAt i ↔ ∀ j : Fin n, i < j → σ j < σ i := Iff.rfl

theorem isLeftToRightMinAt_def (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsLeftToRightMinAt i ↔ ∀ j : Fin n, j < i → σ i < σ j := Iff.rfl

theorem isRightToLeftMinAt_def (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRightToLeftMinAt i ↔ ∀ j : Fin n, i < j → σ i < σ j := Iff.rfl

@[simp, grind =] theorem isLeftToRightMaxAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsLeftToRightMaxAt i ↔ ∀ j : Fin n, j < i → σ j < σ i := Iff.rfl

@[simp, grind =] theorem isRightToLeftMaxAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRightToLeftMaxAt i ↔ ∀ j : Fin n, i < j → σ j < σ i := Iff.rfl

@[simp, grind =] theorem isLeftToRightMinAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsLeftToRightMinAt i ↔ ∀ j : Fin n, j < i → σ i < σ j := Iff.rfl

@[simp, grind =] theorem isRightToLeftMinAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRightToLeftMinAt i ↔ ∀ j : Fin n, i < j → σ i < σ j := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsLeftToRightMaxAt`. -/
instance instDecidableIsLeftToRightMaxAt (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (σ.IsLeftToRightMaxAt i) :=
  inferInstanceAs (Decidable (∀ j : Fin n, j < i → σ j < σ i))

/-- Computable decidability of `Equiv.Perm.IsRightToLeftMaxAt`. -/
instance instDecidableIsRightToLeftMaxAt (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (σ.IsRightToLeftMaxAt i) :=
  inferInstanceAs (Decidable (∀ j : Fin n, i < j → σ j < σ i))

/-- Computable decidability of `Equiv.Perm.IsLeftToRightMinAt`. -/
instance instDecidableIsLeftToRightMinAt (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (σ.IsLeftToRightMinAt i) :=
  inferInstanceAs (Decidable (∀ j : Fin n, j < i → σ i < σ j))

/-- Computable decidability of `Equiv.Perm.IsRightToLeftMinAt`. -/
instance instDecidableIsRightToLeftMinAt (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (σ.IsRightToLeftMinAt i) :=
  inferInstanceAs (Decidable (∀ j : Fin n, i < j → σ i < σ j))

/-- The finset of left-to-right maximum positions `{i : Fin n | σ.IsLeftToRightMaxAt i}`. -/
def lmaxSet (σ : Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter σ.IsLeftToRightMaxAt

/-- The finset of right-to-left maximum positions `{i : Fin n | σ.IsRightToLeftMaxAt i}`. -/
def rmaxSet (σ : Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter σ.IsRightToLeftMaxAt

/-- The finset of left-to-right minimum positions `{i : Fin n | σ.IsLeftToRightMinAt i}`. -/
def lminSet (σ : Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter σ.IsLeftToRightMinAt

/-- The finset of right-to-left minimum positions `{i : Fin n | σ.IsRightToLeftMinAt i}`. -/
def rminSet (σ : Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter σ.IsRightToLeftMinAt

theorem lmaxSet_def (σ : Perm (Fin n)) : σ.lmaxSet = Finset.univ.filter σ.IsLeftToRightMaxAt := rfl

theorem rmaxSet_def (σ : Perm (Fin n)) : σ.rmaxSet = Finset.univ.filter σ.IsRightToLeftMaxAt := rfl

theorem lminSet_def (σ : Perm (Fin n)) : σ.lminSet = Finset.univ.filter σ.IsLeftToRightMinAt := rfl

theorem rminSet_def (σ : Perm (Fin n)) : σ.rminSet = Finset.univ.filter σ.IsRightToLeftMinAt := rfl

@[simp, grind =] theorem mem_lmaxSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.lmaxSet ↔ σ.IsLeftToRightMaxAt i := by simp [lmaxSet_def]

@[simp, grind =] theorem mem_rmaxSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.rmaxSet ↔ σ.IsRightToLeftMaxAt i := by simp [rmaxSet_def]

@[simp, grind =] theorem mem_lminSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.lminSet ↔ σ.IsLeftToRightMinAt i := by simp [lminSet_def]

@[simp, grind =] theorem mem_rminSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.rminSet ↔ σ.IsRightToLeftMinAt i := by simp [rminSet_def]

/-- The number `lmax(σ)` of left-to-right maxima of `σ : Perm (Fin n)`. -/
def lmax (σ : Perm (Fin n)) : ℕ := σ.lmaxSet.card

/-- The number `rmax(σ)` of right-to-left maxima of `σ : Perm (Fin n)`. -/
def rmax (σ : Perm (Fin n)) : ℕ := σ.rmaxSet.card

/-- The number `lmin(σ)` of left-to-right minima of `σ : Perm (Fin n)`. -/
def lmin (σ : Perm (Fin n)) : ℕ := σ.lminSet.card

/-- The number `rmin(σ)` of right-to-left minima of `σ : Perm (Fin n)`. -/
def rmin (σ : Perm (Fin n)) : ℕ := σ.rminSet.card

theorem lmax_def (σ : Perm (Fin n)) : σ.lmax = σ.lmaxSet.card := rfl

theorem rmax_def (σ : Perm (Fin n)) : σ.rmax = σ.rmaxSet.card := rfl

theorem lmin_def (σ : Perm (Fin n)) : σ.lmin = σ.lminSet.card := rfl

theorem rmin_def (σ : Perm (Fin n)) : σ.rmin = σ.rminSet.card := rfl

@[simp, grind =] theorem lmaxSet_zero (σ : Perm (Fin 0)) : σ.lmaxSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem rmaxSet_zero (σ : Perm (Fin 0)) : σ.rmaxSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem lminSet_zero (σ : Perm (Fin 0)) : σ.lminSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem rminSet_zero (σ : Perm (Fin 0)) : σ.rminSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem lmax_zero (σ : Perm (Fin 0)) : σ.lmax = 0 := by simp [lmax_def]

@[simp, grind =] theorem rmax_zero (σ : Perm (Fin 0)) : σ.rmax = 0 := by simp [rmax_def]

@[simp, grind =] theorem lmin_zero (σ : Perm (Fin 0)) : σ.lmin = 0 := by simp [lmin_def]

@[simp, grind =] theorem rmin_zero (σ : Perm (Fin 0)) : σ.rmin = 0 := by simp [rmin_def]

/-- For `0 < n`, the initial index `⟨0, hn⟩` is always a left-to-right maximum of `σ`. -/
theorem zero_mem_lmaxSet (σ : Perm (Fin n)) (hn : 0 < n) : (⟨0, hn⟩ : Fin n) ∈ σ.lmaxSet :=
  (mem_lmaxSet_iff σ _).mpr fun _ hj ↦ absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _)

/-- For `0 < n`, the initial index `⟨0, hn⟩` is always a left-to-right minimum of `σ`. -/
theorem zero_mem_lminSet (σ : Perm (Fin n)) (hn : 0 < n) : (⟨0, hn⟩ : Fin n) ∈ σ.lminSet :=
  (mem_lminSet_iff σ _).mpr fun _ hj ↦ absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _)

/-- For `0 < n`, the final index `⟨n - 1, h⟩` is always a right-to-left maximum of `σ`. -/
theorem pred_mem_rmaxSet (σ : Perm (Fin n)) (h : n - 1 < n) : (⟨n - 1, h⟩ : Fin n) ∈ σ.rmaxSet :=
  (mem_rmaxSet_iff σ _).mpr fun j hj ↦ by have := j.isLt; have : n - 1 < j.val := hj; omega

/-- For `0 < n`, the final index `⟨n - 1, h⟩` is always a right-to-left minimum of `σ`. -/
theorem pred_mem_rminSet (σ : Perm (Fin n)) (h : n - 1 < n) : (⟨n - 1, h⟩ : Fin n) ∈ σ.rminSet :=
  (mem_rminSet_iff σ _).mpr fun j hj ↦ by have := j.isLt; have : n - 1 < j.val := hj; omega

private lemma apply_lt_pred_of_ne (σ : Perm (Fin n)) {h : n - 1 < n} {j : Fin n}
    (hne : j ≠ σ.symm ⟨n - 1, h⟩) : σ j < σ (σ.symm ⟨n - 1, h⟩) := by
  rw [Equiv.apply_symm_apply, Fin.lt_def]; dsimp only
  have hne_val : (σ j).val ≠ n - 1 := fun heq ↦
    hne (σ.injective ((Fin.ext heq).trans (σ.apply_symm_apply ⟨n - 1, h⟩).symm))
  have hjlt := (σ j).isLt; omega

private lemma zero_lt_apply_of_ne (σ : Perm (Fin n)) {hn : 0 < n} {j : Fin n}
    (hne : j ≠ σ.symm ⟨0, hn⟩) : σ (σ.symm ⟨0, hn⟩) < σ j := by
  rw [Equiv.apply_symm_apply, Fin.lt_def]; dsimp only
  have hne_val : (σ j).val ≠ 0 := fun heq ↦
    hne (σ.injective ((Fin.ext heq).trans (σ.apply_symm_apply ⟨0, hn⟩).symm))
  omega

/-- The position `σ.symm ⟨n - 1, h⟩` of the global maximum is a left-to-right maximum of `σ`. -/
theorem symm_pred_mem_lmaxSet (σ : Perm (Fin n)) (h : n - 1 < n) :
    σ.symm ⟨n - 1, h⟩ ∈ σ.lmaxSet :=
  (mem_lmaxSet_iff σ _).mpr fun _ hj ↦ apply_lt_pred_of_ne σ hj.ne

/-- The position `σ.symm ⟨n - 1, h⟩` of the global maximum is a right-to-left maximum of `σ`. -/
theorem symm_pred_mem_rmaxSet (σ : Perm (Fin n)) (h : n - 1 < n) :
    σ.symm ⟨n - 1, h⟩ ∈ σ.rmaxSet :=
  (mem_rmaxSet_iff σ _).mpr fun _ hj ↦ apply_lt_pred_of_ne σ hj.ne'

/-- The position `σ.symm ⟨0, hn⟩` of the global minimum is a left-to-right minimum of `σ`. -/
theorem symm_zero_mem_lminSet (σ : Perm (Fin n)) (hn : 0 < n) : σ.symm ⟨0, hn⟩ ∈ σ.lminSet :=
  (mem_lminSet_iff σ _).mpr fun _ hj ↦ zero_lt_apply_of_ne σ hj.ne

/-- The position `σ.symm ⟨0, hn⟩` of the global minimum is a right-to-left minimum of `σ`. -/
theorem symm_zero_mem_rminSet (σ : Perm (Fin n)) (hn : 0 < n) : σ.symm ⟨0, hn⟩ ∈ σ.rminSet :=
  (mem_rminSet_iff σ _).mpr fun _ hj ↦ zero_lt_apply_of_ne σ hj.ne'

/-- Every permutation `σ : Perm (Fin n)` has at most `n` left-to-right maxima. -/
theorem lmax_le (σ : Perm (Fin n)) : σ.lmax ≤ n := (Finset.card_le_univ _).trans_eq (by simp)

/-- Every permutation `σ : Perm (Fin n)` has at most `n` right-to-left maxima. -/
theorem rmax_le (σ : Perm (Fin n)) : σ.rmax ≤ n := (Finset.card_le_univ _).trans_eq (by simp)

/-- Every permutation `σ : Perm (Fin n)` has at most `n` left-to-right minima. -/
theorem lmin_le (σ : Perm (Fin n)) : σ.lmin ≤ n := (Finset.card_le_univ _).trans_eq (by simp)

/-- Every permutation `σ : Perm (Fin n)` has at most `n` right-to-left minima. -/
theorem rmin_le (σ : Perm (Fin n)) : σ.rmin ≤ n := (Finset.card_le_univ _).trans_eq (by simp)

/-- For `0 < n`, every permutation `σ : Perm (Fin n)` has at least one left-to-right maximum. -/
theorem one_le_lmax (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.lmax :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, σ.zero_mem_lmaxSet hn⟩

/-- For `0 < n`, every permutation `σ : Perm (Fin n)` has at least one right-to-left maximum. -/
theorem one_le_rmax (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.rmax :=
  Finset.card_pos.mpr ⟨_, σ.pred_mem_rmaxSet (Nat.sub_lt hn Nat.one_pos)⟩

/-- For `0 < n`, every permutation `σ : Perm (Fin n)` has at least one left-to-right minimum. -/
theorem one_le_lmin (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.lmin :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, σ.zero_mem_lminSet hn⟩

/-- For `0 < n`, every permutation `σ : Perm (Fin n)` has at least one right-to-left minimum. -/
theorem one_le_rmin (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.rmin :=
  Finset.card_pos.mpr ⟨_, σ.pred_mem_rminSet (Nat.sub_lt hn Nat.one_pos)⟩

/-- Sharp lower and upper bounds `1 ≤ σ.lmax ≤ n` for `0 < n`. -/
theorem lmax_bounds (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.lmax ∧ σ.lmax ≤ n :=
  ⟨σ.one_le_lmax hn, σ.lmax_le⟩

/-- Sharp lower and upper bounds `1 ≤ σ.rmax ≤ n` for `0 < n`. -/
theorem rmax_bounds (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.rmax ∧ σ.rmax ≤ n :=
  ⟨σ.one_le_rmax hn, σ.rmax_le⟩

/-- Sharp lower and upper bounds `1 ≤ σ.lmin ≤ n` for `0 < n`. -/
theorem lmin_bounds (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.lmin ∧ σ.lmin ≤ n :=
  ⟨σ.one_le_lmin hn, σ.lmin_le⟩

/-- Sharp lower and upper bounds `1 ≤ σ.rmin ≤ n` for `0 < n`. -/
theorem rmin_bounds (σ : Perm (Fin n)) (hn : 0 < n) : 1 ≤ σ.rmin ∧ σ.rmin ≤ n :=
  ⟨σ.one_le_rmin hn, σ.rmin_le⟩

@[simp, grind =] theorem lmax_one (σ : Perm (Fin 1)) : σ.lmax = 1 :=
  le_antisymm σ.lmax_le (σ.one_le_lmax Nat.one_pos)

@[simp, grind =] theorem rmax_one (σ : Perm (Fin 1)) : σ.rmax = 1 :=
  le_antisymm σ.rmax_le (σ.one_le_rmax Nat.one_pos)

@[simp, grind =] theorem lmin_one (σ : Perm (Fin 1)) : σ.lmin = 1 :=
  le_antisymm σ.lmin_le (σ.one_le_lmin Nat.one_pos)

@[simp, grind =] theorem rmin_one (σ : Perm (Fin 1)) : σ.rmin = 1 :=
  le_antisymm σ.rmin_le (σ.one_le_rmin Nat.one_pos)

/-- The ascent and descent counts of `σ : Perm (Fin n)` sum to `n - 1`. -/
theorem ascentCount_add_descentCount (σ : Perm (Fin n)) :
    σ.ascentCount + σ.descentCount = n - 1 := by
  rw [add_comm]; exact σ.descentCount_add_ascentCount

end DefinitionsAndBounds

section DihedralSymmetries

variable {n : ℕ}

private lemma forall_lt_rev_iff {P : Fin n → Prop} (i : Fin n) :
    (∀ j : Fin n, j < i → P j.rev) ↔ ∀ k : Fin n, i.rev < k → P k :=
  ⟨fun h k hk ↦ Fin.rev_rev k ▸ h k.rev (Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hk)),
   fun h j hj ↦ h j.rev (Fin.rev_lt_rev.mpr hj)⟩

private lemma forall_gt_rev_iff {P : Fin n → Prop} (i : Fin n) :
    (∀ j : Fin n, i < j → P j.rev) ↔ ∀ k : Fin n, k < i.rev → P k :=
  ⟨fun h k hk ↦ Fin.rev_rev k ▸ h k.rev (Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hk)),
   fun h j hj ↦ h j.rev (Fin.rev_lt_rev.mpr hj)⟩

private lemma filter_rev_eq_map {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i : Fin n, P i ↔ Q i.rev) :
    Finset.univ.filter P = (Finset.univ.filter Q).map Fin.revPerm.toEmbedding := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply, Fin.revPerm_apply, hPQ i]
  exact ⟨fun h ↦ ⟨i.rev, h, Fin.rev_rev i⟩, by rintro ⟨k, hk, rfl⟩; simpa only [Fin.rev_rev]⟩

/-- Position reversal maps `σ.rmaxSet` onto `(σ * Fin.revPerm).lmaxSet` via `Fin.revPerm`. -/
theorem lmaxSet_mul_revPerm (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).lmaxSet = σ.rmaxSet.map Fin.revPerm.toEmbedding :=
  filter_rev_eq_map fun i ↦ forall_lt_rev_iff (P := fun x ↦ σ x < σ i.rev) i

/-- Position reversal maps `σ.lmaxSet` onto `(σ * Fin.revPerm).rmaxSet` via `Fin.revPerm`. -/
theorem rmaxSet_mul_revPerm (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).rmaxSet = σ.lmaxSet.map Fin.revPerm.toEmbedding :=
  filter_rev_eq_map fun i ↦ forall_gt_rev_iff (P := fun x ↦ σ x < σ i.rev) i

/-- Position reversal maps `σ.rminSet` onto `(σ * Fin.revPerm).lminSet` via `Fin.revPerm`. -/
theorem lminSet_mul_revPerm (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).lminSet = σ.rminSet.map Fin.revPerm.toEmbedding :=
  filter_rev_eq_map fun i ↦ forall_lt_rev_iff (P := fun x ↦ σ i.rev < σ x) i

/-- Position reversal maps `σ.lminSet` onto `(σ * Fin.revPerm).rminSet` via `Fin.revPerm`. -/
theorem rminSet_mul_revPerm (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).rminSet = σ.lminSet.map Fin.revPerm.toEmbedding :=
  filter_rev_eq_map fun i ↦ forall_gt_rev_iff (P := fun x ↦ σ i.rev < σ x) i

/-- Position reversal exchanges `lmax` and `rmax`. -/
@[simp, grind =] theorem lmax_mul_revPerm (σ : Perm (Fin n)) : (σ * Fin.revPerm).lmax = σ.rmax := by
  rw [lmax_def, lmaxSet_mul_revPerm, Finset.card_map, ← rmax_def]

/-- Position reversal exchanges `rmax` and `lmax`. -/
@[simp, grind =] theorem rmax_mul_revPerm (σ : Perm (Fin n)) : (σ * Fin.revPerm).rmax = σ.lmax := by
  rw [rmax_def, rmaxSet_mul_revPerm, Finset.card_map, ← lmax_def]

/-- Position reversal exchanges `lmin` and `rmin`. -/
@[simp, grind =] theorem lmin_mul_revPerm (σ : Perm (Fin n)) : (σ * Fin.revPerm).lmin = σ.rmin := by
  rw [lmin_def, lminSet_mul_revPerm, Finset.card_map, ← rmin_def]

/-- Position reversal exchanges `rmin` and `lmin`. -/
@[simp, grind =] theorem rmin_mul_revPerm (σ : Perm (Fin n)) : (σ * Fin.revPerm).rmin = σ.lmin := by
  rw [rmin_def, rminSet_mul_revPerm, Finset.card_map, ← lmin_def]

/-- Value complementation identifies `(Fin.revPerm * σ).lmaxSet` with `σ.lminSet`. -/
@[simp, grind =] theorem lmaxSet_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).lmaxSet = σ.lminSet := by
  ext i; simp [Perm.mul_apply, Fin.rev_lt_rev]

/-- Value complementation identifies `(Fin.revPerm * σ).lminSet` with `σ.lmaxSet`. -/
@[simp, grind =] theorem lminSet_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).lminSet = σ.lmaxSet := by
  ext i; simp [Perm.mul_apply, Fin.rev_lt_rev]

/-- Value complementation identifies `(Fin.revPerm * σ).rmaxSet` with `σ.rminSet`. -/
@[simp, grind =] theorem rmaxSet_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).rmaxSet = σ.rminSet := by
  ext i; simp [Perm.mul_apply, Fin.rev_lt_rev]

/-- Value complementation identifies `(Fin.revPerm * σ).rminSet` with `σ.rmaxSet`. -/
@[simp, grind =] theorem rminSet_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).rminSet = σ.rmaxSet := by
  ext i; simp [Perm.mul_apply, Fin.rev_lt_rev]

/-- Value complementation exchanges `lmax` and `lmin`. -/
@[simp, grind =] theorem lmax_revPerm_mul (σ : Perm (Fin n)) : (Fin.revPerm * σ).lmax = σ.lmin := by
  rw [lmax_def, lmaxSet_revPerm_mul, ← lmin_def]

/-- Value complementation exchanges `lmin` and `lmax`. -/
@[simp, grind =] theorem lmin_revPerm_mul (σ : Perm (Fin n)) : (Fin.revPerm * σ).lmin = σ.lmax := by
  rw [lmin_def, lminSet_revPerm_mul, ← lmax_def]

/-- Value complementation exchanges `rmax` and `rmin`. -/
@[simp, grind =] theorem rmax_revPerm_mul (σ : Perm (Fin n)) : (Fin.revPerm * σ).rmax = σ.rmin := by
  rw [rmax_def, rmaxSet_revPerm_mul, ← rmin_def]

/-- Value complementation exchanges `rmin` and `rmax`. -/
@[simp, grind =] theorem rmin_revPerm_mul (σ : Perm (Fin n)) : (Fin.revPerm * σ).rmin = σ.rmax := by
  rw [rmin_def, rminSet_revPerm_mul, ← rmax_def]

/-- Conjugation by `Fin.revPerm` maps `σ.rminSet` onto `(Fin.revPerm * σ * Fin.revPerm).lmaxSet`. -/
theorem lmaxSet_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).lmaxSet = σ.rminSet.map Fin.revPerm.toEmbedding := by
  rw [lmaxSet_mul_revPerm, rmaxSet_revPerm_mul]

/-- Conjugation by `Fin.revPerm` maps `σ.lmaxSet` onto `(Fin.revPerm * σ * Fin.revPerm).rminSet`. -/
theorem rminSet_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).rminSet = σ.lmaxSet.map Fin.revPerm.toEmbedding := by
  rw [rminSet_mul_revPerm, lminSet_revPerm_mul]

/-- Conjugation by `Fin.revPerm` maps `σ.lminSet` onto `(Fin.revPerm * σ * Fin.revPerm).rmaxSet`. -/
theorem rmaxSet_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).rmaxSet = σ.lminSet.map Fin.revPerm.toEmbedding := by
  rw [rmaxSet_mul_revPerm, lmaxSet_revPerm_mul]

/-- Conjugation by `Fin.revPerm` maps `σ.rmaxSet` onto `(Fin.revPerm * σ * Fin.revPerm).lminSet`. -/
theorem lminSet_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).lminSet = σ.rmaxSet.map Fin.revPerm.toEmbedding := by
  rw [lminSet_mul_revPerm, rminSet_revPerm_mul]

/-- Conjugation by `Fin.revPerm` exchanges `lmax` and `rmin`. -/
@[grind =] theorem lmax_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).lmax = σ.rmin := by simp

/-- Conjugation by `Fin.revPerm` exchanges `rmin` and `lmax`. -/
@[grind =] theorem rmin_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).rmin = σ.lmax := by simp

/-- Conjugation by `Fin.revPerm` exchanges `rmax` and `lmin`. -/
@[grind =] theorem rmax_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).rmax = σ.lmin := by simp

/-- Conjugation by `Fin.revPerm` exchanges `lmin` and `rmax`. -/
@[grind =] theorem lmin_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).lmin = σ.rmax := by simp

private lemma filter_inv_eq_map {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q]
    (σ : Perm (Fin n)) (hPQ : ∀ i : Fin n, Q i ↔ P (σ i)) :
    Finset.univ.filter P = (Finset.univ.filter Q).map σ.toEmbedding := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun hv ↦ ⟨σ.symm v, (hPQ (σ.symm v)).mpr (by rwa [σ.apply_symm_apply]),
    σ.apply_symm_apply v⟩, by rintro ⟨i, hi, rfl⟩; exact (hPQ i).mp hi⟩

private lemma isLeftToRightMaxAt_iff_inv (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsLeftToRightMaxAt i ↔ σ⁻¹.IsRightToLeftMinAt (σ i) := by
  rw [isLeftToRightMaxAt_iff, isRightToLeftMinAt_iff]
  change (∀ j : Fin n, j < i → σ j < σ i) ↔ ∀ v : Fin n, σ i < v → σ.symm (σ i) < σ.symm v
  rw [σ.symm_apply_apply]; refine ⟨fun h v hv ↦ ?_, fun h j hj ↦ ?_⟩
  · rcases lt_trichotomy (σ.symm v) i with hlt | heq | hgt
    · exact absurd ((σ.apply_symm_apply v) ▸ h (σ.symm v) hlt) (not_lt_of_gt hv)
    · exact absurd ((σ.apply_symm_apply v) ▸ congrArg σ heq) hv.ne'
    · exact hgt
  · rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
    · exact hlt
    · exact absurd (σ.injective heq) hj.ne
    · exact absurd ((σ.symm_apply_apply j) ▸ h (σ j) hgt) (not_lt_of_gt hj)

private lemma isRightToLeftMaxAt_iff_inv (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsRightToLeftMaxAt i ↔ σ⁻¹.IsRightToLeftMaxAt (σ i) := by
  rw [isRightToLeftMaxAt_iff, isRightToLeftMaxAt_iff]
  change (∀ j : Fin n, i < j → σ j < σ i) ↔ ∀ v : Fin n, σ i < v → σ.symm v < σ.symm (σ i)
  rw [σ.symm_apply_apply]; refine ⟨fun h v hv ↦ ?_, fun h j hj ↦ ?_⟩
  · rcases lt_trichotomy (σ.symm v) i with hlt | heq | hgt
    · exact hlt
    · exact absurd ((σ.apply_symm_apply v) ▸ congrArg σ heq) hv.ne'
    · exact absurd ((σ.apply_symm_apply v) ▸ h (σ.symm v) hgt) (not_lt_of_gt hv)
  · rcases lt_trichotomy (σ j) (σ i) with hlt | heq | hgt
    · exact hlt
    · exact absurd (σ.injective heq) hj.ne'
    · exact absurd ((σ.symm_apply_apply j) ▸ h (σ j) hgt) (not_lt_of_gt hj)

/-- Group inversion maps `σ.lmaxSet` bijectively onto `σ⁻¹.rminSet` via `σ`. -/
theorem rminSet_inv_eq_map_lmaxSet (σ : Perm (Fin n)) :
    σ⁻¹.rminSet = σ.lmaxSet.map σ.toEmbedding := filter_inv_eq_map σ (isLeftToRightMaxAt_iff_inv σ)

/-- Group inversion maps `σ.rminSet` bijectively onto `σ⁻¹.lmaxSet` via `σ`. -/
theorem lmaxSet_inv_eq_map_rminSet (σ : Perm (Fin n)) :
    σ⁻¹.lmaxSet = σ.rminSet.map σ.toEmbedding :=
  filter_inv_eq_map σ fun i ↦ by
    have h := (isLeftToRightMaxAt_iff_inv σ⁻¹ (σ i)).symm
    have heq : σ⁻¹ (σ i) = i := σ.symm_apply_apply i; rwa [inv_inv, heq] at h

/-- Group inversion maps `σ.rmaxSet` bijectively onto `σ⁻¹.rmaxSet` via `σ`. -/
theorem rmaxSet_inv_eq_map_rmaxSet (σ : Perm (Fin n)) :
    σ⁻¹.rmaxSet = σ.rmaxSet.map σ.toEmbedding := filter_inv_eq_map σ (isRightToLeftMaxAt_iff_inv σ)

/-- Group inversion maps `σ.lminSet` bijectively onto `σ⁻¹.lminSet` via `σ`. -/
theorem lminSet_inv_eq_map_lminSet (σ : Perm (Fin n)) :
    σ⁻¹.lminSet = σ.lminSet.map σ.toEmbedding :=
  filter_inv_eq_map σ fun i ↦ by
    rw [isLeftToRightMinAt_iff, isLeftToRightMinAt_iff]
    change (∀ j : Fin n, j < i → σ i < σ j) ↔ ∀ v : Fin n, v < σ i → σ.symm (σ i) < σ.symm v
    rw [σ.symm_apply_apply]; refine ⟨fun h v hv ↦ ?_, fun h j hj ↦ ?_⟩
    · rcases lt_trichotomy (σ.symm v) i with hlt | heq | hgt
      · exact absurd ((σ.apply_symm_apply v) ▸ h (σ.symm v) hlt) (not_lt_of_gt hv)
      · exact absurd ((σ.apply_symm_apply v) ▸ congrArg σ heq) hv.ne
      · exact hgt
    · rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
      · exact hlt
      · exact absurd (σ.injective heq) hj.ne'
      · exact absurd ((σ.symm_apply_apply j) ▸ h (σ j) hgt) (not_lt_of_gt hj)

/-- Group inversion sends `lmax` to `rmin`: `σ⁻¹.lmax = σ.rmin`. -/
@[simp, grind =] theorem lmax_inv (σ : Perm (Fin n)) : σ⁻¹.lmax = σ.rmin := by
  rw [lmax_def, lmaxSet_inv_eq_map_rminSet, Finset.card_map, ← rmin_def]

/-- Group inversion sends `rmin` to `lmax`: `σ⁻¹.rmin = σ.lmax`. -/
@[simp, grind =] theorem rmin_inv (σ : Perm (Fin n)) : σ⁻¹.rmin = σ.lmax := by
  rw [rmin_def, rminSet_inv_eq_map_lmaxSet, Finset.card_map, ← lmax_def]

/-- Group inversion preserves `rmax`: `σ⁻¹.rmax = σ.rmax`. -/
@[simp, grind =] theorem rmax_inv (σ : Perm (Fin n)) : σ⁻¹.rmax = σ.rmax := by
  rw [rmax_def, rmaxSet_inv_eq_map_rmaxSet, Finset.card_map, ← rmax_def]

/-- Group inversion preserves `lmin`: `σ⁻¹.lmin = σ.lmin`. -/
@[simp, grind =] theorem lmin_inv (σ : Perm (Fin n)) : σ⁻¹.lmin = σ.lmin := by
  rw [lmin_def, lminSet_inv_eq_map_lminSet, Finset.card_map, ← lmin_def]

end DihedralSymmetries

end Equiv.Perm

/-! ### 2. Ascent and record statistics, symmetries, and direct sums on `PatternPerm` -/

namespace PatternPerm

section StatisticsAndBounds

/-- The ascent finset of `π : PatternPerm`, delegating to `Equiv.Perm.ascentSet`. -/
def ascentSet (π : PatternPerm) : Finset (Fin π.size) := π.perm.ascentSet

theorem ascentSet_def (π : PatternPerm) : π.ascentSet = π.perm.ascentSet := rfl

@[simp, grind =] theorem ascentSet_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).ascentSet = σ.ascentSet := rfl

@[simp, grind =] theorem descentSet_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).descentSet = σ.descentSet := rfl

/-- The ascent count `asc(π) = |Asc(π)|`, delegating to `Equiv.Perm.ascentCount`. -/
def asc (π : PatternPerm) : ℕ := π.perm.ascentCount

theorem asc_def (π : PatternPerm) : π.asc = π.perm.ascentCount := rfl

theorem asc_eq_card_ascentSet (π : PatternPerm) : π.asc = π.ascentSet.card := rfl

@[simp, grind =] theorem asc_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).asc = σ.ascentCount := rfl

@[simp, grind =] theorem des_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).des = σ.descentCount := rfl

/-- The ascent and descent counts of any nonempty permutation `π` sum to `π.size - 1`. -/
theorem asc_add_des (π : PatternPerm) : π.asc + π.des = π.size - 1 :=
  π.perm.ascentCount_add_descentCount

/-- Every permutation `π : PatternPerm` has at most `π.size - 1` ascents. -/
theorem asc_le_pred (π : PatternPerm) : π.asc ≤ π.size - 1 := π.perm.ascentCount_le_pred

@[simp, grind =] theorem asc_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).asc = n - 1 := Equiv.Perm.ascentCount_perm_one n

@[simp, grind =] theorem asc_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (decreasingPerm n hn).asc = 0 := by
  have h := asc_add_des (decreasingPerm n hn)
  rw [des_decreasingPerm, size_decreasingPerm] at h; omega

@[simp, grind =] theorem asc_perm1 : perm1.asc = 0 := asc_increasingPerm 1 (by decide)

/-- The left-to-right maximum position finset of `π : PatternPerm`. -/
def lmaxSet (π : PatternPerm) : Finset (Fin π.size) := π.perm.lmaxSet

/-- The right-to-left maximum position finset of `π : PatternPerm`. -/
def rmaxSet (π : PatternPerm) : Finset (Fin π.size) := π.perm.rmaxSet

/-- The left-to-right minimum position finset of `π : PatternPerm`. -/
def lminSet (π : PatternPerm) : Finset (Fin π.size) := π.perm.lminSet

/-- The right-to-left minimum position finset of `π : PatternPerm`. -/
def rminSet (π : PatternPerm) : Finset (Fin π.size) := π.perm.rminSet

theorem lmaxSet_def (π : PatternPerm) : π.lmaxSet = π.perm.lmaxSet := rfl

theorem rmaxSet_def (π : PatternPerm) : π.rmaxSet = π.perm.rmaxSet := rfl

theorem lminSet_def (π : PatternPerm) : π.lminSet = π.perm.lminSet := rfl

theorem rminSet_def (π : PatternPerm) : π.rminSet = π.perm.rminSet := rfl

@[simp, grind =] theorem lmaxSet_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).lmaxSet = σ.lmaxSet := rfl

@[simp, grind =] theorem rmaxSet_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).rmaxSet = σ.rmaxSet := rfl

@[simp, grind =] theorem lminSet_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).lminSet = σ.lminSet := rfl

@[simp, grind =] theorem rminSet_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).rminSet = σ.rminSet := rfl

/-- The left-to-right maximum count `lmax(π)` of `π : PatternPerm`. -/
def lmax (π : PatternPerm) : ℕ := π.perm.lmax

/-- The right-to-left maximum count `rmax(π)` of `π : PatternPerm`. -/
def rmax (π : PatternPerm) : ℕ := π.perm.rmax

/-- The left-to-right minimum count `lmin(π)` of `π : PatternPerm`. -/
def lmin (π : PatternPerm) : ℕ := π.perm.lmin

/-- The right-to-left minimum count `rmin(π)` of `π : PatternPerm`. -/
def rmin (π : PatternPerm) : ℕ := π.perm.rmin

theorem lmax_def (π : PatternPerm) : π.lmax = π.perm.lmax := rfl

theorem rmax_def (π : PatternPerm) : π.rmax = π.perm.rmax := rfl

theorem lmin_def (π : PatternPerm) : π.lmin = π.perm.lmin := rfl

theorem rmin_def (π : PatternPerm) : π.rmin = π.perm.rmin := rfl

theorem lmax_eq_card_lmaxSet (π : PatternPerm) : π.lmax = π.lmaxSet.card := rfl

theorem rmax_eq_card_rmaxSet (π : PatternPerm) : π.rmax = π.rmaxSet.card := rfl

theorem lmin_eq_card_lminSet (π : PatternPerm) : π.lmin = π.lminSet.card := rfl

theorem rmin_eq_card_rminSet (π : PatternPerm) : π.rmin = π.rminSet.card := rfl

@[simp, grind =] theorem lmax_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).lmax = σ.lmax := rfl

@[simp, grind =] theorem rmax_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).rmax = σ.rmax := rfl

@[simp, grind =] theorem lmin_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).lmin = σ.lmin := rfl

@[simp, grind =] theorem rmin_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (ofPerm hn σ).rmin = σ.rmin := rfl

@[simp, grind =] theorem lmax_perm1 : perm1.lmax = 1 := Equiv.Perm.lmax_one _

@[simp, grind =] theorem rmax_perm1 : perm1.rmax = 1 := Equiv.Perm.rmax_one _

@[simp, grind =] theorem lmin_perm1 : perm1.lmin = 1 := Equiv.Perm.lmin_one _

@[simp, grind =] theorem rmin_perm1 : perm1.rmin = 1 := Equiv.Perm.rmin_one _

/-- Every nonempty permutation `π` has at least one left-to-right maximum. -/
theorem one_le_lmax (π : PatternPerm) : 1 ≤ π.lmax := π.perm.one_le_lmax π.size_pos

/-- Every nonempty permutation `π` has at most `π.size` left-to-right maxima. -/
theorem lmax_le_size (π : PatternPerm) : π.lmax ≤ π.size := π.perm.lmax_le

/-- Every nonempty permutation `π` has at least one right-to-left maximum. -/
theorem one_le_rmax (π : PatternPerm) : 1 ≤ π.rmax := π.perm.one_le_rmax π.size_pos

/-- Every nonempty permutation `π` has at most `π.size` right-to-left maxima. -/
theorem rmax_le_size (π : PatternPerm) : π.rmax ≤ π.size := π.perm.rmax_le

/-- Every nonempty permutation `π` has at least one left-to-right minimum. -/
theorem one_le_lmin (π : PatternPerm) : 1 ≤ π.lmin := π.perm.one_le_lmin π.size_pos

/-- Every nonempty permutation `π` has at most `π.size` left-to-right minima. -/
theorem lmin_le_size (π : PatternPerm) : π.lmin ≤ π.size := π.perm.lmin_le

/-- Every nonempty permutation `π` has at least one right-to-left minimum. -/
theorem one_le_rmin (π : PatternPerm) : 1 ≤ π.rmin := π.perm.one_le_rmin π.size_pos

/-- Every nonempty permutation `π` has at most `π.size` right-to-left minima. -/
theorem rmin_le_size (π : PatternPerm) : π.rmin ≤ π.size := π.perm.rmin_le

end StatisticsAndBounds

section DihedralLaws

/-- Reversal sends ascent count to descent count: `πʳ.asc = π.des`. -/
@[simp, grind =] theorem asc_reverse (π : PatternPerm) : π.reverse.asc = π.des :=
  π.perm.ascentCount_mul_revPerm

/-- Reversal sends descent count to ascent count: `πʳ.des = π.asc`. -/
@[simp, grind =] theorem des_reverse_eq_asc (π : PatternPerm) : π.reverse.des = π.asc := by
  have h1 := des_reverse π; have h2 := asc_add_des π; omega

/-- Reversal exchanges `lmax` and `rmax`: `πʳ.lmax = π.rmax`. -/
@[simp, grind =] theorem lmax_reverse (π : PatternPerm) : π.reverse.lmax = π.rmax :=
  π.perm.lmax_mul_revPerm

/-- Reversal exchanges `rmax` and `lmax`: `πʳ.rmax = π.lmax`. -/
@[simp, grind =] theorem rmax_reverse (π : PatternPerm) : π.reverse.rmax = π.lmax :=
  π.perm.rmax_mul_revPerm

/-- Reversal exchanges `lmin` and `rmin`: `πʳ.lmin = π.rmin`. -/
@[simp, grind =] theorem lmin_reverse (π : PatternPerm) : π.reverse.lmin = π.rmin :=
  π.perm.lmin_mul_revPerm

/-- Reversal exchanges `rmin` and `lmin`: `πʳ.rmin = π.lmin`. -/
@[simp, grind =] theorem rmin_reverse (π : PatternPerm) : π.reverse.rmin = π.lmin :=
  π.perm.rmin_mul_revPerm

/-- Complement sends ascent count to descent count: `πᶜ.asc = π.des`. -/
@[simp, grind =] theorem asc_complement (π : PatternPerm) : π.complement.asc = π.des :=
  π.perm.ascentCount_revPerm_mul

/-- Complement sends descent count to ascent count: `πᶜ.des = π.asc`. -/
@[simp, grind =] theorem des_complement_eq_asc (π : PatternPerm) : π.complement.des = π.asc := by
  have h1 := des_complement π; have h2 := asc_add_des π; omega

/-- Complement exchanges `lmax` and `lmin`: `πᶜ.lmax = π.lmin`. -/
@[simp, grind =] theorem lmax_complement (π : PatternPerm) : π.complement.lmax = π.lmin :=
  π.perm.lmax_revPerm_mul

/-- Complement exchanges `lmin` and `lmax`: `πᶜ.lmin = π.lmax`. -/
@[simp, grind =] theorem lmin_complement (π : PatternPerm) : π.complement.lmin = π.lmax :=
  π.perm.lmin_revPerm_mul

/-- Complement exchanges `rmax` and `rmin`: `πᶜ.rmax = π.rmin`. -/
@[simp, grind =] theorem rmax_complement (π : PatternPerm) : π.complement.rmax = π.rmin :=
  π.perm.rmax_revPerm_mul

/-- Complement exchanges `rmin` and `rmax`: `πᶜ.rmin = π.rmax`. -/
@[simp, grind =] theorem rmin_complement (π : PatternPerm) : π.complement.rmin = π.rmax :=
  π.perm.rmin_revPerm_mul

/-- Reverse-complement preserves ascent count: `πʳᶜ.asc = π.asc`. -/
@[simp, grind =] theorem asc_revComplement (π : PatternPerm) : π.revComplement.asc = π.asc := by
  rw [revComplement_def, asc_complement, des_reverse_eq_asc]

/-- Reverse-complement sends `lmax` to `rmin`: `πʳᶜ.lmax = π.rmin`. -/
@[simp, grind =] theorem lmax_revComplement (π : PatternPerm) : π.revComplement.lmax = π.rmin := by
  rw [revComplement_def, lmax_complement, lmin_reverse]

/-- Reverse-complement sends `rmin` to `lmax`: `πʳᶜ.rmin = π.lmax`. -/
@[simp, grind =] theorem rmin_revComplement (π : PatternPerm) : π.revComplement.rmin = π.lmax := by
  rw [revComplement_def, rmin_complement, rmax_reverse]

/-- Reverse-complement sends `rmax` to `lmin`: `πʳᶜ.rmax = π.lmin`. -/
@[simp, grind =] theorem rmax_revComplement (π : PatternPerm) : π.revComplement.rmax = π.lmin := by
  rw [revComplement_def, rmax_complement, rmin_reverse]

/-- Reverse-complement sends `lmin` to `rmax`: `πʳᶜ.lmin = π.rmax`. -/
@[simp, grind =] theorem lmin_revComplement (π : PatternPerm) : π.revComplement.lmin = π.rmax := by
  rw [revComplement_def, lmin_complement, lmax_reverse]

/-- Inversion sends `lmax` to `rmin`: `π⁻¹.lmax = π.rmin`. -/
@[simp, grind =] theorem lmax_inv (π : PatternPerm) : π.inv.lmax = π.rmin := π.perm.lmax_inv

/-- Inversion sends `rmin` to `lmax`: `π⁻¹.rmin = π.lmax`. -/
@[simp, grind =] theorem rmin_inv (π : PatternPerm) : π.inv.rmin = π.lmax := π.perm.rmin_inv

/-- Inversion preserves `rmax`: `π⁻¹.rmax = π.rmax`. -/
@[simp, grind =] theorem rmax_inv (π : PatternPerm) : π.inv.rmax = π.rmax := π.perm.rmax_inv

/-- Inversion preserves `lmin`: `π⁻¹.lmin = π.lmin`. -/
@[simp, grind =] theorem lmin_inv (π : PatternPerm) : π.inv.lmin = π.lmin := π.perm.lmin_inv

end DihedralLaws

section DirectSumLaws

/-- Reverse-complement reverses the order of summands in a direct sum:
`(σ ⊕ τ)ʳᶜ = τʳᶜ ⊕ σʳᶜ`. -/
theorem revComplement_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).revComplement = τ.revComplement.directSum σ.revComplement := by
  have hsz : (σ.directSum τ).revComplement.size =
      (τ.revComplement.directSum σ.revComplement).size := by
    simp only [size_revComplement, size_directSum]; exact Nat.add_comm σ.size τ.size
  refine eq_of_size_eq hsz fun x ↦ ?_
  let x' : Fin (σ.directSum τ).size := x.cast (size_revComplement (σ.directSum τ))
  let y : Fin (τ.revComplement.directSum σ.revComplement).size := x.cast hsz
  have hxlt : x.val < σ.size + τ.size := x.isLt
  have hxrev : x'.rev.val = σ.size + τ.size - (x.val + 1) := by
    change (σ.directSum τ).size - (x.val + 1) = _; rw [size_directSum]
  have hy : y.val = x.val := rfl
  have hdsz : (σ.directSum τ).size = σ.size + τ.size := size_directSum σ τ
  have hτsz : τ.revComplement.size = τ.size := size_revComplement τ
  have hL : ((σ.directSum τ).revComplement.perm x).val =
      (σ.directSum τ).size - (((σ.directSum τ).perm x'.rev).val + 1) :=
    (congrArg Fin.val (perm_revComplement_apply (σ.directSum τ) x')).trans (Fin.val_rev _)
  rw [hL, val_perm_directSum σ τ x'.rev, val_perm_directSum τ.revComplement σ.revComplement y]
  by_cases hxt : x.val < τ.size
  · have hxr : ¬ x'.rev.val < σ.size := by omega
    have hyt : y.val < τ.revComplement.size := by omega
    rw [dite_eq_right hxr, dite_eq_left hyt]
    have hidx : (⟨x'.rev.val - σ.size, by
        have := x'.rev.isLt; simp only [size_directSum] at this; omega⟩ : Fin τ.size) =
        (⟨x.val, hxt⟩ : Fin τ.size).rev :=
      Fin.ext (by rw [Fin.val_mk, hxrev, Fin.val_rev, Fin.val_mk]; omega)
    have hτrc : ((τ.revComplement).perm ⟨y.val, hyt⟩).val =
        τ.size - ((τ.perm (⟨x.val, hxt⟩ : Fin τ.size).rev).val + 1) :=
      (congrArg Fin.val (perm_revComplement_apply τ ⟨x.val, hxt⟩)).trans (Fin.val_rev _)
    rw [hidx, hτrc]
    have hlt := (τ.perm (⟨x.val, hxt⟩ : Fin τ.size).rev).isLt; omega
  · have hxr : x'.rev.val < σ.size := by omega
    have hyt : ¬ y.val < τ.revComplement.size := by omega
    rw [dite_eq_left hxr, dite_eq_right hyt]
    have hidx : (⟨x'.rev.val, hxr⟩ : Fin σ.size) =
        (⟨x.val - τ.size, by omega⟩ : Fin σ.size).rev :=
      Fin.ext (by rw [Fin.val_mk, hxrev, Fin.val_rev]; dsimp only; omega)
    have hσrc : ((σ.revComplement).perm ⟨y.val - τ.revComplement.size, by
        have := y.isLt; simp only [size_directSum] at this; omega⟩).val =
        σ.size - ((σ.perm (⟨x.val - τ.size, by omega⟩ : Fin σ.size).rev).val + 1) :=
      (congrArg Fin.val (perm_revComplement_apply σ ⟨x.val - τ.size, by omega⟩)).trans
        (Fin.val_rev _)
    rw [hidx, hσrc]
    have hlt := (σ.perm (⟨x.val - τ.size, by omega⟩ : Fin σ.size).rev).isLt; omega

/-- Direct sum increments the sum of ascent counts by `1` at the block boundary:
`asc(σ ⊕ τ) = asc(σ) + asc(τ) + 1`. -/
@[simp, grind =] theorem asc_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).asc = σ.asc + τ.asc + 1 := by
  have hsum := asc_add_des (σ.directSum τ)
  have hσ := asc_add_des σ; have hτ := asc_add_des τ
  have hσpos := σ.size_pos; have hτpos := τ.size_pos
  rw [des_directSum, size_directSum] at hsum; omega

/-- Direct sum is additive on left-to-right maxima: `lmax(σ ⊕ τ) = lmax(σ) + lmax(τ)`. -/
@[simp, grind =] theorem lmax_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).lmax = σ.lmax + τ.lmax := by
  rw [lmax_eq_card_lmaxSet, lmax_eq_card_lmaxSet, lmax_eq_card_lmaxSet,
    ← Finset.card_filter_add_card_filter_not (fun x ↦ x.val < σ.size)]
  congr 1 <;> symm
  · refine Finset.card_bij
      (fun (i : Fin σ.size) _ ↦ (⟨i.val, by rw [size_directSum]; omega⟩ : Fin (σ.directSum τ).size))
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.ext_iff] using h))
      (fun x hx ↦ ?_)
    · have hi' := (Equiv.Perm.mem_lmaxSet_iff σ.perm i).mp hi
      refine Finset.mem_filter.mpr ⟨(Equiv.Perm.mem_lmaxSet_iff _ _).mpr fun y hy ↦ ?_, i.isLt⟩
      have hylt : y.val < σ.size := lt_trans (Fin.lt_def.mp hy) i.isLt
      rw [Fin.lt_def, val_perm_directSum, val_perm_directSum, dite_eq_left hylt,
        dite_eq_left i.isLt]
      exact hi' ⟨y.val, hylt⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hy))
    · obtain ⟨hxm, hxlt⟩ := Finset.mem_filter.mp hx
      have hxm' := (Equiv.Perm.mem_lmaxSet_iff _ x).mp hxm
      refine ⟨⟨x.val, hxlt⟩, (Equiv.Perm.mem_lmaxSet_iff σ.perm _).mpr fun j hj ↦ ?_, Fin.ext rfl⟩
      have hlt := Fin.lt_def.mp (hxm' ⟨j.val, by rw [size_directSum]; omega⟩
        (Fin.lt_def.mpr (Fin.lt_def.mp hj)))
      rwa [val_perm_directSum, val_perm_directSum, dite_eq_left j.isLt, dite_eq_left hxlt] at hlt
  · refine Finset.card_bij (fun (j : Fin τ.size) _ ↦
        (⟨σ.size + j.val, by rw [size_directSum]; omega⟩ : Fin (σ.directSum τ).size))
      (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x hx ↦ ?_)
    · have hj' := (Equiv.Perm.mem_lmaxSet_iff τ.perm j).mp hj
      refine Finset.mem_filter.mpr ⟨(Equiv.Perm.mem_lmaxSet_iff _ _).mpr fun y hy ↦ ?_,
        by dsimp only; omega⟩
      rw [Fin.lt_def, val_perm_directSum, val_perm_directSum,
        dite_eq_right (show ¬ σ.size + j.val < σ.size by omega)]
      by_cases hylt : y.val < σ.size
      · rw [dite_eq_left hylt]; have := (σ.perm ⟨y.val, hylt⟩).isLt; omega
      · rw [dite_eq_right hylt]
        have hyj : (⟨y.val - σ.size, by
            have := y.isLt; simp only [size_directSum] at this; omega⟩ : Fin τ.size) < j := by
          rw [Fin.lt_def] at hy ⊢; dsimp only at hy ⊢; omega
        have hτlt := Fin.lt_def.mp (hj' _ hyj)
        rw [show (⟨σ.size + j.val - σ.size, by omega⟩ : Fin τ.size) = j from
          Fin.ext (by dsimp only; omega)]; omega
    · obtain ⟨hxm, hxge⟩ := Finset.mem_filter.mp hx
      have hxm' := (Equiv.Perm.mem_lmaxSet_iff _ x).mp hxm
      refine ⟨⟨x.val - σ.size, by have := x.isLt; simp only [size_directSum] at this; omega⟩,
        (Equiv.Perm.mem_lmaxSet_iff τ.perm _).mpr fun j hj ↦ ?_, Fin.ext (by dsimp only; omega)⟩
      have hlt := Fin.lt_def.mp (hxm' ⟨σ.size + j.val, by rw [size_directSum]; omega⟩
        (Fin.lt_def.mpr (by have : j.val < x.val - σ.size := hj; dsimp only; omega)))
      rw [val_perm_directSum, val_perm_directSum, dite_eq_right (by dsimp only; omega),
        dite_eq_right hxge, show (⟨σ.size + j.val - σ.size, by omega⟩ : Fin τ.size) = j from
          Fin.ext (by dsimp only; omega)] at hlt
      exact Fin.lt_def.mpr (by omega)

/-- Direct sum projects left-to-right minima to the first summand: `lmin(σ ⊕ τ) = lmin(σ)`. -/
@[simp, grind =] theorem lmin_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).lmin = σ.lmin := by
  rw [lmin_eq_card_lminSet, lmin_eq_card_lminSet]; symm
  refine Finset.card_bij
    (fun (i : Fin σ.size) _ ↦ (⟨i.val, by rw [size_directSum]; omega⟩ : Fin (σ.directSum τ).size))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa only [Fin.ext_iff] using h)) (fun x hx ↦ ?_)
  · have hi' := (Equiv.Perm.mem_lminSet_iff σ.perm i).mp hi
    refine (Equiv.Perm.mem_lminSet_iff _ _).mpr fun y hy ↦ ?_
    have hylt : y.val < σ.size := lt_trans (Fin.lt_def.mp hy) i.isLt
    rw [Fin.lt_def, val_perm_directSum, val_perm_directSum, dite_eq_left i.isLt,
      dite_eq_left hylt]
    exact hi' ⟨y.val, hylt⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hy))
  · have hx' := (Equiv.Perm.mem_lminSet_iff _ x).mp hx
    have hxlt : x.val < σ.size := by
      by_contra hxge
      have hval := Fin.lt_def.mp (hx' ⟨0, by rw [size_directSum]; have := σ.size_pos; omega⟩
        (Fin.lt_def.mpr (by dsimp only; have := σ.size_pos; omega)))
      rw [val_perm_directSum, val_perm_directSum, dite_eq_right hxge,
        dite_eq_left σ.size_pos] at hval
      have h0val := (σ.perm ⟨0, σ.size_pos⟩).isLt; omega
    refine ⟨⟨x.val, hxlt⟩, (Equiv.Perm.mem_lminSet_iff σ.perm _).mpr fun j hj ↦ ?_, Fin.ext rfl⟩
    have hlt := Fin.lt_def.mp (hx' ⟨j.val, by rw [size_directSum]; omega⟩
      (Fin.lt_def.mpr (Fin.lt_def.mp hj)))
    rwa [val_perm_directSum, val_perm_directSum, dite_eq_left hxlt, dite_eq_left j.isLt] at hlt

/-- Direct sum projects right-to-left maxima to the second summand: `rmax(σ ⊕ τ) = rmax(τ)`. -/
@[simp, grind =] theorem rmax_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).rmax = τ.rmax := by
  rw [← lmin_revComplement, revComplement_directSum, lmin_directSum, lmin_revComplement]

/-- Direct sum is additive on right-to-left minima: `rmin(σ ⊕ τ) = rmin(σ) + rmin(τ)`. -/
@[simp, grind =] theorem rmin_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).rmin = σ.rmin + τ.rmin := by
  rw [← lmax_inv, inv_directSum, lmax_directSum, lmax_inv, lmax_inv]

/-- Appending a top element increments `asc` by `1`. -/
@[simp, grind =] theorem asc_appendTop (π : PatternPerm) : π.appendTop.asc = π.asc + 1 := by
  rw [← directSum_perm1_eq_appendTop, asc_directSum, asc_perm1, add_zero]

/-- Appending a top element increments `lmax` by `1`. -/
@[simp, grind =] theorem lmax_appendTop (π : PatternPerm) : π.appendTop.lmax = π.lmax + 1 := by
  rw [← directSum_perm1_eq_appendTop, lmax_directSum, lmax_perm1]

/-- Appending a top element sets `rmax` to `1`. -/
@[simp, grind =] theorem rmax_appendTop (π : PatternPerm) : π.appendTop.rmax = 1 := by
  rw [← directSum_perm1_eq_appendTop, rmax_directSum, rmax_perm1]

/-- Appending a top element preserves `lmin`. -/
@[simp, grind =] theorem lmin_appendTop (π : PatternPerm) : π.appendTop.lmin = π.lmin := by
  rw [← directSum_perm1_eq_appendTop, lmin_directSum]

/-- Appending a top element increments `rmin` by `1`. -/
@[simp, grind =] theorem rmin_appendTop (π : PatternPerm) : π.appendTop.rmin = π.rmin + 1 := by
  rw [← directSum_perm1_eq_appendTop, rmin_directSum, rmin_perm1]

end DirectSumLaws

section BenchmarkWitnesses

/-- Concrete benchmark evaluation `des(561423) = 2`. -/
theorem des_561423 : (ofList [5, 6, 1, 4, 2, 3] (by decide) (by decide) (by decide)).des = 2 := by
  decide

/-- Concrete benchmark evaluation `asc(25134) = 3`. -/
theorem asc_25134 : (ofList [2, 5, 1, 3, 4] (by decide) (by decide) (by decide)).asc = 3 := by
  decide

/-- Concrete benchmark evaluation `rmax(426513) = 3`. -/
theorem rmax_426513 : (ofList [4, 2, 6, 5, 1, 3] (by decide) (by decide) (by decide)).rmax = 3 := by
  decide

/-- Concrete benchmark evaluation `rmin(426153) = 2`. -/
theorem rmin_426153 : (ofList [4, 2, 6, 1, 5, 3] (by decide) (by decide) (by decide)).rmin = 2 := by
  decide

/-- Concrete benchmark evaluation `lmax(425163) = 3`. -/
theorem lmax_425163 : (ofList [4, 2, 5, 1, 6, 3] (by decide) (by decide) (by decide)).lmax = 3 := by
  decide

/-- Concrete benchmark evaluation `lmin(426153) = 3`. -/
theorem lmin_426153 : (ofList [4, 2, 6, 1, 5, 3] (by decide) (by decide) (by decide)).lmin = 3 := by
  decide

/-- Combined benchmark witness bundle verifying all six classical statistic evaluations. -/
theorem record_benchmark_witnesses :
    (ofList [5, 6, 1, 4, 2, 3] (by decide) (by decide) (by decide)).des = 2 ∧
      (ofList [2, 5, 1, 3, 4] (by decide) (by decide) (by decide)).asc = 3 ∧
      (ofList [4, 2, 6, 5, 1, 3] (by decide) (by decide) (by decide)).rmax = 3 ∧
      (ofList [4, 2, 6, 1, 5, 3] (by decide) (by decide) (by decide)).rmin = 2 ∧
      (ofList [4, 2, 5, 1, 6, 3] (by decide) (by decide) (by decide)).lmax = 3 ∧
      (ofList [4, 2, 6, 1, 5, 3] (by decide) (by decide) (by decide)).lmin = 3 :=
  ⟨des_561423, asc_25134, rmax_426513, rmin_426153, lmax_425163, lmin_426153⟩

end BenchmarkWitnesses

end PatternPerm
