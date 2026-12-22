module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Catalan Enumeration of Length-3 Pattern-Avoiding Permutations

This module establishes the exact Catalan enumeration of `Equiv.Perm (Fin n)` avoiding any of the
four length-3 non-monotone patterns `perm312`, `perm231`, `perm132`, and `perm213` (complementing
the `123`/`321` bijection in `PaperLib.Combinatorics.Enumerative.Krattenthaler`).

1. **Block decomposition for `312`-avoiding permutations**: for `ω : Equiv.Perm (Fin (n + 1))`
   avoiding `perm312`, if `k = ω.symm 0` is the position of `0`, every value to the left of `k`
   is strictly smaller than every value to the right of `k`, inducing the Catalan block-splitting
   bijection `Equiv.Perm.avoids312SplitEquiv`.
2. **Catalan counts**: induction yields
   `Equiv.Perm.card_avoidsPattern_perm312_eq_catalan`, and dihedral symmetries from
   `PaperLib.Combinatorics.PermutationPattern.SmallPatterns` immediately transport this count
   to `perm231`, `perm132`, and `perm213`.

## Main declarations

- `Equiv.Perm.avoids312SplitEquiv`: recursive Catalan block decomposition of `312`-avoiding
  permutations around the position of `0`.
- `Equiv.Perm.card_avoidsPattern_perm312_eq_catalan`,
  `Equiv.Perm.card_avoidsPattern_perm231_eq_catalan`,
  `Equiv.Perm.card_avoidsPattern_perm132_eq_catalan`,
  `Equiv.Perm.card_avoidsPattern_perm213_eq_catalan`: Catalan enumeration of all four
  non-monotone length-3 pattern avoidance classes.
- `Equiv.Perm.card_avoidsPattern_perm312_three`,
  `Equiv.Perm.card_avoidsPattern_perm312_four`: concrete verification witnesses on `Fin 3` and
  `Fin 4`.

## References

* Julian Allagan, Shanzhen Gao, Benjamin Testart, *Iterating the Lehmer code on inversion
  sequences: Catalan fixed points and finite stabilization*, arXiv:2608.24476 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

section BlockSplit312

private lemma val_lt_val_of_lt_symm_zero_lt {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm312) {a c : Fin (n + 1)}
    (ha : a < ω.symm 0) (hc : ω.symm 0 < c) : ω a < ω c := by
  have hav := (avoidsPattern_perm312_iff ω).mp hω a (ω.symm 0) c ha hc
  have hzero : ω (ω.symm 0) = 0 := ω.apply_symm_apply 0
  have hc_pos : ω (ω.symm 0) < ω c := by
    rw [hzero]
    exact Fin.pos_of_ne_zero fun hcz ↦ hc.ne' (ω.injective (hcz.trans hzero.symm))
  by_contra hnot
  rcases lt_or_eq_of_le (not_lt.mp hnot) with hca | hca
  · exact hav ⟨hc_pos, hca⟩
  · exact (ha.trans hc).ne (ω.injective hca.symm)

private lemma val_le_of_lt_symm_zero {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm312) {a : Fin (n + 1)}
    (ha : a < ω.symm 0) : (ω a).val ≤ (ω.symm 0).val := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun c ↦ ω.symm 0 < c
  have hcardS : S.card = n - (ω.symm 0).val := by
    have hbij : S = Finset.Ioi (ω.symm 0) := by ext c; simp [S]
    rw [hbij, Fin.card_Ioi]
    omega
  have himg : S.image ω ⊆ Finset.Ioi (ω a) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact Finset.mem_Ioi.mpr (val_lt_val_of_lt_symm_zero_lt hω ha hc)
  have hle : S.card ≤ (Finset.Ioi (ω a)).card := by
    rw [← Finset.card_image_of_injective S ω.injective]
    exact Finset.card_le_card himg
  rw [hcardS, Fin.card_Ioi] at hle
  have hlt := (ω a).isLt
  have hk := (ω.symm 0).isLt
  omega

private lemma val_pos_of_lt_symm_zero {n : ℕ} {ω : Perm (Fin (n + 1))}
    {a : Fin (n + 1)} (ha : a < ω.symm 0) : 1 ≤ (ω a).val := by
  have hne : ω a ≠ 0 := fun hz ↦ ha.ne (ω.injective (hz.trans (ω.apply_symm_apply 0).symm))
  exact Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))

private lemma symm_zero_lt_val_of_symm_zero_lt {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm312) {c : Fin (n + 1)}
    (hc : ω.symm 0 < c) : (ω.symm 0).val < (ω c).val := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun a ↦ a < ω.symm 0
  have hcardS : S.card = (ω.symm 0).val := by
    have hbij : S = Finset.Iio (ω.symm 0) := by ext a; simp [S]
    rw [hbij, Fin.card_Iio]
  have himg : S.image ω ⊆ Finset.Ioo 0 (ω c) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.mem_Ioo.mpr
      ⟨Fin.pos_of_ne_zero fun hz ↦ ?_, val_lt_val_of_lt_symm_zero_lt hω ha hc⟩
    exact ha.ne (ω.injective (hz.trans (ω.apply_symm_apply 0).symm))
  have hle : S.card ≤ (Finset.Ioo 0 (ω c)).card := by
    rw [← Finset.card_image_of_injective S ω.injective]
    exact Finset.card_le_card himg
  have hc_pos : 0 < (ω c).val :=
    Nat.pos_of_ne_zero fun h ↦ hc.ne' (ω.injective ((Fin.ext h).trans (ω.apply_symm_apply 0).symm))
  rw [hcardS, Fin.card_Ioo] at hle
  dsimp only [Fin.val_zero] at hle
  omega

private noncomputable def splitLeft312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    Perm (Fin (ω.symm 0).val) :=
  let k := ω.symm 0
  let f : Fin k.val → Fin k.val := fun i ↦
    ⟨(ω ⟨i.val, i.isLt.trans k.isLt⟩).val - 1, by
      have ha : (⟨i.val, i.isLt.trans k.isLt⟩ : Fin (n + 1)) < ω.symm 0 := Fin.lt_def.mpr i.isLt
      have hle := val_le_of_lt_symm_zero hω ha
      have hpos := val_pos_of_lt_symm_zero ha
      omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    have hi : 1 ≤ (ω ⟨i.val, i.isLt.trans k.isLt⟩).val :=
      val_pos_of_lt_symm_zero (Fin.lt_def.mpr i.isLt)
    have hj : 1 ≤ (ω ⟨j.val, j.isLt.trans k.isLt⟩).val :=
      val_pos_of_lt_symm_zero (Fin.lt_def.mpr j.isLt)
    have hval : (ω ⟨i.val, i.isLt.trans k.isLt⟩).val = (ω ⟨j.val, j.isLt.trans k.isLt⟩).val := by
      have := congrArg Fin.val hij
      dsimp only [f] at this
      omega
    exact congrArg (Fin.val : Fin (n + 1) → ℕ) (ω.injective (Fin.ext hval))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

private lemma val_splitLeft312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) (i : Fin (ω.symm 0).val) :
    (splitLeft312 ω hω i).val = (ω ⟨i.val, i.isLt.trans (ω.symm 0).isLt⟩).val - 1 := rfl

private lemma splitLeft312_avoids {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    (splitLeft312 ω hω).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  intro i j m hij hjm ⟨hjm_val, hmi_val⟩
  have hav := (avoidsPattern_perm312_iff ω).mp hω
    ⟨i.val, i.isLt.trans (ω.symm 0).isLt⟩
    ⟨j.val, j.isLt.trans (ω.symm 0).isLt⟩
    ⟨m.val, m.isLt.trans (ω.symm 0).isLt⟩ hij hjm
  have hi1 : 1 ≤ (ω ⟨i.val, i.isLt.trans (ω.symm 0).isLt⟩).val :=
    val_pos_of_lt_symm_zero (Fin.lt_def.mpr i.isLt)
  have hj1 : 1 ≤ (ω ⟨j.val, j.isLt.trans (ω.symm 0).isLt⟩).val :=
    val_pos_of_lt_symm_zero (Fin.lt_def.mpr j.isLt)
  have hm1 : 1 ≤ (ω ⟨m.val, m.isLt.trans (ω.symm 0).isLt⟩).val :=
    val_pos_of_lt_symm_zero (Fin.lt_def.mpr m.isLt)
  change (splitLeft312 ω hω j).val < (splitLeft312 ω hω m).val at hjm_val
  change (splitLeft312 ω hω m).val < (splitLeft312 ω hω i).val at hmi_val
  rw [val_splitLeft312, val_splitLeft312] at hjm_val hmi_val
  exact hav ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private noncomputable def splitRight312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    Perm (Fin (n - (ω.symm 0).val)) :=
  let k := ω.symm 0
  let f : Fin (n - k.val) → Fin (n - k.val) := fun j ↦
    ⟨(ω ⟨k.val + 1 + j.val, by have := j.isLt; omega⟩).val - (k.val + 1), by
      have hj := j.isLt
      have hval := (ω ⟨k.val + 1 + j.val, by omega⟩).isLt
      omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    have hiLt := i.isLt
    have hjLt := j.isLt
    have hi := symm_zero_lt_val_of_symm_zero_lt hω
      (Fin.lt_def.mpr (by dsimp only; omega) :
        ω.symm 0 < ⟨k.val + 1 + i.val, by omega⟩)
    have hj := symm_zero_lt_val_of_symm_zero_lt hω
      (Fin.lt_def.mpr (by dsimp only; omega) :
        ω.symm 0 < ⟨k.val + 1 + j.val, by omega⟩)
    have hval : (ω ⟨k.val + 1 + i.val, by omega⟩).val = (ω ⟨k.val + 1 + j.val, by omega⟩).val := by
      have := congrArg Fin.val hij
      dsimp only [f] at this
      omega
    have hinj := congrArg (Fin.val : Fin (n + 1) → ℕ) (ω.injective (Fin.ext hval))
    dsimp only at hinj
    omega
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

private lemma val_splitRight312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) (j : Fin (n - (ω.symm 0).val)) :
    (splitRight312 ω hω j).val =
      (ω ⟨(ω.symm 0).val + 1 + j.val, by have := j.isLt; omega⟩).val - ((ω.symm 0).val + 1) := rfl

private lemma splitRight312_avoids {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    (splitRight312 ω hω).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  intro i j m hij hjm ⟨hjm_val, hmi_val⟩
  let k := ω.symm 0
  have hiLt := i.isLt
  have hjLt := j.isLt
  have hmLt := m.isLt
  have hav := (avoidsPattern_perm312_iff ω).mp hω
    ⟨k.val + 1 + i.val, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩ ⟨k.val + 1 + m.val, by omega⟩
    (Fin.lt_def.mpr (by change i.val < j.val at hij; dsimp only; omega))
    (Fin.lt_def.mpr (by change j.val < m.val at hjm; dsimp only; omega))
  have hi := symm_zero_lt_val_of_symm_zero_lt hω
    (Fin.lt_def.mpr (by dsimp only; omega) : ω.symm 0 < ⟨k.val + 1 + i.val, by omega⟩)
  have hj := symm_zero_lt_val_of_symm_zero_lt hω
    (Fin.lt_def.mpr (by dsimp only; omega) : ω.symm 0 < ⟨k.val + 1 + j.val, by omega⟩)
  have hm := symm_zero_lt_val_of_symm_zero_lt hω
    (Fin.lt_def.mpr (by dsimp only; omega) : ω.symm 0 < ⟨k.val + 1 + m.val, by omega⟩)
  change (splitRight312 ω hω j).val < (splitRight312 ω hω m).val at hjm_val
  change (splitRight312 ω hω m).val < (splitRight312 ω hω i).val at hmi_val
  rw [val_splitRight312, val_splitRight312] at hjm_val hmi_val
  dsimp only [k] at hi hj hm hav
  exact hav ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private def join312Fun {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) (i : Fin (n + 1)) : Fin (n + 1) :=
  if hi : i.val < k.val then
    ⟨(α ⟨i.val, hi⟩).val + 1, by have := (α ⟨i.val, hi⟩).isLt; have := k.isLt; omega⟩
  else if _heq : i.val = k.val then 0
  else
    ⟨k.val + 1 + (β ⟨i.val - (k.val + 1), by omega⟩).val, by
      have := (β ⟨i.val - (k.val + 1), by omega⟩).isLt; omega⟩

private lemma join312Fun_lt_val {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) {i : Fin (n + 1)} (hi : i.val < k.val) :
    (join312Fun k α β i).val = (α ⟨i.val, hi⟩).val + 1 := by
  simp [join312Fun, hi]

private lemma join312Fun_eq {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) {i : Fin (n + 1)} (hi : i.val = k.val) :
    join312Fun k α β i = 0 := by
  simp [join312Fun, hi]

private lemma join312Fun_gt_val {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) {i : Fin (n + 1)} (hi : k.val < i.val) :
    (join312Fun k α β i).val = k.val + 1 + (β ⟨i.val - (k.val + 1), by omega⟩).val := by
  simp [join312Fun, Nat.not_lt.mpr hi.le, hi.ne']

private lemma join312Fun_lt_bounds {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) {i : Fin (n + 1)} (hi : i.val < k.val) :
    1 ≤ (join312Fun k α β i).val ∧ (join312Fun k α β i).val ≤ k.val := by
  rw [join312Fun_lt_val k α β hi]
  have := (α ⟨i.val, hi⟩).isLt
  omega

private lemma join312Fun_gt_bound {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) {i : Fin (n + 1)} (hi : k.val < i.val) :
    k.val + 1 ≤ (join312Fun k α β i).val := by
  rw [join312Fun_gt_val k α β hi]
  omega

private lemma join312Fun_injective {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) : Function.Injective (join312Fun k α β) := by
  intro i j hij
  have hij_val : (join312Fun k α β i).val = (join312Fun k α β j).val := congrArg Fin.val hij
  rcases lt_trichotomy i.val k.val with hi | hi | hi <;>
    rcases lt_trichotomy j.val k.val with hj | hj | hj
  · rw [join312Fun_lt_val k α β hi, join312Fun_lt_val k α β hj] at hij_val
    have hinj := congrArg (Fin.val : Fin k.val → ℕ)
      (α.injective (Fin.ext (by omega : (α ⟨i.val, hi⟩).val = (α ⟨j.val, hj⟩).val)))
    exact Fin.ext hinj
  · have hb := (join312Fun_lt_bounds k α β hi).1
    rw [join312Fun_eq k α β hj, Fin.val_zero] at hij_val
    omega
  · have hb1 := (join312Fun_lt_bounds k α β hi).2
    have hb2 := join312Fun_gt_bound k α β hj
    omega
  · have hb := (join312Fun_lt_bounds k α β hj).1
    rw [join312Fun_eq k α β hi, Fin.val_zero] at hij_val
    omega
  · exact Fin.ext (hi.trans hj.symm)
  · have hb := join312Fun_gt_bound k α β hj
    rw [join312Fun_eq k α β hi, Fin.val_zero] at hij_val
    omega
  · have hb1 := join312Fun_gt_bound k α β hi
    have hb2 := (join312Fun_lt_bounds k α β hj).2
    omega
  · have hb := join312Fun_gt_bound k α β hi
    rw [join312Fun_eq k α β hj, Fin.val_zero] at hij_val
    omega
  · rw [join312Fun_gt_val k α β hi, join312Fun_gt_val k α β hj] at hij_val
    have hinj := congrArg (Fin.val : Fin (n - k.val) → ℕ)
      (β.injective (Fin.ext (by omega : (β ⟨i.val - (k.val + 1), by omega⟩).val =
        (β ⟨j.val - (k.val + 1), by omega⟩).val)))
    dsimp only at hinj
    exact Fin.ext (by omega)

private noncomputable def join312 {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) : Perm (Fin (n + 1)) :=
  Equiv.ofBijective (join312Fun k α β)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨join312Fun_injective k α β, rfl⟩)

private lemma join312_symm_zero {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.val))
    (β : Perm (Fin (n - k.val))) : (join312 k α β).symm 0 = k := by
  rw [Equiv.symm_apply_eq]
  symm
  exact join312Fun_eq k α β rfl

private lemma join312_avoids {n : ℕ} (k : Fin (n + 1))
    (α : {p : Perm (Fin k.val) // p.AvoidsPattern PatternPerm.perm312})
    (β : {p : Perm (Fin (n - k.val)) // p.AvoidsPattern PatternPerm.perm312}) :
    (join312 k α.val β.val).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  intro a b c hab hbc ⟨hbc_val, hca_val⟩
  have h1 : (join312Fun k α.val β.val b).val < (join312Fun k α.val β.val c).val := hbc_val
  have h2 : (join312Fun k α.val β.val c).val < (join312Fun k α.val β.val a).val := hca_val
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  by_cases ha : a.val < k.val
  · by_cases hc : c.val < k.val
    · have hb : b.val < k.val := hbc'.trans hc
      rw [join312Fun_lt_val k α.val β.val hb, join312Fun_lt_val k α.val β.val hc] at h1
      rw [join312Fun_lt_val k α.val β.val hc, join312Fun_lt_val k α.val β.val ha] at h2
      have hα := (avoidsPattern_perm312_iff α.val).mp α.property ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩
        (Fin.lt_def.mpr hab') (Fin.lt_def.mpr hbc')
      exact hα ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · by_cases hceq : c.val = k.val
      · rw [join312Fun_eq k α.val β.val hceq, Fin.val_zero] at h1
        omega
      · have hck : k.val < c.val := by omega
        have hcb := join312Fun_gt_bound k α.val β.val hck
        have habnd := (join312Fun_lt_bounds k α.val β.val ha).2
        omega
  · by_cases haeq : a.val = k.val
    · rw [join312Fun_eq k α.val β.val haeq, Fin.val_zero] at h2
      omega
    · have hak : k.val < a.val := by omega
      have hbk : k.val < b.val := hak.trans hab'
      have hck : k.val < c.val := hbk.trans hbc'
      rw [join312Fun_gt_val k α.val β.val hbk, join312Fun_gt_val k α.val β.val hck] at h1
      rw [join312Fun_gt_val k α.val β.val hck, join312Fun_gt_val k α.val β.val hak] at h2
      have hβ := (avoidsPattern_perm312_iff β.val).mp β.property
        ⟨a.val - (k.val + 1), by omega⟩ ⟨b.val - (k.val + 1), by omega⟩ ⟨c.val - (k.val +
            1), by omega⟩
        (Fin.lt_def.mpr (by change a.val - (k.val + 1) < b.val - (k.val + 1); omega))
        (Fin.lt_def.mpr (by change b.val - (k.val + 1) < c.val - (k.val + 1); omega))
      exact hβ ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma sigma_pair_eq_of_eq {n : ℕ} {k k' : Fin (n + 1)} (hk : k' = k)
    {L' : {p : Perm (Fin k'.val) // p.AvoidsPattern PatternPerm.perm312}}
    {R' : {p : Perm (Fin (n - k'.val)) // p.AvoidsPattern PatternPerm.perm312}}
    {L : {p : Perm (Fin k.val) // p.AvoidsPattern PatternPerm.perm312}}
    {R : {p : Perm (Fin (n - k.val)) // p.AvoidsPattern PatternPerm.perm312}}
    (hL : ∀ i j, i.val = j.val → (L'.val i).val = (L.val j).val)
    (hR : ∀ i j, i.val = j.val → (R'.val i).val = (R.val j).val) :
    (⟨k', L', R'⟩ : Σ m : Fin (n + 1),
      {p : Perm (Fin m.val) // p.AvoidsPattern PatternPerm.perm312} ×
      {p : Perm (Fin (n - m.val)) // p.AvoidsPattern PatternPerm.perm312}) =
      ⟨k, L, R⟩ := by
  subst hk
  congr 1
  ext i
  · exact hL i i rfl
  · exact hR i i rfl

/-- Recursive block decomposition of `312`-avoiding permutations of `Fin (n + 1)` around the
unique index `k = ω.symm 0` where `ω` attains `0`. -/
noncomputable def avoids312SplitEquiv (n : ℕ) :
    {ω : Perm (Fin (n + 1)) // ω.AvoidsPattern PatternPerm.perm312} ≃
      Σ k : Fin (n + 1),
        {α : Perm (Fin k.val) // α.AvoidsPattern PatternPerm.perm312} ×
        {β : Perm (Fin (n - k.val)) // β.AvoidsPattern PatternPerm.perm312} where
  toFun ω := ⟨ω.val.symm 0,
    ⟨splitLeft312 ω.val ω.property, splitLeft312_avoids ω.val ω.property⟩,
    ⟨splitRight312 ω.val ω.property, splitRight312_avoids ω.val ω.property⟩⟩
  invFun p := ⟨join312 p.1 p.2.1.val p.2.2.val, join312_avoids p.1 p.2.1 p.2.2⟩
  left_inv ω := Subtype.ext <| Equiv.ext fun i ↦ Fin.ext <| by
    change (join312Fun (ω.val.symm 0) (splitLeft312 ω.val ω.property)
        (splitRight312 ω.val ω.property) i).val =
      (ω.val i).val
    rcases lt_trichotomy i.val (ω.val.symm 0).val with hlt | heq | hgt
    · rw [join312Fun_lt_val _ _ _ hlt, val_splitLeft312]
      have hpos : 1 ≤ (ω.val i).val := val_pos_of_lt_symm_zero (Fin.lt_def.mpr hlt)
      have hcongr : (ω.val ⟨(⟨i.val, hlt⟩ : Fin (ω.val.symm 0).val).val,
          hlt.trans (ω.val.symm 0).isLt⟩).val = (ω.val i).val := rfl
      omega
    · have hieq : i = ω.val.symm 0 := Fin.ext heq
      subst hieq
      rw [join312Fun_eq _ _ _ rfl]
      simp
    · rw [join312Fun_gt_val _ _ _ hgt, val_splitRight312]
      have hval := symm_zero_lt_val_of_symm_zero_lt ω.property (Fin.lt_def.mpr hgt)
      have hcongr : (ω.val ⟨(ω.val.symm 0).val + 1 +
          (⟨i.val - ((ω.val.symm 0).val + 1), by omega⟩ : Fin (n - (ω.val.symm 0).val)).val,
          by dsimp only; omega⟩).val = (ω.val i).val :=
        congrArg (fun x ↦ (ω.val x).val) (Fin.ext (by dsimp only; omega))
      omega
  right_inv p := by
    rcases p with ⟨k, ⟨α, hα⟩, ⟨β, hβ⟩⟩
    have hk : (join312 k α β).symm 0 = k := join312_symm_zero k α β
    refine sigma_pair_eq_of_eq hk (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · rw [val_splitLeft312]
      have hi : i.val < k.val := by rw [hij]; exact j.isLt
      change (join312Fun k α β ⟨i.val, _⟩).val - 1 = (α j).val
      rw [join312Fun_lt_val k α β hi]
      have heq : (⟨i.val, hi⟩ : Fin k.val) = j := Fin.ext hij
      rw [heq]
      omega
    · rw [val_splitRight312]
      have hkval : ((join312 k α β).symm 0).val = k.val := congrArg Fin.val hk
      have hlt : k.val < ((join312 k α β).symm 0).val + 1 + i.val := by omega
      change (join312Fun k α β ⟨((join312 k α β).symm 0).val + 1 + i.val, _⟩).val -
        (((join312 k α β).symm 0).val + 1) = (β j).val
      rw [join312Fun_gt_val k α β hlt]
      have heq : (⟨((join312 k α β).symm 0).val + 1 + i.val - (k.val + 1), by omega⟩ :
          Fin (n - k.val)) = j := Fin.ext (by dsimp only; omega)
      rw [heq]
      omega

end BlockSplit312

section CatalanEnumeration

private theorem card_subtype_avoids312 (n : ℕ) :
    Fintype.card {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm312} = catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have : Unique {ω : Perm (Fin 0) // ω.AvoidsPattern PatternPerm.perm312} :=
        ⟨⟨⟨1, avoidsPattern_zero 1 _⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      simp [Fintype.card_unique]
    | succ m =>
      rw [Fintype.card_congr (avoids312SplitEquiv m), Fintype.card_sigma, catalan_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, ih k.val k.isLt, ih (m - k.val) (by omega)]

/-- The number of `312`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm312_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm312).card =
      catalan n := by
  rw [← Fintype.card_subtype]
  exact card_subtype_avoids312 n

/-- The number of `231`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm231_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm231).card =
      catalan n := by
  rw [← card_avoidsPattern_perm312_eq_catalan n]
  refine Finset.card_bij (fun ω _ ↦ ω⁻¹) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ inv_injective h) (fun ω hω ↦ ⟨ω⁻¹, ?_, inv_inv ω⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_inv_iff, PatternPerm.inv_perm312]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_inv_iff, PatternPerm.inv_perm231]

/-- The number of `132`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm132_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm132).card =
      catalan n := by
  rw [← card_avoidsPattern_perm312_eq_catalan n]
  refine Finset.card_bij (fun ω _ ↦ Fin.revPerm * ω) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h) (fun ω hω ↦ ⟨Fin.revPerm * ω, ?_, by ext x; simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_revPerm_mul_iff, PatternPerm.complement_perm312]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_revPerm_mul_iff, PatternPerm.complement_perm132]

/-- The number of `213`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm213_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm213).card =
      catalan n := by
  rw [← card_avoidsPattern_perm312_eq_catalan n]
  refine Finset.card_bij (fun ω _ ↦ ω * Fin.revPerm) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ mul_right_cancel h) (fun ω hω ↦ ⟨ω * Fin.revPerm, ?_, by ext x; simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm312]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm213]

end CatalanEnumeration

section Witnesses

/-- In `S_3`, exactly `5 = catalan 3` permutations avoid `312`. -/
theorem card_avoidsPattern_perm312_three :
    (Finset.univ.filter fun ω : Perm (Fin 3) ↦ ω.AvoidsPattern PatternPerm.perm312).card = 5 := by
  rw [card_avoidsPattern_perm312_eq_catalan]
  exact catalan_three

/-- In `S_4`, exactly `14 = catalan 4` permutations avoid `312` (whereas `|S_4| = 24`). -/
theorem card_avoidsPattern_perm312_four :
    (Finset.univ.filter fun ω : Perm (Fin 4) ↦ ω.AvoidsPattern PatternPerm.perm312).card = 14 := by
  rw [card_avoidsPattern_perm312_eq_catalan, catalan_eq_centralBinom_div]
  norm_num [Nat.centralBinom, Nat.choose]

end Witnesses

end Equiv.Perm
