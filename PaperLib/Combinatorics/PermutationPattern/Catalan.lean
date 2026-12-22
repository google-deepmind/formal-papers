module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Catalan Avoidance Classes

Finite sets `avoidsFinset n π` of pattern-avoiding permutations in `Equiv.Perm (Fin n)`, dihedral
symmetry bijections and cardinality invariance, minimum-entry block gluing (`splitGlue` and
`splitGlueCast`), structural decomposition of `213`-avoiding permutations around the position of
`0` (`avoids213DecompEquiv` and `sum_avoidsFinset_perm213_succ`), and the Catalan enumeration
theorem `|S_n(213)| = |S_n(312)| = |S_n(132)| = |S_n(231)| = catalan n` for all `n : ℕ`.

## Main declarations

- `Equiv.Perm.avoidsFinset`, `Equiv.Perm.avoidsFinset_def`, `Equiv.Perm.mem_avoidsFinset`,
  `Equiv.Perm.avoidsFinset_zero`: general pattern-avoidance finsets on `Perm (Fin n)`.
- `Equiv.Perm.avoidsReverseEquiv`, `Equiv.Perm.avoidsComplementEquiv`,
  `Equiv.Perm.avoidsRevComplementEquiv`, `Equiv.Perm.avoidsInvEquiv`,
  `Equiv.Perm.card_avoidsFinset_reverse`, `Equiv.Perm.card_avoidsFinset_complement`,
  `Equiv.Perm.card_avoidsFinset_revComplement`, `Equiv.Perm.card_avoidsFinset_inv`,
  `Equiv.Perm.avoids213Equiv312`: dihedral bijections and cardinality equalities.
- `Equiv.Perm.splitGlue`, `Equiv.Perm.splitGlueCast`, `Equiv.Perm.avoidsPattern_perm213_splitGlue`,
  `Equiv.Perm.avoidsPattern_perm213_splitGlueCast`: minimum-entry block gluing and `213`-avoidance
  characterization.
- `Equiv.Perm.lt_of_avoidsPattern_perm213_of_eq_zero`,
  `Equiv.Perm.sub_add_one_le_val_of_avoidsPattern_perm213`,
  `Equiv.Perm.one_le_val_and_val_le_of_avoidsPattern_perm213`,
  `Equiv.Perm.avoids213DecompEquiv`, `Equiv.Perm.avoids213DecompEquiv_apply`,
  `Equiv.Perm.avoids213DecompEquiv_apply_fst`, `Equiv.Perm.avoids213DecompEquiv_apply_snd_fst`,
  `Equiv.Perm.avoids213DecompEquiv_apply_snd_snd`, `Equiv.Perm.avoids213DecompEquiv_symm_apply`,
  `Equiv.Perm.sum_avoidsFinset_perm213_succ`: structural bounds, block-splitting equivalence,
  and sum decomposition for `213`-avoiding permutations.
- `Equiv.Perm.card_avoidsFinset_perm213`, `Equiv.Perm.avoidsFinset_nonempty_perm213`,
  `Equiv.Perm.card_avoidsFinset_perm312`, `Equiv.Perm.card_avoidsFinset_perm132`,
  `Equiv.Perm.card_avoidsFinset_perm231`: Catalan enumerations and concrete witnesses.

## References

* N. B. Huamaní, *Vertex degrees in grid graphs associated with 213-avoiding permutations*,
  arXiv:2601.18173 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Equiv.Perm

section AvoidsFinset

/-- The finset of permutations in `Perm (Fin n)` avoiding the pattern `π`. -/
def avoidsFinset (n : ℕ) (π : PatternPerm) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (·.AvoidsPattern π)

/-- Definitional characterization of `avoidsFinset n π` as the filtered `Finset.univ`. -/
theorem avoidsFinset_def (n : ℕ) (π : PatternPerm) :
    avoidsFinset n π = Finset.univ.filter (·.AvoidsPattern π) := rfl

/-- A permutation `ω : Perm (Fin n)` belongs to `avoidsFinset n π` iff it avoids `π`. -/
@[simp, grind =] theorem mem_avoidsFinset {n : ℕ} {π : PatternPerm} {ω : Perm (Fin n)} :
    ω ∈ avoidsFinset n π ↔ ω.AvoidsPattern π := by
  simp [avoidsFinset]

/-- For `n = 0`, every pattern `π` is avoided by the unique permutation in `Perm (Fin 0)`, so
`avoidsFinset 0 π = {1}`. -/
@[simp] theorem avoidsFinset_zero (π : PatternPerm) : avoidsFinset 0 π = {1} := by
  ext ω
  simp [avoidsFinset, Subsingleton.elim ω 1]

/-- Reversal `ω ↦ ω * Fin.revPerm` gives a bijection `avoidsFinset n π ≃ avoidsFinset n π.reverse`.
-/
def avoidsReverseEquiv (n : ℕ) (π : PatternPerm) :
    avoidsFinset n π ≃ avoidsFinset n π.reverse where
  toFun x := ⟨x.val * Fin.revPerm, mem_avoidsFinset.mpr
    ((avoidsPattern_mul_revPerm_iff x.val π.reverse).mpr
      (by rw [PatternPerm.reverse_reverse]; exact mem_avoidsFinset.mp x.property))⟩
  invFun y := ⟨y.val * Fin.revPerm, mem_avoidsFinset.mpr
    ((avoidsPattern_mul_revPerm_iff y.val π).mpr (mem_avoidsFinset.mp y.property))⟩
  left_inv x := Subtype.ext (by ext i; simp)
  right_inv y := Subtype.ext (by ext i; simp)

/-- Pointwise action of `avoidsReverseEquiv` on `Perm (Fin n)`. -/
@[simp] theorem avoidsReverseEquiv_apply (n : ℕ) (π : PatternPerm) (x : avoidsFinset n π) :
    ((avoidsReverseEquiv n π x : Perm (Fin n))) = x.val * Fin.revPerm := rfl

/-- Pointwise action of `(avoidsReverseEquiv n π).symm` on `Perm (Fin n)`. -/
@[simp] theorem avoidsReverseEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : avoidsFinset n π.reverse) :
    (((avoidsReverseEquiv n π).symm y : Perm (Fin n))) = y.val * Fin.revPerm := rfl

/-- Complement `ω ↦ Fin.revPerm * ω` gives a bijection
`avoidsFinset n π ≃ avoidsFinset n π.complement`. -/
def avoidsComplementEquiv (n : ℕ) (π : PatternPerm) :
    avoidsFinset n π ≃ avoidsFinset n π.complement where
  toFun x := ⟨Fin.revPerm * x.val, mem_avoidsFinset.mpr
    ((avoidsPattern_revPerm_mul_iff x.val π.complement).mpr
      (by rw [PatternPerm.complement_complement]; exact mem_avoidsFinset.mp x.property))⟩
  invFun y := ⟨Fin.revPerm * y.val, mem_avoidsFinset.mpr
    ((avoidsPattern_revPerm_mul_iff y.val π).mpr (mem_avoidsFinset.mp y.property))⟩
  left_inv x := Subtype.ext (by ext i; simp)
  right_inv y := Subtype.ext (by ext i; simp)

/-- Pointwise action of `avoidsComplementEquiv` on `Perm (Fin n)`. -/
@[simp] theorem avoidsComplementEquiv_apply (n : ℕ) (π : PatternPerm) (x : avoidsFinset n π) :
    ((avoidsComplementEquiv n π x : Perm (Fin n))) = Fin.revPerm * x.val := rfl

/-- Pointwise action of `(avoidsComplementEquiv n π).symm` on `Perm (Fin n)`. -/
@[simp] theorem avoidsComplementEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : avoidsFinset n π.complement) :
    (((avoidsComplementEquiv n π).symm y : Perm (Fin n))) = Fin.revPerm * y.val := rfl

/-- Reverse-complement `ω ↦ Fin.revPerm * ω * Fin.revPerm` gives a bijection
`avoidsFinset n π ≃ avoidsFinset n π.revComplement`. -/
def avoidsRevComplementEquiv (n : ℕ) (π : PatternPerm) :
    avoidsFinset n π ≃ avoidsFinset n π.revComplement where
  toFun x := ⟨Fin.revPerm * x.val * Fin.revPerm, mem_avoidsFinset.mpr
    ((avoidsPattern_revComplement_iff x.val π.revComplement).mpr
      (by rw [PatternPerm.revComplement_revComplement]; exact mem_avoidsFinset.mp x.property))⟩
  invFun y := ⟨Fin.revPerm * y.val * Fin.revPerm, mem_avoidsFinset.mpr
    ((avoidsPattern_revComplement_iff y.val π).mpr (mem_avoidsFinset.mp y.property))⟩
  left_inv x := Subtype.ext (by ext i; simp)
  right_inv y := Subtype.ext (by ext i; simp)

/-- Pointwise action of `avoidsRevComplementEquiv` on `Perm (Fin n)`. -/
@[simp] theorem avoidsRevComplementEquiv_apply (n : ℕ) (π : PatternPerm)
    (x : avoidsFinset n π) :
    ((avoidsRevComplementEquiv n π x : Perm (Fin n))) = Fin.revPerm * x.val * Fin.revPerm := rfl

/-- Pointwise action of `(avoidsRevComplementEquiv n π).symm` on `Perm (Fin n)`. -/
@[simp] theorem avoidsRevComplementEquiv_symm_apply (n : ℕ) (π : PatternPerm)
    (y : avoidsFinset n π.revComplement) :
    (((avoidsRevComplementEquiv n π).symm y : Perm (Fin n))) =
      Fin.revPerm * y.val * Fin.revPerm := rfl

/-- Inversion `ω ↦ ω⁻¹` gives a bijection `avoidsFinset n π ≃ avoidsFinset n π.inv`. -/
def avoidsInvEquiv (n : ℕ) (π : PatternPerm) : avoidsFinset n π ≃ avoidsFinset n π.inv where
  toFun x := ⟨x.val⁻¹, mem_avoidsFinset.mpr
    ((avoidsPattern_inv_iff x.val π.inv).mpr
      (by rw [PatternPerm.inv_inv]; exact mem_avoidsFinset.mp x.property))⟩
  invFun y := ⟨y.val⁻¹, mem_avoidsFinset.mpr
    ((avoidsPattern_inv_iff y.val π).mpr (mem_avoidsFinset.mp y.property))⟩
  left_inv x := Subtype.ext (inv_inv x.val)
  right_inv y := Subtype.ext (inv_inv y.val)

/-- Pointwise action of `avoidsInvEquiv` on `Perm (Fin n)`. -/
@[simp] theorem avoidsInvEquiv_apply (n : ℕ) (π : PatternPerm) (x : avoidsFinset n π) :
    ((avoidsInvEquiv n π x : Perm (Fin n))) = x.val⁻¹ := rfl

/-- Pointwise action of `(avoidsInvEquiv n π).symm` on `Perm (Fin n)`. -/
@[simp] theorem avoidsInvEquiv_symm_apply (n : ℕ) (π : PatternPerm) (y : avoidsFinset n π.inv) :
    (((avoidsInvEquiv n π).symm y : Perm (Fin n))) = y.val⁻¹ := rfl

/-- Reversal preserves avoidance-class cardinality. -/
@[simp] theorem card_avoidsFinset_reverse (n : ℕ) (π : PatternPerm) :
    (avoidsFinset n π.reverse).card = (avoidsFinset n π).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (avoidsReverseEquiv n π)).symm

/-- Complement preserves avoidance-class cardinality. -/
@[simp] theorem card_avoidsFinset_complement (n : ℕ) (π : PatternPerm) :
    (avoidsFinset n π.complement).card = (avoidsFinset n π).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (avoidsComplementEquiv n π)).symm

/-- Reverse-complement preserves avoidance-class cardinality. -/
@[simp] theorem card_avoidsFinset_revComplement (n : ℕ) (π : PatternPerm) :
    (avoidsFinset n π.revComplement).card = (avoidsFinset n π).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (avoidsRevComplementEquiv n π)).symm

/-- Inversion preserves avoidance-class cardinality. -/
@[simp] theorem card_avoidsFinset_inv (n : ℕ) (π : PatternPerm) :
    (avoidsFinset n π.inv).card = (avoidsFinset n π).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (avoidsInvEquiv n π)).symm

/-- Reversal `ω ↦ ω * Fin.revPerm` restricts to an explicit bijection between `213`-avoiding
and `312`-avoiding permutations of `Fin n`. -/
def avoids213Equiv312 (n : ℕ) :
    avoidsFinset n PatternPerm.perm213 ≃ avoidsFinset n PatternPerm.perm312 where
  toFun x := ⟨x.val * Fin.revPerm, mem_avoidsFinset.mpr
    ((avoidsPattern_mul_revPerm_iff x.val PatternPerm.perm312).mpr
      (by rw [PatternPerm.reverse_perm312]; exact mem_avoidsFinset.mp x.property))⟩
  invFun y := ⟨y.val * Fin.revPerm, mem_avoidsFinset.mpr
    ((avoidsPattern_mul_revPerm_iff y.val PatternPerm.perm213).mpr
      (by rw [PatternPerm.reverse_perm213]; exact mem_avoidsFinset.mp y.property))⟩
  left_inv x := Subtype.ext (by ext i; simp)
  right_inv y := Subtype.ext (by ext i; simp)

/-- Pointwise action of `avoids213Equiv312` on `Perm (Fin n)`. -/
@[simp] theorem avoids213Equiv312_apply (n : ℕ) (x : avoidsFinset n PatternPerm.perm213) :
    ((avoids213Equiv312 n x : Perm (Fin n))) = x.val * Fin.revPerm := rfl

/-- Pointwise action of `(avoids213Equiv312 n).symm` on `Perm (Fin n)`. -/
@[simp] theorem avoids213Equiv312_symm_apply (n : ℕ) (y : avoidsFinset n PatternPerm.perm312) :
    (((avoids213Equiv312 n).symm y : Perm (Fin n))) = y.val * Fin.revPerm := rfl

end AvoidsFinset

section SplitGlue

/-- Glue `α : Perm (Fin i)` and `β : Perm (Fin j)` around a minimum value `0` at index `i`:
entries `x < i` map to `(α x) + j + 1`, `x = i` maps to `0`, and `x > i` maps to
`(β (x - (i + 1))) + 1`. -/
def splitGlue {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) : Perm (Fin (i + 1 + j)) :=
  let toF : Fin (i + 1 + j) → Fin (i + 1 + j) := fun x ↦
    if hx : x.val < i then ⟨(α ⟨x.val, hx⟩).val + j + 1, by omega⟩
    else if hx' : x.val = i then ⟨0, by omega⟩
    else ⟨(β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val + 1, by omega⟩
  let invF : Fin (i + 1 + j) → Fin (i + 1 + j) := fun y ↦
    if hy0 : y.val = 0 then ⟨i, by omega⟩
    else if hyj : y.val ≤ j then ⟨i + 1 + (β.symm ⟨y.val - 1, by omega⟩).val, by omega⟩
    else ⟨(α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩).val, by omega⟩
  { toFun := toF
    invFun := invF
    left_inv := fun x ↦ by
      suffices ∀ y : Fin (i + 1 + j), y = toF x → invF y = x from this (toF x) rfl
      intro y hy
      by_cases hx : x.val < i
      · have hto : y = ⟨(α ⟨x.val, hx⟩).val + j + 1, by omega⟩ :=
          hy.trans (dite_eq_left hx)
        have hto_val : y.val = (α ⟨x.val, hx⟩).val + j + 1 := congrArg Fin.val hto
        have hy0 : y.val ≠ 0 := by omega
        have hyj : ¬ y.val ≤ j := by omega
        have hinv : invF y = ⟨(α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩).val,
            by omega⟩ := by
          dsimp only [invF]; rw [dite_eq_right hy0, dite_eq_right hyj]
        have hinv_val : (invF y).val =
            (α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩).val :=
          congrArg Fin.val hinv
        have ha : (⟨y.val - (j + 1), by have := y.isLt; omega⟩ : Fin i) = α ⟨x.val, hx⟩ :=
          Fin.ext (by dsimp only; omega)
        have hα_val : (α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩).val = x.val := by
          rw [congrArg (fun t ↦ (α.symm t).val) ha, Equiv.symm_apply_apply]
        exact Fin.ext (hinv_val.trans hα_val)
      · by_cases hx' : x.val = i
        · have hto : y = ⟨0, by omega⟩ := by
            refine hy.trans ?_; dsimp only [toF]; rw [dite_eq_right hx, dite_eq_left hx']
          have hy0 : y.val = 0 := congrArg Fin.val hto
          have hinv : invF y = ⟨i, by omega⟩ := dite_eq_left hy0
          exact hinv.trans (Fin.ext hx'.symm)
        · have hto : y = ⟨(β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val + 1,
              by omega⟩ := by
            refine hy.trans ?_; dsimp only [toF]; rw [dite_eq_right hx, dite_eq_right hx']
          have hlt : (β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val < j := (β _).isLt
          have hto_val : y.val = (β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val + 1 :=
            congrArg Fin.val hto
          have hy0 : y.val ≠ 0 := by omega
          have hyj : y.val ≤ j := by omega
          have hinv : invF y = ⟨i + 1 + (β.symm ⟨y.val - 1, by omega⟩).val, by omega⟩ := by
            dsimp only [invF]; rw [dite_eq_right hy0, dite_eq_left hyj]
          have hinv_val : (invF y).val = i + 1 + (β.symm ⟨y.val - 1, by omega⟩).val :=
            congrArg Fin.val hinv
          have hb : (⟨y.val - 1, by omega⟩ : Fin j) =
              β ⟨x.val - (i + 1), by have := x.isLt; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hβ_val : (β.symm ⟨y.val - 1, by omega⟩).val = x.val - (i + 1) := by
            rw [congrArg (fun t ↦ (β.symm t).val) hb, Equiv.symm_apply_apply]
          exact Fin.ext (by rw [hinv_val, hβ_val]; omega)
    right_inv := fun y ↦ by
      suffices ∀ x : Fin (i + 1 + j), x = invF y → toF x = y from this (invF y) rfl
      intro x hx
      by_cases hy0 : y.val = 0
      · have hinv : x = ⟨i, by omega⟩ := hx.trans (dite_eq_left hy0)
        have hinv_val : x.val = i := congrArg Fin.val hinv
        have hlt : ¬ x.val < i := by omega
        have hto : toF x = ⟨0, by omega⟩ := by
          dsimp only [toF]; rw [dite_eq_right hlt, dite_eq_left hinv_val]
        exact hto.trans (Fin.ext hy0.symm)
      · by_cases hyj : y.val ≤ j
        · have hinv : x = ⟨i + 1 + (β.symm ⟨y.val - 1, by omega⟩).val, by omega⟩ := by
            refine hx.trans ?_; dsimp only [invF]; rw [dite_eq_right hy0, dite_eq_left hyj]
          have hinv_val : x.val = i + 1 + (β.symm ⟨y.val - 1, by omega⟩).val :=
            congrArg Fin.val hinv
          have hlt : ¬ x.val < i := by omega
          have hne : x.val ≠ i := by omega
          have hto : toF x = ⟨(β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val + 1,
              by omega⟩ := by
            dsimp only [toF]; rw [dite_eq_right hlt, dite_eq_right hne]
          have hto_val : (toF x).val =
              (β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val + 1 :=
            congrArg Fin.val hto
          have hb : (⟨x.val - (i + 1), by have := x.isLt; omega⟩ : Fin j) =
              β.symm ⟨y.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hβ_val : (β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val = y.val - 1 := by
            rw [congrArg (fun t ↦ (β t).val) hb, Equiv.apply_symm_apply]
          exact Fin.ext (by rw [hto_val, hβ_val]; omega)
        · have hinv : x = ⟨(α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩).val,
              by omega⟩ := by
            refine hx.trans ?_; dsimp only [invF]; rw [dite_eq_right hy0, dite_eq_right hyj]
          have hinv_val : x.val = (α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩).val :=
            congrArg Fin.val hinv
          have hlt : x.val < i := by
            rw [hinv_val]; exact (α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩).isLt
          have hto : toF x = ⟨(α ⟨x.val, hlt⟩).val + j + 1, by omega⟩ := dite_eq_left hlt
          have hto_val : (toF x).val = (α ⟨x.val, hlt⟩).val + j + 1 := congrArg Fin.val hto
          have ha : (⟨x.val, hlt⟩ : Fin i) =
              α.symm ⟨y.val - (j + 1), by have := y.isLt; omega⟩ :=
            Fin.ext (by dsimp only; exact hinv_val)
          have hα_val : (α ⟨x.val, hlt⟩).val = y.val - (j + 1) := by
            rw [congrArg (fun t ↦ (α t).val) ha, Equiv.apply_symm_apply]
          exact Fin.ext (by rw [hto_val, hα_val]; omega) }

/-- Value of `splitGlue α β x` on the left block `x < i`: `(α x).val + j + 1`. -/
@[simp, grind =] theorem val_splitGlue_lt {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j))
    {x : Fin (i + 1 + j)} (hx : x.val < i) :
    (splitGlue α β x).val = (α ⟨x.val, hx⟩).val + j + 1 := by
  dsimp only [splitGlue]
  rw [Equiv.coe_fn_mk, dite_eq_left hx]

/-- Value of `splitGlue α β x` at the pivot index `x = i`: `0`. -/
@[simp, grind =] theorem val_splitGlue_eq {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j))
    {x : Fin (i + 1 + j)} (hx : x.val = i) :
    (splitGlue α β x).val = 0 := by
  have hlt : ¬ x.val < i := by omega
  dsimp only [splitGlue]
  rw [Equiv.coe_fn_mk, dite_eq_right hlt, dite_eq_left hx]

/-- Value of `splitGlue α β x` on the right block `x > i`: `(β (x - (i + 1))).val + 1`. -/
@[simp, grind =] theorem val_splitGlue_gt {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j))
    {x : Fin (i + 1 + j)} (hx : i < x.val) :
    (splitGlue α β x).val = (β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val + 1 := by
  have hlt : ¬ x.val < i := by omega
  have hne : x.val ≠ i := by omega
  dsimp only [splitGlue]
  rw [Equiv.coe_fn_mk, dite_eq_right hlt, dite_eq_right hne]

/-- The inverse image of `0` under `splitGlue α β` is the pivot index `⟨i, _⟩`. -/
@[simp, grind =] theorem splitGlue_symm_zero {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (splitGlue α β).symm 0 = ⟨i, by omega⟩ :=
  (splitGlue α β).injective (Fin.ext (by simp))

/-- Transport `splitGlue α β` along an arithmetic equality `hij : i + j = n` to
`Perm (Fin (n + 1))`. -/
def splitGlueCast {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i)) (β : Perm (Fin j)) :
    Perm (Fin (n + 1)) :=
  Equiv.permCongr (finCongr (by omega)) (splitGlue α β)

/-- Definitional unfolding of `splitGlueCast hij α β` via `Equiv.permCongr` along `finCongr`. -/
theorem splitGlueCast_def {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i)) (β : Perm (Fin j)) :
    splitGlueCast hij α β = Equiv.permCongr (finCongr (by omega)) (splitGlue α β) := rfl

/-- Value of `splitGlueCast hij α β x` on the left block `x < i`: `(α x).val + j + 1`. -/
@[simp, grind =] theorem val_splitGlueCast_lt {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) {x : Fin (n + 1)} (hx : x.val < i) :
    (splitGlueCast hij α β x).val = (α ⟨x.val, hx⟩).val + j + 1 := by
  simp only [splitGlueCast_def, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast]
  exact val_splitGlue_lt α β hx

/-- Value of `splitGlueCast hij α β x` at the pivot index `x = i`: `0`. -/
@[simp, grind =] theorem val_splitGlueCast_eq {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) {x : Fin (n + 1)} (hx : x.val = i) :
    (splitGlueCast hij α β x).val = 0 := by
  simp only [splitGlueCast_def, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast]
  exact val_splitGlue_eq α β hx

/-- Evaluating `splitGlueCast hij α β` at `⟨i, hi⟩` gives `0`. -/
@[simp, grind =] theorem splitGlueCast_mk_eq_zero {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) (hi : i < n + 1) :
    splitGlueCast hij α β ⟨i, hi⟩ = 0 :=
  Fin.ext (val_splitGlueCast_eq hij α β rfl)

/-- Value of `splitGlueCast hij α β x` on the right block `x > i`:
`(β (x - (i + 1))).val + 1`. -/
@[simp, grind =] theorem val_splitGlueCast_gt {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) {x : Fin (n + 1)} (hx : i < x.val) :
    (splitGlueCast hij α β x).val =
      (β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).val + 1 := by
  simp only [splitGlueCast_def, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast]
  exact val_splitGlue_gt α β hx

/-- The inverse image of `0` under `splitGlueCast hij α β` is the pivot index `⟨i, _⟩`. -/
@[simp, grind =] theorem splitGlueCast_symm_zero {n i j : ℕ} (hij : i + j = n)
    (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (splitGlueCast hij α β).symm 0 = ⟨i, by omega⟩ :=
  (splitGlueCast hij α β).injective (Fin.ext (by simp))

private lemma val_splitGlue_le_of_ge {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j))
    {x : Fin (i + 1 + j)} (hx : i ≤ x.val) : (splitGlue α β x).val ≤ j := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [val_splitGlue_eq α β h.symm]; exact Nat.zero_le j
  · rw [val_splitGlue_gt α β h]
    exact (β ⟨x.val - (i + 1), by have := x.isLt; omega⟩).isLt

/-- `splitGlue α β` avoids `213` if and only if both `α` and `β` avoid `213`. -/
theorem avoidsPattern_perm213_splitGlue {i j : ℕ} (α : Perm (Fin i)) (β : Perm (Fin j)) :
    (splitGlue α β).AvoidsPattern PatternPerm.perm213 ↔
      α.AvoidsPattern PatternPerm.perm213 ∧ β.AvoidsPattern PatternPerm.perm213 := by
  rw [avoidsPattern_perm213_iff, avoidsPattern_perm213_iff, avoidsPattern_perm213_iff]
  constructor
  · intro h
    constructor
    · intro p q r hpq hqr ⟨hqp, hpr⟩
      refine h ⟨p.val, by omega⟩ ⟨q.val, by omega⟩ ⟨r.val, by omega⟩ hpq hqr ⟨?_, ?_⟩
      · rw [Fin.lt_def, val_splitGlue_lt α β q.isLt, val_splitGlue_lt α β p.isLt]
        simp only [Fin.eta]
        have : (α q).val < (α p).val := hqp
        omega
      · rw [Fin.lt_def, val_splitGlue_lt α β p.isLt, val_splitGlue_lt α β r.isLt]
        simp only [Fin.eta]
        have : (α p).val < (α r).val := hpr
        omega
    · intro p q r hpq hqr ⟨hqp, hpr⟩
      refine h ⟨i + 1 + p.val, by omega⟩ ⟨i + 1 + q.val, by omega⟩ ⟨i + 1 + r.val, by omega⟩
        (Fin.lt_def.mpr (by dsimp; have : p.val < q.val := hpq; omega))
        (Fin.lt_def.mpr (by dsimp; have : q.val < r.val := hqr; omega)) ⟨?_, ?_⟩
      · rw [Fin.lt_def, val_splitGlue_gt α β (by dsimp; omega),
          val_splitGlue_gt α β (by dsimp; omega)]
        have hp_eq : (⟨i + 1 + p.val - (i + 1), by omega⟩ : Fin j) = p := Fin.ext (by dsimp; omega)
        have hq_eq : (⟨i + 1 + q.val - (i + 1), by omega⟩ : Fin j) = q := Fin.ext (by dsimp; omega)
        rw [hp_eq, hq_eq]
        have : (β q).val < (β p).val := hqp
        omega
      · rw [Fin.lt_def, val_splitGlue_gt α β (by dsimp; omega),
          val_splitGlue_gt α β (by dsimp; omega)]
        have hp_eq : (⟨i + 1 + p.val - (i + 1), by omega⟩ : Fin j) = p := Fin.ext (by dsimp; omega)
        have hr_eq : (⟨i + 1 + r.val - (i + 1), by omega⟩ : Fin j) = r := Fin.ext (by dsimp; omega)
        rw [hp_eq, hr_eq]
        have : (β p).val < (β r).val := hpr
        omega
  · rintro ⟨hα, hβ⟩ p q r hpq hqr ⟨hqp, hpr⟩
    have hpq' : p.val < q.val := hpq
    have hqr' : q.val < r.val := hqr
    by_cases hp : p.val < i
    · by_cases hr : r.val < i
      · have hq : q.val < i := by omega
        refine hα ⟨p.val, hp⟩ ⟨q.val, hq⟩ ⟨r.val, hr⟩ hpq' hqr' ⟨?_, ?_⟩
        · rw [Fin.lt_def]; rw [Fin.lt_def, val_splitGlue_lt α β hq, val_splitGlue_lt α β hp] at hqp
          omega
        · rw [Fin.lt_def]; rw [Fin.lt_def, val_splitGlue_lt α β hp, val_splitGlue_lt α β hr] at hpr
          omega
      · have h1 := val_splitGlue_lt α β hp
        have h2 := val_splitGlue_le_of_ge α β (not_lt.mp hr)
        have hlt : (splitGlue α β p).val < (splitGlue α β r).val := hpr
        omega
    · have hpi : i ≤ p.val := not_lt.mp hp
      rcases eq_or_lt_of_le hpi with hpeq | hpgt
      · have hp0 : (splitGlue α β p).val = 0 := val_splitGlue_eq α β hpeq.symm
        have hlt : (splitGlue α β q).val < (splitGlue α β p).val := hqp
        omega
      · have hqgt : i < q.val := by omega
        have hrgt : i < r.val := by omega
        refine hβ ⟨p.val - (i + 1), by have := p.isLt; omega⟩
          ⟨q.val - (i + 1), by have := q.isLt; omega⟩
          ⟨r.val - (i + 1), by have := r.isLt; omega⟩
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) ⟨?_, ?_⟩
        · rw [Fin.lt_def]; rw [Fin.lt_def, val_splitGlue_gt α β hqgt,
            val_splitGlue_gt α β hpgt] at hqp
          omega
        · rw [Fin.lt_def]; rw [Fin.lt_def, val_splitGlue_gt α β hpgt,
            val_splitGlue_gt α β hrgt] at hpr
          omega

private lemma avoidsPattern_permCongr_finCongr {m n : ℕ} (h : m = n) (ω : Perm (Fin m))
    (π : PatternPerm) : (Equiv.permCongr (finCongr h) ω).AvoidsPattern π ↔ ω.AvoidsPattern π := by
  subst h
  have heq : Equiv.permCongr (finCongr rfl) ω = ω := by ext x; rfl
  rw [heq]

/-- `splitGlueCast hij α β` avoids `213` if and only if both `α` and `β` avoid `213`. -/
theorem avoidsPattern_perm213_splitGlueCast {n i j : ℕ} (hij : i + j = n) (α : Perm (Fin i))
    (β : Perm (Fin j)) :
    (splitGlueCast hij α β).AvoidsPattern PatternPerm.perm213 ↔
      α.AvoidsPattern PatternPerm.perm213 ∧ β.AvoidsPattern PatternPerm.perm213 :=
  (avoidsPattern_permCongr_finCongr (by omega) (splitGlue α β) PatternPerm.perm213).trans
    (avoidsPattern_perm213_splitGlue α β)

end SplitGlue

section BlockDecomposition

/-- In a `213`-avoiding permutation `ω : Perm (Fin (n + 1))` with `ω k = 0`, every entry
strictly left of `k` exceeds every entry strictly right of `k`. -/
theorem lt_of_avoidsPattern_perm213_of_eq_zero {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm213) {k p q : Fin (n + 1)} (hk : ω k = 0)
    (hpk : p < k) (hkq : k < q) : ω q < ω p := by
  have hnot := (avoidsPattern_perm213_iff ω).mp hω p k q hpk hkq
  have hkp : ω k < ω p := by
    rw [hk]
    exact Fin.pos_iff_ne_zero.mpr fun h ↦ hpk.ne (ω.injective (h.trans hk.symm))
  have hle : ω q ≤ ω p := le_of_not_gt fun hpq ↦ hnot ⟨hkp, hpq⟩
  exact lt_of_le_of_ne hle fun heq ↦ (hpk.trans hkq).ne (ω.injective heq.symm)

/-- In a `213`-avoiding permutation `ω : Perm (Fin (n + 1))` with `ω k = 0`, every entry strictly
left of `k` has value at least `n - k.val + 1`. -/
theorem sub_add_one_le_val_of_avoidsPattern_perm213 {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm213) {k p : Fin (n + 1)} (hk : ω k = 0) (hpk : p < k) :
    n - k.val + 1 ≤ (ω p).val := by
  let f : Fin (n - k.val + 1) → Fin (ω p).val := fun t ↦
    ⟨(ω ⟨k.val + t.val, by have := t.isLt; omega⟩).val, by
      rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
      · have hkeq : (⟨k.val + t.val, by have := t.isLt; omega⟩ : Fin (n + 1)) = k :=
          Fin.ext (by dsimp; omega)
        rw [hkeq, hk]
        exact Fin.pos_iff_ne_zero.mpr fun h ↦ hpk.ne (ω.injective (h.trans hk.symm))
      · exact lt_of_avoidsPattern_perm213_of_eq_zero hω hk hpk (Fin.lt_def.mpr (by dsimp; omega))⟩
  have hf : Function.Injective f := fun t₁ t₂ h ↦ by
    have hval := congrArg Fin.val h
    have hinj := congrArg Fin.val (ω.injective (Fin.ext hval))
    exact Fin.ext (by dsimp at hinj; omega)
  simpa using Fintype.card_le_of_injective f hf

/-- In a `213`-avoiding permutation `ω : Perm (Fin (n + 1))` with `ω k = 0`, every entry strictly
right of `k` has value in `[1, n - k.val]`. -/
theorem one_le_val_and_val_le_of_avoidsPattern_perm213 {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm213) {k q : Fin (n + 1)} (hk : ω k = 0) (hkq : k < q) :
    1 ≤ (ω q).val ∧ (ω q).val ≤ n - k.val := by
  have hpos : 1 ≤ (ω q).val :=
    Nat.succ_le_of_lt (Fin.pos_iff_ne_zero.mpr fun h ↦ hkq.ne' (ω.injective (h.trans hk.symm)))
  refine ⟨hpos, ?_⟩
  let f : Fin k.val → Fin (n - (ω q).val) := fun t ↦
    ⟨n - (ω ⟨t.val, by have := t.isLt; omega⟩).val, by
      have hlt := lt_of_avoidsPattern_perm213_of_eq_zero hω hk
        (p := ⟨t.val, by have := t.isLt; omega⟩) (Fin.lt_def.mpr t.isLt) hkq
      have hle : (ω ⟨t.val, by have := t.isLt; omega⟩).val ≤ n :=
        Nat.le_of_lt_succ (ω _).isLt
      have hqlt : (ω q).val < (ω ⟨t.val, by have := t.isLt; omega⟩).val := hlt
      omega⟩
  have hf : Function.Injective f := fun t₁ t₂ h ↦ by
    have hval : n - (ω ⟨t₁.val, by have := t₁.isLt; omega⟩).val =
        n - (ω ⟨t₂.val, by have := t₂.isLt; omega⟩).val := congrArg Fin.val h
    have hle₁ : (ω ⟨t₁.val, by have := t₁.isLt; omega⟩).val ≤ n := Nat.le_of_lt_succ (ω _).isLt
    have hle₂ : (ω ⟨t₂.val, by have := t₂.isLt; omega⟩).val ≤ n := Nat.le_of_lt_succ (ω _).isLt
    have hval' : (ω ⟨t₁.val, by have := t₁.isLt; omega⟩).val =
        (ω ⟨t₂.val, by have := t₂.isLt; omega⟩).val := by omega
    have heq := congrArg Fin.val (ω.injective (Fin.ext hval'))
    exact Fin.ext heq
  have hcard : k.val ≤ n - (ω q).val := by simpa using Fintype.card_le_of_injective f hf
  have hqle : (ω q).val ≤ n := Nat.le_of_lt_succ (ω q).isLt
  omega

/-- Left block extracted from a `213`-avoiding permutation `ω : Perm (Fin (n + 1))` strictly left of
`k = ω.symm 0`. -/
def leftSplitPerm {n : ℕ} (ω : Perm (Fin (n + 1))) (hω : ω.AvoidsPattern PatternPerm.perm213) :
    Perm (Fin (ω.symm 0).val) :=
  let k := ω.symm 0
  have hk : ω k = 0 := ω.apply_symm_apply 0
  have hbound : ∀ p : Fin k.val, n - k.val + 1 ≤ (ω ⟨p.val, by omega⟩).val := fun p ↦
    sub_add_one_le_val_of_avoidsPattern_perm213 hω hk (Fin.lt_def.mpr p.isLt)
  have hinv_bound : ∀ y : Fin k.val,
      (ω.symm ⟨y.val + (n - k.val + 1), by have := y.isLt; omega⟩).val < k.val := by
    intro y
    let x := ω.symm ⟨y.val + (n - k.val + 1), by have := y.isLt; omega⟩
    have hx : (ω x).val = y.val + (n - k.val + 1) :=
      congrArg Fin.val (ω.apply_symm_apply _)
    by_contra hge
    have hkle : k ≤ x := Fin.le_def.mpr (not_lt.mp hge)
    rcases eq_or_lt_of_le hkle with hkeq | hklt
    · have hx0 : (ω x).val = 0 := by rw [← hkeq, hk]; rfl
      omega
    · have hle := (one_le_val_and_val_le_of_avoidsPattern_perm213 hω hk hklt).2
      omega
  { toFun := fun p ↦ ⟨(ω ⟨p.val, by omega⟩).val - (n - k.val + 1), by
      have := hbound p; have := (ω ⟨p.val, by omega⟩).isLt; omega⟩
    invFun := fun y ↦ ⟨(ω.symm ⟨y.val + (n - k.val + 1), by have := y.isLt; omega⟩).val,
      hinv_bound y⟩
    left_inv := fun p ↦ Fin.ext <| by
      have hp := hbound p
      have heq : (⟨(ω ⟨p.val, by omega⟩).val - (n - k.val + 1) + (n - k.val + 1),
          by have := (ω ⟨p.val, by omega⟩).isLt; omega⟩ : Fin (n + 1)) =
          ω ⟨p.val, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only
      rw [heq, Equiv.symm_apply_apply]
    right_inv := fun y ↦ Fin.ext <| by
      have heq : (⟨(ω.symm ⟨y.val + (n - k.val + 1), by have := y.isLt; omega⟩).val,
          by have := hinv_bound y; omega⟩ : Fin (n + 1)) =
          ω.symm ⟨y.val + (n - k.val + 1), by have := y.isLt; omega⟩ := Fin.ext rfl
      dsimp only
      rw [heq, Equiv.apply_symm_apply]
      dsimp; omega }

/-- Pointwise value of `leftSplitPerm ω hω p` as `(ω p).val - (n - (ω.symm 0).val + 1)`. -/
@[simp, grind =] theorem val_leftSplitPerm {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm213) (p : Fin (ω.symm 0).val) :
    (leftSplitPerm ω hω p).val = (ω ⟨p.val, by omega⟩).val - (n - (ω.symm 0).val + 1) := rfl

/-- Right block extracted from a `213`-avoiding permutation `ω : Perm (Fin (n + 1))` strictly right
of `k = ω.symm 0`. -/
def rightSplitPerm {n : ℕ} (ω : Perm (Fin (n + 1))) (hω : ω.AvoidsPattern PatternPerm.perm213) :
    Perm (Fin (n - (ω.symm 0).val)) :=
  let k := ω.symm 0
  have hk : ω k = 0 := ω.apply_symm_apply 0
  have hbound : ∀ q : Fin (n - k.val),
      1 ≤ (ω ⟨k.val + 1 + q.val, by have := q.isLt; omega⟩).val ∧
        (ω ⟨k.val + 1 + q.val, by have := q.isLt; omega⟩).val ≤ n - k.val := fun q ↦
    one_le_val_and_val_le_of_avoidsPattern_perm213 hω hk
      (q := ⟨k.val + 1 + q.val, by have := q.isLt; omega⟩) (Fin.lt_def.mpr (by dsimp; omega))
  have hinv_bound : ∀ y : Fin (n - k.val),
      k.val < (ω.symm ⟨y.val + 1, by have := y.isLt; omega⟩).val := by
    intro y
    let x := ω.symm ⟨y.val + 1, by have := y.isLt; omega⟩
    have hx : (ω x).val = y.val + 1 := congrArg Fin.val (ω.apply_symm_apply _)
    by_contra hle
    have hxk : x ≤ k := Fin.le_def.mpr (not_lt.mp hle)
    rcases eq_or_lt_of_le hxk with hxeq | hxlt
    · have hx0 : (ω x).val = 0 := by rw [hxeq, hk]; rfl
      omega
    · have hge := sub_add_one_le_val_of_avoidsPattern_perm213 hω hk hxlt
      have hy : y.val < n - k.val := y.isLt
      omega
  { toFun := fun q ↦ ⟨(ω ⟨k.val + 1 + q.val, by have := q.isLt; omega⟩).val - 1, by
      have := (hbound q).1; have := (hbound q).2; have := q.isLt; omega⟩
    invFun := fun y ↦ ⟨(ω.symm ⟨y.val + 1, by have := y.isLt; omega⟩).val - (k.val + 1), by
      have := hinv_bound y
      have := (ω.symm ⟨y.val + 1, by have := y.isLt; omega⟩).isLt
      omega⟩
    left_inv := fun q ↦ Fin.ext <| by
      have hq := (hbound q).1
      have heq : (⟨(ω ⟨k.val + 1 + q.val, by have := q.isLt; omega⟩).val - 1 + 1,
          by have := (ω ⟨k.val + 1 + q.val, by have := q.isLt; omega⟩).isLt; omega⟩ :
          Fin (n + 1)) = ω ⟨k.val + 1 + q.val, by have := q.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only
      rw [heq, Equiv.symm_apply_apply]
      dsimp; omega
    right_inv := fun y ↦ Fin.ext <| by
      have hlt := hinv_bound y
      have heq : (⟨k.val + 1 + ((ω.symm ⟨y.val + 1, by have := y.isLt; omega⟩).val - (k.val + 1)),
          by have := (ω.symm ⟨y.val + 1, by have := y.isLt; omega⟩).isLt; omega⟩ :
          Fin (n + 1)) = ω.symm ⟨y.val + 1, by have := y.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only
      rw [heq, Equiv.apply_symm_apply]
      dsimp }

/-- Pointwise value of `rightSplitPerm ω hω q` as `(ω ((ω.symm 0).val + 1 + q)).val - 1`. -/
@[simp, grind =] theorem val_rightSplitPerm {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm213) (q : Fin (n - (ω.symm 0).val)) :
    (rightSplitPerm ω hω q).val =
      (ω ⟨(ω.symm 0).val + 1 + q.val, by have := q.isLt; omega⟩).val - 1 := rfl

/-- The extracted left block `leftSplitPerm ω hω` avoids `213`. -/
theorem leftSplitPerm_avoids {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm213) :
    (leftSplitPerm ω hω).AvoidsPattern PatternPerm.perm213 := by
  rw [avoidsPattern_perm213_iff]
  intro p q r hpq hqr ⟨hqp, hpr⟩
  have hk := ω.apply_symm_apply 0
  have h1 := sub_add_one_le_val_of_avoidsPattern_perm213 hω hk
    (p := ⟨q.val, by omega⟩) (Fin.lt_def.mpr q.isLt)
  have h2 := sub_add_one_le_val_of_avoidsPattern_perm213 hω hk
    (p := ⟨p.val, by omega⟩) (Fin.lt_def.mpr p.isLt)
  have h3 := sub_add_one_le_val_of_avoidsPattern_perm213 hω hk
    (p := ⟨r.val, by omega⟩) (Fin.lt_def.mpr r.isLt)
  simp only [Fin.lt_def, val_leftSplitPerm] at hqp hpr
  refine (avoidsPattern_perm213_iff ω).mp hω
    ⟨p.val, by omega⟩ ⟨q.val, by omega⟩ ⟨r.val, by omega⟩ hpq hqr ⟨?_, ?_⟩
  · rw [Fin.lt_def]; omega
  · rw [Fin.lt_def]; omega

/-- The extracted right block `rightSplitPerm ω hω` avoids `213`. -/
theorem rightSplitPerm_avoids {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm213) :
    (rightSplitPerm ω hω).AvoidsPattern PatternPerm.perm213 := by
  rw [avoidsPattern_perm213_iff]
  intro p q r hpq hqr ⟨hqp, hpr⟩
  have hk := ω.apply_symm_apply 0
  have h1 := (one_le_val_and_val_le_of_avoidsPattern_perm213 hω hk
    (q := ⟨(ω.symm 0).val + 1 + q.val, by have := q.isLt; omega⟩)
    (Fin.lt_def.mpr (by dsimp; omega))).1
  have h2 := (one_le_val_and_val_le_of_avoidsPattern_perm213 hω hk
    (q := ⟨(ω.symm 0).val + 1 + p.val, by have := p.isLt; omega⟩)
    (Fin.lt_def.mpr (by dsimp; omega))).1
  have h3 := (one_le_val_and_val_le_of_avoidsPattern_perm213 hω hk
    (q := ⟨(ω.symm 0).val + 1 + r.val, by have := r.isLt; omega⟩)
    (Fin.lt_def.mpr (by dsimp; omega))).1
  simp only [Fin.lt_def, val_rightSplitPerm] at hqp hpr
  have hpq' : p.val < q.val := hpq
  have hqr' : q.val < r.val := hqr
  refine (avoidsPattern_perm213_iff ω).mp hω
    ⟨(ω.symm 0).val + 1 + p.val, by have := p.isLt; omega⟩
    ⟨(ω.symm 0).val + 1 + q.val, by have := q.isLt; omega⟩
    ⟨(ω.symm 0).val + 1 + r.val, by have := r.isLt; omega⟩
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) ⟨?_, ?_⟩
  · rw [Fin.lt_def]; omega
  · rw [Fin.lt_def]; omega

private lemma decomp_pair_heq {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂)
    {α₁ : avoidsFinset k₁.val PatternPerm.perm213}
    {β₁ : avoidsFinset (n - k₁.val) PatternPerm.perm213}
    {α₂ : avoidsFinset k₂.val PatternPerm.perm213}
    {β₂ : avoidsFinset (n - k₂.val) PatternPerm.perm213}
    (hα : ∀ i : Fin k₁.val, (α₁.val i).val = (α₂.val (i.cast (congrArg Fin.val hk))).val)
    (hβ : ∀ j : Fin (n - k₁.val),
      (β₁.val j).val = (β₂.val (j.cast (congrArg (n - ·.val) hk))).val) :
    (⟨α₁, β₁⟩ : avoidsFinset k₁.val PatternPerm.perm213 ×
      avoidsFinset (n - k₁.val) PatternPerm.perm213) ≍
    (⟨α₂, β₂⟩ : avoidsFinset k₂.val PatternPerm.perm213 ×
      avoidsFinset (n - k₂.val) PatternPerm.perm213) := by
  subst hk
  refine heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · ext i; exact hα i
  · ext j; exact hβ j

/-- Explicit structural decomposition of `213`-avoiding permutations of length `n + 1` by the
position `k` of `0` into pairs of `213`-avoiding permutations of lengths `k` and `n - k`. -/
def avoids213DecompEquiv (n : ℕ) :
    avoidsFinset (n + 1) PatternPerm.perm213 ≃
      Σ k : Fin (n + 1),
        avoidsFinset k.val PatternPerm.perm213 × avoidsFinset (n - k.val) PatternPerm.perm213 where
  toFun ω :=
    let hω := mem_avoidsFinset.mp ω.property
    ⟨ω.val.symm 0,
      ⟨leftSplitPerm ω.val hω, mem_avoidsFinset.mpr (leftSplitPerm_avoids ω.val hω)⟩,
      ⟨rightSplitPerm ω.val hω, mem_avoidsFinset.mpr (rightSplitPerm_avoids ω.val hω)⟩⟩
  invFun p :=
    ⟨splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.isLt)) p.2.1.val p.2.2.val,
      mem_avoidsFinset.mpr
        ((avoidsPattern_perm213_splitGlueCast _ p.2.1.val p.2.2.val).mpr
          ⟨mem_avoidsFinset.mp p.2.1.property, mem_avoidsFinset.mp p.2.2.property⟩)⟩
  left_inv ω := Subtype.ext <| Equiv.ext fun x ↦ Fin.ext <| by
    have hω := mem_avoidsFinset.mp ω.property
    let k := ω.val.symm 0
    have hk : ω.val k = 0 := ω.val.apply_symm_apply 0
    let hij : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
    by_cases hlt : x.val < k.val
    · rw [val_splitGlueCast_lt hij _ _ hlt, val_leftSplitPerm]
      have hb := sub_add_one_le_val_of_avoidsPattern_perm213 hω hk (Fin.lt_def.mpr hlt)
      change (ω.val ⟨x.val, _⟩).val - (n - k.val + 1) + (n - k.val) + 1 = (ω.val x).val
      have hx : (⟨x.val, by omega⟩ : Fin (n + 1)) = x := Fin.ext rfl
      rw [hx]
      omega
    · by_cases heq : x.val = k.val
      · rw [val_splitGlueCast_eq hij _ _ heq]
        have hx : x = k := Fin.ext heq
        rw [hx, hk]; rfl
      · have hgt : k.val < x.val := by omega
        rw [val_splitGlueCast_gt hij _ _ hgt, val_rightSplitPerm]
        have hb := (one_le_val_and_val_le_of_avoidsPattern_perm213 hω hk
          (Fin.lt_def.mpr hgt)).1
        change (ω.val ⟨k.val + 1 + (x.val - (k.val + 1)), _⟩).val - 1 + 1 = (ω.val x).val
        have hx : (⟨k.val + 1 + (x.val - (k.val + 1)),
            by have := x.isLt; omega⟩ : Fin (n + 1)) = x := Fin.ext (by dsimp; omega)
        rw [hx]
        omega
  right_inv p := by
    rcases p with ⟨k, α, β⟩
    let hij : k.val + (n - k.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
    let ω := splitGlueCast hij α.val β.val
    have hk : ω.symm 0 = k := Fin.ext (congrArg Fin.val (splitGlueCast_symm_zero hij α.val β.val))
    have hkval : (ω.symm 0).val = k.val := congrArg Fin.val hk
    refine Sigma.ext hk (decomp_pair_heq hk (fun i ↦ ?_) (fun j ↦ ?_))
    · dsimp only
      have hik : i.val < k.val := by rw [← hkval]; exact i.isLt
      have hval : (ω ⟨i.val, by omega⟩).val = (α.val ⟨i.val, hik⟩).val + (n - k.val) + 1 :=
        val_splitGlueCast_lt hij α.val β.val hik
      have hcast : (α.val ⟨i.val, hik⟩).val = (α.val (i.cast (congrArg Fin.val hk))).val :=
        congrArg (fun t ↦ (α.val t).val) (Fin.ext rfl)
      have hsymm : ((splitGlueCast hij α.val β.val).symm 0).val = k.val := hkval
      rw [val_leftSplitPerm, hval, ← hcast]
      omega
    · dsimp only
      have hgt : k.val < (ω.symm 0).val + 1 + j.val := by omega
      have hval : (ω ⟨(ω.symm 0).val + 1 + j.val, by have := j.isLt; omega⟩).val =
          (β.val ⟨((ω.symm 0).val + 1 + j.val) - (k.val + 1),
            by have := j.isLt; omega⟩).val + 1 := val_splitGlueCast_gt hij α.val β.val hgt
      rw [val_rightSplitPerm, hval]
      have hcast : (⟨((ω.symm 0).val + 1 + j.val) - (k.val + 1),
          by have := j.isLt; omega⟩ : Fin (n - k.val)) =
          j.cast (congrArg (n - ·.val) hk) := Fin.ext (by dsimp; omega)
      rw [← hcast]
      omega

/-- Definitional evaluation of `avoids213DecompEquiv n ω`. -/
theorem avoids213DecompEquiv_apply (n : ℕ)
    (ω : avoidsFinset (n + 1) PatternPerm.perm213) :
    avoids213DecompEquiv n ω =
      ⟨ω.val.symm 0,
        ⟨leftSplitPerm ω.val (mem_avoidsFinset.mp ω.property),
          mem_avoidsFinset.mpr (leftSplitPerm_avoids ω.val (mem_avoidsFinset.mp ω.property))⟩,
        ⟨rightSplitPerm ω.val (mem_avoidsFinset.mp ω.property),
          mem_avoidsFinset.mpr (rightSplitPerm_avoids ω.val
              (mem_avoidsFinset.mp ω.property))⟩⟩ := rfl

/-- The first component of `avoids213DecompEquiv n ω` is the index `ω.1.symm 0` of `0` in `ω.1`.
-/
@[simp] theorem avoids213DecompEquiv_apply_fst (n : ℕ)
    (ω : avoidsFinset (n + 1) PatternPerm.perm213) :
    (avoids213DecompEquiv n ω).1 = ω.val.symm 0 := rfl

/-- The left-block permutation extracted by `avoids213DecompEquiv n ω` is `leftSplitPerm`. -/
@[simp] theorem avoids213DecompEquiv_apply_snd_fst (n : ℕ)
    (ω : avoidsFinset (n + 1) PatternPerm.perm213) :
    (avoids213DecompEquiv n ω).2.1.val = leftSplitPerm ω.val (mem_avoidsFinset.mp ω.property) := rfl

/-- The right-block permutation extracted by `avoids213DecompEquiv n ω` is `rightSplitPerm`. -/
@[simp] theorem avoids213DecompEquiv_apply_snd_snd (n : ℕ)
    (ω : avoidsFinset (n + 1) PatternPerm.perm213) :
    (avoids213DecompEquiv n ω).2.2.val =
        rightSplitPerm ω.val (mem_avoidsFinset.mp ω.property) := rfl

/-- Pointwise inverse action of `(avoids213DecompEquiv n).symm` via `splitGlueCast`. -/
@[simp] theorem avoids213DecompEquiv_symm_apply (n : ℕ)
    (p : Σ k : Fin (n + 1),
      avoidsFinset k.val PatternPerm.perm213 × avoidsFinset (n - k.val) PatternPerm.perm213) :
    ((avoids213DecompEquiv n).symm p : Perm (Fin (n + 1))) =
      splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.isLt)) p.2.1.val p.2.2.val := rfl

/-- Sum decomposition over `avoidsFinset (n + 1) PatternPerm.perm213` via minimum-entry block
splitting. -/
theorem sum_avoidsFinset_perm213_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Perm (Fin (n + 1)) → M) :
    ∑ ω ∈ avoidsFinset (n + 1) PatternPerm.perm213, f ω =
      ∑ k : Fin (n + 1),
        ∑ α ∈ avoidsFinset k.val PatternPerm.perm213,
          ∑ β ∈ avoidsFinset (n - k.val) PatternPerm.perm213,
            f (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β) := by
  rw [← Finset.sum_coe_sort (avoidsFinset (n + 1) PatternPerm.perm213) f]
  rw [← Equiv.sum_comp (avoids213DecompEquiv n).symm]
  simp only [avoids213DecompEquiv_symm_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  have hinner : ∀ α : Perm (Fin k.val),
      (∑ β : avoidsFinset (n - k.val) PatternPerm.perm213,
        f (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β.val)) =
      ∑ β ∈ avoidsFinset (n - k.val) PatternPerm.perm213,
        f (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β) := fun α ↦
    Finset.sum_coe_sort (avoidsFinset (n - k.val) PatternPerm.perm213)
      (fun β ↦ f (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β))
  simp_rw [hinner]
  exact Finset.sum_coe_sort (avoidsFinset k.val PatternPerm.perm213)
    (fun α ↦ ∑ β ∈ avoidsFinset (n - k.val) PatternPerm.perm213,
      f (splitGlueCast (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)) α β))

end BlockDecomposition

section CatalanEnumeration

/-- The number of `213`-avoiding permutations in `Perm (Fin n)` equals the `n`-th Catalan
number `catalan n`. -/
theorem card_avoidsFinset_perm213 (n : ℕ) :
    (avoidsFinset n PatternPerm.perm213).card = catalan n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ n =>
      have hcard := Fintype.card_congr (avoids213DecompEquiv n)
      simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod] at hcard
      rw [hcard, catalan_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ih k.val k.isLt, ih (n - k.val) (Nat.lt_succ_of_le (Nat.sub_le n k.val))]

/-- For every `n : ℕ`, there exists a `213`-avoiding permutation in `Perm (Fin n)` (for instance,
the identity permutation `1`). -/
theorem avoidsFinset_nonempty_perm213 (n : ℕ) :
    (avoidsFinset n PatternPerm.perm213).Nonempty := by
  refine ⟨1, mem_avoidsFinset.mpr ?_⟩
  rw [avoidsPattern_perm213_iff]
  intro i j k hij _ ⟨hji, _⟩
  exact (hij.trans hji).false

/-- The number of `312`-avoiding permutations in `Perm (Fin n)` equals `catalan n`. -/
theorem card_avoidsFinset_perm312 (n : ℕ) :
    (avoidsFinset n PatternPerm.perm312).card = catalan n := by
  rw [← PatternPerm.reverse_perm213, card_avoidsFinset_reverse, card_avoidsFinset_perm213]

/-- The number of `132`-avoiding permutations in `Perm (Fin n)` equals `catalan n`. -/
theorem card_avoidsFinset_perm132 (n : ℕ) :
    (avoidsFinset n PatternPerm.perm132).card = catalan n := by
  rw [← PatternPerm.revComplement_perm213, card_avoidsFinset_revComplement,
    card_avoidsFinset_perm213]

/-- The number of `231`-avoiding permutations in `Perm (Fin n)` equals `catalan n`. -/
theorem card_avoidsFinset_perm231 (n : ℕ) :
    (avoidsFinset n PatternPerm.perm231).card = catalan n := by
  rw [← PatternPerm.complement_perm213, card_avoidsFinset_complement, card_avoidsFinset_perm213]

end CatalanEnumeration

section CatalanWitnesses

/-- Concrete `213`-avoidance and containment witnesses on `Fin 4`: `4132` (`swap 0 1 * swap 0 3`)
and `3412` (`swap 0 2 * swap 1 3`) avoid `213`, whereas `2134` (`swap 0 1`) contains `213`. -/
theorem perm213_witnesses_fin4 :
    (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3) ∈ avoidsFinset 4 PatternPerm.perm213 ∧
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) ∈ avoidsFinset 4 PatternPerm.perm213 ∧
      (Equiv.swap (0 : Fin 4) 1).ContainsPattern PatternPerm.perm213 :=
  ⟨mem_avoidsFinset.mpr (by decide), mem_avoidsFinset.mpr (by decide), by decide⟩

/-- Concrete `splitGlueCast` and `avoids213DecompEquiv` witness on `Fin 4`: gluing `1 ∈ S_1` and
`21 ∈ S_2` around `0` at index `1` yields `4132`, and `avoids213DecompEquiv 3` sends `4132` back
to index `1`. -/
theorem splitGlueCast_witness_fin4 :
    splitGlueCast (by decide : 1 + 2 = 3) (1 : Perm (Fin 1)) Fin.revPerm =
        Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3 ∧
      (avoids213DecompEquiv 3
        ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3, mem_avoidsFinset.mpr (by decide)⟩).1 =
          (1 : Fin 4) := by
  refine ⟨by decide, ?_⟩
  rw [avoids213DecompEquiv_apply_fst]
  decide

/-- Small-`n` Catalan cardinality verification for `213`-avoiding permutations (`n = 0, 1, 2, 3`).
-/
theorem card_avoidsFinset_perm213_small :
    (avoidsFinset 0 PatternPerm.perm213).card = 1 ∧
      (avoidsFinset 1 PatternPerm.perm213).card = 1 ∧
      (avoidsFinset 2 PatternPerm.perm213).card = 2 ∧
      (avoidsFinset 3 PatternPerm.perm213).card = 5 := by
  decide

end CatalanWitnesses

end Equiv.Perm
