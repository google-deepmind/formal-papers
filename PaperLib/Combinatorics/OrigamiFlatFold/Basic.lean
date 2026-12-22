module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat-Foldable Origami: Mountain--Valley Assignments, Maekawa--Justin, and Kawasaki--Justin

Foundational combinatorics and algebra of flat-foldable origami around a vertex: crease signs and
MV assignments, Maekawa--Justin (`M - V = ±2`) and Jan Siwanowicz's flat-polygon angle sum,
degree-4 structure, cyclic indexing/subwords, sector angle sequences, the Kawasaki--Justin
ant-walk theorem, and interval crossing.

## Main declarations

- `CreaseSign`, `CreaseSign.toInt`, `CreaseSign.flip`, `MVAssignment`, `MVAssignment.flip`,
  `MVAssignment.mvDiff`, `MVAssignment.valleyFinsetEquiv`, `MVAssignment.card_mvDiff_eq_zero_fin`,
  `MVAssignment.card_mvDiff_eq_toInt_fin`.
- `MVAssignment.IsPointingUp`, `MVAssignment.IsPointingDown`, `MVAssignment.SatisfiesMaekawa`,
  `MVAssignment.card_satisfiesMaekawa_eq_two_mul_choose`, `MVAssignment.fourthMaekawaSign`,
  `MVAssignment.SatisfiesSiwanowiczAngleSum`,
  `MVAssignment.satisfiesMaekawa_iff_exists_siwanowiczAngleSum`.
- `cyclicSucc`, `cyclicPred`, `cyclicSuccEquiv`, `cyclicSubwordFinset`, `SatisfiesKawasaki`,
  `foldedCreasePos`, `IsAntWalkPosition`, `IsLocallyFlatFoldable`,
  `isLocallyFlatFoldable_iff_satisfiesKawasaki`, `IntervalsCross`.
-/

@[expose] public section

namespace OrigamiFlatFold

/-! ### Section 1: Crease signs and mountain--valley assignments -/

/-- Binary orientation of a crease: convex (`mountain`) or concave (`valley`). -/
inductive CreaseSign : Type
  | mountain
  | valley
  deriving DecidableEq, Repr

namespace CreaseSign

/-- Finite type instance on `CreaseSign` with elements `{.mountain, .valley}`. -/
instance instFintype : Fintype CreaseSign where
  elems := {.mountain, .valley}
  complete s := by cases s <;> simp

/-- Default crease sign is `.mountain`. -/
instance instInhabited : Inhabited CreaseSign := ⟨.mountain⟩

/-- `CreaseSign` has two distinct elements. -/
instance instNontrivial : Nontrivial CreaseSign := ⟨⟨.mountain, .valley, by decide⟩⟩

@[simp] theorem card_eq_two : Fintype.card CreaseSign = 2 := rfl

lemma eq_or_eq (s : CreaseSign) : s = .mountain ∨ s = .valley := by cases s <;> simp

/-- Integer sign encoding of a crease: `+1` for mountain, `-1` for valley. -/
def toInt : CreaseSign → ℤ | .mountain => 1 | .valley => -1

@[simp, grind =] lemma toInt_mountain : toInt .mountain = 1 := rfl

@[simp, grind =] lemma toInt_valley : toInt .valley = -1 := rfl

/-- `CreaseSign.toInt` is injective. -/
theorem toInt_injective : Function.Injective toInt := fun a b h ↦ by
  cases a <;> cases b <;> simp_all

@[simp] lemma toInt_ne_zero (s : CreaseSign) : s.toInt ≠ 0 := by cases s <;> decide

@[simp] lemma toInt_sq (s : CreaseSign) : s.toInt ^ 2 = 1 := by cases s <;> decide

lemma toInt_add_toInt_eq_zero_of_ne {s t : CreaseSign} (h : s ≠ t) : s.toInt + t.toInt = 0 := by
  cases s <;> cases t <;> simp_all

/-- The sign-reversing involution swapping mountain and valley creases. -/
def flip : CreaseSign ≃ CreaseSign where
  toFun | .mountain => .valley | .valley => .mountain
  invFun | .mountain => .valley | .valley => .mountain
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =] lemma flip_mountain : flip .mountain = .valley := rfl

@[simp, grind =] lemma flip_valley : flip .valley = .mountain := rfl

@[simp, grind =] lemma flip_symm : flip.symm = flip := rfl

@[simp, grind =] lemma flip_flip (s : CreaseSign) : flip (flip s) = s := by cases s <;> rfl

@[simp, grind =] lemma toInt_flip (s : CreaseSign) : (flip s).toInt = -s.toInt := by cases s <;> rfl

@[simp] lemma flip_ne_self (s : CreaseSign) : flip s ≠ s := by cases s <;> decide

lemma eq_flip_of_ne {s t : CreaseSign} (h : s ≠ t) : s = flip t := by
  cases s <;> cases t <;> simp_all

end CreaseSign

/-- A mountain--valley (MV) assignment on a type of creases `E`. -/
abbrev MVAssignment (E : Type*) : Type _ := E → CreaseSign

namespace MVAssignment

section Basic

variable {E : Type*}

/-- Pointwise sign reversal of an MV assignment, corresponding to turning the paper over. -/
def flip : MVAssignment E ≃ MVAssignment E where
  toFun f e := (f e).flip
  invFun f e := (f e).flip
  left_inv f := funext fun e ↦ CreaseSign.flip_flip (f e)
  right_inv f := funext fun e ↦ CreaseSign.flip_flip (f e)

@[simp, grind =] lemma flip_apply (f : MVAssignment E) (e : E) : flip f e = (f e).flip := rfl

@[simp, grind =] lemma flip_symm : (flip (E := E)).symm = flip := rfl

@[simp, grind =] lemma flip_flip (f : MVAssignment E) : flip (flip f) = f :=
  funext fun e ↦ CreaseSign.flip_flip (f e)

/-- The subset of `s` assigned mountain creases by `f`. -/
def mountainFinset (f : MVAssignment E) (s : Finset E) : Finset E :=
  s.filter (fun e ↦ f e = .mountain)

/-- The subset of `s` assigned valley creases by `f`. -/
def valleyFinset (f : MVAssignment E) (s : Finset E) : Finset E :=
  s.filter (fun e ↦ f e = .valley)

/-- The number of mountain creases of `f` in `s`. -/
def mountainCountOn (f : MVAssignment E) (s : Finset E) : ℕ := (mountainFinset f s).card

/-- The number of valley creases of `f` in `s`. -/
def valleyCountOn (f : MVAssignment E) (s : Finset E) : ℕ := (valleyFinset f s).card

/-- The mountain-minus-valley difference `M - V` of `f` on `s`. -/
def mvDiffOn (f : MVAssignment E) (s : Finset E) : ℤ :=
  (mountainCountOn f s : ℤ) - (valleyCountOn f s : ℤ)

lemma mountainFinset_def (f : MVAssignment E) (s : Finset E) :
    f.mountainFinset s = s.filter (fun e ↦ f e = .mountain) := rfl

lemma valleyFinset_def (f : MVAssignment E) (s : Finset E) :
    f.valleyFinset s = s.filter (fun e ↦ f e = .valley) := rfl

lemma mountainCountOn_def (f : MVAssignment E) (s : Finset E) :
    f.mountainCountOn s = (f.mountainFinset s).card := rfl

lemma valleyCountOn_def (f : MVAssignment E) (s : Finset E) :
    f.valleyCountOn s = (f.valleyFinset s).card := rfl

lemma mvDiffOn_def (f : MVAssignment E) (s : Finset E) :
    f.mvDiffOn s = (f.mountainCountOn s : ℤ) - (f.valleyCountOn s : ℤ) := rfl

@[simp, grind =] lemma mem_mountainFinset {f : MVAssignment E} {s : Finset E} {e : E} :
    e ∈ f.mountainFinset s ↔ e ∈ s ∧ f e = .mountain := by simp [mountainFinset]

@[simp, grind =] lemma mem_valleyFinset {f : MVAssignment E} {s : Finset E} {e : E} :
    e ∈ f.valleyFinset s ↔ e ∈ s ∧ f e = .valley := by simp [valleyFinset]

@[simp] lemma mountainFinset_empty (f : MVAssignment E) : f.mountainFinset ∅ = ∅ := rfl

@[simp] lemma valleyFinset_empty (f : MVAssignment E) : f.valleyFinset ∅ = ∅ := rfl

@[simp] lemma mountainCountOn_empty (f : MVAssignment E) : f.mountainCountOn ∅ = 0 := rfl

@[simp] lemma valleyCountOn_empty (f : MVAssignment E) : f.valleyCountOn ∅ = 0 := rfl

@[simp] lemma mvDiffOn_empty (f : MVAssignment E) : f.mvDiffOn ∅ = 0 := rfl

private lemma valleyFinset_eq_filter_not_mountain (f : MVAssignment E) (s : Finset E) :
    f.valleyFinset s = s.filter (fun e ↦ ¬ f e = .mountain) := by
  ext e; cases hf : f e <;> simp [hf]

/-- On any finite set `s`, the mountain and valley counts partition `s.card`. -/
theorem mountainCountOn_add_valleyCountOn (f : MVAssignment E) (s : Finset E) :
    f.mountainCountOn s + f.valleyCountOn s = s.card := by
  rw [mountainCountOn_def, valleyCountOn_def, valleyFinset_eq_filter_not_mountain]
  exact Finset.card_filter_add_card_filter_not (fun e ↦ f e = .mountain)

/-- Expresses `mvDiffOn f s` in terms of `s.card` and `valleyCountOn f s`. -/
theorem mvDiffOn_eq_card_sub_two_mul_valleyCountOn (f : MVAssignment E) (s : Finset E) :
    f.mvDiffOn s = (s.card : ℤ) - 2 * (f.valleyCountOn s : ℤ) := by
  have := mountainCountOn_add_valleyCountOn f s; rw [mvDiffOn_def]; omega

/-- Expresses `mvDiffOn f s` in terms of `mountainCountOn f s` and `s.card`. -/
theorem mvDiffOn_eq_two_mul_mountainCountOn_sub_card (f : MVAssignment E) (s : Finset E) :
    f.mvDiffOn s = 2 * (f.mountainCountOn s : ℤ) - (s.card : ℤ) := by
  have := mountainCountOn_add_valleyCountOn f s; rw [mvDiffOn_def]; omega

/-- The MV difference on `s` equals the sum of integer crease signs `(f e).toInt` over `s`. -/
theorem mvDiffOn_eq_sum_toInt (f : MVAssignment E) (s : Finset E) :
    f.mvDiffOn s = ∑ e ∈ s, (f e).toInt := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun e ↦ f e = .mountain),
    ← valleyFinset_eq_filter_not_mountain, mvDiffOn_def, sub_eq_add_neg]
  exact congrArg₂ (· + ·)
    ((Finset.sum_congr (rfl : _ = f.mountainFinset s) fun e he ↦ by
        rw [(mem_mountainFinset.mp he).2]).trans (by simp [mountainCountOn])).symm
    ((Finset.sum_congr rfl fun e he ↦ by
        rw [(mem_valleyFinset.mp he).2]).trans (by simp [valleyCountOn])).symm

@[simp] lemma mountainFinset_flip (f : MVAssignment E) (s : Finset E) :
    (flip f).mountainFinset s = f.valleyFinset s := by ext e; cases h : f e <;> simp [h]

@[simp] lemma valleyFinset_flip (f : MVAssignment E) (s : Finset E) :
    (flip f).valleyFinset s = f.mountainFinset s := by ext e; cases h : f e <;> simp [h]

@[simp] lemma mountainCountOn_flip (f : MVAssignment E) (s : Finset E) :
    (flip f).mountainCountOn s = f.valleyCountOn s := by simp [mountainCountOn, valleyCountOn]

@[simp] lemma valleyCountOn_flip (f : MVAssignment E) (s : Finset E) :
    (flip f).valleyCountOn s = f.mountainCountOn s := by simp [mountainCountOn, valleyCountOn]

@[simp] lemma mvDiffOn_flip (f : MVAssignment E) (s : Finset E) :
    (flip f).mvDiffOn s = -f.mvDiffOn s := by simp [mvDiffOn]

lemma mountainCountOn_union_of_disjoint [DecidableEq E] (f : MVAssignment E) {s t : Finset E}
    (h : Disjoint s t) : f.mountainCountOn (s ∪ t) = f.mountainCountOn s + f.mountainCountOn t := by
  simpa [mountainCountOn, mountainFinset, Finset.filter_union] using Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset (fun e ↦ f e = .mountain) s) (Finset.filter_subset _ t))

lemma valleyCountOn_union_of_disjoint [DecidableEq E] (f : MVAssignment E) {s t : Finset E}
    (h : Disjoint s t) : f.valleyCountOn (s ∪ t) = f.valleyCountOn s + f.valleyCountOn t := by
  simpa [valleyCountOn, valleyFinset, Finset.filter_union] using Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset (fun e ↦ f e = .valley) s) (Finset.filter_subset _ t))

lemma mvDiffOn_union_of_disjoint [DecidableEq E] (f : MVAssignment E) {s t : Finset E}
    (h : Disjoint s t) : f.mvDiffOn (s ∪ t) = f.mvDiffOn s + f.mvDiffOn t := by
  rw [mvDiffOn_def, mvDiffOn_def, mvDiffOn_def, mountainCountOn_union_of_disjoint f h,
    valleyCountOn_union_of_disjoint f h]; push_cast; ring

end Basic

section GlobalCounts
variable {E : Type*} [Fintype E]

/-- Total number of mountain creases in `f`. -/
def mountainCount (f : MVAssignment E) : ℕ := f.mountainCountOn Finset.univ

/-- Total number of valley creases in `f`. -/
def valleyCount (f : MVAssignment E) : ℕ := f.valleyCountOn Finset.univ

/-- Total mountain-minus-valley difference `M - V` of `f`. -/
def mvDiff (f : MVAssignment E) : ℤ := f.mvDiffOn Finset.univ

lemma mountainCount_def (f : MVAssignment E) :
    f.mountainCount = f.mountainCountOn Finset.univ := rfl

lemma valleyCount_def (f : MVAssignment E) : f.valleyCount = f.valleyCountOn Finset.univ := rfl

lemma mvDiff_def (f : MVAssignment E) : f.mvDiff = f.mvDiffOn Finset.univ := rfl

lemma mvDiff_eq_sub (f : MVAssignment E) :
    f.mvDiff = (f.mountainCount : ℤ) - (f.valleyCount : ℤ) := rfl

/-- The total mountain and valley counts sum to `Fintype.card E`. -/
theorem mountainCount_add_valleyCount (f : MVAssignment E) :
    f.mountainCount + f.valleyCount = Fintype.card E := by
  simpa [mountainCount, valleyCount] using mountainCountOn_add_valleyCountOn f Finset.univ

/-- Expresses `f.mvDiff` in terms of `Fintype.card E` and `f.valleyCount`. -/
theorem mvDiff_eq_card_sub_two_mul_valleyCount (f : MVAssignment E) :
    f.mvDiff = (Fintype.card E : ℤ) - 2 * (f.valleyCount : ℤ) := by
  simpa [mvDiff, valleyCount] using mvDiffOn_eq_card_sub_two_mul_valleyCountOn f Finset.univ

/-- Expresses `f.mvDiff` in terms of `f.mountainCount` and `Fintype.card E`. -/
theorem mvDiff_eq_two_mul_mountainCount_sub_card (f : MVAssignment E) :
    f.mvDiff = 2 * (f.mountainCount : ℤ) - (Fintype.card E : ℤ) := by
  simpa [mvDiff, mountainCount] using mvDiffOn_eq_two_mul_mountainCountOn_sub_card f Finset.univ

/-- The global MV difference equals the sum of integer crease signs over `E`. -/
theorem mvDiff_eq_sum_toInt (f : MVAssignment E) : f.mvDiff = ∑ e : E, (f e).toInt :=
  mvDiffOn_eq_sum_toInt f Finset.univ

@[simp] lemma mountainCount_flip (f : MVAssignment E) : (flip f).mountainCount = f.valleyCount :=
  mountainCountOn_flip f Finset.univ

@[simp] lemma valleyCount_flip (f : MVAssignment E) : (flip f).valleyCount = f.mountainCount :=
  valleyCountOn_flip f Finset.univ

@[simp] lemma mvDiff_flip (f : MVAssignment E) : (flip f).mvDiff = -f.mvDiff :=
  mvDiffOn_flip f Finset.univ

section DecidableGlobal
variable [DecidableEq E]

lemma mvDiffOn_compl (f : MVAssignment E) (s : Finset E) :
    f.mvDiffOn sᶜ = f.mvDiff - f.mvDiffOn s := by
  have h := mvDiffOn_union_of_disjoint f (disjoint_compl_right : Disjoint s sᶜ)
  rw [Finset.union_compl] at h; rw [mvDiff_def, h]; ring

/-- Equivalence identifying an MV assignment with its finset of valley creases. -/
def valleyFinsetEquiv : MVAssignment E ≃ Finset E where
  toFun f := f.valleyFinset Finset.univ
  invFun s e := if e ∈ s then .valley else .mountain
  left_inv f := funext fun e ↦ by cases h : f e <;> simp [h]
  right_inv s := by ext e; by_cases he : e ∈ s <;> simp [he]

@[simp, grind =] lemma valleyFinsetEquiv_apply (f : MVAssignment E) :
    valleyFinsetEquiv f = f.valleyFinset Finset.univ := rfl

@[simp, grind =] lemma valleyFinsetEquiv_symm_apply (s : Finset E) (e : E) :
    valleyFinsetEquiv.symm s e = if e ∈ s then .valley else .mountain := rfl

/-- Equivalence identifying an MV assignment with its finset of mountain creases. -/
def mountainFinsetEquiv : MVAssignment E ≃ Finset E where
  toFun f := f.mountainFinset Finset.univ
  invFun s e := if e ∈ s then .mountain else .valley
  left_inv f := funext fun e ↦ by cases h : f e <;> simp [h]
  right_inv s := by ext e; by_cases he : e ∈ s <;> simp [he]

@[simp, grind =] lemma mountainFinsetEquiv_apply (f : MVAssignment E) :
    mountainFinsetEquiv f = f.mountainFinset Finset.univ := rfl

@[simp, grind =] lemma mountainFinsetEquiv_symm_apply (s : Finset E) (e : E) :
    mountainFinsetEquiv.symm s e = if e ∈ s then .mountain else .valley := rfl

private lemma card_filter_flip {P Q : MVAssignment E → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ f, Q (flip f) ↔ P f) : (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  Finset.card_bij (fun f _ ↦ flip f)
    (fun f hf ↦ by simp [hPQ, (Finset.mem_filter.mp hf).2])
    (fun _ _ _ _ h ↦ flip.injective h)
    fun f hf ↦ ⟨flip f, by simp [← hPQ, (Finset.mem_filter.mp hf).2], flip_flip f⟩

/-- The number of MV assignments on `E` with `k` valley creases is `(Fintype.card E).choose k`. -/
theorem card_mvAssignment_valleyCount_eq (k : ℕ) :
    (Finset.univ.filter (fun f : MVAssignment E ↦ f.valleyCount = k)).card =
      (Fintype.card E).choose k := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard k]
  refine Finset.card_bij (fun f _ ↦ valleyFinsetEquiv f)
    (fun f hf ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩)
    (fun _ _ _ _ h ↦ valleyFinsetEquiv.injective h) fun s hs ↦
      ⟨valleyFinsetEquiv.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        valleyFinsetEquiv.apply_symm_apply s⟩
  simpa [valleyCount, valleyCountOn, ← valleyFinsetEquiv_apply] using
    (Finset.mem_powersetCard.mp hs).2

/-- The number of MV assignments on `E` with `k` mountain creases is `(Fintype.card E).choose k`. -/
theorem card_mvAssignment_mountainCount_eq (k : ℕ) :
    (Finset.univ.filter (fun f : MVAssignment E ↦ f.mountainCount = k)).card =
      (Fintype.card E).choose k := by
  rw [card_filter_flip (Q := fun f : MVAssignment E ↦ f.valleyCount = k) (fun f ↦ by simp),
    card_mvAssignment_valleyCount_eq]

end DecidableGlobal
end GlobalCounts

section BinomialMVDiff

private lemma card_mvDiff_eq_choose_of_valley {m r : ℕ} {d : ℤ}
    (h : ∀ f : MVAssignment (Fin m), f.mvDiff = d ↔ f.valleyCount = r) :
    (Finset.univ.filter (fun f : MVAssignment (Fin m) ↦ f.mvDiff = d)).card = m.choose r := by
  simpa [h] using card_mvAssignment_valleyCount_eq (E := Fin m) r

/-- For odd `k`, there are `(k + 1).choose ((k + 1) / 2)` MV assignments with `M - V = 0`. -/
theorem card_mvDiff_eq_zero_fin {k : ℕ} (hk : Odd k) :
    (Finset.univ.filter (fun f : MVAssignment (Fin (k + 1)) ↦ f.mvDiff = 0)).card =
      (k + 1).choose ((k + 1) / 2) :=
  card_mvDiff_eq_choose_of_valley fun f ↦ by
    rw [mvDiff_eq_card_sub_two_mul_valleyCount, Fintype.card_fin]; rcases hk with ⟨m, rfl⟩; omega

/-- For even `k`, there are `(k + 1).choose (k / 2)` MV assignments with `M - V = 1`. -/
theorem card_mvDiff_eq_one_fin {k : ℕ} (hk : Even k) :
    (Finset.univ.filter (fun f : MVAssignment (Fin (k + 1)) ↦ f.mvDiff = 1)).card =
      (k + 1).choose (k / 2) :=
  card_mvDiff_eq_choose_of_valley fun f ↦ by
    rw [mvDiff_eq_card_sub_two_mul_valleyCount, Fintype.card_fin]; rcases hk with ⟨m, rfl⟩; omega

/-- For even `k`, there are `(k + 1).choose (k / 2)` MV assignments with `M - V = -1`. -/
theorem card_mvDiff_eq_neg_one_fin {k : ℕ} (hk : Even k) :
    (Finset.univ.filter (fun f : MVAssignment (Fin (k + 1)) ↦ f.mvDiff = -1)).card =
      (k + 1).choose (k / 2) := by
  rw [card_filter_flip (Q := fun f : MVAssignment (Fin (k + 1)) ↦ f.mvDiff = 1)
    (fun f ↦ by simp; omega), card_mvDiff_eq_one_fin hk]

/-- For even `k` and sign `s`, there are `(k + 1).choose (k / 2)` assignments with `M - V = s`. -/
theorem card_mvDiff_eq_toInt_fin {k : ℕ} (hk : Even k) (s : CreaseSign) :
    (Finset.univ.filter (fun f : MVAssignment (Fin (k + 1)) ↦ f.mvDiff = s.toInt)).card =
      (k + 1).choose (k / 2) := by
  cases s; exacts [card_mvDiff_eq_one_fin hk, card_mvDiff_eq_neg_one_fin hk]

end BinomialMVDiff

/-! ### Section 2: Pointing-up, pointing-down, Maekawa--Justin, degree-4, and Siwanowicz -/

section Maekawa
variable {E : Type*} [Fintype E]

/-- An MV assignment points up if `M - V = 2`. -/
def IsPointingUp (f : MVAssignment E) : Prop := f.mvDiff = 2

/-- An MV assignment points down if `M - V = -2`. -/
def IsPointingDown (f : MVAssignment E) : Prop := f.mvDiff = -2

/-- An MV assignment satisfies the Maekawa--Justin condition if `M - V = ±2`. -/
def SatisfiesMaekawa (f : MVAssignment E) : Prop := f.mvDiff = 2 ∨ f.mvDiff = -2

@[grind =] lemma isPointingUp_iff (f : MVAssignment E) :
    f.IsPointingUp ↔ f.mvDiff = 2 := Iff.rfl

@[grind =] lemma isPointingDown_iff (f : MVAssignment E) :
    f.IsPointingDown ↔ f.mvDiff = -2 := Iff.rfl

@[grind =] lemma satisfiesMaekawa_iff (f : MVAssignment E) :
    f.SatisfiesMaekawa ↔ f.mvDiff = 2 ∨ f.mvDiff = -2 := Iff.rfl

lemma satisfiesMaekawa_iff_isPointingUp_or_isPointingDown (f : MVAssignment E) :
    f.SatisfiesMaekawa ↔ f.IsPointingUp ∨ f.IsPointingDown := Iff.rfl

/-- Decidability of `IsPointingUp`. -/
instance instDecidablePredIsPointingUp : DecidablePred (IsPointingUp (E := E)) :=
  fun f ↦ inferInstanceAs (Decidable (f.mvDiff = 2))

/-- Decidability of `IsPointingDown`. -/
instance instDecidablePredIsPointingDown : DecidablePred (IsPointingDown (E := E)) :=
  fun f ↦ inferInstanceAs (Decidable (f.mvDiff = -2))

/-- Decidability of `SatisfiesMaekawa`. -/
instance instDecidablePredSatisfiesMaekawa : DecidablePred (SatisfiesMaekawa (E := E)) :=
  fun f ↦ inferInstanceAs (Decidable (f.mvDiff = 2 ∨ f.mvDiff = -2))

@[simp] lemma isPointingUp_flip_iff (f : MVAssignment E) :
    (flip f).IsPointingUp ↔ f.IsPointingDown := by simp [IsPointingUp, IsPointingDown]; omega

@[simp] lemma isPointingDown_flip_iff (f : MVAssignment E) :
    (flip f).IsPointingDown ↔ f.IsPointingUp := by simp [IsPointingUp, IsPointingDown]

@[simp] lemma satisfiesMaekawa_flip_iff (f : MVAssignment E) :
    (flip f).SatisfiesMaekawa ↔ f.SatisfiesMaekawa := by simp [SatisfiesMaekawa]; omega

lemma not_isPointingUp_and_isPointingDown (f : MVAssignment E) :
    ¬ (f.IsPointingUp ∧ f.IsPointingDown) := by simp [IsPointingUp, IsPointingDown]; omega

/-- Any finite crease set admitting a Maekawa-valid MV assignment has even cardinality. -/
theorem even_card_of_satisfiesMaekawa {f : MVAssignment E} (hf : f.SatisfiesMaekawa) :
    Even (Fintype.card E) := by
  have := mvDiff_eq_card_sub_two_mul_valleyCount f
  exact hf.elim (fun h ↦ ⟨f.valleyCount + 1, by omega⟩) (fun h ↦ ⟨f.valleyCount - 1, by omega⟩)

/-- Any finite crease set admitting a Maekawa-valid MV assignment has at least `2` creases. -/
theorem two_le_card_of_satisfiesMaekawa {f : MVAssignment E} (hf : f.SatisfiesMaekawa) :
    2 ≤ Fintype.card E := by
  have := mountainCount_add_valleyCount f; have := mvDiff_eq_sub f; rcases hf with h | h <;> omega

/-- For `Fintype.card E = 2 * n` (`1 ≤ n`), pointing up is equivalent to `valleyCount = n - 1`. -/
theorem isPointingUp_iff_valleyCount_eq {n : ℕ} (hE : Fintype.card E = 2 * n) (hn : 1 ≤ n)
    (f : MVAssignment E) : f.IsPointingUp ↔ f.valleyCount = n - 1 := by
  rw [isPointingUp_iff, mvDiff_eq_card_sub_two_mul_valleyCount, hE]; omega

/-- For `Fintype.card E = 2 * n`, pointing down is equivalent to `valleyCount = n + 1`. -/
theorem isPointingDown_iff_valleyCount_eq {n : ℕ} (hE : Fintype.card E = 2 * n)
    (f : MVAssignment E) : f.IsPointingDown ↔ f.valleyCount = n + 1 := by
  rw [isPointingDown_iff, mvDiff_eq_card_sub_two_mul_valleyCount, hE]; omega

/-- On `2 * n` creases (`1 ≤ n`), there are `(2 * n).choose (n - 1)` pointing-up assignments. -/
theorem card_isPointingUp_eq_choose [DecidableEq E] {n : ℕ} (hE : Fintype.card E = 2 * n)
    (hn : 1 ≤ n) :
    (Finset.univ.filter (fun f : MVAssignment E ↦ f.IsPointingUp)).card =
      (2 * n).choose (n - 1) := by
  rw [show Finset.univ.filter (fun f : MVAssignment E ↦ f.IsPointingUp) =
      Finset.univ.filter (fun f : MVAssignment E ↦ f.valleyCount = n - 1) by
    simp only [isPointingUp_iff_valleyCount_eq hE hn], card_mvAssignment_valleyCount_eq, hE]

/-- On `2 * n` creases (`1 ≤ n`), there are `(2 * n).choose (n - 1)` pointing-down assignments. -/
theorem card_isPointingDown_eq_choose [DecidableEq E] {n : ℕ} (hE : Fintype.card E = 2 * n)
    (hn : 1 ≤ n) :
    (Finset.univ.filter (fun f : MVAssignment E ↦ f.IsPointingDown)).card =
      (2 * n).choose (n - 1) := by
  rw [card_filter_flip (Q := fun f : MVAssignment E ↦ f.IsPointingUp) isPointingUp_flip_iff,
    card_isPointingUp_eq_choose hE hn]

/-- On `2 * n` creases (`1 ≤ n`), there are `2 * (2 * n).choose (n - 1)` Maekawa assignments. -/
theorem card_satisfiesMaekawa_eq_two_mul_choose [DecidableEq E] {n : ℕ}
    (hE : Fintype.card E = 2 * n) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun f : MVAssignment E ↦ f.SatisfiesMaekawa)).card =
      2 * (2 * n).choose (n - 1) := by
  rw [show Finset.univ.filter (fun f : MVAssignment E ↦ f.SatisfiesMaekawa) =
        Finset.univ.filter (fun f : MVAssignment E ↦ f.IsPointingUp) ∪
        Finset.univ.filter (fun f : MVAssignment E ↦ f.IsPointingDown) by
        ext f; simp [satisfiesMaekawa_iff_isPointingUp_or_isPointingDown],
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun f h1 h2 ↦
      not_isPointingUp_and_isPointingDown f ⟨(Finset.mem_filter.mp h1).2,
        (Finset.mem_filter.mp h2).2⟩),
    card_isPointingUp_eq_choose hE hn, card_isPointingDown_eq_choose hE hn]; ring

/-- Positive witness for `IsPointingUp` on `Fin 4`. -/
theorem exists_isPointingUp_fin_four : ∃ f : MVAssignment (Fin 4), f.IsPointingUp :=
  ⟨![.mountain, .mountain, .mountain, .valley], by decide⟩

/-- Negative witness for `IsPointingUp` on `Fin 4`. -/
theorem exists_not_isPointingUp_fin_four : ∃ f : MVAssignment (Fin 4), ¬ f.IsPointingUp :=
  ⟨![.mountain, .mountain, .valley, .valley], by decide⟩

/-- Positive witness for `IsPointingDown` on `Fin 4`. -/
theorem exists_isPointingDown_fin_four : ∃ f : MVAssignment (Fin 4), f.IsPointingDown :=
  ⟨![.valley, .valley, .valley, .mountain], by decide⟩

/-- Negative witness for `IsPointingDown` on `Fin 4`. -/
theorem exists_not_isPointingDown_fin_four : ∃ f : MVAssignment (Fin 4), ¬ f.IsPointingDown :=
  ⟨![.mountain, .mountain, .valley, .valley], by decide⟩

/-- Positive witness for `SatisfiesMaekawa` on `Fin 4`. -/
theorem exists_satisfiesMaekawa_fin_four : ∃ f : MVAssignment (Fin 4), f.SatisfiesMaekawa :=
  ⟨![.mountain, .mountain, .mountain, .valley], by decide⟩

/-- Negative witness for `SatisfiesMaekawa` on `Fin 4`. -/
theorem exists_not_satisfiesMaekawa_fin_four : ∃ f : MVAssignment (Fin 4), ¬ f.SatisfiesMaekawa :=
  ⟨![.mountain, .mountain, .valley, .valley], by decide⟩

end Maekawa

section DegreeFour

/-- On `Fin 4`, an MV assignment satisfies Maekawa--Justin iff `∏ i, (f i).toInt = -1`. -/
theorem satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one (f : MVAssignment (Fin 4)) :
    f.SatisfiesMaekawa ↔ ∏ i : Fin 4, (f i).toInt = -1 := by
  rw [satisfiesMaekawa_iff, mvDiff_eq_sum_toInt, Fin.sum_univ_four, Fin.prod_univ_four]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

/-- The unique fourth sign completing `(s₀, s₁, s₂)` to a Maekawa-valid degree-4 assignment. -/
def fourthMaekawaSign (s₀ s₁ s₂ : CreaseSign) : CreaseSign :=
  if s₀.toInt * s₁.toInt * s₂.toInt = 1 then .valley else .mountain

@[simp] lemma toInt_fourthMaekawaSign (s₀ s₁ s₂ : CreaseSign) :
    (fourthMaekawaSign s₀ s₁ s₂).toInt = -(s₀.toInt * s₁.toInt * s₂.toInt) := by
  cases s₀ <;> cases s₁ <;> cases s₂ <;> rfl

/-- Degree-4 Maekawa holds iff `f 3 = fourthMaekawaSign (f 0) (f 1) (f 2)`. -/
theorem satisfiesMaekawa_fin_four_iff_eq_fourthMaekawaSign (f : MVAssignment (Fin 4)) :
    f.SatisfiesMaekawa ↔ f 3 = fourthMaekawaSign (f 0) (f 1) (f 2) := by
  rw [satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

/-- There are `8` Maekawa-valid MV assignments on `Fin 4`. -/
theorem card_satisfiesMaekawa_fin_four :
    (Finset.univ.filter (fun f : MVAssignment (Fin 4) ↦ f.SatisfiesMaekawa)).card = 8 := by
  simpa using card_satisfiesMaekawa_eq_two_mul_choose (E := Fin 4) (n := 2) rfl (by omega)

/-- Fixing crease `0` to `s`, there are `4` Maekawa-valid MV assignments on `Fin 4`. -/
theorem card_satisfiesMaekawa_fin_four_of_apply_zero (s : CreaseSign) :
    (Finset.univ.filter (fun f : MVAssignment (Fin 4) ↦ f.SatisfiesMaekawa ∧ f 0 = s)).card = 4 :=
  by cases s <;> decide

/-- Fixing crease `1` to `s`, there are `4` Maekawa-valid MV assignments on `Fin 4`. -/
theorem card_satisfiesMaekawa_fin_four_of_apply_one (s : CreaseSign) :
    (Finset.univ.filter (fun f : MVAssignment (Fin 4) ↦ f.SatisfiesMaekawa ∧ f 1 = s)).card = 4 :=
  by cases s <;> decide

/-- Fixing creases `0` and `1` to `s₀, s₁`, there are `2` Maekawa-valid assignments on `Fin 4`. -/
theorem card_satisfiesMaekawa_fin_four_of_apply_zero_and_one (s₀ s₁ : CreaseSign) :
    (Finset.univ.filter (fun f : MVAssignment (Fin 4) ↦
      f.SatisfiesMaekawa ∧ f 0 = s₀ ∧ f 1 = s₁)).card = 2 := by cases s₀ <;> cases s₁ <;> decide

/-- On `Fin 4`, a Maekawa-valid assignment satisfies `f 0 ≠ f 1` iff `f 0 ≠ f 1 ∧ f 2 = f 3`. -/
theorem satisfiesMaekawa_and_apply_zero_ne_apply_one_iff (f : MVAssignment (Fin 4)) :
    (f.SatisfiesMaekawa ∧ f 0 ≠ f 1) ↔ (f 0 ≠ f 1 ∧ f 2 = f 3) := by
  rw [satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide

end DegreeFour

section Siwanowicz
variable {E : Type*} [Fintype E]

/-- Jan Siwanowicz's flat-polygon cross-section interior angle sum identity for an MV assignment. -/
def SatisfiesSiwanowiczAngleSum (upward : Bool) (f : MVAssignment E) : Prop :=
  2 ≤ Fintype.card E ∧
    if upward then 0 * (f.valleyCount : ℤ) + 360 * (f.mountainCount : ℤ) =
      ((Fintype.card E : ℤ) - 2) * 180
    else 0 * (f.mountainCount : ℤ) + 360 * (f.valleyCount : ℤ) = ((Fintype.card E : ℤ) - 2) * 180

lemma satisfiesSiwanowiczAngleSum_def (upward : Bool) (f : MVAssignment E) :
    f.SatisfiesSiwanowiczAngleSum upward ↔ 2 ≤ Fintype.card E ∧
      if upward then 0 * (f.valleyCount : ℤ) + 360 * (f.mountainCount : ℤ) =
        ((Fintype.card E : ℤ) - 2) * 180
      else 0 * (f.mountainCount : ℤ) + 360 * (f.valleyCount : ℤ) =
        ((Fintype.card E : ℤ) - 2) * 180 := Iff.rfl

/-- Under `upward = true` (valleys `0°`, mountains `360°`), Siwanowicz holds iff `M - V = -2`. -/
theorem satisfiesSiwanowiczAngleSum_true_iff (f : MVAssignment E) :
    f.SatisfiesSiwanowiczAngleSum true ↔ f.mvDiff = -2 := by
  have := mountainCount_add_valleyCount f; have := mvDiff_eq_sub f
  simp only [SatisfiesSiwanowiczAngleSum, ↓reduceIte]; omega

/-- Under `upward = false` (mountains `0°`, valleys `360°`), Siwanowicz holds iff `M - V = 2`. -/
theorem satisfiesSiwanowiczAngleSum_false_iff (f : MVAssignment E) :
    f.SatisfiesSiwanowiczAngleSum false ↔ f.mvDiff = 2 := by
  have := mountainCount_add_valleyCount f; have := mvDiff_eq_sub f
  simp only [SatisfiesSiwanowiczAngleSum, Bool.false_eq_true, ↓reduceIte]; omega

/-- An MV assignment satisfies Maekawa--Justin iff it satisfies Siwanowicz's angle sum identity. -/
theorem satisfiesMaekawa_iff_exists_siwanowiczAngleSum (f : MVAssignment E) :
    f.SatisfiesMaekawa ↔ ∃ upward, f.SatisfiesSiwanowiczAngleSum upward :=
  ⟨fun h ↦ h.elim (fun h2 ↦ ⟨false, (satisfiesSiwanowiczAngleSum_false_iff f).mpr h2⟩)
      (fun hm2 ↦ ⟨true, (satisfiesSiwanowiczAngleSum_true_iff f).mpr hm2⟩),
    fun ⟨u, h⟩ ↦ match u, h with
      | false, h => Or.inl ((satisfiesSiwanowiczAngleSum_false_iff f).mp h)
      | true, h => Or.inr ((satisfiesSiwanowiczAngleSum_true_iff f).mp h)⟩

/-- Positive witness for `SatisfiesSiwanowiczAngleSum` on `Fin 4`. -/
theorem exists_satisfiesSiwanowiczAngleSum_fin_four :
    ∃ (upward : Bool) (f : MVAssignment (Fin 4)), f.SatisfiesSiwanowiczAngleSum upward :=
  ⟨false, ![.mountain, .mountain, .mountain, .valley],
    (satisfiesSiwanowiczAngleSum_false_iff _).mpr (by decide)⟩

/-- Negative witness for `SatisfiesSiwanowiczAngleSum` on `Fin 4`. -/
theorem exists_not_satisfiesSiwanowiczAngleSum_fin_four :
    ∃ f : MVAssignment (Fin 4), ∀ upward, ¬ f.SatisfiesSiwanowiczAngleSum upward :=
  ⟨![.mountain, .mountain, .valley, .valley], fun u h ↦
    absurd ((satisfiesMaekawa_iff_exists_siwanowiczAngleSum _).mpr ⟨u, h⟩) (by decide)⟩

end Siwanowicz
end MVAssignment

/-! ### Section 3: Cyclic indexing, sector angle sequences, Kawasaki--Justin, and crossing -/

section CyclicIndexing
variable {m : ℕ} (hm : 0 < m)

/-- Cyclic successor on `Fin m` for `0 < m`. -/
def cyclicSucc (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

/-- Cyclic predecessor on `Fin m` for `0 < m`. -/
def cyclicPred (i : Fin m) : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

@[simp, grind =] lemma cyclicSucc_val (i : Fin m) : (cyclicSucc hm i).val = (i.val + 1) % m := rfl

@[simp, grind =] lemma cyclicPred_val (i : Fin m) :
    (cyclicPred hm i).val = (i.val + m - 1) % m := rfl

@[simp] lemma cyclicSucc_cyclicPred (i : Fin m) : cyclicSucc hm (cyclicPred hm i) = i := by
  ext; simp only [cyclicSucc_val, cyclicPred_val, Nat.mod_add_mod]
  rw [show i.val + m - 1 + 1 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp] lemma cyclicPred_cyclicSucc (i : Fin m) : cyclicPred hm (cyclicSucc hm i) = i := by
  ext; simp only [cyclicPred_val, cyclicSucc_val]
  rw [show (i.val + 1) % m + m - 1 = (i.val + 1) % m + (m - 1) by omega, Nat.mod_add_mod,
    show i.val + 1 + (m - 1) = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- The cyclic shift equivalence `i ↦ i + 1 (mod m)` on `Fin m` for `0 < m`. -/
def cyclicSuccEquiv : Fin m ≃ Fin m where
  toFun := cyclicSucc hm
  invFun := cyclicPred hm
  left_inv := cyclicPred_cyclicSucc hm
  right_inv := cyclicSucc_cyclicPred hm

@[simp, grind =] lemma cyclicSuccEquiv_apply (i : Fin m) :
    cyclicSuccEquiv hm i = cyclicSucc hm i := rfl

@[simp, grind =] lemma cyclicSuccEquiv_symm_apply (i : Fin m) :
    (cyclicSuccEquiv hm).symm i = cyclicPred hm i := rfl

@[simp] lemma cyclicSucc_zero : cyclicSucc hm ⟨0, hm⟩ = ⟨1 % m, Nat.mod_lt 1 hm⟩ := by ext; simp

@[simp] lemma cyclicPred_zero :
    cyclicPred hm ⟨0, hm⟩ = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  ext; simp [Nat.mod_eq_of_lt (Nat.sub_lt hm Nat.one_pos)]

@[simp] lemma cyclicSucc_last :
    cyclicSucc hm ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = ⟨0, hm⟩ := by
  ext; simp [Nat.sub_add_cancel hm]

/-- Telescoping sum around a cyclic index: `∑ i, (g (cyclicSucc hm i) - g i) = 0`. -/
theorem sum_sub_cyclicSucc {R : Type*} [AddCommGroup R] (g : Fin m → R) :
    ∑ i : Fin m, (g (cyclicSucc hm i) - g i) = 0 := by
  rw [Finset.sum_sub_distrib]
  change ∑ i : Fin m, g (cyclicSuccEquiv hm i) - ∑ i : Fin m, g i = 0
  rw [Equiv.sum_comp (cyclicSuccEquiv hm) g, sub_self]

/-- The cyclic subword of length `len` starting at index `i` modulo `m`. -/
def cyclicSubwordFinset (i len : ℕ) : Finset (Fin m) :=
  (Finset.range len).image (fun k ↦ ⟨(i + k) % m, Nat.mod_lt _ hm⟩)

lemma cyclicSubwordFinset_def (i len : ℕ) :
    cyclicSubwordFinset hm i len =
      (Finset.range len).image (fun k ↦ ⟨(i + k) % m, Nat.mod_lt _ hm⟩) := rfl

@[simp] lemma cyclicSubwordFinset_zero (i : ℕ) : cyclicSubwordFinset hm i 0 = ∅ := rfl

lemma mem_cyclicSubwordFinset {i len : ℕ} {x : Fin m} :
    x ∈ cyclicSubwordFinset hm i len ↔ ∃ k < len, (i + k) % m = x.val := by
  simp [cyclicSubwordFinset, Fin.ext_iff]

private lemma eq_of_add_mod_eq {i a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (i + a) % m = (i + b) % m) : a = b := by
  have hi : i % m < m := Nat.mod_lt i (by omega)
  have h1 : (i % m + a) % m = (i % m + b) % m := by rw [Nat.mod_add_mod, h, ← Nat.mod_add_mod]
  have hred : ∀ x < m, (i % m + x) % m = if i % m + x < m then i % m + x else i % m + x - m :=
    fun x hx ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · calc (i % m + x) % m = ((i % m + x - m) + m) % m := by congr 1; omega
          _ = i % m + x - m := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hred a ha, hred b hb] at h1; split_ifs at h1 <;> omega

/-- A cyclic subword of length `len ≤ m` has cardinality `len`. -/
theorem card_cyclicSubwordFinset (i len : ℕ) (hlen : len ≤ m) :
    (cyclicSubwordFinset hm i len).card = len := by
  rw [cyclicSubwordFinset_def, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq; simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact eq_of_add_mod_eq (lt_of_lt_of_le ha hlen) (lt_of_lt_of_le hb hlen) (congrArg Fin.val heq)

/-- Adjacent cyclic subwords of combined length `len₁ + len₂ ≤ m` are disjoint. -/
theorem disjoint_cyclicSubwordFinset (i len₁ len₂ : ℕ) (hlen : len₁ + len₂ ≤ m) :
    Disjoint (cyclicSubwordFinset hm i len₁) (cyclicSubwordFinset hm (i + len₁) len₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂; rw [mem_cyclicSubwordFinset] at hx₁ hx₂
  rcases hx₁ with ⟨k₁, hk₁, heq₁⟩; rcases hx₂ with ⟨k₂, hk₂, heq₂⟩
  have := eq_of_add_mod_eq (m := m) (i := i) (a := k₁) (b := len₁ + k₂) (by omega) (by omega)
    (by rw [heq₁, ← heq₂, add_assoc]); omega

/-- A cyclic subword of length `len₁ + len₂` splits into two contiguous cyclic subwords. -/
theorem cyclicSubwordFinset_add (i len₁ len₂ : ℕ) :
    cyclicSubwordFinset hm i (len₁ + len₂) =
      cyclicSubwordFinset hm i len₁ ∪ cyclicSubwordFinset hm (i + len₁) len₂ := by
  ext x; simp only [Finset.mem_union, mem_cyclicSubwordFinset]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ if hk₁ : k < len₁ then Or.inl ⟨k, hk₁, heq⟩
    else Or.inr ⟨k - len₁, by omega, by simpa [show i + len₁ + (k - len₁) = i + k by omega]⟩,
    fun h ↦ h.elim (fun ⟨k, hk, heq⟩ ↦ ⟨k, by omega, heq⟩)
      fun ⟨k, hk, heq⟩ ↦ ⟨len₁ + k, by omega, by simpa [add_assoc] using heq⟩⟩

/-- A cyclic subword of full length `m` covers `Finset.univ`. -/
theorem cyclicSubwordFinset_eq_univ (i : ℕ) : cyclicSubwordFinset hm i m = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [card_cyclicSubwordFinset hm i m le_rfl, Fintype.card_fin])

/-- Mountain count of `f` on the cyclic subword starting at `i` of length `len`. -/
def MVAssignment.subwordMountainCount (f : MVAssignment (Fin m)) (i len : ℕ) : ℕ :=
  f.mountainCountOn (cyclicSubwordFinset hm i len)

/-- Valley count of `f` on the cyclic subword starting at `i` of length `len`. -/
def MVAssignment.subwordValleyCount (f : MVAssignment (Fin m)) (i len : ℕ) : ℕ :=
  f.valleyCountOn (cyclicSubwordFinset hm i len)

/-- MV difference `M - V` of `f` on the cyclic subword starting at `i` of length `len`. -/
def MVAssignment.subwordMVDiff (f : MVAssignment (Fin m)) (i len : ℕ) : ℤ :=
  f.mvDiffOn (cyclicSubwordFinset hm i len)

@[simp] lemma MVAssignment.subwordMountainCount_flip (f : MVAssignment (Fin m)) (i len : ℕ) :
    (MVAssignment.flip f).subwordMountainCount hm i len = f.subwordValleyCount hm i len :=
  f.mountainCountOn_flip _

@[simp] lemma MVAssignment.subwordValleyCount_flip (f : MVAssignment (Fin m)) (i len : ℕ) :
    (MVAssignment.flip f).subwordValleyCount hm i len = f.subwordMountainCount hm i len :=
  f.valleyCountOn_flip _

@[simp] lemma MVAssignment.subwordMVDiff_flip (f : MVAssignment (Fin m)) (i len : ℕ) :
    (MVAssignment.flip f).subwordMVDiff hm i len = -f.subwordMVDiff hm i len := f.mvDiffOn_flip _

lemma MVAssignment.subwordMountainCount_add (f : MVAssignment (Fin m)) (i len₁ len₂ : ℕ)
    (hlen : len₁ + len₂ ≤ m) : f.subwordMountainCount hm i (len₁ + len₂) =
      f.subwordMountainCount hm i len₁ + f.subwordMountainCount hm (i + len₁) len₂ := by
  simpa [MVAssignment.subwordMountainCount, cyclicSubwordFinset_add] using
    f.mountainCountOn_union_of_disjoint (disjoint_cyclicSubwordFinset hm i len₁ len₂ hlen)

lemma MVAssignment.subwordValleyCount_add (f : MVAssignment (Fin m)) (i len₁ len₂ : ℕ)
    (hlen : len₁ + len₂ ≤ m) : f.subwordValleyCount hm i (len₁ + len₂) =
      f.subwordValleyCount hm i len₁ + f.subwordValleyCount hm (i + len₁) len₂ := by
  simpa [MVAssignment.subwordValleyCount, cyclicSubwordFinset_add] using
    f.valleyCountOn_union_of_disjoint (disjoint_cyclicSubwordFinset hm i len₁ len₂ hlen)

lemma MVAssignment.subwordMVDiff_add (f : MVAssignment (Fin m)) (i len₁ len₂ : ℕ)
    (hlen : len₁ + len₂ ≤ m) : f.subwordMVDiff hm i (len₁ + len₂) =
      f.subwordMVDiff hm i len₁ + f.subwordMVDiff hm (i + len₁) len₂ := by
  simpa [MVAssignment.subwordMVDiff, cyclicSubwordFinset_add] using
    f.mvDiffOn_union_of_disjoint (disjoint_cyclicSubwordFinset hm i len₁ len₂ hlen)

lemma MVAssignment.subwordMVDiff_full (f : MVAssignment (Fin m)) (i : ℕ) :
    f.subwordMVDiff hm i m = f.mvDiff := by
  simp [MVAssignment.subwordMVDiff, cyclicSubwordFinset_eq_univ, MVAssignment.mvDiff_def]

end CyclicIndexing

section AngleSequences

/-- A sequence of sector angles is positive if every angle is strictly positive. -/
def IsPositiveAngleSeq {R : Type*} [Zero R] [LT R] {m : ℕ} (α : Fin m → R) : Prop := ∀ i, 0 < α i

@[simp, grind =] lemma isPositiveAngleSeq_iff {R : Type*} [Zero R] [LT R] {m : ℕ}
    (α : Fin m → R) : IsPositiveAngleSeq α ↔ ∀ i, 0 < α i := Iff.rfl

section AddCommMonoidAngles
variable {R : Type*} [AddCommMonoid R] {m : ℕ}

/-- The total sum `∑ i, α i` of a finite sequence of sector angles. -/
def totalAngleSum (α : Fin m → R) : R := ∑ i, α i

/-- Sum of odd-numbered (1-based: `α₁, α₃, ...`, i.e., `Even (i : ℕ)`) sector angles. -/
def oddIndexAngleSum (α : Fin m → R) : R :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Even (i : ℕ)), α i

/-- Sum of even-numbered (1-based: `α₂, α₄, ...`, i.e., `Odd (i : ℕ)`) sector angles. -/
def evenIndexAngleSum (α : Fin m → R) : R :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd (i : ℕ)), α i

lemma totalAngleSum_def (α : Fin m → R) : totalAngleSum α = ∑ i, α i := rfl

lemma oddIndexAngleSum_def (α : Fin m → R) :
    oddIndexAngleSum α = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Even (i : ℕ)), α i := rfl

lemma evenIndexAngleSum_def (α : Fin m → R) :
    evenIndexAngleSum α = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd (i : ℕ)), α i := rfl

private lemma filter_odd_eq_filter_not_even (m : ℕ) :
    Finset.univ.filter (fun i : Fin m ↦ Odd (i : ℕ)) =
      Finset.univ.filter (fun i : Fin m ↦ ¬ Even (i : ℕ)) := by ext i; simp [Nat.not_even_iff_odd]

/-- The total angle sum decomposes into the odd-numbered and even-numbered sector sums. -/
theorem totalAngleSum_eq_oddIndexAngleSum_add_evenIndexAngleSum (α : Fin m → R) :
    totalAngleSum α = oddIndexAngleSum α + evenIndexAngleSum α := by
  rw [totalAngleSum_def, oddIndexAngleSum_def, evenIndexAngleSum_def, filter_odd_eq_filter_not_even]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ Even (i : ℕ)) α).symm

end AddCommMonoidAngles

section AddCommGroupAngles
variable {R : Type*} [AddCommGroup R] {m : ℕ}

/-- The alternating sum `∑ i, (-1)^i • α i` of a finite sequence of sector angles. -/
def alternatingAngleSum (α : Fin m → R) : R := ∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • α i

/-- The Kawasaki--Justin isometries condition: the alternating sum of sector angles vanishes. -/
def SatisfiesKawasaki (α : Fin m → R) : Prop := alternatingAngleSum α = 0

lemma alternatingAngleSum_def (α : Fin m → R) :
    alternatingAngleSum α = ∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • α i := rfl

@[simp, grind =] lemma satisfiesKawasaki_iff (α : Fin m → R) :
    SatisfiesKawasaki α ↔ alternatingAngleSum α = 0 := Iff.rfl

/-- The alternating angle sum equals `oddIndexAngleSum α - evenIndexAngleSum α`. -/
theorem alternatingAngleSum_eq_oddIndexAngleSum_sub_evenIndexAngleSum (α : Fin m → R) :
    alternatingAngleSum α = oddIndexAngleSum α - evenIndexAngleSum α := by
  rw [alternatingAngleSum_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ Even (i : ℕ)),
    ← filter_odd_eq_filter_not_even, sub_eq_add_neg, oddIndexAngleSum_def, evenIndexAngleSum_def,
    ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.neg_one_pow, one_zsmul])
    (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.neg_one_pow, neg_one_zsmul])

/-- Kawasaki--Justin holds iff the odd-numbered and even-numbered sector sums coincide. -/
theorem satisfiesKawasaki_iff_oddIndexAngleSum_eq_evenIndexAngleSum (α : Fin m → R) :
    SatisfiesKawasaki α ↔ oddIndexAngleSum α = evenIndexAngleSum α := by
  rw [satisfiesKawasaki_iff, alternatingAngleSum_eq_oddIndexAngleSum_sub_evenIndexAngleSum,
    sub_eq_zero]

/-- If `totalAngleSum α = 2 • c` (torsion-free `R`), Kawasaki holds iff `oddIndexAngleSum α = c`. -/
theorem satisfiesKawasaki_iff_oddIndexAngleSum_eq_of_totalAngleSum_eq_two_nsmul
    [IsAddTorsionFree R] {α : Fin m → R} {c : R} (htot : totalAngleSum α = 2 • c) :
    SatisfiesKawasaki α ↔ oddIndexAngleSum α = c := by
  rw [satisfiesKawasaki_iff_oddIndexAngleSum_eq_evenIndexAngleSum]
  have hsum := totalAngleSum_eq_oddIndexAngleSum_add_evenIndexAngleSum α; rw [htot] at hsum
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [← heq, ← two_nsmul] at hsum
    exact ((AddCommute.all _ _).nsmul_right_inj (by decide : (2 : ℕ) ≠ 0)).mp hsum.symm
  · rw [heq, two_nsmul] at hsum; exact heq.trans (add_left_cancel hsum.symm).symm

end AddCommGroupAngles

/-- A flat-sheet vertex angle sequence in degrees: positive sector angles summing to `360`. -/
def IsFlatSheetAngleSeq {m : ℕ} (α : Fin m → ℝ) : Prop :=
  IsPositiveAngleSeq α ∧ totalAngleSum α = 360

/-- A cone-vertex angle sequence in degrees: positive sector angles summing to `< 360`. -/
def IsConeAngleSeq {m : ℕ} (α : Fin m → ℝ) : Prop :=
  IsPositiveAngleSeq α ∧ totalAngleSum α < 360

@[simp, grind =] lemma isFlatSheetAngleSeq_iff {m : ℕ} (α : Fin m → ℝ) :
    IsFlatSheetAngleSeq α ↔ IsPositiveAngleSeq α ∧ totalAngleSum α = 360 := Iff.rfl

@[simp, grind =] lemma isConeAngleSeq_iff {m : ℕ} (α : Fin m → ℝ) :
    IsConeAngleSeq α ↔ IsPositiveAngleSeq α ∧ totalAngleSum α < 360 := Iff.rfl

/-- On a flat sheet (`∑ α = 360`), Kawasaki--Justin holds iff `oddIndexAngleSum α = 180`. -/
theorem satisfiesKawasaki_iff_oddIndexAngleSum_eq_180_of_isFlatSheetAngleSeq {m : ℕ}
    {α : Fin m → ℝ} (hflat : IsFlatSheetAngleSeq α) :
    SatisfiesKawasaki α ↔ oddIndexAngleSum α = 180 :=
  satisfiesKawasaki_iff_oddIndexAngleSum_eq_of_totalAngleSum_eq_two_nsmul
    (by rw [hflat.2]; norm_num : totalAngleSum α = 2 • (180 : ℝ))

/-- On a flat sheet (`∑ α = 360`), Kawasaki--Justin holds iff `evenIndexAngleSum α = 180`. -/
theorem satisfiesKawasaki_iff_evenIndexAngleSum_eq_180_of_isFlatSheetAngleSeq {m : ℕ}
    {α : Fin m → ℝ} (hflat : IsFlatSheetAngleSeq α) :
    SatisfiesKawasaki α ↔ evenIndexAngleSum α = 180 := by
  rw [satisfiesKawasaki_iff_oddIndexAngleSum_eq_evenIndexAngleSum]
  have hsum := totalAngleSum_eq_oddIndexAngleSum_add_evenIndexAngleSum α
  rw [hflat.2] at hsum; constructor <;> intro h <;> linarith

/-- On a cone (`∑ α < 360`) satisfying Kawasaki--Justin, `oddIndexAngleSum α < 180`. -/
theorem oddIndexAngleSum_lt_180_of_isConeAngleSeq_of_satisfiesKawasaki {m : ℕ} {α : Fin m → ℝ}
    (hcone : IsConeAngleSeq α) (hK : SatisfiesKawasaki α) : oddIndexAngleSum α < 180 := by
  have hsum := totalAngleSum_eq_oddIndexAngleSum_add_evenIndexAngleSum α
  have heq := (satisfiesKawasaki_iff_oddIndexAngleSum_eq_evenIndexAngleSum α).mp hK
  linarith [hcone.2]

end AngleSequences

section KawasakiAntWalk
variable {R : Type*} [AddCommGroup R]

/-- Cumulative alternating angular position of crease `i` along the folded paper. -/
def foldedCreasePos {m : ℕ} (α : Fin m → R) (i : Fin m) : R :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ)), (-1 : ℤ) ^ (j : ℕ) • α j

lemma foldedCreasePos_def {m : ℕ} (α : Fin m → R) (i : Fin m) :
    foldedCreasePos α i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ)), (-1 : ℤ) ^ (j : ℕ) • α j :=
  rfl

@[simp] lemma foldedCreasePos_zero {m : ℕ} (hm : 0 < m) (α : Fin m → R) :
    foldedCreasePos α ⟨0, hm⟩ = 0 := by simp [foldedCreasePos]

/-- Step recurrence for `foldedCreasePos` at non-wrapping indices `i + 1 < m`. -/
theorem foldedCreasePos_add_one {m : ℕ} (α : Fin m → R) {i : Fin m} (hi : (i : ℕ) + 1 < m) :
    foldedCreasePos α ⟨(i : ℕ) + 1, hi⟩ = foldedCreasePos α i + (-1 : ℤ) ^ (i : ℕ) • α i := by
  have hset : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ))) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [foldedCreasePos_def, hset, Finset.sum_insert (by simp), ← foldedCreasePos_def, add_comm]

/-- Under `SatisfiesKawasaki α`, `foldedCreasePos α` satisfies the cyclic alternating recurrence. -/
theorem foldedCreasePos_cyclicSucc_sub {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R}
    (hK : SatisfiesKawasaki α) (i : Fin (2 * n)) :
    foldedCreasePos α (cyclicSucc (by omega) i) - foldedCreasePos α i =
      (-1 : ℤ) ^ (i : ℕ) • α i := by
  by_cases hlast : (i : ℕ) + 1 < 2 * n
  · rw [show cyclicSucc (by omega) i = ⟨(i : ℕ) + 1, hlast⟩ from Fin.ext (Nat.mod_eq_of_lt hlast),
      foldedCreasePos_add_one α hlast, add_sub_cancel_left]
  · have hi : (i : ℕ) = 2 * n - 1 := by have := i.isLt; omega
    have hsucc : cyclicSucc (by omega) i = ⟨0, by omega⟩ := Fin.ext <| by
      change (i.val + 1) % (2 * n) = 0; rw [hi, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
    have hset : insert i (Finset.univ.filter (fun j : Fin (2 * n) ↦ (j : ℕ) < (i : ℕ))) =
        Finset.univ := by
      ext j; have := j.isLt; simp [Fin.ext_iff]; omega
    have htot : (-1 : ℤ) ^ (i : ℕ) • α i + foldedCreasePos α i = 0 := by
      have hK' : alternatingAngleSum α = 0 := hK
      rwa [alternatingAngleSum_def, ← hset, Finset.sum_insert (by simp)] at hK'
    rw [hsucc, foldedCreasePos_zero, zero_sub]; exact (eq_neg_of_add_eq_zero_left htot).symm

/-- `pos` is a closed ant-walk position function for `α` with initial travel direction `s₀`. -/
def IsAntWalkPosition {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) (s₀ : CreaseSign)
    (pos : Fin (2 * n) → R) : Prop :=
  ∀ i : Fin (2 * n), pos (cyclicSucc (by omega) i) - pos i =
    (s₀.toInt * (-1 : ℤ) ^ (i : ℕ)) • α i

@[simp, grind =] lemma isAntWalkPosition_iff {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (s₀ : CreaseSign) (pos : Fin (2 * n) → R) :
    IsAntWalkPosition hn α s₀ pos ↔ ∀ i : Fin (2 * n),
      pos (cyclicSucc (by omega) i) - pos i = (s₀.toInt * (-1 : ℤ) ^ (i : ℕ)) • α i := Iff.rfl

/-- An even-degree vertex angle sequence is locally flat-foldable if it admits a closed ant walk. -/
def IsLocallyFlatFoldable {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) : Prop :=
  ∃ (s₀ : CreaseSign) (pos : Fin (2 * n) → R), IsAntWalkPosition hn α s₀ pos

@[simp, grind =] lemma isLocallyFlatFoldable_iff {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) :
    IsLocallyFlatFoldable hn α ↔
      ∃ (s₀ : CreaseSign) (pos : Fin (2 * n) → R), IsAntWalkPosition hn α s₀ pos := Iff.rfl

/-- Under Kawasaki--Justin, `foldedCreasePos α` is an ant-walk position with sign `.mountain`. -/
theorem isAntWalkPosition_foldedCreasePos {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R}
    (hK : SatisfiesKawasaki α) : IsAntWalkPosition hn α .mountain (foldedCreasePos α) := fun i ↦ by
  simpa using foldedCreasePos_cyclicSucc_sub hn hK i

/-- **Kawasaki--Justin Theorem**: local flat-foldability iff `SatisfiesKawasaki`. -/
theorem isLocallyFlatFoldable_iff_satisfiesKawasaki {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) :
    IsLocallyFlatFoldable hn α ↔ SatisfiesKawasaki α := by
  refine ⟨fun ⟨s₀, pos, hpos⟩ ↦ ?_,
    fun hK ↦ ⟨.mountain, foldedCreasePos α, isAntWalkPosition_foldedCreasePos hn hK⟩⟩
  have hsum : ∑ i : Fin (2 * n), (s₀.toInt * (-1 : ℤ) ^ (i : ℕ)) • α i = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ (hpos i).symm).trans (sum_sub_cyclicSucc (by omega) pos)
  cases s₀
  · simpa [satisfiesKawasaki_iff, alternatingAngleSum_def] using hsum
  · exact neg_eq_zero.mp (by rw [alternatingAngleSum_def, ← Finset.sum_neg_distrib]
                             simpa [mul_zsmul] using hsum)

/-- A constant sequence of `2 * n` sector angles has alternating sum `0`. -/
theorem alternatingAngleSum_const_zero (n : ℕ) (c : R) :
    alternatingAngleSum (fun _ : Fin (2 * n) ↦ c) = 0 := by
  rw [alternatingAngleSum_eq_oddIndexAngleSum_sub_evenIndexAngleSum,
    oddIndexAngleSum_def, evenIndexAngleSum_def, Finset.sum_const, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun i : Fin (2 * n) ↦ Even (i : ℕ))).card =
      (Finset.univ.filter (fun i : Fin (2 * n) ↦ Odd (i : ℕ))).card :=
    Finset.card_bij
      (fun i hi ↦ ⟨i.val + 1, by rcases (Finset.mem_filter.mp hi).2 with ⟨k, hk⟩; omega⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.add_one⟩)
      (fun _ _ _ _ heq ↦ Fin.ext <| by have h1 := congrArg Fin.val heq; dsimp at h1; omega)
      (fun j hj ↦ by rcases (Finset.mem_filter.mp hj).2 with ⟨k, hk⟩
                     exact ⟨⟨2 * k, by omega⟩, by simp, by ext; simp [hk]⟩)
  rw [hcard, sub_self]

/-- An even-degree sequence constant `= c` except `α i₀ ≠ c` cannot satisfy Kawasaki--Justin. -/
theorem not_satisfiesKawasaki_of_unique_ne {n : ℕ} {α : Fin (2 * n) → R} {i₀ : Fin (2 * n)}
    {c : R} (heq : ∀ j, j ≠ i₀ → α j = c) (hne : α i₀ ≠ c) : ¬ SatisfiesKawasaki α := by
  intro hK
  have hdiff : alternatingAngleSum α - alternatingAngleSum (fun _ : Fin (2 * n) ↦ c) =
      (-1 : ℤ) ^ (i₀ : ℕ) • (α i₀ - c) := by
    rw [alternatingAngleSum_def, alternatingAngleSum_def, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [heq j hj, sub_self])
        (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀), zsmul_sub]
  rw [hK, alternatingAngleSum_const_zero, sub_zero] at hdiff
  rcases Nat.even_or_odd (i₀ : ℕ) with h | h
  · rw [h.neg_one_pow, one_zsmul] at hdiff; exact hne (sub_eq_zero.mp hdiff.symm)
  · rw [h.neg_one_pow, neg_one_zsmul, eq_comm, neg_eq_zero] at hdiff
    exact hne (sub_eq_zero.mp hdiff)

/-- An even-degree sequence constant `= c` except `α i₀ > c` cannot satisfy Kawasaki--Justin. -/
theorem not_satisfiesKawasaki_of_unique_gt [Preorder R] {n : ℕ} {α : Fin (2 * n) → R}
    {i₀ : Fin (2 * n)} {c : R} (heq : ∀ j, j ≠ i₀ → α j = c) (hgt : c < α i₀) :
    ¬ SatisfiesKawasaki α := not_satisfiesKawasaki_of_unique_ne heq (ne_of_gt hgt)

private lemma isPositiveAngleSeq_vec4 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : IsPositiveAngleSeq ![a, b, c, d] :=
  fun i ↦ match i with | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb | ⟨2, _⟩ => hc | ⟨3, _⟩ => hd

/-- Positive witness for `IsFlatSheetAngleSeq`, `SatisfiesKawasaki`, and `IsLocallyFlatFoldable`. -/
theorem exists_flatSheet_kawasaki_witness :
    ∃ α : Fin 4 → ℝ,
      IsFlatSheetAngleSeq α ∧ SatisfiesKawasaki α ∧ IsLocallyFlatFoldable (by omega : 0 < 2) α := by
  have hK : SatisfiesKawasaki (![90, 90, 90, 90] : Fin 4 → ℝ) := by
    simp [SatisfiesKawasaki, alternatingAngleSum, Fin.sum_univ_four]; norm_num
  exact ⟨![90, 90, 90, 90], ⟨isPositiveAngleSeq_vec4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), by simp [totalAngleSum, Fin.sum_univ_four]; norm_num⟩,
    hK, (isLocallyFlatFoldable_iff_satisfiesKawasaki _ _).mpr hK⟩

/-- Negative witness for `SatisfiesKawasaki` and `IsLocallyFlatFoldable` on `Fin 4 → ℝ`. -/
theorem exists_flatSheet_not_kawasaki_witness :
    ∃ α : Fin 4 → ℝ, IsFlatSheetAngleSeq α ∧ ¬ SatisfiesKawasaki α ∧
      ¬ IsLocallyFlatFoldable (by omega : 0 < 2) α := by
  have hK : ¬ SatisfiesKawasaki (![100, 90, 90, 80] : Fin 4 → ℝ) := by
    simp [SatisfiesKawasaki, alternatingAngleSum, Fin.sum_univ_four]; norm_num
  exact ⟨![100, 90, 90, 80], ⟨isPositiveAngleSeq_vec4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), by simp [totalAngleSum, Fin.sum_univ_four]; norm_num⟩,
    hK, fun h ↦ hK ((isLocallyFlatFoldable_iff_satisfiesKawasaki _ _).mp h)⟩

/-- Positive witness for `IsConeAngleSeq` and `SatisfiesKawasaki` on `Fin 4 → ℝ`. -/
theorem exists_cone_kawasaki_witness :
    ∃ α : Fin 4 → ℝ, IsConeAngleSeq α ∧ SatisfiesKawasaki α :=
  ⟨![60, 60, 60, 60], ⟨isPositiveAngleSeq_vec4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), by simp [totalAngleSum, Fin.sum_univ_four]; norm_num⟩,
    by simp [SatisfiesKawasaki, alternatingAngleSum, Fin.sum_univ_four]; norm_num⟩

end KawasakiAntWalk

section IntervalCrossing
variable {α : Type*} [LinearOrder α]

/-- Two unordered intervals `[min a b, max a b]` and `[min c d, max c d]` cross (interleave). -/
def IntervalsCross (a b c d : α) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
    (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

@[grind =] lemma intervalsCross_iff (a b c d : α) :
    IntervalsCross a b c d ↔
      (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
        (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b) := Iff.rfl

/-- Decidability of `IntervalsCross` in any linear order. -/
instance instDecidableIntervalsCross (a b c d : α) : Decidable (IntervalsCross a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

lemma intervalsCross_symm {a b c d : α} (h : IntervalsCross a b c d) :
    IntervalsCross c d a b := h.symm

lemma intervalsCross_comm_left (a b c d : α) :
    IntervalsCross a b c d ↔ IntervalsCross b a c d := by
  simp [intervalsCross_iff, min_comm a b, max_comm a b]

lemma intervalsCross_comm_right (a b c d : α) :
    IntervalsCross a b c d ↔ IntervalsCross a b d c := by
  simp [intervalsCross_iff, min_comm c d, max_comm c d]

@[simp] lemma not_intervalsCross_self (a b : α) : ¬ IntervalsCross a b a b := by
  simp [IntervalsCross]

/-- Strictly monotone maps preserve and reflect `IntervalsCross`. -/
theorem intervalsCross_map_iff {β : Type*} [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (a b c d : α) : IntervalsCross (f a) (f b) (f c) (f d) ↔ IntervalsCross a b c d := by
  simp only [intervalsCross_iff, ← hf.monotone.map_min, ← hf.monotone.map_max, hf.lt_iff_lt]

/-- Strictly antitone maps (such as `Fin.rev`) preserve and reflect `IntervalsCross`. -/
theorem intervalsCross_anti_iff {β : Type*} [LinearOrder β] {f : α → β} (hf : StrictAnti f)
    (a b c d : α) : IntervalsCross (f a) (f b) (f c) (f d) ↔ IntervalsCross a b c d := by
  simp only [intervalsCross_iff, ← hf.antitone.map_max, ← hf.antitone.map_min, hf.lt_iff_gt]; tauto

/-- Positive witness for `IntervalsCross` on `ℕ`. -/
theorem exists_intervalsCross_nat : ∃ a b c d : ℕ, IntervalsCross a b c d := ⟨0, 2, 1, 3, by decide⟩

/-- Negative witness for `IntervalsCross` on `ℕ`. -/
theorem exists_not_intervalsCross_nat : ∃ a b c d : ℕ, ¬ IntervalsCross a b c d :=
  ⟨0, 3, 1, 2, by decide⟩

end IntervalCrossing
end OrigamiFlatFold
