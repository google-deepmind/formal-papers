module

public import PaperLib.Combinatorics.Design.FlorentineArray.Basic
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Combinatorics.Design.FlorentineArray.Bounds
import Mathlib.Tactic

/-!
# Concrete Florentine Arrays, Shift Tightness, and Small-Order Evaluations

Concrete witnesses, sharpness constructions, and small-order evaluations accompanying
`PaperLib.FlorentineArray` (`PaperLib/Combinatorics/Design/FlorentineArray/{Basic,Bounds}.lean`):

1. **Explicit order-`6` and order-`7` Florentine arrays**:
   - `PaperLib.FlorentineArray.florentineSixBySix`,
     `PaperLib.FlorentineArray.florentineSixBySix_apply`, and
     `PaperLib.FlorentineArray.isFlorentineArray_florentineSixBySix`: explicit $6 \times 6$
     Florentine square over `Fin 6`, together with `PaperLib.FlorentineArray.florentineMaxRows_six`
     ($F(6) = 6$).
   - `PaperLib.FlorentineArray.florentineSixBySeven`,
     `PaperLib.FlorentineArray.florentineSixBySeven_apply`, and
     `PaperLib.FlorentineArray.isFlorentineArray_florentineSixBySeven`: explicit $6 \times 7$
     Florentine array over `Fin 7`.
2. **Tightness of the modular shift coincidence bound**:
   - `PaperLib.FlorentineArray.florentineSixBySixZMod`,
     `PaperLib.FlorentineArray.florentineSixBySixZMod_apply`,
     `PaperLib.FlorentineArray.isFlorentineArray_florentineSixBySixZMod`,
     `PaperLib.FlorentineArray.numEqShiftFinset_florentineSixBySixZMod`
     ($\mathcal{N}^2_{(0, 1)} = \{3, 5\}$),
     `PaperLib.FlorentineArray.card_numEqShiftFinset_florentineSixBySixZMod`
     ($|\mathcal{N}^2_{(0, 1)}| = 2$), and
     `PaperLib.FlorentineArray.exists_tight_numEqShiftFinset`.
3. **Small-order evaluations and order-`3` shift coincidence**:
   - `PaperLib.FlorentineArray.florentineMaxRows_two` ($F(2) = 2$),
     `PaperLib.FlorentineArray.florentineMaxRows_three` ($F(3) = 2$), and
     `PaperLib.FlorentineArray.card_numEqShiftFinset_three_eq_one`: every $m \times 3$ Florentine
     array over `ZMod 3` satisfies $|\mathcal{N}^l_{(i, j)}| = 1$ for all $i \neq j$ and
     $l \in \mathbb{Z}/3\mathbb{Z}$.
   - Prime-predecessor Florentine squares: `PaperLib.FlorentineArray.florentineMaxRows_four`
     ($F(4) = 4$), `PaperLib.FlorentineArray.florentineMaxRows_ten` ($F(10) = 10$),
     `PaperLib.FlorentineArray.florentineMaxRows_twelve` ($F(12) = 12$),
     `PaperLib.FlorentineArray.florentineMaxRows_sixteen` ($F(16) = 16$),
     `PaperLib.FlorentineArray.florentineMaxRows_eighteen` ($F(18) = 18$),
     `PaperLib.FlorentineArray.florentineMaxRows_twentyTwo` ($F(22) = 22$),
     `PaperLib.FlorentineArray.florentineMaxRows_twentyEight` ($F(28) = 28$), and
     `PaperLib.FlorentineArray.florentineMaxRows_thirty` ($F(30) = 30$).

## Main definitions

* `PaperLib.FlorentineArray.florentineSixBySix`: explicit $6 \times 6$ Florentine square over
  `Fin 6`.
* `PaperLib.FlorentineArray.florentineSixBySeven`: explicit $6 \times 7$ Florentine array over
  `Fin 7`.
* `PaperLib.FlorentineArray.florentineSixBySixZMod`: the explicit $6 \times 6$ Florentine square
  viewed with entries in `ZMod 6`.

## Main results

* `PaperLib.FlorentineArray.florentineSixBySix_apply`,
  `PaperLib.FlorentineArray.florentineSixBySix_zero`,
  `PaperLib.FlorentineArray.isFlorentineArray_florentineSixBySix`,
  `PaperLib.FlorentineArray.florentineMaxRows_six`: explicit $6 \times 6$ Florentine square
  verification and $F(6) = 6$.
* `PaperLib.FlorentineArray.florentineSixBySeven_apply`,
  `PaperLib.FlorentineArray.florentineSixBySeven_three`,
  `PaperLib.FlorentineArray.isFlorentineArray_florentineSixBySeven`: explicit $6 \times 7$
  Florentine array evaluation and verification.
* `PaperLib.FlorentineArray.florentineSixBySixZMod_apply`,
  `PaperLib.FlorentineArray.florentineSixBySixZMod_zero`,
  `PaperLib.FlorentineArray.isFlorentineArray_florentineSixBySixZMod`,
  `PaperLib.FlorentineArray.numEqShiftFinset_florentineSixBySixZMod`,
  `PaperLib.FlorentineArray.card_numEqShiftFinset_florentineSixBySixZMod`,
  `PaperLib.FlorentineArray.exists_tight_numEqShiftFinset`: modular shift coincidence tightness
  witness.
* `PaperLib.FlorentineArray.florentineMaxRows_two`,
  `PaperLib.FlorentineArray.florentineMaxRows_three`,
  `PaperLib.FlorentineArray.card_numEqShiftFinset_three_eq_one`: exact order-`2` and order-`3`
  results.
* `PaperLib.FlorentineArray.florentineMaxRows_four`,
  `PaperLib.FlorentineArray.florentineMaxRows_ten`,
  `PaperLib.FlorentineArray.florentineMaxRows_twelve`,
  `PaperLib.FlorentineArray.florentineMaxRows_sixteen`,
  `PaperLib.FlorentineArray.florentineMaxRows_eighteen`,
  `PaperLib.FlorentineArray.florentineMaxRows_twentyTwo`,
  `PaperLib.FlorentineArray.florentineMaxRows_twentyEight`,
  `PaperLib.FlorentineArray.florentineMaxRows_thirty`: prime-predecessor Florentine squares.

## References

* H. Taylor, *Florentine rows or left-right shifted permutation matrices with cross-correlation
  values ≤ 1*, Discrete Mathematics (1991). doi:10.1016/0012-365x(91)90259-5
* H.-Y. Song, *The existence of circular Florentine arrays*, Computers & Mathematics with
  Applications (2000). doi:10.1016/s0898-1221(00)00104-8
* T. Etzion, S. W. Golomb, and H. Taylor, *Tuscan-$K$ squares*, Advances in Applied Mathematics
  **10** (1989), 164–174. doi:10.1016/0196-8858(89)90009-2
* C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman
  and Hall/CRC, Boca Raton, FL, 2006. doi:10.1201/9781420010541
* Dan Zhang, Staal A. Vinterbo, *A New Family of Perfect Polyphase Sequences with Low
  Cross-Correlation*, arXiv:2308.04837 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FlorentineArray

/-! ### Boolean Verification Helper for Concrete Arrays -/

section CheckHelper

private def checkRowsInjBool {m n : ℕ} (C : Fin m → Fin n → Fin n) : Bool :=
  (List.finRange m).all fun i ↦
    (List.finRange n).all fun c₁ ↦
      (List.finRange n).all fun c₂ ↦
        !(C i c₁ == C i c₂) || (c₁ == c₂)

private def checkTuscanPairsBool {m n : ℕ} (C : Fin m → Fin n → Fin n) : Bool :=
  (List.finRange m).all fun i₁ ↦
    (List.finRange m).all fun i₂ ↦
      (List.finRange n).all fun c₁ ↦
        (List.finRange n).all fun c₂ ↦
          (List.finRange n).all fun t ↦
            if h : 1 ≤ t.val ∧ c₁.val + t.val < n ∧ c₂.val + t.val < n then
              !(C i₁ c₁ == C i₂ c₂ &&
                C i₁ ⟨c₁.val + t.val, h.2.1⟩ == C i₂ ⟨c₂.val + t.val, h.2.2⟩) || (i₁ == i₂)
            else true

private lemma isFlorentineArray_of_checkBool {m n : ℕ} {C : Fin m → Fin n → Fin n}
    (hrows : checkRowsInjBool C = true) (hpairs : checkTuscanPairsBool C = true) :
    IsFlorentineArray C := by
  rw [isFlorentineArray_iff]
  refine ⟨fun i ↦ ?_, fun i₁ i₂ c₁ c₂ t ht h₁ h₂ ha hb ↦ ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun c₁ c₂ hc ↦ ?_, rfl⟩
    have h1 := List.all_eq_true.mp hrows i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 c₁ (List.mem_finRange c₁)
    have h3 := List.all_eq_true.mp h2 c₂ (List.mem_finRange c₂)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at h3
    rcases h3 with hne | heq
    · exact absurd hc hne
    · exact heq
  · have ht_lt : t < n := by omega
    let tFin : Fin n := ⟨t, ht_lt⟩
    have h1 := List.all_eq_true.mp hpairs i₁ (List.mem_finRange i₁)
    have h2 := List.all_eq_true.mp h1 i₂ (List.mem_finRange i₂)
    have h3 := List.all_eq_true.mp h2 c₁ (List.mem_finRange c₁)
    have h4 := List.all_eq_true.mp h3 c₂ (List.mem_finRange c₂)
    have h5 := List.all_eq_true.mp h4 tFin (List.mem_finRange tFin)
    split_ifs at h5 with hcond
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, beq_iff_eq] at h5
      rcases h5 with (hne | hne) | heq
      · exact absurd ha hne
      · exact absurd hb hne
      · exact heq
    · exact absurd ⟨ht, h₁, h₂⟩ hcond

end CheckHelper

/-! ### Explicit $6 \times 6$ and $6 \times 7$ Florentine Arrays -/

section ExplicitSixSeven

private def baseSix : Fin 6 → Fin 6 := ![0, 2, 1, 4, 5, 3]

/-- Explicit $6 \times 6$ cyclic-shift Florentine square over `Fin 6`. -/
def florentineSixBySix : Fin 6 → Fin 6 → Fin 6 :=
  fun i j ↦ i + baseSix j

/-- Pointwise evaluation formula for `PaperLib.FlorentineArray.florentineSixBySix`. -/
theorem florentineSixBySix_apply (i j : Fin 6) :
    florentineSixBySix i j = i + (![0, 2, 1, 4, 5, 3] : Fin 6 → Fin 6) j := by
  rfl

/-- Zero-row specialization `florentineSixBySix 0 j = baseSix j`. -/
@[simp]
theorem florentineSixBySix_zero (j : Fin 6) :
    florentineSixBySix 0 j = (![0, 2, 1, 4, 5, 3] : Fin 6 → Fin 6) j := by
  simp [florentineSixBySix_apply]

/-- `PaperLib.FlorentineArray.florentineSixBySix` is a Florentine array (and square). -/
theorem isFlorentineArray_florentineSixBySix : IsFlorentineArray florentineSixBySix :=
  isFlorentineArray_of_checkBool (by decide) (by decide)

/-- `F(6) = 6`. -/
theorem florentineMaxRows_six : florentineMaxRows 6 = 6 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 7)

/-- Explicit $6 \times 7$ Florentine array over `Fin 7`. -/
def florentineSixBySeven : Fin 6 → Fin 7 → Fin 7 :=
  ![ ![1, 2, 3, 4, 5, 6, 0],
     ![2, 5, 0, 4, 3, 1, 6],
     ![3, 0, 1, 4, 6, 5, 2],
     ![5, 3, 6, 4, 0, 2, 1],
     ![6, 1, 5, 4, 2, 0, 3],
     ![0, 6, 2, 4, 1, 3, 5] ]

/-- Pointwise evaluation formula for `PaperLib.FlorentineArray.florentineSixBySeven`. -/
theorem florentineSixBySeven_apply (i : Fin 6) (j : Fin 7) :
    florentineSixBySeven i j =
      (![ ![1, 2, 3, 4, 5, 6, 0],
          ![2, 5, 0, 4, 3, 1, 6],
          ![3, 0, 1, 4, 6, 5, 2],
          ![5, 3, 6, 4, 0, 2, 1],
          ![6, 1, 5, 4, 2, 0, 3],
          ![0, 6, 2, 4, 1, 3, 5] ] : Fin 6 → Fin 7 → Fin 7) i j := by
  rfl

/-- Center-column specialization `florentineSixBySeven i 3 = 4`. -/
@[simp]
theorem florentineSixBySeven_three (i : Fin 6) : florentineSixBySeven i 3 = 4 := by
  fin_cases i <;> decide

/-- `PaperLib.FlorentineArray.florentineSixBySeven` is a $6 \times 7$ Florentine array. -/
theorem isFlorentineArray_florentineSixBySeven : IsFlorentineArray florentineSixBySeven :=
  isFlorentineArray_of_checkBool (by decide) (by decide)

end ExplicitSixSeven

/-! ### Tightness of the Modular Shift Coincidence Bound -/

section ShiftTightness

/-- The explicit $6 \times 6$ Florentine square viewed with entries in `ZMod 6`. -/
def florentineSixBySixZMod : Fin 6 → Fin 6 → ZMod 6 :=
  fun i j ↦ ((florentineSixBySix i j).val : ZMod 6)

/-- Pointwise evaluation formula for `PaperLib.FlorentineArray.florentineSixBySixZMod`. -/
theorem florentineSixBySixZMod_apply (i j : Fin 6) :
    florentineSixBySixZMod i j = ((florentineSixBySix i j).val : ZMod 6) := by
  rfl

/-- Zero-row specialization of `PaperLib.FlorentineArray.florentineSixBySixZMod`. -/
@[simp]
theorem florentineSixBySixZMod_zero (j : Fin 6) :
    florentineSixBySixZMod 0 j =
      (((![0, 2, 1, 4, 5, 3] : Fin 6 → Fin 6) j).val : ZMod 6) := by
  simp [florentineSixBySixZMod_apply]

/-- `PaperLib.FlorentineArray.florentineSixBySixZMod` is a Florentine array over `ZMod 6`. -/
theorem isFlorentineArray_florentineSixBySixZMod : IsFlorentineArray florentineSixBySixZMod := by
  have heq : florentineSixBySixZMod =
      fun i j ↦ (zmodEquivFin 6).symm (florentineSixBySix i j) := by
    ext i j
    simp only [florentineSixBySixZMod_apply, zmodEquivFin_symm_apply]
  rw [heq]
  exact isFlorentineArray_florentineSixBySix.congr_symm (zmodEquivFin 6).symm

/-- For rows `0` and `1` and shift `2` in `PaperLib.FlorentineArray.florentineSixBySixZMod`,
$\mathcal{N}^2_{(0, 1)} = \{3, 5\}$. -/
theorem numEqShiftFinset_florentineSixBySixZMod :
    numEqShiftFinset florentineSixBySixZMod 0 1 2 = ({3, 5} : Finset (ZMod 6)) := by
  ext t
  rw [mem_numEqShiftFinset, rowZMod_apply, rowZMod_apply, Finset.mem_insert, Finset.mem_singleton,
    ← (ZMod.val_injective 6).eq_iff, ← (ZMod.val_injective 6).eq_iff,
    ← (ZMod.val_injective 6).eq_iff]
  fin_cases t <;>
    simp only [florentineSixBySixZMod_apply, florentineSixBySix_apply] <;>
    decide

/-- $|\mathcal{N}^2_{(0, 1)}| = 2$ for `PaperLib.FlorentineArray.florentineSixBySixZMod`. -/
theorem card_numEqShiftFinset_florentineSixBySixZMod :
    (numEqShiftFinset florentineSixBySixZMod 0 1 2).card = 2 := by
  rw [numEqShiftFinset_florentineSixBySixZMod]
  exact Finset.card_pair (ne_of_apply_ne ZMod.val (by decide))

/-- The modular shift coincidence bound $|\mathcal{N}^l_{(i, j)}| \le 2$ is tight. -/
theorem exists_tight_numEqShiftFinset :
    ∃ (m n : ℕ) (_ : NeZero n) (C : Fin m → Fin n → ZMod n) (i j : Fin m) (l : ZMod n),
      IsFlorentineArray C ∧ i ≠ j ∧ (numEqShiftFinset C i j l).card = 2 :=
  ⟨6, 6, ⟨by decide⟩, florentineSixBySixZMod, 0, 1, 2,
    isFlorentineArray_florentineSixBySixZMod, by decide,
    card_numEqShiftFinset_florentineSixBySixZMod⟩

end ShiftTightness

/-! ### Exact Small Orders, Order-3 Shift Coincidence, and Prime-Predecessor Squares -/

section SmallOrders

/-- `F(2) = 2`. -/
theorem florentineMaxRows_two : florentineMaxRows 2 = 2 :=
  florentineMaxRows_pred_eq_of_prime Nat.prime_three

private def rowParityThree (a₀ a₁ : Fin 3) : Bool :=
  decide (a₁.val == (a₀.val + 1) % 3)

private def validOrderThreePairBool (a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3) : Bool :=
  a₀ != a₁ && a₀ != a₂ && a₁ != a₂ &&
  b₀ != b₁ && b₀ != b₂ && b₁ != b₂ &&
  !(a₀ == b₀ && a₁ == b₁) && !(a₀ == b₁ && a₁ == b₂) &&
  !(a₁ == b₀ && a₂ == b₁) && !(a₁ == b₁ && a₂ == b₂)

private lemma validOrderThreePairBool_of_florentine {m : ℕ} {C : Fin m → Fin 3 → Fin 3}
    (hC : IsFlorentineArray C) {i j : Fin m} (hij : i ≠ j) :
    validOrderThreePairBool (C i 0) (C i 1) (C i 2) (C j 0) (C j 1) (C j 2) = true := by
  rw [isFlorentineArray_iff] at hC
  have hinj₁ := (hC.1 i).injective
  have hinj₂ := (hC.1 j).injective
  have ha01 : C i 0 ≠ C i 1 := fun h ↦ absurd (hinj₁ h) (by decide)
  have ha02 : C i 0 ≠ C i 2 := fun h ↦ absurd (hinj₁ h) (by decide)
  have ha12 : C i 1 ≠ C i 2 := fun h ↦ absurd (hinj₁ h) (by decide)
  have hb01 : C j 0 ≠ C j 1 := fun h ↦ absurd (hinj₂ h) (by decide)
  have hb02 : C j 0 ≠ C j 2 := fun h ↦ absurd (hinj₂ h) (by decide)
  have hb12 : C j 1 ≠ C j 2 := fun h ↦ absurd (hinj₂ h) (by decide)
  have hp00 : ¬(C i 0 = C j 0 ∧ C i 1 = C j 1) := by
    rintro ⟨h0, h1⟩
    exact hij (hC.2 (i₁ := i) (i₂ := j) (c₁ := 0) (c₂ := 0) (t := 1)
      le_rfl (by decide) (by decide) h0 h1)
  have hp01 : ¬(C i 0 = C j 1 ∧ C i 1 = C j 2) := by
    rintro ⟨h0, h1⟩
    exact hij (hC.2 (i₁ := i) (i₂ := j) (c₁ := 0) (c₂ := 1) (t := 1)
      le_rfl (by decide) (by decide) h0 h1)
  have hp10 : ¬(C i 1 = C j 0 ∧ C i 2 = C j 1) := by
    rintro ⟨h0, h1⟩
    exact hij (hC.2 (i₁ := i) (i₂ := j) (c₁ := 1) (c₂ := 0) (t := 1)
      le_rfl (by decide) (by decide) h0 h1)
  have hp11 : ¬(C i 1 = C j 1 ∧ C i 2 = C j 2) := by
    rintro ⟨h0, h1⟩
    exact hij (hC.2 (i₁ := i) (i₂ := j) (c₁ := 1) (c₂ := 1) (t := 1)
      le_rfl (by decide) (by decide) h0 h1)
  simp only [validOrderThreePairBool, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, bne_iff_ne, beq_eq_false_iff_ne, ne_eq]
  tauto

private def checkOrderThreeParityBool : Bool :=
  (List.finRange 3).all fun a₀ ↦
    (List.finRange 3).all fun a₁ ↦
      (List.finRange 3).all fun a₂ ↦
        (List.finRange 3).all fun b₀ ↦
          (List.finRange 3).all fun b₁ ↦
            (List.finRange 3).all fun b₂ ↦
              if validOrderThreePairBool a₀ a₁ a₂ b₀ b₁ b₂ then
                rowParityThree a₀ a₁ != rowParityThree b₀ b₁
              else true

private lemma rowParityThree_ne_of_valid {a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3}
    (hv : validOrderThreePairBool a₀ a₁ a₂ b₀ b₁ b₂ = true) :
    rowParityThree a₀ a₁ ≠ rowParityThree b₀ b₁ := by
  have hok : checkOrderThreeParityBool = true := by decide
  have h1 := List.all_eq_true.mp hok a₀ (List.mem_finRange a₀)
  have h2 := List.all_eq_true.mp h1 a₁ (List.mem_finRange a₁)
  have h3 := List.all_eq_true.mp h2 a₂ (List.mem_finRange a₂)
  have h4 := List.all_eq_true.mp h3 b₀ (List.mem_finRange b₀)
  have h5 := List.all_eq_true.mp h4 b₁ (List.mem_finRange b₁)
  have h6 := List.all_eq_true.mp h5 b₂ (List.mem_finRange b₂)
  simp only [hv, ↓reduceIte, bne_iff_ne, ne_eq] at h6
  exact h6

/-- `F(3) = 2`: no Florentine array of order `3` has more than two rows. -/
theorem florentineMaxRows_three : florentineMaxRows 3 = 2 := by
  refine le_antisymm ?_ (sub_one_le_florentineMaxRows_of_prime Nat.prime_three)
  refine florentineMaxRows_le_of_forall fun m C hC _ ↦ ?_
  let tag : Fin m → Bool := fun i ↦ rowParityThree (C i 0) (C i 1)
  have htag_inj : Function.Injective tag := by
    intro i₁ i₂ htag
    by_contra hij
    exact rowParityThree_ne_of_valid (validOrderThreePairBool_of_florentine hC hij) htag
  simpa using Fintype.card_le_of_injective tag htag_inj

private def evalThree (a₀ a₁ a₂ : Fin 3) (t : Fin 3) : Fin 3 :=
  if t = 0 then a₀ else if t = 1 then a₁ else a₂

private def countThreeCoincidences (a₀ a₁ a₂ b₀ b₁ b₂ l : Fin 3) : ℕ :=
  (List.finRange 3).countP fun t ↦
    evalThree a₀ a₁ a₂ t == evalThree b₀ b₁ b₂ (t + l)

private def checkOrderThreeShiftBool : Bool :=
  (List.finRange 3).all fun a₀ ↦
    (List.finRange 3).all fun a₁ ↦
      (List.finRange 3).all fun a₂ ↦
        (List.finRange 3).all fun b₀ ↦
          (List.finRange 3).all fun b₁ ↦
            (List.finRange 3).all fun b₂ ↦
              (List.finRange 3).all fun l ↦
                if validOrderThreePairBool a₀ a₁ a₂ b₀ b₁ b₂ then
                  countThreeCoincidences a₀ a₁ a₂ b₀ b₁ b₂ l == 1
                else true

private lemma countThreeCoincidences_eq_one {a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3} (l : Fin 3)
    (hv : validOrderThreePairBool a₀ a₁ a₂ b₀ b₁ b₂ = true) :
    countThreeCoincidences a₀ a₁ a₂ b₀ b₁ b₂ l = 1 := by
  have hok : checkOrderThreeShiftBool = true := by decide
  have h1 := List.all_eq_true.mp hok a₀ (List.mem_finRange a₀)
  have h2 := List.all_eq_true.mp h1 a₁ (List.mem_finRange a₁)
  have h3 := List.all_eq_true.mp h2 a₂ (List.mem_finRange a₂)
  have h4 := List.all_eq_true.mp h3 b₀ (List.mem_finRange b₀)
  have h5 := List.all_eq_true.mp h4 b₁ (List.mem_finRange b₁)
  have h6 := List.all_eq_true.mp h5 b₂ (List.mem_finRange b₂)
  have h7 := List.all_eq_true.mp h6 l (List.mem_finRange l)
  simp only [hv, ↓reduceIte, beq_iff_eq] at h7
  exact h7

/-- Every Florentine array over `ZMod 3` satisfies $|\mathcal{N}^l_{(i, j)}| = 1$ for all
distinct rows `i ≠ j` and all shifts `l : ZMod 3`. -/
theorem card_numEqShiftFinset_three_eq_one {m : ℕ} {C : Fin m → Fin 3 → ZMod 3}
    (hC : IsFlorentineArray C) {i j : Fin m} (hij : i ≠ j) (l : ZMod 3) :
    (numEqShiftFinset C i j l).card = 1 := by
  let C' : Fin m → Fin 3 → Fin 3 := fun r c ↦ zmodEquivFin 3 (C r c)
  have hC' : IsFlorentineArray C' := hC.congr_symm (zmodEquivFin 3)
  let lFin : Fin 3 := zmodEquivFin 3 l
  have hcount : countThreeCoincidences (C' i 0) (C' i 1) (C' i 2)
      (C' j 0) (C' j 1) (C' j 2) lFin = 1 :=
    countThreeCoincidences_eq_one lFin (validOrderThreePairBool_of_florentine hC' hij)
  have hcard_fin : (Finset.univ.filter fun t : Fin 3 ↦
      evalThree (C' i 0) (C' i 1) (C' i 2) t =
        evalThree (C' j 0) (C' j 1) (C' j 2) (t + lFin)).card = 1 := by
    rw [← hcount, countThreeCoincidences, List.countP_eq_length_filter]
    have hnodup : (List.finRange 3).Nodup := List.nodup_finRange 3
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    congr 1
    ext t
    simp
  have hrow_eval : ∀ (r : Fin m) (t : Fin 3),
      zmodEquivFin 3 (rowZMod C r ((zmodEquivFin 3).symm t)) =
        evalThree (C' r 0) (C' r 1) (C' r 2) t := by
    intro r t
    have hidx : (⟨((zmodEquivFin 3).symm t).val, ZMod.val_lt _⟩ : Fin 3) = t := by
      ext
      simp
    rw [rowZMod_apply, hidx]
    change C' r t = evalThree (C' r 0) (C' r 1) (C' r 2) t
    fin_cases t <;> rfl
  have hadd_eval : ∀ t : Fin 3,
      (zmodEquivFin 3).symm (t + lFin) = (zmodEquivFin 3).symm t + l := by
    intro t
    simp only [zmodEquivFin_symm_apply, lFin, zmodEquivFin_apply, Fin.val_add]
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hbij : (numEqShiftFinset C i j l).card = (Finset.univ.filter fun t : Fin 3 ↦
      evalThree (C' i 0) (C' i 1) (C' i 2) t =
        evalThree (C' j 0) (C' j 1) (C' j 2) (t + lFin)).card := by
    refine Finset.card_bij (fun t _ ↦ zmodEquivFin 3 t) ?_ ?_ ?_
    · intro t ht
      rw [mem_numEqShiftFinset] at ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hrow_eval i, ← hrow_eval j, Equiv.symm_apply_apply, hadd_eval,
        Equiv.symm_apply_apply, ht]
    · intro t₁ _ t₂ _ h
      exact (zmodEquivFin 3).injective h
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨(zmodEquivFin 3).symm t, ?_, Equiv.apply_symm_apply _ t⟩
      rw [mem_numEqShiftFinset]
      apply (zmodEquivFin 3).injective
      rw [hrow_eval i, ← hadd_eval, hrow_eval j]
      exact ht.2
  rw [hbij, hcard_fin]

/-- `F(4) = 4` (from prime `5`). -/
theorem florentineMaxRows_four : florentineMaxRows 4 = 4 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 5)

/-- `F(10) = 10` (from prime `11`). -/
theorem florentineMaxRows_ten : florentineMaxRows 10 = 10 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 11)

/-- `F(12) = 12` (from prime `13`). -/
theorem florentineMaxRows_twelve : florentineMaxRows 12 = 12 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 13)

/-- `F(16) = 16` (from prime `17`). -/
theorem florentineMaxRows_sixteen : florentineMaxRows 16 = 16 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 17)

/-- `F(18) = 18` (from prime `19`). -/
theorem florentineMaxRows_eighteen : florentineMaxRows 18 = 18 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 19)

/-- `F(22) = 22` (from prime `23`). -/
theorem florentineMaxRows_twentyTwo : florentineMaxRows 22 = 22 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 23)

/-- `F(28) = 28` (from prime `29`). -/
theorem florentineMaxRows_twentyEight : florentineMaxRows 28 = 28 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 29)

/-- `F(30) = 30` (from prime `31`). -/
theorem florentineMaxRows_thirty : florentineMaxRows 30 = 30 :=
  florentineMaxRows_pred_eq_of_prime (by decide : Nat.Prime 31)

end SmallOrders

end PaperLib.FlorentineArray
