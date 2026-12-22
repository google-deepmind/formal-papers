module

public import PaperLib.Computability.Complexity.Valiant.PermanentGadget
public import PaperLib.Computability.Complexity.OracleReducible
public import Mathlib.Data.ZMod.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Valiant's Modular Reduction from 3-SAT Counting to `(0, 1)`-Matrix Permanents

Eliminates the `7 * m` negative (`-1`) entries of `Computability.valiantSignedMat Φ` modulo
`2 ^ valiantK Φ` via `Computability.negOneGadget (valiantK Φ)` to construct a `(0, 1)`-matrix
`Computability.valiantMat Φ : ZeroOneMat` in deterministic polynomial time from `Φ`, yielding an
exact modular permanent congruence, an exact division recovery formula for the satisfying-assignment
cardinality `Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ}`, and a
polynomial-time Turing reduction to `Computability.zeroOnePermCount`.

## Main declarations

- **Modular `-1` gadget**: `Computability.negOneGadget`, `Computability.negOneGadget_apply`,
  `Computability.negOneGadget_permanent`, `Computability.negOneGadget_loopMinor`,
  `Computability.negOneGadget_loopMinor_zmod`.
- **Modular `(0, 1)`-matrix reduction and recovery**: `Computability.valiantK`,
  `Computability.valiantK_def`, `Computability.valiantMat`, `Computability.valiantMat_fst`,
  `Computability.valiantMat_snd`, `Computability.valiantMat_permanent_modEq`,
  `Computability.natCard_threeSAT_eq_valiantMat_perm`.
- **Polynomial-time computability and `#P` reduction**:
  `Computability.computableInPolyTime_valiantK`, `Computability.computableInPolyTime_valiantMat`,
  `Computability.natCard_threeSAT_polyTimeTuringReducible_zeroOnePermCount`.
-/

public section

namespace Computability

/-! ### Section 1: Valiant's Modular `-1` Gadget over Arbitrary Semirings and `ZMod (2 ^ K)` -/

/-- `(K + 2) × (K + 2)` Boolean gadget matrix replacing a `-1` edge modulo `2 ^ K`: upper
triangular (`r ≤ c`) with all diagonal self-loops enabled and the direct corner `(0, K + 1)`
disabled. -/
@[expose]
def negOneGadget (K : ℕ) : Matrix (Fin (K + 2)) (Fin (K + 2)) Bool :=
  Matrix.of fun r c ↦ decide (r.val ≤ c.val) && !(decide (r.val = 0) && decide (c.val = K + 1))

/-- Entry formula for `Computability.negOneGadget`. -/
@[simp]
theorem negOneGadget_apply (K : ℕ) (r c : Fin (K + 2)) :
    negOneGadget K r c =
      (decide (r.val ≤ c.val) && !(decide (r.val = 0) && decide (c.val = K + 1))) :=
  rfl

private lemma perm_eq_one_of_le {n : ℕ} (π : Equiv.Perm (Fin n))
    (hle : ∀ i : Fin n, i.val ≤ (π i).val) : π = 1 := by
  refine Equiv.ext fun i ↦ ?_
  by_contra hne
  have hne' : i.val ≠ (π i).val := fun h ↦ hne (Fin.ext h.symm)
  have hlt : i.val < (π i).val := lt_of_le_of_ne (hle i) hne'
  have hsum_lt : (∑ x : Fin n, x.val) < ∑ x : Fin n, (π x).val :=
    Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨i, Finset.mem_univ i, hlt⟩
  have hsum_eq : (∑ x : Fin n, (π x).val) = ∑ x : Fin n, x.val :=
    Fintype.sum_equiv π (fun x : Fin n ↦ (π x).val) (fun x : Fin n ↦ x.val) fun _ ↦ rfl
  omega

/-- Over any commutative semiring `R`, the `(0, 1)`-permanent of `negOneGadget K` equals `1`. -/
theorem negOneGadget_permanent (K : ℕ) {R : Type*} [CommSemiring R] :
    ((negOneGadget K).map fun b ↦ if b then (1 : R) else 0).permanent = 1 := by
  rw [permanent_eq_sum_row, Finset.sum_eq_single (1 : Equiv.Perm (Fin (K + 2)))]
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases h0 : i.val = 0 <;> simp [negOneGadget_apply, h0]
  · intro π _ hne
    by_contra hnz
    have hall : ∀ i : Fin (K + 2), i.val ≤ (π i).val := fun i ↦ by
      by_contra hlt
      apply hnz
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [negOneGadget_apply, show ¬ (i.val ≤ (π i).val) from hlt]
    exact hne (perm_eq_one_of_le π hall)
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private abbrev StepPerm (K : ℕ) : Type :=
  {f : Equiv.Perm (Fin (K + 1)) // ∀ i : Fin (K + 1), i.val ≤ (f i).val + 1}

private def extendPermLast {n : ℕ} (g : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then (g ⟨i.val, h⟩).castSucc else Fin.last n
  invFun i := if h : i.val < n then (g.symm ⟨i.val, h⟩).castSucc else Fin.last n
  left_inv i := by
    by_cases h : i.val < n
    · have h1 : (⟨(g ⟨i.val, h⟩).val, (g ⟨i.val, h⟩).isLt⟩ : Fin n) = g ⟨i.val, h⟩ := rfl
      simp only [dite_eq_left h, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
      exact Fin.ext (by simp [h1])
    · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
      subst hi
      simp
  right_inv i := by
    by_cases h : i.val < n
    · have h1 : (⟨(g.symm ⟨i.val, h⟩).val, (g.symm ⟨i.val, h⟩).isLt⟩ : Fin n) =
          g.symm ⟨i.val, h⟩ := rfl
      simp only [dite_eq_left h, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
      exact Fin.ext (by simp [h1])
    · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
      subst hi
      simp

private lemma extendPermLast_apply_lt {n : ℕ} (g : Equiv.Perm (Fin n)) {i : Fin (n + 1)}
    (hi : i.val < n) : extendPermLast g i = (g ⟨i.val, hi⟩).castSucc := by
  simp [extendPermLast, hi]

private lemma extendPermLast_apply_last {n : ℕ} (g : Equiv.Perm (Fin n)) :
    extendPermLast g (Fin.last n) = Fin.last n := by
  simp [extendPermLast]

private def restrictPermLast {n : ℕ} (h : Equiv.Perm (Fin (n + 1)))
    (hlast : h (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(h i.castSucc).val, by
    have hle : (h i.castSucc).val ≤ n := Nat.lt_succ_iff.mp (h i.castSucc).isLt
    have hne : h i.castSucc ≠ Fin.last n := fun eq ↦
      Fin.ne_of_lt i.is_lt (h.injective (eq.trans hlast.symm))
    have hne_val : (h i.castSucc).val ≠ n := fun eq ↦
      hne (Fin.ext (by rw [Fin.val_last]; exact eq))
    omega⟩
  invFun i := ⟨(h.symm i.castSucc).val, by
    have hle : (h.symm i.castSucc).val ≤ n := Nat.lt_succ_iff.mp (h.symm i.castSucc).isLt
    have hne : h.symm i.castSucc ≠ Fin.last n := fun eq ↦
      Fin.ne_of_lt i.is_lt
        (h.symm.injective (eq.trans (h.symm_apply_eq.mpr hlast.symm).symm))
    have hne_val : (h.symm i.castSucc).val ≠ n := fun eq ↦
      hne (Fin.ext (by rw [Fin.val_last]; exact eq))
    omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Fin.ext (by simp)

private lemma extendPermLast_restrictPermLast {n : ℕ} (h : Equiv.Perm (Fin (n + 1)))
    (hlast : h (Fin.last n) = Fin.last n) :
    extendPermLast (restrictPermLast h hlast) = h := by
  ext i
  by_cases hi : i.val < n
  · simp [extendPermLast_apply_lt _ hi, restrictPermLast]
  · have : i = Fin.last n := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
    subst this
    simp [extendPermLast_apply_last, hlast]

private lemma restrictPermLast_extendPermLast {n : ℕ} (g : Equiv.Perm (Fin n)) :
    restrictPermLast (extendPermLast g) (extendPermLast_apply_last g) = g := by
  ext i
  simp [restrictPermLast, extendPermLast_apply_lt]

private lemma restrictPermLast_apply {n : ℕ} (h : Equiv.Perm (Fin (n + 1)))
    (hlast : h (Fin.last n) = Fin.last n) (i : Fin n) :
    (restrictPermLast h hlast i).val = (h i.castSucc).val := rfl

private def stepPermSuccEquiv (K : ℕ) : StepPerm (K + 1) ≃ Bool × StepPerm K :=
  let last : Fin (K + 2) := Fin.last (K + 1)
  let prev : Fin (K + 2) := ⟨K, by omega⟩
  { toFun := fun f ↦
      let b : Bool := decide (f.val last = last)
      let h : Equiv.Perm (Fin (K + 2)) := if b then f.val else f.val.trans (Equiv.swap prev last)
      have hlast : h last = last := by
        by_cases hb : f.val last = last
        · simp [h, b, hb]
        · have hle : K + 1 ≤ (f.val last).val + 1 := by simpa [last] using f.property last
          have hprev : f.val last = prev := Fin.ext (by
            have hne : (f.val last).val ≠ K + 1 := fun eq ↦
              hb (Fin.ext (by rw [Fin.val_last]; exact eq))
            have hlt := (f.val last).isLt
            dsimp [prev]
            omega)
          dsimp only [h, b]
          rw [ite_eq_right (by simp [hb])]
          simp [hprev, prev, last]
      (b, ⟨restrictPermLast h hlast, fun i ↦ by
        change i.val ≤ (h i.castSucc).val + 1
        by_cases hb : f.val last = last
        · simp only [h, b, hb, decide_true, ↓reduceIte]
          exact f.property i.castSucc
        · simp only [h, b, hb, decide_false, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply]
          have hf := f.property i.castSucc
          by_cases h1 : f.val i.castSucc = last
          · rw [h1, Equiv.swap_apply_right]
            dsimp [prev]
            omega
          · by_cases h2 : f.val i.castSucc = prev
            · rw [h2, Equiv.swap_apply_left]
              change i.val ≤ last.val + 1
              dsimp only [last]
              rw [Fin.val_last]
              have := i.is_lt
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
              exact hf⟩)
    invFun := fun p ↦
      let base := extendPermLast p.2.val
      let f : Equiv.Perm (Fin (K + 2)) := if p.1 then base else base.trans (Equiv.swap prev last)
      ⟨f, fun i ↦ by
        by_cases hi : i.val < K + 1
        · have hbase : base i = (p.2.val ⟨i.val, hi⟩).castSucc := extendPermLast_apply_lt _ hi
          have hne_last : base i ≠ last := by
            rw [hbase]
            exact Fin.ne_of_lt (p.2.val ⟨i.val, hi⟩).is_lt
          have hp := p.2.property ⟨i.val, hi⟩
          cases hb : p.1
          · simp only [f, hb, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply]
            by_cases h2 : base i = prev
            · rw [h2, Equiv.swap_apply_left]
              change i.val ≤ last.val + 1
              dsimp only [last]
              rw [Fin.val_last]
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne h2 hne_last, hbase]
              exact hp
          · simp only [f, hb, ↓reduceIte, hbase]
            exact hp
        · have hil : i = last :=
            Fin.ext (by have := i.isLt; dsimp only [last]; rw [Fin.val_last]; omega)
          subst hil
          cases hb : p.1
          · have hf : f last = prev := by
              simp only [f, base, hb, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply, last,
                extendPermLast_apply_last, Equiv.swap_apply_right]
            rw [hf]
            change last.val ≤ prev.val + 1
            dsimp only [last, prev]
            rw [Fin.val_last]
          · have hf : f last = last := by
              simp only [f, base, hb, ↓reduceIte, last, extendPermLast_apply_last]
            rw [hf]
            omega⟩
    left_inv := fun f ↦ by
      apply Subtype.ext
      dsimp only
      by_cases hb : f.val last = last
      · simp only [hb, decide_true, ↓reduceIte]
        exact extendPermLast_restrictPermLast f.val hb
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [extendPermLast_restrictPermLast, Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]
    right_inv := fun ⟨b, g⟩ ↦ by
      dsimp only
      cases b
      · have hne : (extendPermLast g.val).trans (Equiv.swap prev last) last ≠ last := by
          rw [Equiv.trans_apply, extendPermLast_apply_last, Equiv.swap_apply_right, ne_eq,
            Fin.ext_iff]
          dsimp only [prev, last]
          rw [Fin.val_last]
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, hne, decide_false]
        refine Prod.ext rfl (Subtype.ext (Equiv.ext fun i ↦ Fin.ext ?_))
        rw [restrictPermLast_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_self,
          extendPermLast_apply_lt _ i.is_lt]
        simp [Fin.val_castSucc]
      · have heq : extendPermLast g.val last = last := extendPermLast_apply_last g.val
        simp only [↓reduceIte, heq, decide_true]
        exact Prod.ext rfl (Subtype.ext (restrictPermLast_extendPermLast g.val)) }

private lemma card_stepPerm (K : ℕ) : Fintype.card (StepPerm K) = 2 ^ K := by
  induction K with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have : Unique (StepPerm 0) :=
      { default := ⟨1, fun i ↦ by omega⟩
        uniq := fun ⟨f, _⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ Subsingleton.elim _ _) }
    simp
  | succ K ih =>
    rw [Fintype.card_congr (stepPermSuccEquiv K), Fintype.card_prod, Fintype.card_bool, ih,
      pow_succ']

private def shiftUpLast (K : ℕ) : Equiv.Perm (Fin (K + 2)) where
  toFun i := if h : i.val < K + 1 then ⟨i.val + 1, by omega⟩ else 0
  invFun i := if h : i.val = 0 then Fin.last (K + 1) else ⟨i.val - 1, by omega⟩
  left_inv i := by
    by_cases h : i.val < K + 1
    · simp only [dite_eq_left h]
      exact Fin.ext (by simp)
    · have hi : i = Fin.last (K + 1) := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
      subst hi
      simp
  right_inv i := by
    by_cases h : i.val = 0
    · simp [h, Fin.ext_iff]
    · have hi : (⟨i.val - 1, by omega⟩ : Fin (K + 2)).val < K + 1 := by simp; omega
      simp only [dite_eq_right h, dite_eq_left hi]
      exact Fin.ext (by simp; omega)

private lemma shiftUpLast_last (K : ℕ) : shiftUpLast K (Fin.last (K + 1)) = 0 := by
  simp [shiftUpLast]

private lemma shiftUpLast_castSucc (K : ℕ) (i : Fin (K + 1)) :
    (shiftUpLast K i.castSucc).val = i.val + 1 := by
  dsimp [shiftUpLast]
  rw [dite_eq_left i.is_lt]

private lemma shiftUpLast_symm_zero (K : ℕ) :
    (shiftUpLast K).symm 0 = Fin.last (K + 1) := by
  simp [shiftUpLast]

private lemma shiftUpLast_symm_pos (K : ℕ) {i : Fin (K + 2)} (hi : i ≠ 0) :
    ((shiftUpLast K).symm i).val = i.val - 1 := by
  have hne : i.val ≠ 0 := fun eq ↦ hi (Fin.ext eq)
  dsimp [shiftUpLast]
  change (if h : i.val = 0 then Fin.last (K + 1) else ⟨i.val - 1, by omega⟩).val = i.val - 1
  rw [dite_eq_right hne]

private lemma card_predFull (K : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (K + 2)) //
        π (Fin.last (K + 1)) = 0 ∧ ∀ i : Fin (K + 2), i ≠ Fin.last (K + 1) → i.val ≤ (π i).val} =
      2 ^ K := by
  let Pred := {π : Equiv.Perm (Fin (K + 2)) //
    π (Fin.last (K + 1)) = 0 ∧ ∀ i : Fin (K + 2), i ≠ Fin.last (K + 1) → i.val ≤ (π i).val}
  let toStep (π : Pred) : StepPerm K :=
    let π' : Equiv.Perm (Fin (K + 2)) := π.val.trans (shiftUpLast K).symm
    have hπ' : π' (Fin.last (K + 1)) = Fin.last (K + 1) := by
      simp [π', π.property.1, shiftUpLast_symm_zero]
    ⟨restrictPermLast π' hπ', fun i ↦ by
      change i.val ≤ (π' i.castSucc).val + 1
      have hne : i.castSucc ≠ Fin.last (K + 1) := Fin.ne_of_lt i.is_lt
      have hpos : π.val i.castSucc ≠ 0 :=
        fun h0 ↦ hne (π.val.injective (h0.trans π.property.1.symm))
      have hpos_val : 0 < (π.val i.castSucc).val := Nat.pos_of_ne_zero fun eq ↦ hpos (Fin.ext eq)
      have hle := π.property.2 i.castSucc hne
      rw [Fin.val_castSucc] at hle
      rw [Equiv.trans_apply, shiftUpLast_symm_pos K hpos]
      change i.val ≤ (π.val i.castSucc).val - 1 + 1
      omega⟩
  let ofStep (f : StepPerm K) : Pred :=
    let π : Equiv.Perm (Fin (K + 2)) := (extendPermLast f.val).trans (shiftUpLast K)
    ⟨π, by
      refine ⟨?_, ?_⟩
      · simp [π, extendPermLast_apply_last, shiftUpLast_last]
      · intro i hi
        have hil : i.val < K + 1 :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext (by simpa using h)))
        have hbase : extendPermLast f.val i = (f.val ⟨i.val, hil⟩).castSucc :=
          extendPermLast_apply_lt _ hil
        change i.val ≤ (shiftUpLast K (extendPermLast f.val i)).val
        rw [hbase, shiftUpLast_castSucc]
        exact f.property ⟨i.val, hil⟩⟩
  have he : Pred ≃ StepPerm K :=
    { toFun := toStep
      invFun := ofStep
      left_inv := fun π ↦ Subtype.ext <| by
        dsimp only [ofStep, toStep]
        rw [extendPermLast_restrictPermLast]
        ext x
        simp
      right_inv := fun f ↦ Subtype.ext <| by
        dsimp only [toStep, ofStep]
        have heq : ((extendPermLast f.val).trans (shiftUpLast K)).trans (shiftUpLast K).symm =
            extendPermLast f.val := by
          ext x
          simp
        have hre := restrictPermLast_extendPermLast f.val
        convert hre using 1
        ext i
        simp [restrictPermLast, heq] }
  rw [Fintype.card_congr he, card_stepPerm]

private lemma negOneGadget_bad_unique (K : ℕ) (π : Equiv.Perm (Fin (K + 2)))
    (hlast : π (Fin.last (K + 1)) = 0)
    (hle : ∀ i : Fin (K + 2), i ≠ Fin.last (K + 1) → i.val ≤ (π i).val)
    (h0 : (π 0).val = K + 1) : π = Equiv.swap 0 (Fin.last (K + 1)) := by
  have h0_eq : π 0 = Fin.last (K + 1) := Fin.ext (by rw [Fin.val_last]; exact h0)
  let g : Fin K → Fin K := fun j ↦ ⟨(π ⟨j.val + 1, by omega⟩).val - 1, by
    have hj := j.isLt
    have hne0 : (⟨j.val + 1, by omega⟩ : Fin (K + 2)) ≠ Fin.last (K + 1) :=
      Fin.ext_iff.not.mpr (by simp; omega)
    have hne1 : π ⟨j.val + 1, by omega⟩ ≠ 0 := fun eq ↦ hne0 (π.injective (eq.trans hlast.symm))
    have hneL : π ⟨j.val + 1, by omega⟩ ≠ Fin.last (K + 1) := fun eq ↦
      Fin.ext_iff.not.mpr (by simp) (π.injective (eq.trans h0_eq.symm))
    have hv1 : 0 < (π ⟨j.val + 1, by omega⟩).val := Nat.pos_of_ne_zero fun eq ↦ hne1 (Fin.ext eq)
    have hv2 : (π ⟨j.val + 1, by omega⟩).val < K + 1 :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (π _).isLt) fun eq ↦
        hneL (Fin.ext (by rw [Fin.val_last]; exact eq))
    omega⟩
  have hgInj : Function.Injective g := fun j₁ j₂ h ↦ by
    have hj1 := j₁.isLt
    have hj2 := j₂.isLt
    have hne01 : (⟨j₁.val + 1, by omega⟩ : Fin (K + 2)) ≠ Fin.last (K + 1) :=
      Fin.ext_iff.not.mpr (by simp; omega)
    have hne02 : (⟨j₂.val + 1, by omega⟩ : Fin (K + 2)) ≠ Fin.last (K + 1) :=
      Fin.ext_iff.not.mpr (by simp; omega)
    have hp1 : 0 < (π ⟨j₁.val + 1, by omega⟩).val :=
      Nat.pos_of_ne_zero fun eq ↦ hne01 (π.injective ((Fin.ext eq).trans hlast.symm))
    have hp2 : 0 < (π ⟨j₂.val + 1, by omega⟩).val :=
      Nat.pos_of_ne_zero fun eq ↦ hne02 (π.injective ((Fin.ext eq).trans hlast.symm))
    have hv := congrArg Fin.val h
    have hpi : π ⟨j₁.val + 1, by omega⟩ = π ⟨j₂.val + 1, by omega⟩ :=
      Fin.ext (by dsimp [g] at hv; omega)
    exact Fin.ext (by have := congrArg Fin.val (π.injective hpi); simp at this; omega)
  let σg : Equiv.Perm (Fin K) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgInj)
  have hσg : σg = 1 := perm_eq_one_of_le σg fun j ↦ by
    have hj := j.isLt
    have hne : (⟨j.val + 1, by omega⟩ : Fin (K + 2)) ≠ Fin.last (K + 1) :=
      Fin.ext_iff.not.mpr (by simp; omega)
    have hne0 : π ⟨j.val + 1, by omega⟩ ≠ 0 := fun eq ↦ hne (π.injective (eq.trans hlast.symm))
    have hpos : 0 < (π ⟨j.val + 1, by omega⟩).val := Nat.pos_of_ne_zero fun eq ↦ hne0 (Fin.ext eq)
    have hle' : j.val + 1 ≤ (π ⟨j.val + 1, by omega⟩).val := by
      simpa using hle ⟨j.val + 1, by omega⟩ hne
    change j.val ≤ (g j).val
    dsimp [g]
    omega
  ext i
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [h0_eq]
  · rcases eq_or_ne i (Fin.last (K + 1)) with rfl | hil
    · simp [hlast]
    · have hv1 : 0 < i.val := Nat.pos_of_ne_zero fun eq ↦ hi0 (Fin.ext eq)
      have hv2 : i.val < K + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun eq ↦
          hil (Fin.ext (by rw [Fin.val_last]; exact eq))
      have hij : i.val - 1 < K := by omega
      have hfix : (σg ⟨i.val - 1, hij⟩).val = i.val - 1 := by simp [hσg]
      change (g ⟨i.val - 1, hij⟩).val = i.val - 1 at hfix
      dsimp [g] at hfix
      have hsub : (⟨(i.val - 1) + 1, by omega⟩ : Fin (K + 2)) = i := Fin.ext (by simp; omega)
      rw [hsub] at hfix
      have hpi_ne : π i ≠ 0 := fun eq ↦ hil (π.injective (eq.trans hlast.symm))
      have hv_pi : 0 < (π i).val := Nat.pos_of_ne_zero fun eq ↦ hpi_ne (Fin.ext eq)
      rw [Equiv.swap_apply_of_ne_of_ne hi0 hil]
      change (π i).val = i.val
      omega

/-- Over any commutative semiring `R`, the single-edge loop minor of `negOneGadget K` with entry
at `0` and exit at `Fin.last (K + 1)` equals `(2 ^ K - 1 : ℕ)`. -/
theorem negOneGadget_loopMinor (K : ℕ) {R : Type*} [CommSemiring R] :
    (∑ π : Equiv.Perm (Fin (K + 2)),
      if π (Fin.last (K + 1)) = 0 then
        ∏ i ∈ Finset.univ.erase (Fin.last (K + 1)),
          (if negOneGadget K i (π i) then (1 : R) else 0)
      else 0) = ((2 ^ K - 1 : ℕ) : R) := by
  let PFull : Equiv.Perm (Fin (K + 2)) → Prop := fun π ↦
    π (Fin.last (K + 1)) = 0 ∧ ∀ i : Fin (K + 2), i ≠ Fin.last (K + 1) → i.val ≤ (π i).val
  let PGood : Equiv.Perm (Fin (K + 2)) → Prop := fun π ↦
    PFull π ∧ (π 0).val ≠ K + 1
  have hterm : ∀ π : Equiv.Perm (Fin (K + 2)),
      (if π (Fin.last (K + 1)) = 0 then
        ∏ i ∈ Finset.univ.erase (Fin.last (K + 1)),
          (if negOneGadget K i (π i) then (1 : R) else 0)
      else 0) = if PGood π then (1 : R) else 0 := fun π ↦ by
    by_cases hlast : π (Fin.last (K + 1)) = 0
    · rw [ite_eq_left hlast]
      by_cases hgood : PGood π
      · rw [ite_eq_left hgood]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ Fin.last (K + 1) := (Finset.mem_erase.mp hi).1
        have hle : i.val ≤ (π i).val := hgood.1.2 i hne
        have hnc : ¬ (i.val = 0 ∧ (π i).val = K + 1) := by
          rintro ⟨hi0, hpi⟩
          have : i = 0 := Fin.ext hi0
          subst this
          exact hgood.2 hpi
        have hng : negOneGadget K i (π i) = true := by
          simp only [negOneGadget_apply, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨hle, not_and_or.mp hnc⟩
        simp only [hng, ite_true]
      · rw [ite_eq_right hgood]
        have hbad : ∃ i ∈ Finset.univ.erase (Fin.last (K + 1)), negOneGadget K i (π i) = false := by
          by_cases hle : ∀ i : Fin (K + 2), i ≠ Fin.last (K + 1) → i.val ≤ (π i).val
          · have h0 : (π 0).val = K + 1 := by
              by_contra h0ne
              exact hgood ⟨⟨hlast, hle⟩, h0ne⟩
            refine ⟨0, Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp), Finset.mem_univ _⟩, ?_⟩
            simp [negOneGadget_apply, h0]
          · push Not at hle
            rcases hle with ⟨i, hne, hlt⟩
            refine ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
            simp [negOneGadget_apply, show ¬ (i.val ≤ (π i).val) by omega]
        rcases hbad with ⟨i, hi, hf⟩
        exact Finset.prod_eq_zero hi (by simp only [hf, Bool.false_eq_true, ite_false])
    · rw [ite_eq_right hlast, ite_eq_right fun hg ↦ hlast hg.1.1]
  simp_rw [hterm]
  classical
  rw [Finset.sum_boole]
  congr 1
  let s : Equiv.Perm (Fin (K + 2)) := Equiv.swap 0 (Fin.last (K + 1))
  have hsFull : PFull s := ⟨by simp [s], fun i hi ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [s]
    · simp [s, Equiv.swap_apply_of_ne_of_ne hi0 hi]⟩
  have hsBad : (s 0).val = K + 1 := by simp [s]
  have hsplit : (Finset.univ.filter fun π : Equiv.Perm (Fin (K + 2)) ↦ PFull π) =
      insert s (Finset.univ.filter fun π : Equiv.Perm (Fin (K + 2)) ↦ PGood π) := by
    ext π
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, PGood]
    constructor
    · intro hfull
      by_cases h0 : (π 0).val = K + 1
      · exact Or.inl (negOneGadget_bad_unique K π hfull.1 hfull.2 h0)
      · exact Or.inr ⟨hfull, h0⟩
    · rintro (rfl | ⟨hfull, _⟩)
      · exact hsFull
      · exact hfull
  have hsNotMem : s ∉ Finset.univ.filter fun π : Equiv.Perm (Fin (K + 2)) ↦ PGood π := by
    simp [PGood, hsBad]
  have hcardFull : (Finset.univ.filter fun π : Equiv.Perm (Fin (K + 2)) ↦ PFull π).card =
      2 ^ K := by
    rw [← Fintype.card_subtype]
    exact card_predFull K
  rw [hsplit, Finset.card_insert_of_notMem hsNotMem] at hcardFull
  omega

/-- Over `ZMod (2 ^ K)`, the single-edge loop minor of `negOneGadget K` evaluates to `-1`. -/
theorem negOneGadget_loopMinor_zmod (K : ℕ) :
    (∑ π : Equiv.Perm (Fin (K + 2)),
      if π (Fin.last (K + 1)) = 0 then
        ∏ i ∈ Finset.univ.erase (Fin.last (K + 1)),
          (if negOneGadget K i (π i) then (1 : ZMod (2 ^ K)) else 0)
      else 0) = (-1 : ZMod (2 ^ K)) := by
  have hsum : ((2 ^ K - 1 : ℕ) : ZMod (2 ^ K)) + 1 = 0 := by
    rw [← Nat.cast_one (R := ZMod (2 ^ K)), ← Nat.cast_add,
      Nat.sub_add_cancel Nat.one_le_two_pow, ZMod.natCast_self]
  rw [negOneGadget_loopMinor K (R := ZMod (2 ^ K)), eq_neg_iff_add_eq_zero]
  exact hsum

/-! ### Section 2: Modular Reduction of `valiantSignedMat Φ` to `valiantMat Φ : ZeroOneMat` -/

/-- Bit-length exponent `K = 3 * m + n + 1` ensuring `(valiantSignedMat Φ).permanent < 2 ^ K`. -/
@[expose]
def valiantK (Φ : ThreeSATInstance) : ℕ :=
  3 * Φ.clauses.length + Φ.numVars + 1

/-- Definitional unfolding of `Computability.valiantK`. -/
lemma valiantK_def (Φ : ThreeSATInstance) :
    valiantK Φ = 3 * Φ.clauses.length + Φ.numVars + 1 := rfl

/-- Raw `(r, c)` entry indicator for Valiant's modular `(0, 1)`-matrix `valiantMat Φ`. -/
@[expose]
def valiantMatRaw (Φ : ThreeSATInstance) (r c : ℕ) : Bool :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let K := valiantK Φ
  let d := valiantSignedDim Φ
  let g := K + 2
  if r < d ∧ c < d then
    valiantSignedPos Φ r c
  else if r < d ∧ d ≤ c then
    let k := (c - d) / g
    let j := (c - d) % g
    decide (j = 0) && decide (r = valiantNegRow n m k)
  else if d ≤ r ∧ c < d then
    let k := (r - d) / g
    let i := (r - d) % g
    decide (i = K + 1) && decide (c = valiantNegCol n m k)
  else
    let kr := (r - d) / g
    let ir := (r - d) % g
    let kc := (c - d) / g
    let ic := (c - d) % g
    decide (kr = kc) && decide (ir ≤ ic) && !(decide (ir = 0) && decide (ic = K + 1))

/-- Explicit `(0, 1)`-matrix `valiantMat Φ : ZeroOneMat` obtained by splicing `7 * m` copies of
`negOneGadget (valiantK Φ)` into `valiantSignedMat Φ`. -/
@[expose]
def valiantMat (Φ : ThreeSATInstance) : ZeroOneMat :=
  ⟨valiantSignedDim Φ + 7 * Φ.clauses.length * (valiantK Φ + 2),
    Matrix.of fun r c ↦ valiantMatRaw Φ r.val c.val⟩

/-- Dimension of `valiantMat Φ`. -/
@[simp]
lemma valiantMat_fst (Φ : ThreeSATInstance) :
    (valiantMat Φ).1 = valiantSignedDim Φ + 7 * Φ.clauses.length * (valiantK Φ + 2) :=
  rfl

/-- Matrix entry formula of `valiantMat Φ`. -/
@[simp]
lemma valiantMat_snd (Φ : ThreeSATInstance) (r c : Fin (valiantMat Φ).1) :
    (valiantMat Φ).2 r c = valiantMatRaw Φ r.val c.val :=
  rfl

private def modPartialMat (Φ : ThreeSATInstance) (k : ℕ) :
    Matrix (Fin (valiantSignedDim Φ) ⊕ (Fin k × Fin (valiantK Φ + 2)))
      (Fin (valiantSignedDim Φ) ⊕ (Fin k × Fin (valiantK Φ + 2))) (ZMod (2 ^ valiantK Φ)) :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let K := valiantK Φ
  Matrix.of fun x y ↦ match x, y with
  | .inl r, .inl c =>
    if valiantSignedPos Φ r.val c.val then 1
    else if (∃ t : Fin (7 * m), k ≤ t.val ∧ r.val = valiantNegRow n m t.val ∧
        c.val = valiantNegCol n m t.val) then -1
    else 0
  | .inl r, .inr (t, j) =>
    if r.val = valiantNegRow n m t.val ∧ j.val = 0 then 1 else 0
  | .inr (t, i), .inl c =>
    if i.val = K + 1 ∧ c.val = valiantNegCol n m t.val then 1 else 0
  | .inr (t₁, i), .inr (t₂, j) =>
    if t₁ = t₂ ∧ negOneGadget K i j = true then 1 else 0

private def splitNegEquiv_aux {d k g : ℕ} :
    (Fin d ⊕ (Fin (k + 1) × Fin g)) ≃ (Fin d ⊕ (Fin k × Fin g)) ⊕ Fin g where
  toFun
    | .inl r => .inl (.inl r)
    | .inr (t, i) => if h : t.val < k then .inl (.inr (⟨t.val, h⟩, i)) else .inr i
  invFun
    | .inl (.inl r) => .inl r
    | .inl (.inr (t, i)) => .inr (⟨t.val, by omega⟩, i)
    | .inr i => .inr (⟨k, Nat.lt_succ_self k⟩, i)
  left_inv x := by
    rcases x with r | ⟨⟨t, ht⟩, i⟩
    · rfl
    · dsimp only
      by_cases h : t < k
      · simp [h]
      · simp [show t = k by omega]
  right_inv x := by
    rcases x with (r | ⟨⟨t, ht⟩, i⟩) | i <;> first | rfl | simp [ht] | simp

private lemma permanent_replace_entry_with_gadget {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (A C : Matrix α α R) (u v : α) (hA0 : A u v = 0)
    (hCuv : C u v = -1) (hCne : ∀ x y, (x, y) ≠ (u, v) → C x y = A x y) :
    C.permanent =
      A.permanent +
        (Matrix.of fun x y : α ↦
          if x = u ∧ y = v then 1 else if x = u ∨ y = v then 0 else A x y).permanent * (-1) := by
  let B : Matrix α α R := Matrix.of fun x y : α ↦
    if x = u ∧ y = v then 1 else if x = u ∨ y = v then 0 else A x y
  change C.permanent = A.permanent + B.permanent * (-1)
  rw [permanent_eq_sum_row C, permanent_eq_sum_row A, permanent_eq_sum_row B, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : σ u = v
  · have hprodA : (∏ x : α, A x (σ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) (by rw [hσ, hA0])
    have hprodC : (∏ x : α, C x (σ x)) = (-1) * ∏ x ∈ Finset.univ.erase u, A x (σ x) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ C x (σ x)) (Finset.mem_univ u), hσ, hCuv]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ u := (Finset.mem_erase.mp hx).1
      exact hCne x (σ x) fun heq ↦ hne (Prod.mk.inj heq).1
    have hprodB : (∏ x : α, B x (σ x)) = ∏ x ∈ Finset.univ.erase u, A x (σ x) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ B x (σ x)) (Finset.mem_univ u)]
      have hBu : B u (σ u) = 1 := by simp [B, hσ]
      rw [hBu, one_mul]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ u := (Finset.mem_erase.mp hx).1
      have hne' : σ x ≠ v := fun h ↦ hne (σ.injective (h.trans hσ.symm))
      simp [B, hne, hne']
    rw [hprodC, hprodA, hprodB, zero_add, mul_comm]
  · have hprodC : (∏ x : α, C x (σ x)) = ∏ x : α, A x (σ x) := by
      refine Finset.prod_congr rfl fun x _ ↦ hCne x (σ x) fun heq ↦ ?_
      have h1 : x = u := (Prod.mk.inj heq).1
      have h2 : σ x = v := (Prod.mk.inj heq).2
      exact hσ (h1 ▸ h2)
    have hprodB : (∏ x : α, B x (σ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) (by simp [B, hσ])
    rw [hprodC, hprodB, zero_mul, add_zero]

private lemma modPartialMat_zero (Φ : ThreeSATInstance) :
    ((valiantSignedMat Φ).permanent : ZMod (2 ^ valiantK Φ)) =
      (modPartialMat Φ 0).permanent := by
  let K := valiantK Φ
  let d := valiantSignedDim Φ
  let n := Φ.numVars
  let m := Φ.clauses.length
  let e : Fin d ≃ Fin d ⊕ (Fin 0 × Fin (K + 2)) :=
    { toFun := Sum.inl
      invFun := Sum.elim id fun p ↦ Fin.elim0 p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr p => Fin.elim0 p.1 }
  have hcast : ((valiantSignedMat Φ).permanent : ZMod (2 ^ K)) =
      ((valiantSignedMat Φ).map (Int.cast : ℤ → ZMod (2 ^ K))).permanent := by
    rw [Matrix.permanent, Matrix.permanent, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Int.cast_prod]
    rfl
  rw [hcast, ← permanent_reindex e]
  congr 1
  ext x y
  rcases x with rx | px
  · rcases y with cy | py
    · have hes : ∀ z, e.symm (Sum.inl z) = z := fun _ ↦ rfl
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hes, hes, Matrix.map_apply,
        valiantSignedMat_apply]
      dsimp only [modPartialMat, Matrix.of_apply]
      by_cases hp : valiantSignedPos Φ rx.val cy.val = true
      · simp [hp]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        by_cases hn : valiantSignedNeg n m rx.val cy.val = true
        · have hex : ∃ t : Fin (7 * m), 0 ≤ t.val ∧ rx.val = valiantNegRow n m t.val ∧
              cy.val = valiantNegCol n m t.val := by
            rcases (valiantSignedNeg_iff n m rx.val cy.val).mp hn with ⟨t, hr, hc⟩
            exact ⟨t, Nat.zero_le _, hr, hc⟩
          dsimp only [n, m] at hn hex
          simp only [hn, hex, ↓reduceIte, Int.cast_neg, Int.cast_one]
        · have hnex : ¬ ∃ t : Fin (7 * m), 0 ≤ t.val ∧ rx.val = valiantNegRow n m t.val ∧
              cy.val = valiantNegCol n m t.val := by
            rintro ⟨t, _, hr, hc⟩
            exact hn ((valiantSignedNeg_iff n m rx.val cy.val).mpr ⟨t, hr, hc⟩)
          dsimp only [n, m] at hn hnex
          simp only [hn, hnex, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
    · exact Fin.elim0 py.1
  · exact Fin.elim0 px.1

private lemma modPartialMat_succ (Φ : ThreeSATInstance) {k : ℕ} (hk : k < 7 * Φ.clauses.length) :
    (modPartialMat Φ (k + 1)).permanent = (modPartialMat Φ k).permanent := by
  let n := Φ.numVars
  let m := Φ.clauses.length
  let K := valiantK Φ
  let d := valiantSignedDim Φ
  let e := splitNegEquiv_aux (d := d) (k := k) (g := K + 2)
  let M' : Matrix ((Fin d ⊕ (Fin k × Fin (K + 2))) ⊕ Fin (K + 2))
      ((Fin d ⊕ (Fin k × Fin (K + 2))) ⊕ Fin (K + 2)) (ZMod (2 ^ K)) :=
    (modPartialMat Φ (k + 1)).reindex e e
  let u : Fin d ⊕ (Fin k × Fin (K + 2)) := Sum.inl ⟨valiantNegRow n m k, valiantNegRow_lt hk⟩
  let v : Fin d ⊕ (Fin k × Fin (K + 2)) := Sum.inl ⟨valiantNegCol n m k, valiantNegCol_lt hk⟩
  let inV : Fin (K + 2) := 0
  let outV : Fin (K + 2) := Fin.last (K + 1)
  have h_in : ∀ x j, M' (Sum.inl x) (Sum.inr j) = if x = u ∧ j = inV then 1 else 0 := by
    intro x j
    rcases x with r | ⟨⟨t, ht⟩, i⟩
    · simp only [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux,
        Equiv.coe_fn_symm_mk, modPartialMat, Matrix.of_apply, u, inV, Sum.inl.injEq, Fin.ext_iff,
        Fin.val_zero]
      rfl
    · have hne_x : Sum.inr (⟨t, ht⟩, i) ≠ u := by simp [u]
      have hne_k : (⟨t, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        simp [Fin.ext_iff, show t ≠ k by omega]
      simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux, modPartialMat,
        hne_x, hne_k]
  have h_out : ∀ i y, M' (Sum.inr i) (Sum.inl y) = if i = outV ∧ y = v then 1 else 0 := by
    intro i y
    rcases y with c | ⟨⟨t, ht⟩, j⟩
    · simp only [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux,
        Equiv.coe_fn_symm_mk, modPartialMat, Matrix.of_apply, outV, v, Sum.inl.injEq, Fin.ext_iff,
        Fin.val_last]
      rfl
    · have hne_y : Sum.inr (⟨t, ht⟩, j) ≠ v := by simp [v]
      have hne_k : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨t, by omega⟩ := by
        simp [Fin.ext_iff, show k ≠ t by omega]
      simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux, modPartialMat,
        hne_y, hne_k]
  have helim := permanent_elimSingleEdgeGadget M' u v inV outV h_in h_out
  have hSubR : M'.submatrix Sum.inr Sum.inr =
      (negOneGadget K).map (fun b ↦ if b then (1 : ZMod (2 ^ K)) else 0) := by
    ext i j
    simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux, modPartialMat, K]
  have hPermR : (M'.submatrix Sum.inr Sum.inr).permanent = 1 := by
    rw [hSubR]
    exact negOneGadget_permanent K
  have hMinor : (∑ π : Equiv.Perm (Fin (K + 2)),
      if π outV = inV then
        ∏ i ∈ Finset.univ.erase outV, M' (Sum.inr i) (Sum.inr (π i))
      else 0) = (-1 : ZMod (2 ^ K)) := by
    have hcongr : ∀ i j, M' (Sum.inr i) (Sum.inr j) =
        if negOneGadget K i j then (1 : ZMod (2 ^ K)) else 0 := fun i j ↦ by
      simp [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux,
        modPartialMat, K]
    simp_rw [hcongr]
    exact negOneGadget_loopMinor_zmod K
  have hM'_eq : M'.permanent = (modPartialMat Φ (k + 1)).permanent := by
    dsimp only [M']
    exact permanent_reindex e (modPartialMat Φ (k + 1))
  rw [← hM'_eq, helim, hPermR, mul_one, hMinor]
  have hPosUV : valiantSignedPos Φ (valiantNegRow n m k) (valiantNegCol n m k) = false := by
    by_contra ht
    have hneg := (valiantSignedNeg_iff n m (valiantNegRow n m k) (valiantNegCol n m k)).mpr
      ⟨⟨k, hk⟩, rfl, rfl⟩
    exact valiantSignedMat_pos_not_neg Φ _ _ ⟨Bool.eq_true_of_not_eq_false ht, hneg⟩
  have hA0 : (M'.submatrix Sum.inl Sum.inl) u v = 0 := by
    simp only [Matrix.submatrix_apply, M', e, Matrix.reindex_apply, splitNegEquiv_aux,
      Equiv.coe_fn_symm_mk, modPartialMat, Matrix.of_apply, u, v, hPosUV, Bool.false_eq_true,
      ↓reduceIte, ite_eq_right_iff]
    rintro ⟨t, htk, hr, _⟩
    have hkt := valiantNeg_inj hr
    omega
  have hCuv : modPartialMat Φ k u v = -1 := by
    simp only [modPartialMat, Matrix.of_apply, u, v, hPosUV, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left ⟨⟨k, hk⟩, le_rfl, rfl, rfl⟩]
  have hCne : ∀ x y, (x, y) ≠ (u, v) →
      modPartialMat Φ k x y = (M'.submatrix Sum.inl Sum.inl) x y := fun x y hxy ↦ by
    rcases x with rx | ⟨⟨tx, htx⟩, ix⟩ <;> rcases y with cy | ⟨⟨ty, hty⟩, iy⟩
    · simp only [modPartialMat, Matrix.of_apply, Matrix.submatrix_apply, M', e,
        Matrix.reindex_apply, splitNegEquiv_aux, Equiv.coe_fn_symm_mk]
      by_cases hp : valiantSignedPos Φ rx.val cy.val = true
      · simp [hp]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have hex_iff : (∃ t : Fin (7 * m), k ≤ t.val ∧ rx.val = valiantNegRow n m t.val ∧
            cy.val = valiantNegCol n m t.val) ↔
            (∃ t : Fin (7 * m), k + 1 ≤ t.val ∧ rx.val = valiantNegRow n m t.val ∧
              cy.val = valiantNegCol n m t.val) := by
          constructor
          · rintro ⟨t, htk, hr, hc⟩
            rcases eq_or_lt_of_le htk with rfl | hlt
            · exfalso
              apply hxy
              ext <;> simp [u, v, Fin.ext_iff, hr, hc]
            · exact ⟨t, hlt, hr, hc⟩
          · rintro ⟨t, htk, hr, hc⟩
            exact ⟨t, by omega, hr, hc⟩
        dsimp only [n, m] at hex_iff
        exact if_congr hex_iff rfl rfl
    · simp [modPartialMat, M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux]
    · simp [modPartialMat, M', e, Matrix.reindex_apply, Matrix.submatrix_apply, splitNegEquiv_aux]
    · simp only [modPartialMat, Matrix.of_apply, Matrix.submatrix_apply, M', e,
        Matrix.reindex_apply, splitNegEquiv_aux, Equiv.coe_fn_symm_mk]
      have htx_iff : (⟨tx, htx⟩ : Fin k) = ⟨ty, hty⟩ ↔
          (⟨tx, by omega⟩ : Fin (k + 1)) = ⟨ty, by omega⟩ := by
        simp [Fin.ext_iff]
      exact if_congr (and_congr htx_iff Iff.rfl) rfl rfl
  exact (permanent_replace_entry_with_gadget (M'.submatrix Sum.inl Sum.inl) (modPartialMat Φ k)
    u v hA0 hCuv hCne).symm

private def fullMatEquiv (Φ : ThreeSATInstance) :
    (Fin (valiantSignedDim Φ) ⊕ (Fin (7 * Φ.clauses.length) × Fin (valiantK Φ + 2))) ≃
      Fin (valiantSignedDim Φ + 7 * Φ.clauses.length * (valiantK Φ + 2)) :=
  let d := valiantSignedDim Φ
  let m := Φ.clauses.length
  let g := valiantK Φ + 2
  { toFun := fun
      | .inl r => ⟨r.val, by omega⟩
      | .inr (t, i) => ⟨d + (t.val * g + i.val), by
          dsimp only [d, m, g]
          nlinarith [t.isLt, i.isLt]⟩
    invFun := fun idx ↦
      if h : idx.val < d then .inl ⟨idx.val, h⟩
      else .inr (⟨(idx.val - d) / g, Nat.div_lt_of_lt_mul (by
          have hidx := idx.isLt
          dsimp only [d, m, g] at hidx ⊢
          rw [Nat.mul_comm (valiantK Φ + 2)]
          omega)⟩,
        ⟨(idx.val - d) % g, Nat.mod_lt _ (by dsimp only [g]; omega)⟩)
    left_inv := fun
      | .inl r => by
        dsimp only [d]
        simp [r.isLt]
      | .inr (t, i) => by
        have hge : ¬ (d + (t.val * g + i.val) < d) := by omega
        have hsub : d + (t.val * g + i.val) - d = i.val + g * t.val := by
          rw [Nat.add_sub_cancel_left, add_comm, mul_comm]
        have hdiv : (i.val + g * t.val) / g = t.val := by
          rw [Nat.add_mul_div_left _ _ (by dsimp only [g]; omega),
            Nat.div_eq_of_lt i.isLt, zero_add]
        have hmod : (i.val + g * t.val) % g = i.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        simp only [dite_eq_right hge, hsub, hdiv, hmod]
    right_inv := fun idx ↦ by
      by_cases h : idx.val < d
      · simp [h]
      · simp only [dite_eq_right h]
        refine Fin.ext ?_
        have hdm : (idx.val - d) / g * g + (idx.val - d) % g = idx.val - d := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod _ _
        simp only [hdm]
        omega }

private lemma modPartialMat_top (Φ : ThreeSATInstance) :
    (modPartialMat Φ (7 * Φ.clauses.length)).permanent =
      (zeroOnePermCount (valiantMat Φ) : ZMod (2 ^ valiantK Φ)) := by
  let K := valiantK Φ
  let d := valiantSignedDim Φ
  let n := Φ.numVars
  let m := Φ.clauses.length
  let g := K + 2
  have hcast : (zeroOnePermCount (valiantMat Φ) : ZMod (2 ^ K)) =
      ((valiantMat Φ).2.map fun b ↦ if b then (1 : ZMod (2 ^ K)) else 0).permanent := by
    rw [zeroOnePermCount_def, Matrix.permanent, Matrix.permanent, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Matrix.map_apply]
    cases (valiantMat Φ).2 (σ j) j <;> simp
  rw [hcast, ← permanent_reindex (fullMatEquiv Φ) (modPartialMat Φ (7 * m))]
  congr 1
  ext r c
  change (modPartialMat Φ (7 * m)) ((fullMatEquiv Φ).symm r) ((fullMatEquiv Φ).symm c) =
    if valiantMatRaw Φ r.val c.val then 1 else 0
  have hdiv_lt : ∀ {x : Fin (valiantSignedDim Φ + 7 * Φ.clauses.length * (valiantK Φ + 2))},
      ¬ x.val < d → (x.val - d) / g < 7 * m := fun {x} _ ↦
    Nat.div_lt_of_lt_mul (by
      have := x.isLt
      dsimp only [d, m, g, K] at this ⊢
      rw [Nat.mul_comm (valiantK Φ + 2)]
      omega)
  by_cases hr : r.val < d <;> by_cases hc : c.val < d
  · have hfr : (fullMatEquiv Φ).symm r = Sum.inl ⟨r.val, hr⟩ := dite_eq_left hr
    have hfc : (fullMatEquiv Φ).symm c = Sum.inl ⟨c.val, hc⟩ := dite_eq_left hc
    rw [hfr, hfc]
    have hno : ¬ ∃ t : Fin (7 * m), 7 * m ≤ t.val ∧ r.val = valiantNegRow n m t.val ∧
        c.val = valiantNegCol n m t.val := fun ⟨t, htk, _⟩ ↦ by omega
    have hraw : valiantMatRaw Φ r.val c.val = valiantSignedPos Φ r.val c.val := by
      dsimp only [valiantMatRaw]
      exact ite_eq_left ⟨hr, hc⟩
    dsimp only [modPartialMat, Matrix.of_apply, n, m] at hno ⊢
    rw [hraw]
    simp only [hno, ↓reduceIte]
  · have hfr : (fullMatEquiv Φ).symm r = Sum.inl ⟨r.val, hr⟩ := dite_eq_left hr
    have hfc : (fullMatEquiv Φ).symm c = Sum.inr
        (⟨(c.val - d) / g, hdiv_lt hc⟩,
          ⟨(c.val - d) % g, Nat.mod_lt _ (by dsimp only [g]; omega)⟩) :=
      dite_eq_right hc
    rw [hfr, hfc]
    have hraw : valiantMatRaw Φ r.val c.val =
        (decide ((c.val - d) % g = 0) && decide (r.val = valiantNegRow n m ((c.val - d) / g))) := by
      dsimp only [valiantMatRaw]
      rw [ite_eq_right fun h ↦ hc h.2, ite_eq_left ⟨hr, Nat.le_of_not_lt hc⟩]
    dsimp only [modPartialMat, Matrix.of_apply]
    rw [hraw]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [n, m, g, K]
    by_cases h0 : (c.val - d) % (valiantK Φ + 2) = 0 <;>
      by_cases hrow : r.val = valiantNegRow Φ.numVars Φ.clauses.length
        ((c.val - d) / (valiantK Φ + 2)) <;>
      simp [h0, hrow]
  · have hfr : (fullMatEquiv Φ).symm r = Sum.inr
        (⟨(r.val - d) / g, hdiv_lt hr⟩,
          ⟨(r.val - d) % g, Nat.mod_lt _ (by dsimp only [g]; omega)⟩) :=
      dite_eq_right hr
    have hfc : (fullMatEquiv Φ).symm c = Sum.inl ⟨c.val, hc⟩ := dite_eq_left hc
    rw [hfr, hfc]
    have hraw : valiantMatRaw Φ r.val c.val =
        (decide ((r.val - d) % g = K + 1) &&
          decide (c.val = valiantNegCol n m ((r.val - d) / g))) := by
      dsimp only [valiantMatRaw]
      rw [ite_eq_right fun h ↦ hr h.1, ite_eq_right fun h ↦ hr h.1,
        ite_eq_left ⟨Nat.le_of_not_lt hr, hc⟩]
    dsimp only [modPartialMat, Matrix.of_apply]
    rw [hraw]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [n, m, K]
  · have hfr : (fullMatEquiv Φ).symm r = Sum.inr
        (⟨(r.val - d) / g, hdiv_lt hr⟩,
          ⟨(r.val - d) % g, Nat.mod_lt _ (by dsimp only [g]; omega)⟩) :=
      dite_eq_right hr
    have hfc : (fullMatEquiv Φ).symm c = Sum.inr
        (⟨(c.val - d) / g, hdiv_lt hc⟩,
          ⟨(c.val - d) % g, Nat.mod_lt _ (by dsimp only [g]; omega)⟩) :=
      dite_eq_right hc
    rw [hfr, hfc]
    have hraw : valiantMatRaw Φ r.val c.val =
        (decide ((r.val - d) / g = (c.val - d) / g) && decide ((r.val - d) % g ≤ (c.val - d) % g) &&
          !(decide ((r.val - d) % g = 0) && decide ((c.val - d) % g = K + 1))) := by
      dsimp only [valiantMatRaw]
      rw [ite_eq_right fun h ↦ hr h.1, ite_eq_right fun h ↦ hr h.1,
        ite_eq_right fun h ↦ hc h.2]
    dsimp only [modPartialMat, Matrix.of_apply]
    rw [hraw]
    simp only [negOneGadget_apply, Fin.ext_iff, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    dsimp only [g, K]
    by_cases hk : (r.val - d) / (valiantK Φ + 2) = (c.val - d) / (valiantK Φ + 2) <;>
      by_cases hle : (r.val - d) % (valiantK Φ + 2) ≤ (c.val - d) % (valiantK Φ + 2) <;>
      by_cases h0 : (r.val - d) % (valiantK Φ + 2) = 0 <;>
      by_cases h1c : (c.val - d) % (valiantK Φ + 2) = valiantK Φ + 1 <;>
      simp [hk, hle, h0, h1c]

/-- Exact modular permanent congruence between `valiantSignedMat Φ` and `valiantMat Φ` modulo
`2 ^ valiantK Φ`. -/
theorem valiantMat_permanent_modEq (Φ : ThreeSATInstance) :
    ((valiantSignedMat Φ).permanent : ZMod (2 ^ valiantK Φ)) =
      (zeroOnePermCount (valiantMat Φ) : ZMod (2 ^ valiantK Φ)) := by
  have hind : ∀ k ≤ 7 * Φ.clauses.length,
      (modPartialMat Φ k).permanent = (modPartialMat Φ 0).permanent := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [modPartialMat_succ Φ (by omega)]
      exact ih (by omega)
  rw [modPartialMat_zero, ← hind (7 * Φ.clauses.length) le_rfl, modPartialMat_top]

/-- Exact recovery of the satisfying-assignment cardinality of `Φ` from
`zeroOnePermCount (valiantMat Φ)` modulo `2 ^ valiantK Φ`. -/
theorem natCard_threeSAT_eq_valiantMat_perm (Φ : ThreeSATInstance) :
    Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ} =
      (zeroOnePermCount (valiantMat Φ) % 2 ^ valiantK Φ) / 2 ^ (3 * Φ.clauses.length) := by
  let cnt := Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ}
  have hperm := valiantSignedMat_permanent Φ
  have hmod := valiantMat_permanent_modEq Φ
  rw [hperm] at hmod
  have hcast : (((2 ^ (3 * Φ.clauses.length) * cnt : ℕ) : ℤ) : ZMod (2 ^ valiantK Φ)) =
      (zeroOnePermCount (valiantMat Φ) : ZMod (2 ^ valiantK Φ)) := by
    simpa only [cnt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast] using hmod
  rw [Int.cast_natCast] at hcast
  have hmodEq : (2 ^ (3 * Φ.clauses.length) * cnt) ≡
      zeroOnePermCount (valiantMat Φ) [MOD 2 ^ valiantK Φ] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hle : cnt ≤ 2 ^ Φ.numVars := by
    classical
    change Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ} ≤ 2 ^ Φ.numVars
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp)
  have hbound : cnt < 2 ^ (Φ.numVars + 1) :=
    hle.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlt : 2 ^ (3 * Φ.clauses.length) * cnt < 2 ^ valiantK Φ := by
    rw [valiantK_def, add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hbound (Nat.two_pow_pos _)
  have heq : 2 ^ (3 * Φ.clauses.length) * cnt =
      zeroOnePermCount (valiantMat Φ) % 2 ^ valiantK Φ := by
    rw [← Nat.mod_eq_of_lt hlt]
    exact hmodEq
  rw [← heq, Nat.mul_div_right _ (Nat.two_pow_pos _)]

/-! ### Section 3: Polynomial-Time Computability and `#3SAT` Reduction -/

section ValiantPolyHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma pfst [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] {β βΓ : Type} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pbne {f g : α → Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x != g x) :=
  (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

private lemma reencode_target_id {β βΓ : Type} {eb : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (eb ∘ f) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩

private lemma reencode_target {β βΓ : Type} {eb : β → List βΓ} {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, eb (f x) = g x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ by simpa [heq x] using M.outputsFun x }⟩

end ValiantPolyHelpers

/-- `valiantK` is computable in polynomial time under `(encodeThreeSAT, unaryUnit)`. -/
theorem computableInPolyTime_valiantK :
    ComputableInPolyTime encodeThreeSAT unaryUnit valiantK := by
  refine (padd (padd (pmul (pconst 3) computableInPolyTime_numClauses_threeSAT)
    computableInPolyTime_numVars_threeSAT) (pconst 1)).of_eq fun Φ ↦ ?_
  rfl

private lemma poly_valiantLitVar :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ valiantLitVar p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  let hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  let hj : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 / 3) :=
    pdiv psnd (pconst 3)
  let hr : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 % 3) :=
    pmod psnd (pconst 3)
  let hv1 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var
  let hv2 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var
  let hv3 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var
  refine (ComputableInPolyTime.ite (peq hr (pconst 0)) hv1
    (ComputableInPolyTime.ite (peq hr (pconst 1)) hv2 hv3)).of_eq fun ⟨Φ, ℓ⟩ ↦ ?_
  simp only [valiantLitVar_def, decide_eq_true_eq]
  rfl

private lemma poly_valiantLitPol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ valiantLitPol p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  let hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  let hj : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 / 3) :=
    pdiv psnd (pconst 3)
  let hr : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 % 3) :=
    pmod psnd (pconst 3)
  let hp1 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol
  let hp2 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol
  let hp3 := (hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol
  refine (ComputableInPolyTime.ite (peq hr (pconst 0)) hp1
    (ComputableInPolyTime.ite (peq hr (pconst 1)) hp2 hp3)).of_eq fun ⟨Φ, ℓ⟩ ↦ ?_
  simp only [valiantLitPol_def, decide_eq_true_eq]
  rfl

private lemma poly_valiantNegRow :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ valiantNegRow p.1.numVars p.1.clauses.length p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  let hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  let hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  let hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  let hvarEnd := pmul hn (padd (pconst 3) (pmul (pconst 12) hm))
  let hclauseEnd := padd hvarEnd (pmul (pconst 3) hm)
  let hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  let b1 := padd (padd hvarEnd (pmul (pconst 3) hk)) (pconst 2)
  let b2 := padd hclauseEnd (pmul (pconst 4) (psub hk hm))
  let b3 := padd (padd hclauseEnd (pmul (pconst 4) (psub hk (pmul (pconst 4) hm)))) (pconst 3)
  refine (ComputableInPolyTime.ite (plt hk hm) b1
    (ComputableInPolyTime.ite (plt hk (pmul (pconst 4) hm)) b2 b3)).of_eq fun ⟨Φ, k⟩ ↦ ?_
  simp only [valiantNegRow_def, decide_eq_true_eq]
  rfl

private lemma poly_valiantNegCol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ valiantNegCol p.1.numVars p.1.clauses.length p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  let hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  let hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  let hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  let hvarEnd := pmul hn (padd (pconst 3) (pmul (pconst 12) hm))
  let hclauseEnd := padd hvarEnd (pmul (pconst 3) hm)
  let hk : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  let b1 := padd (padd hvarEnd (pmul (pconst 3) hk)) (pconst 1)
  let b2 := padd (padd hclauseEnd (pmul (pconst 4) (psub hk hm))) (pconst 3)
  let b3 := padd (padd hclauseEnd (pmul (pconst 4) (psub hk (pmul (pconst 4) hm)))) (pconst 1)
  refine (ComputableInPolyTime.ite (plt hk hm) b1
    (ComputableInPolyTime.ite (plt hk (pmul (pconst 4) hm)) b2 b3)).of_eq fun ⟨Φ, k⟩ ↦ ?_
  simp only [valiantNegCol_def, decide_eq_true_eq]
  rfl

private def posVarBlock (Φ : ThreeSATInstance) (r c : ℕ) : Bool :=
  let m := Φ.clauses.length
  let L := 2 * (3 * m) + 1
  let V := 3 + 12 * m
  let varEnd := Φ.numVars * V
  let clauseEnd := varEnd + 3 * m
  let vr := r / V
  let or_ := r % V
  if c < varEnd then
    let vc := c / V
    let oc := c % V
    decide (vr = vc) &&
      if or_ = 0 then decide (oc = 1) || decide (oc = 1 + L)
      else
        let b := decide (or_ < 1 + L)
        let i := if or_ < 1 + L then or_ - 1 else or_ - (1 + L)
        decide (oc = or_) ||
          (if i + 1 < L then
            decide (oc = or_ + 1) &&
              !(decide (i % 2 = 0) && decide (valiantLitVar Φ (i / 2) = vr) &&
                (valiantLitPol Φ (i / 2) != b))
          else decide (oc = 0))
  else if clauseEnd ≤ c then
    let dc := c - clauseEnd
    let ℓc := dc / 4
    let pc := dc % 4
    decide (pc = 2) && decide (vr = valiantLitVar Φ ℓc) &&
      decide (or_ = 1 + (if valiantLitPol Φ ℓc then L else 0) + 2 * ℓc)
  else false

private def posClauseBlock (Φ : ThreeSATInstance) (r c : ℕ) : Bool :=
  let m := Φ.clauses.length
  let varEnd := Φ.numVars * (3 + 12 * m)
  let clauseEnd := varEnd + 3 * m
  let dr := r - varEnd
  if varEnd ≤ c && c < clauseEnd then
    let dc := c - varEnd
    let jr := dr / 3
    let kr := dr % 3
    let jc := dc / 3
    let kc := dc % 3
    decide (jr = jc) &&
      ((decide (kr = 0) && (decide (kc = 0) || decide (kc = 2))) ||
        (decide (kr = 1) && (decide (kc = 0) || decide (kc = 1))) ||
        (decide (kr = 2) && decide (kc = 2)))
  else if clauseEnd ≤ c then
    let dc := c - clauseEnd
    decide (dc % 4 = 0) && decide (dr = dc / 4)
  else false

private def posXorBlock (Φ : ThreeSATInstance) (r c : ℕ) : Bool :=
  let m := Φ.clauses.length
  let L := 2 * (3 * m) + 1
  let V := 3 + 12 * m
  let varEnd := Φ.numVars * V
  let clauseEnd := varEnd + 3 * m
  let dr := r - clauseEnd
  let ℓr := dr / 4
  let pr := dr % 4
  if c < varEnd then
    let vc := c / V
    let oc := c % V
    decide (pr = 3) && decide (vc = valiantLitVar Φ ℓr) &&
      decide (oc = 1 + (if valiantLitPol Φ ℓr then L else 0) + (2 * ℓr + 1))
  else if c < clauseEnd then
    let dc := c - varEnd
    decide (pr = 1) && decide (dc = ℓr)
  else
    let dc := c - clauseEnd
    let ℓc := dc / 4
    let pc := dc % 4
    decide (ℓr = ℓc) &&
      ((decide (pr = 0) && decide (pc = 0)) ||
        (decide (pr = 2) && decide (pc = 2)) ||
        (decide (pc = 1) && decide (pr ≠ 3)) ||
        (decide (pc = 3) && decide (pr ≠ 0)))

private lemma p3Φ :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeThreeSAT Prod.fst := pfst

private lemma p3r :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p ↦ p.2.1) := psnd.comp pfst

private lemma p3c :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p ↦ p.2.2) := psnd.comp psnd

private lemma p3n :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p ↦ p.1.numVars) := p3Φ.comp computableInPolyTime_numVars_threeSAT

private lemma p3m :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p ↦ p.1.clauses.length) := p3Φ.comp computableInPolyTime_numClauses_threeSAT

private lemma p3V :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p ↦ 3 + 12 * p.1.clauses.length) :=
  padd (pconst 3) (pmul (pconst 12) p3m)

private lemma p3varEnd :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p ↦ p.1.numVars * (3 + 12 * p.1.clauses.length)) :=
  pmul p3n p3V

private lemma p3clauseEnd :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit
      (fun p ↦ p.1.numVars * (3 + 12 * p.1.clauses.length) + 3 * p.1.clauses.length) :=
  padd p3varEnd (pmul (pconst 3) p3m)

private lemma poly_posVarBlock :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ posVarBlock p.1 p.2.1 p.2.2) := by
  let hL := padd (pmul (pconst 2) (pmul (pconst 3) p3m)) (pconst 1)
  let hvr := pdiv p3r p3V
  let hor := pmod p3r p3V
  let hvc := pdiv p3c p3V
  let hoc := pmod p3c p3V
  let hb := plt hor (padd (pconst 1) hL)
  let hi := ComputableInPolyTime.ite hb (psub hor (pconst 1)) (psub hor (padd (pconst 1) hL))
  let hidiv := pdiv hi (pconst 2)
  let hlvar := (p3Φ.prodMk hidiv).comp poly_valiantLitVar
  let hlpol := (p3Φ.prodMk hidiv).comp poly_valiantLitPol
  let hloopElse :=
    (peq hoc hor).or
      (ComputableInPolyTime.ite (plt (padd hi (pconst 1)) hL)
        ((peq hoc (padd hor (pconst 1))).and
          (((peq (pmod hi (pconst 2)) (pconst 0)).and (peq hlvar hvr)).and (pbne hlpol hb)).not)
        (peq hoc (pconst 0)))
  let hb1 := (peq hvr hvc).and
    (ComputableInPolyTime.ite (peq hor (pconst 0))
      ((peq hoc (pconst 1)).or (peq hoc (padd (pconst 1) hL))) hloopElse)
  let hdc := psub p3c p3clauseEnd
  let hℓc := pdiv hdc (pconst 4)
  let hpc := pmod hdc (pconst 4)
  let hℓvar := (p3Φ.prodMk hℓc).comp poly_valiantLitVar
  let hℓpol := (p3Φ.prodMk hℓc).comp poly_valiantLitPol
  let hb2 := ((peq hpc (pconst 2)).and (peq hvr hℓvar)).and
    (peq hor (padd (padd (pconst 1) (ComputableInPolyTime.ite hℓpol hL (pconst 0)))
      (pmul (pconst 2) hℓc)))
  refine (ComputableInPolyTime.ite (plt p3c p3varEnd) hb1
    (ComputableInPolyTime.ite (ple p3clauseEnd p3c) hb2 (pconst false))).of_eq fun ⟨Φ, r, c⟩ ↦ ?_
  simp only [posVarBlock, decide_eq_true_eq]
  rfl

private lemma poly_posClauseBlock :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ posClauseBlock p.1 p.2.1 p.2.2) := by
  let hdr := psub p3r p3varEnd
  let hdc := psub p3c p3varEnd
  let hjr := pdiv hdr (pconst 3)
  let hkr := pmod hdr (pconst 3)
  let hjc := pdiv hdc (pconst 3)
  let hkc := pmod hdc (pconst 3)
  let hb1 := (peq hjr hjc).and
    ((((peq hkr (pconst 0)).and ((peq hkc (pconst 0)).or (peq hkc (pconst 2)))).or
      ((peq hkr (pconst 1)).and ((peq hkc (pconst 0)).or (peq hkc (pconst 1))))).or
      ((peq hkr (pconst 2)).and (peq hkc (pconst 2))))
  let hdc2 := psub p3c p3clauseEnd
  let hb2 := (peq (pmod hdc2 (pconst 4)) (pconst 0)).and (peq hdr (pdiv hdc2 (pconst 4)))
  refine (ComputableInPolyTime.ite ((ple p3varEnd p3c).and (plt p3c p3clauseEnd)) hb1
    (ComputableInPolyTime.ite (ple p3clauseEnd p3c) hb2 (pconst false))).of_eq fun ⟨Φ, r, c⟩ ↦ ?_
  simp only [posClauseBlock, decide_eq_true_eq]

private lemma poly_posXorBlock :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ posXorBlock p.1 p.2.1 p.2.2) := by
  let hL := padd (pmul (pconst 2) (pmul (pconst 3) p3m)) (pconst 1)
  let hdr := psub p3r p3clauseEnd
  let hℓr := pdiv hdr (pconst 4)
  let hpr := pmod hdr (pconst 4)
  let hvc := pdiv p3c p3V
  let hoc := pmod p3c p3V
  let hℓvar := (p3Φ.prodMk hℓr).comp poly_valiantLitVar
  let hℓpol := (p3Φ.prodMk hℓr).comp poly_valiantLitPol
  let hb1 := ((peq hpr (pconst 3)).and (peq hvc hℓvar)).and
    (peq hoc (padd (padd (pconst 1) (ComputableInPolyTime.ite hℓpol hL (pconst 0)))
      (padd (pmul (pconst 2) hℓr) (pconst 1))))
  let hb2 := (peq hpr (pconst 1)).and (peq (psub p3c p3varEnd) hℓr)
  let hdc := psub p3c p3clauseEnd
  let hℓc := pdiv hdc (pconst 4)
  let hpc := pmod hdc (pconst 4)
  let hb3 := (peq hℓr hℓc).and
    ((((peq hpr (pconst 0)).and (peq hpc (pconst 0))).or
      ((peq hpr (pconst 2)).and (peq hpc (pconst 2)))).or
      ((peq hpc (pconst 1)).and (peq hpr (pconst 3)).not) |>.or
      ((peq hpc (pconst 3)).and (peq hpr (pconst 0)).not))
  refine (ComputableInPolyTime.ite (plt p3c p3varEnd) hb1
    (ComputableInPolyTime.ite (plt p3c p3clauseEnd) hb2 hb3)).of_eq fun ⟨Φ, r, c⟩ ↦ ?_
  simp only [posXorBlock, decide_eq_true_eq, ne_eq, decide_not]
  rfl

private lemma poly_valiantSignedPos :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ valiantSignedPos p.1 p.2.1 p.2.2) := by
  let hdim := padd p3clauseEnd (pmul (pconst 12) p3m)
  let hOut := ((plt p3r hdim).and (plt p3c hdim)).not
  refine (ComputableInPolyTime.ite hOut (pconst false)
    (ComputableInPolyTime.ite (plt p3r p3varEnd) poly_posVarBlock
      (ComputableInPolyTime.ite (plt p3r p3clauseEnd) poly_posClauseBlock
        poly_posXorBlock))).of_eq fun ⟨Φ, r, c⟩ ↦ ?_
  simp only [valiantSignedPos_def, posVarBlock, posClauseBlock, posXorBlock, decide_eq_true_eq]

private lemma poly_valiantMatRaw :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ valiantMatRaw p.1 p.2.1 p.2.2) := by
  let hK := p3Φ.comp computableInPolyTime_valiantK
  let hd := padd p3varEnd (pmul (pconst 15) p3m)
  let hg := padd hK (pconst 2)
  let h1 := (plt p3r hd).and (plt p3c hd)
  let h2 := (plt p3r hd).and (ple hd p3c)
  let h3 := (ple hd p3r).and (plt p3c hd)
  let hb2 := (peq (pmod (psub p3c hd) hg) (pconst 0)).and
    (peq p3r ((p3Φ.prodMk (pdiv (psub p3c hd) hg)).comp poly_valiantNegRow))
  let hb3 := (peq (pmod (psub p3r hd) hg) (padd hK (pconst 1))).and
    (peq p3c ((p3Φ.prodMk (pdiv (psub p3r hd) hg)).comp poly_valiantNegCol))
  let hkr := pdiv (psub p3r hd) hg
  let hir := pmod (psub p3r hd) hg
  let hkc := pdiv (psub p3c hd) hg
  let hic := pmod (psub p3c hd) hg
  let hb4 := ((peq hkr hkc).and (ple hir hic)).and
    (((peq hir (pconst 0)).and (peq hic (padd hK (pconst 1)))).not)
  refine (ComputableInPolyTime.ite h1 poly_valiantSignedPos
    (ComputableInPolyTime.ite h2 hb2
      (ComputableInPolyTime.ite h3 hb3 hb4))).of_eq fun ⟨Φ, r, c⟩ ↦ ?_
  simp only [valiantMatRaw, valiantSignedDim_def, Bool.and_eq_true, decide_eq_true_eq]
  rfl

private lemma list_finRange_flatMap_eq_range {D : ℕ} (f : Fin D → Fin D → Bool) :
    ((List.finRange D).flatMap fun i ↦ (List.finRange D).map fun j ↦ f i j) =
      (List.range (D * D)).map fun idx ↦
        if h : idx < D * D then
          have hD : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
          f ⟨idx / D, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨idx % D, Nat.mod_lt _ hD⟩
        else false := by
  have hlen1 : ((List.finRange D).flatMap fun i ↦ (List.finRange D).map fun j ↦ f i j).length =
      D * D := by
    simp [List.length_flatMap, List.sum_replicate]
  refine List.ext_getElem (by simp [hlen1]) fun idx h1 h2 ↦ ?_
  have hidx : idx < D * D := by simpa [List.length_map, List.length_range] using h2
  have hD : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hidx
  have hdiv : idx / D < D := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmod : idx % D < D := Nat.mod_lt _ hD
  have hget2 : ((List.range (D * D)).map fun k ↦
      if h : k < D * D then
        have hDk : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
        f ⟨k / D, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨k % D, Nat.mod_lt _ hDk⟩
      else false)[idx]'h2 = f ⟨idx / D, hdiv⟩ ⟨idx % D, hmod⟩ := by
    simp [hidx]
  rw [hget2]
  have hdm : idx = (idx / D) * D + idx % D := by rw [mul_comm, Nat.div_add_mod]
  have hget1 : ∀ (L : List (Fin D)) (k : ℕ) (hk : k < L.length) (r : Fin D),
      (L.flatMap fun i ↦ (List.finRange D).map fun j ↦ f i j)[k * D + r.val]'(by
        simp [List.length_flatMap, List.sum_replicate]; nlinarith [r.isLt]) =
        f (L[k]'hk) r := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk r
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [r.isLt])]
        simp
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; nlinarith)]
        have hsub : (k + 1) * D + r.val - ((List.finRange D).map fun j ↦ f a j).length =
            k * D + r.val := by
          simp [Nat.add_one_mul]
          omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk) r
  have h1eq := hget1 (List.finRange D) (idx / D) (by simp [hdiv]) ⟨idx % D, hmod⟩
  have hfin : (List.finRange D)[idx / D]'(by simp [hdiv]) = ⟨idx / D, hdiv⟩ := by
    ext; simp
  rw [hfin] at h1eq
  have hget_idx : ∀ (L : List Bool) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro L i j hi hj rfl; rfl
  rw [hget_idx _ h1 (by simp [hlen1, ← hdm, hidx]) hdm]
  exact h1eq

/-- `valiantMat` is computable in polynomial time under `(encodeThreeSAT, encodeZeroOneMatrix)`. -/
theorem computableInPolyTime_valiantMat :
    ComputableInPolyTime encodeThreeSAT encodeZeroOneMatrix valiantMat := by
  have hDim : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ (valiantMat Φ).1) := by
    let hm := computableInPolyTime_numClauses_threeSAT
    let hn := computableInPolyTime_numVars_threeSAT
    let hd := padd (pmul hn (padd (pconst 3) (pmul (pconst 12) hm))) (pmul (pconst 15) hm)
    let htot := padd hd (pmul (pmul (pconst 7) hm) (padd computableInPolyTime_valiantK (pconst 2)))
    exact htot.of_eq fun Φ ↦ by simp [valiantMat_fst, valiantSignedDim_def]
  have hDimSq : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ (valiantMat Φ).1 * (valiantMat Φ).1) := pmul hDim hDim
  have hEntry : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p : ThreeSATInstance × ℕ ↦
        valiantMatRaw p.1 (p.2 / (valiantMat p.1).1) (p.2 % (valiantMat p.1).1)) := by
    let hΦ : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeThreeSAT
        Prod.fst := pfst
    let hD := hΦ.comp hDim
    let hr := pdiv psnd hD
    let hc := pmod psnd hD
    exact (hΦ.prodMk (hr.prodMk hc)).comp poly_valiantMatRaw
  have hBits : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (List.finRange (valiantMat Φ).1).flatMap fun i ↦
        (List.finRange (valiantMat Φ).1).map fun j ↦ (valiantMat Φ).2 i j) := by
    refine (hDimSq.build_bool_list hEntry).of_eq fun Φ ↦ ?_
    symm
    rw [list_finRange_flatMap_eq_range fun i j ↦ (valiantMat Φ).2 i j]
    refine List.map_congr_left fun idx hidx ↦ ?_
    have hlt : idx < (valiantMat Φ).1 * (valiantMat Φ).1 := List.mem_range.mp hidx
    rw [dite_eq_left hlt]
    rfl
  have hPair := hDim.prodMk hBits
  have hRaw := reencode_target_id hPair
  have hSwapped := hRaw.comp (computableInPolyTime_map (Sum.swap : Unit ⊕ Bool → Bool ⊕ Unit))
  exact reencode_target hSwapped fun Φ ↦ by simp [encodeZeroOneMatrix_def]

/-- Satisfying-assignment counting for 3-SAT is polynomial-time Turing reducible to
`zeroOnePermCount` modulo `2 ^ valiantK Φ`. -/
theorem natCard_threeSAT_polyTimeTuringReducible_zeroOnePermCount :
    PolyTimeTuringReducibleFun encodeThreeSAT encodeZeroOneMatrix
      (fun Φ ↦ Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ})
      zeroOnePermCount := by
  let enc := encodeProdList encodeThreeSAT encodeBinaryNat
  have hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  have hans : ComputableInPolyTime enc encodeBinaryNat Prod.snd := psnd
  have hK : ComputableInPolyTime enc unaryUnit (fun p ↦ valiantK p.1) :=
    hΦ.comp computableInPolyTime_valiantK
  have h3m : ComputableInPolyTime enc unaryUnit (fun p ↦ 3 * p.1.clauses.length) :=
    pmul (pconst 3) (hΦ.comp computableInPolyTime_numClauses_threeSAT)
  have hpost : ComputableInPolyTime enc encodeBinaryNat
      (fun p ↦ (p.2 % 2 ^ valiantK p.1) / 2 ^ (3 * p.1.clauses.length)) :=
    (((hans.prodMk hK).comp computableInPolyTime_modPowTwo_binary).prodMk h3m).comp
      computableInPolyTime_divPowTwo_binary
  exact PolyTimeTuringReducibleFun.of_poly_map_post_of_inSharpP encodeZeroOneMatrix_injective
    zeroOnePermCount_inSharpP valiantMat computableInPolyTime_valiantMat
    (fun p ↦ (p.2 % 2 ^ valiantK p.1) / 2 ^ (3 * p.1.clauses.length)) hpost
    natCard_threeSAT_eq_valiantMat_perm

end Computability
