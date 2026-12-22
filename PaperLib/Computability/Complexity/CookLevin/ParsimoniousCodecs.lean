module

public import PaperLib.Computability.Complexity.CookLevin.ParsimoniousGadgets
public import PaperLib.Computability.Complexity.CookLevin.Tableau

/-!
# Canonical Bit Codecs and Parsimonious Local Tableau Relations

Establishes injectivity and canonicality predicates (`Computability.isCanonOptFinBits`,
`Computability.isCanonCtrlBits`) for fixed-width little-endian binary codecs from
`PaperLib.Computability.Complexity.CookLevin.Tableau`, and defines the parsimonious local
Boolean transition relations (`Computability.parsRelCtrl`, `Computability.parsRelHead`,
`Computability.parsRelCell`, `Computability.parsRelFixSym`, `Computability.parsRelWitnessCell`)
together with the uniform auxiliary-variable bound `Computability.parsMicroAuxBound`.

## Main declarations

- **Canonical bit-vector codecs**: `Computability.decodeNatBits_lt_two_pow`,
  `Computability.decodeNatBits_injective`, `Computability.decodeNatBits_eq_iff`,
  `Computability.isCanonOptFinBits`, `Computability.isCanonOptFinBits_and_decodeOptFinBits_iff`,
  `Computability.decodeOptFinBits_eq_some_iff`, `Computability.isCanonCtrlBits`,
  `Computability.isCanonCtrlBits_and_decodeCtrlBits_iff`,
  `Computability.decodeCtrlBits_eq_some_iff`.
- **Parsimonious local tableau relations**: `Computability.parsRelCtrl`,
  `Computability.parsRelHead`, `Computability.parsRelCell`, `Computability.parsRelFixSym`,
  `Computability.parsRelWitnessCell`, `Computability.parsMicroAuxBound`,
  `Computability.parsMicroAuxBound_pos`.
-/

public section

namespace Computability

open Turing

/-! ### Section 1: Canonical Fixed-Width Binary Codecs and Injectivity -/

/-- Every `w`-bit little-endian vector decodes strictly below `2 ^ w`. -/
theorem decodeNatBits_lt_two_pow {w : ℕ} (f : Fin w → Bool) : decodeNatBits f < 2 ^ w := by
  induction w with
  | zero =>
    rw [decodeNatBits_zero]
    decide
  | succ w ih =>
    rw [decodeNatBits_succ, pow_succ']
    have h := ih (f ∘ Fin.succ)
    cases f 0 <;> simp <;> omega

/-- Little-endian `w`-bit decoding `decodeNatBits` is injective on `Fin w → Bool`. -/
theorem decodeNatBits_injective {w : ℕ} : Function.Injective (decodeNatBits (w := w)) := by
  induction w with
  | zero =>
    intro f g _
    funext i
    exact Fin.elim0 i
  | succ w ih =>
    intro f g h
    rw [decodeNatBits_succ, decodeNatBits_succ] at h
    have hf0 : f 0 = g 0 := by
      have hmod := congrArg (· % 2) h
      cases hfb : f 0 <;> cases hgb : g 0 <;> simp [hfb, hgb] at hmod ⊢
    have htl : f ∘ Fin.succ = g ∘ Fin.succ := by
      apply ih
      rw [hf0] at h
      omega
    funext i
    exact Fin.cases hf0 (fun j ↦ congrFun htl j) i

private lemma decodeNatBits_testBit {w x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits (fun i : Fin w ↦ Nat.testBit x i.val) = x := by
  induction w generalizing x with
  | zero =>
    rw [decodeNatBits_zero]
    simp only [pow_zero] at hx
    omega
  | succ w ih =>
    rw [decodeNatBits_succ]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.val) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.val) := by
      funext i
      simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this
      simp
      omega

/-- Exact bit-vector characterization for `decodeNatBits f = x` when `x < 2 ^ w`. -/
theorem decodeNatBits_eq_iff {w : ℕ} (f : Fin w → Bool) {x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits f = x ↔ f = fun i : Fin w ↦ Nat.testBit x i.val :=
  ⟨fun h ↦ decodeNatBits_injective (h.trans (decodeNatBits_testBit hx).symm),
   fun h ↦ h ▸ decodeNatBits_testBit hx⟩

private lemma decodeNatBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    decodeNatBits (encodeOptFinBits N o) = match o with | none => 0 | some x => x.val + 1 := by
  let k := match o with | none => 0 | some x => x.val + 1
  have hfun : encodeOptFinBits N o = fun i : Fin (bitWidth (N + 1)) ↦ Nat.testBit k i.val :=
    funext fun i ↦ encodeOptFinBits_def N o i
  rw [hfun]
  refine decodeNatBits_testBit (lt_two_pow_bitWidth ?_)
  cases o with
  | none => exact Nat.zero_lt_succ N
  | some x => exact Nat.succ_lt_succ x.isLt

/-- Canonicality predicate for `Option (Fin N)` bit-vectors (`decodeNatBits f ≤ N`). -/
@[expose] def isCanonOptFinBits (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) : Bool :=
  decide (decodeNatBits f ≤ N)

/-- Definitional unfolding of `Computability.isCanonOptFinBits`. -/
lemma isCanonOptFinBits_def (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) :
    isCanonOptFinBits N f = decide (decodeNatBits f ≤ N) := rfl

/-- Canonicality holds for every `encodeOptFinBits N o`. -/
@[simp] lemma isCanonOptFinBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    isCanonOptFinBits N (encodeOptFinBits N o) = true := by
  rw [isCanonOptFinBits_def, decodeNatBits_encodeOptFinBits, decide_eq_true_eq]
  cases o with
  | none => exact Nat.zero_le N
  | some x => exact x.isLt

/-- Exact canonical encoding characterization for `Option (Fin N)` bit-vectors. -/
theorem isCanonOptFinBits_and_decodeOptFinBits_iff (N : ℕ)
    (f : Fin (bitWidth (N + 1)) → Bool) (o : Option (Fin N)) :
    (isCanonOptFinBits N f = true ∧ decodeOptFinBits N f = o) ↔
      f = encodeOptFinBits N o := by
  constructor
  · rintro ⟨hcan, hdec⟩
    rw [isCanonOptFinBits_def, decide_eq_true_eq] at hcan
    rw [decodeOptFinBits_def] at hdec
    cases o with
    | none =>
      have h0 : decodeNatBits f = 0 := by
        rcases hd : decodeNatBits f with _ | k
        · rfl
        · rw [hd] at hdec hcan
          dsimp only at hdec
          have hk : k < N := by omega
          rw [dite_eq_left hk] at hdec
          cases hdec
      exact decodeNatBits_injective (h0.trans (decodeNatBits_encodeOptFinBits N none).symm)
    | some x =>
      rcases hd : decodeNatBits f with _ | k
      · rw [hd] at hdec
        cases hdec
      · rw [hd] at hdec hcan
        dsimp only at hdec
        have hk : k < N := by omega
        rw [dite_eq_left hk] at hdec
        have hx : k = x.val := congrArg Fin.val (Option.some.inj hdec)
        exact decodeNatBits_injective (by
          rw [hd, hx, decodeNatBits_encodeOptFinBits])
  · rintro rfl
    exact ⟨isCanonOptFinBits_encodeOptFinBits N o, decodeOptFinBits_encodeOptFinBits N o⟩

/-- Decoding `some x : Option (Fin N)` automatically forces canonical bit representation. -/
theorem decodeOptFinBits_eq_some_iff {N : ℕ} (f : Fin (bitWidth (N + 1)) → Bool) (x : Fin N) :
    decodeOptFinBits N f = some x ↔ f = encodeOptFinBits N (some x) := by
  constructor
  · intro hdec
    have hcan : isCanonOptFinBits N f = true := by
      rw [isCanonOptFinBits_def, decide_eq_true_eq]
      rw [decodeOptFinBits_def] at hdec
      rcases hd : decodeNatBits f with _ | k
      · rw [hd] at hdec; cases hdec
      · rw [hd] at hdec
        dsimp only at hdec
        split_ifs at hdec with hk
        omega
    exact (isCanonOptFinBits_and_decodeOptFinBits_iff N f (some x)).mp ⟨hcan, hdec⟩
  · rintro rfl
    exact decodeOptFinBits_encodeOptFinBits N (some x)

/-- Canonicality predicate for control bit-vectors `(opc, v)` of width
`bitWidth (nPC + 1) + bitWidth nσ`. -/
@[expose] def isCanonCtrlBits (nPC nσ : ℕ)
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) : Bool :=
  let opcBits : Fin (bitWidth (nPC + 1)) → Bool :=
    fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  let vn := decodeNatBits fun i : Fin (bitWidth nσ) ↦
    f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩
  isCanonOptFinBits nPC opcBits && decide (vn < nσ)

/-- Definitional unfolding of `Computability.isCanonCtrlBits`. -/
lemma isCanonCtrlBits_def (nPC nσ : ℕ)
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    isCanonCtrlBits nPC nσ f =
      let opcBits : Fin (bitWidth (nPC + 1)) → Bool :=
        fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let vn := decodeNatBits fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩
      isCanonOptFinBits nPC opcBits && decide (vn < nσ) := rfl

/-- Canonicality holds for every `encodeCtrlBits nPC nσ opc v`. -/
@[simp] lemma isCanonCtrlBits_encodeCtrlBits {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    isCanonCtrlBits nPC nσ (encodeCtrlBits nPC nσ opc v) = true := by
  rw [isCanonCtrlBits_def, Bool.and_eq_true, decide_eq_true_eq]
  have hopc_eq :
      (fun i : Fin (bitWidth (nPC + 1)) ↦
        encodeCtrlBits nPC nσ opc v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
      encodeOptFinBits nPC opc := by
    funext i
    rw [encodeCtrlBits_def, dite_eq_left i.isLt]
  have hv_eq :
      (fun i : Fin (bitWidth nσ) ↦
        encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
      fun i : Fin (bitWidth nσ) ↦ Nat.testBit v.val i.val := by
    funext i
    rw [encodeCtrlBits_def, dite_eq_right (by dsimp only; omega)]
    simp
  refine ⟨?_, ?_⟩
  · rw [hopc_eq]
    exact isCanonOptFinBits_encodeOptFinBits nPC opc
  · rw [hv_eq, decodeNatBits_testBit (lt_two_pow_bitWidth v.isLt)]
    exact v.isLt

/-- Exact canonical encoding characterization for control bit-vectors `encodeCtrlBits`. -/
theorem isCanonCtrlBits_and_decodeCtrlBits_iff {nPC nσ : ℕ}
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool)
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    (isCanonCtrlBits nPC nσ f = true ∧ decodeCtrlBits nPC nσ f = (opc, some v)) ↔
      f = encodeCtrlBits nPC nσ opc v := by
  constructor
  · rintro ⟨hcan, hdec⟩
    rw [isCanonCtrlBits_def, Bool.and_eq_true, decide_eq_true_eq] at hcan
    rw [decodeCtrlBits_def] at hdec
    dsimp only at hcan hdec
    have hopc_bits :
        (fun i : Fin (bitWidth (nPC + 1)) ↦
          f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = encodeOptFinBits nPC opc :=
      (isCanonOptFinBits_and_decodeOptFinBits_iff nPC _ opc).mp
        ⟨hcan.1, congrArg Prod.fst hdec⟩
    have hvn : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) = v.val := by
      have hv2 := congrArg Prod.snd hdec
      dsimp only at hv2
      rw [dite_eq_left hcan.2] at hv2
      exact congrArg Fin.val (Option.some.inj hv2)
    have hv_bits :
        (fun i : Fin (bitWidth nσ) ↦
          f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
        fun i : Fin (bitWidth nσ) ↦ Nat.testBit v.val i.val :=
      (decodeNatBits_eq_iff _ (lt_two_pow_bitWidth v.isLt)).mp hvn
    funext i
    rw [encodeCtrlBits_def]
    by_cases hi : i.val < bitWidth (nPC + 1)
    · rw [dite_eq_left hi]
      exact congrFun hopc_bits ⟨i.val, hi⟩
    · rw [dite_eq_right hi]
      have hj : i.val - bitWidth (nPC + 1) < bitWidth nσ := by omega
      have heq : (⟨bitWidth (nPC + 1) + (i.val - bitWidth (nPC + 1)),
          Nat.add_lt_add_left hj _⟩ : Fin (bitWidth (nPC + 1) + bitWidth nσ)) = i :=
        Fin.ext (by dsimp only; omega)
      have hv_i := congrFun hv_bits ⟨i.val - bitWidth (nPC + 1), hj⟩
      dsimp only at hv_i
      rwa [heq] at hv_i
  · rintro rfl
    exact ⟨isCanonCtrlBits_encodeCtrlBits opc v, decodeCtrlBits_encodeCtrlBits opc v⟩

/-- Decoding `(some pc, some v)` automatically forces canonical control bit representation. -/
theorem decodeCtrlBits_eq_some_iff {nPC nσ : ℕ}
    (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool)
    (pc : Fin nPC) (v : Fin nσ) :
    decodeCtrlBits nPC nσ f = (some pc, some v) ↔ f = encodeCtrlBits nPC nσ (some pc) v := by
  constructor
  · intro hdec
    rw [decodeCtrlBits_def] at hdec
    dsimp only at hdec
    have hopc : decodeOptFinBits nPC
        (fun i : Fin (bitWidth (nPC + 1)) ↦
          f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = some pc :=
      congrArg Prod.fst hdec
    have hv2 := congrArg Prod.snd hdec
    dsimp only at hv2
    have hvn : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) < nσ := by
      split_ifs at hv2 with hlt
      exact hlt
    have hopc_can : isCanonOptFinBits nPC
        (fun i : Fin (bitWidth (nPC + 1)) ↦
          f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) = true :=
      ((isCanonOptFinBits_and_decodeOptFinBits_iff nPC _ (some pc)).mpr
        ((decodeOptFinBits_eq_some_iff _ pc).mp hopc)).1
    have hcan : isCanonCtrlBits nPC nσ f = true := by
      rw [isCanonCtrlBits_def, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hopc_can, hvn⟩
    exact (isCanonCtrlBits_and_decodeCtrlBits_iff f (some pc) v).mp ⟨hcan, by
      rw [decodeCtrlBits_def]; exact hdec⟩
  · rintro rfl
    exact decodeCtrlBits_encodeCtrlBits (some pc) v

/-! ### Section 2: Parsimonious Local Boolean Relations and Auxiliary Bound -/

/-- Parsimonious control-step relation: enforces `microRelCtrl M` together with canonicality
of the target control slot `ctrl(t + 1)`. -/
@[expose] def parsRelCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (2 * microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c1Bits : Fin (microBCtrl M) → Bool :=
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by have hi : i.val < microBCtrl M := i.isLt; omega⟩
  microRelCtrl M w && isCanonCtrlBits M.nPC M.nσ c1Bits

/-- Definitional unfolding of `Computability.parsRelCtrl`. -/
lemma parsRelCtrl_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (2 * microBCtrl M + microBSym M) → Bool) :
    parsRelCtrl M w =
      let c1Bits : Fin (microBCtrl M) → Bool :=
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by have hi : i.val < microBCtrl M := i.isLt; omega⟩
      microRelCtrl M w && isCanonCtrlBits M.nPC M.nσ c1Bits := rfl

/-- Parsimonious head-symbol relation at `(ctrl(t), headSym(t), cell(t, k, 0))`: enforces
canonicality of `headSym(t)`, equals `cell(t, k, 0)` when reading stack `k`, and forces `hs = none`
for halted or non-reading instructions. -/
@[expose] def parsRelHead {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) :
    (Fin (microBCtrl M + 2 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by have hi : i.val < microBCtrl M := i.isLt; omega⟩
  let hsBits : Fin (microBSym M) → Bool :=
    fun i ↦ w ⟨microBCtrl M + i.val, by have hi : i.val < microBSym M := i.isLt; omega⟩
  let hs := decodeOptFinBits M.C hsBits
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by have hi : i.val < microBSym M := i.isLt; omega⟩
  isCanonOptFinBits M.C hsBits &&
    match c0.1, c0.2 with
    | none, some _ => decide (hs = none)
    | some pc, some _ =>
      match M.prog pc with
      | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
      | _ => decide (hs = none)
    | _, _ => false

/-- Definitional unfolding of `Computability.parsRelHead`. -/
lemma parsRelHead_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (w : Fin (microBCtrl M + 2 * microBSym M) → Bool) :
    parsRelHead M k w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by have hi : i.val < microBCtrl M := i.isLt; omega⟩
      let hsBits : Fin (microBSym M) → Bool :=
        fun i ↦ w ⟨microBCtrl M + i.val, by have hi : i.val < microBSym M := i.isLt; omega⟩
      let hs := decodeOptFinBits M.C hsBits
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by have hi : i.val < microBSym M := i.isLt; omega⟩
      isCanonOptFinBits M.C hsBits &&
        match c0.1, c0.2 with
        | none, some _ => decide (hs = none)
        | some pc, some _ =>
          match M.prog pc with
          | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
          | _ => decide (hs = none)
        | _, _ => false := rfl

/-- Parsimonious cell transition relation: enforces `microRelCell M k isZero isLast` together with
canonicality of the target cell `cell(t + 1, k, j)`. -/
@[expose] def parsRelCell {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (isZero isLast : Bool) : (Fin (microBCtrl M + 4 * microBSym M) → Bool) → Bool := fun w ↦
  let nextBits : Fin (microBSym M) → Bool :=
    fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
      by have hi : i.val < microBSym M := i.isLt; omega⟩
  microRelCell M k isZero isLast w && isCanonOptFinBits M.C nextBits

/-- Definitional unfolding of `Computability.parsRelCell`. -/
lemma parsRelCell_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (isZero isLast : Bool) (w : Fin (microBCtrl M + 4 * microBSym M) → Bool) :
    parsRelCell M k isZero isLast w =
      let nextBits : Fin (microBSym M) → Bool :=
        fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
          by have hi : i.val < microBSym M := i.isLt; omega⟩
      microRelCell M k isZero isLast w && isCanonOptFinBits M.C nextBits := rfl

/-- Parsimonious fixed-symbol relation: forces `w = encodeOptFinBits M.C o`. -/
@[expose] def parsRelFixSym {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C)) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  isCanonOptFinBits M.C w && microRelFixSym M o w

/-- Definitional unfolding of `Computability.parsRelFixSym`. -/
lemma parsRelFixSym_def {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C))
    (w : Fin (microBSym M) → Bool) :
    parsRelFixSym M o w = (isCanonOptFinBits M.C w && microRelFixSym M o w) := rfl

/-- Exact characterization of `parsRelFixSym`. -/
@[simp] theorem parsRelFixSym_eq_true_iff {tm : FinTM2} (M : MicroCompiled tm)
    (o : Option (Fin M.C)) (w : Fin (microBSym M) → Bool) :
    parsRelFixSym M o w = true ↔ w = encodeOptFinBits M.C o := by
  rw [parsRelFixSym_def, microRelFixSym_def, Bool.and_eq_true, decide_eq_true_eq]
  exact isCanonOptFinBits_and_decodeOptFinBits_iff M.C w o

/-- Parsimonious witness-cell relation: enforces canonical encoding of `none` or `some (inR b)`. -/
@[expose] def parsRelWitnessCell {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  isCanonOptFinBits M.C w && microRelWitnessCell M inR w

/-- Definitional unfolding of `Computability.parsRelWitnessCell`. -/
lemma parsRelWitnessCell_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (w : Fin (microBSym M) → Bool) :
    parsRelWitnessCell M inR w = (isCanonOptFinBits M.C w && microRelWitnessCell M inR w) := rfl

@[simp] lemma parsRelWitnessCell_encodeOptFinBits_none {tm : FinTM2} (M : MicroCompiled tm)
    (inR : Bool → Fin M.C) :
    parsRelWitnessCell M inR (encodeOptFinBits M.C none) = true := by
  rw [parsRelWitnessCell_def, isCanonOptFinBits_encodeOptFinBits, Bool.true_and,
    microRelWitnessCell_def, decodeOptFinBits_encodeOptFinBits]

@[simp] lemma parsRelWitnessCell_encodeOptFinBits_some {tm : FinTM2} (M : MicroCompiled tm)
    (inR : Bool → Fin M.C) (b : Bool) :
    parsRelWitnessCell M inR (encodeOptFinBits M.C (some (inR b))) = true := by
  rw [parsRelWitnessCell_def, isCanonOptFinBits_encodeOptFinBits, Bool.true_and,
    microRelWitnessCell_def, decodeOptFinBits_encodeOptFinBits]
  cases b <;> simp

/-- Machine-static uniform upper bound `≥ 1` on auxiliary variable counts of all parsimonious
compiled tableau gadgets. -/
@[expose] def parsMicroAuxBound {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : ℕ :=
  let b1 := max (parsCompileBoolRel (microRelInitCtrl M)).2 (parsCompileBoolRel (parsRelCtrl M)).2
  let b2 := max (parsCompileBoolRel (parsRelFixSym M none)).2
    (max (parsCompileBoolRel (parsRelWitnessCell M inR)).2
      (max (parsCompileBoolRel (microRelWitnessBlank M)).2
        (parsCompileBoolRel (microRelAccept M isAcceptSym)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (parsCompileBoolRel (parsRelHead M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (parsCompileBoolRel (parsRelFixSym M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (parsCompileBoolRel (parsRelCell M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

/-- Definitional unfolding of `Computability.parsMicroAuxBound`. -/
lemma parsMicroAuxBound_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) :
    parsMicroAuxBound M inR isAcceptSym =
      let b1 := max (parsCompileBoolRel (microRelInitCtrl M)).2
        (parsCompileBoolRel (parsRelCtrl M)).2
      let b2 := max (parsCompileBoolRel (parsRelFixSym M none)).2
        (max (parsCompileBoolRel (parsRelWitnessCell M inR)).2
          (max (parsCompileBoolRel (microRelWitnessBlank M)).2
            (parsCompileBoolRel (microRelAccept M isAcceptSym)).2))
      let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (parsCompileBoolRel (parsRelHead M k)).2
      let b4 := Finset.univ.sup fun c : Fin M.C ↦ (parsCompileBoolRel (parsRelFixSym M (some c))).2
      let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
        (parsCompileBoolRel (parsRelCell M p.1 p.2.1 p.2.2)).2
      max 1 (max b1 (max b2 (max b3 (max b4 b5)))) := rfl

/-- `parsMicroAuxBound M inR isAcceptSym` is strictly positive. -/
lemma parsMicroAuxBound_pos {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : 0 < parsMicroAuxBound M inR isAcceptSym :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

end Computability
