module

public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.CookLevin.MicroMachine

/-!
# Tableau Encoding and Local Boolean Gadgets for Cook–Levin

Bitwise spacetime tableau encoding (`Computability.TableauParams`) and fixed-arity Boolean relation
gadgets for the Cook–Levin reduction from any uniform finite-stack micro-machine
(`Computability.MicroCompiled`) of a polynomial-time verifier (`Turing.FinTM2`) to canonical 3-SAT
(`Computability.ThreeSATInstance`).

## Main declarations

- **Bit-vector codecs**: `Computability.bitWidth`, `Computability.lt_two_pow_bitWidth`,
  `Computability.decodeNatBits`, `Computability.encodeOptFinBits`, `Computability.decodeOptFinBits`,
  `Computability.encodeCtrlBits`, `Computability.decodeCtrlBits`.
- **Machine-static local relations**: `Computability.microBCtrl`, `Computability.microBSym`,
  `Computability.microRelInitCtrl`, `Computability.microRelCtrl`, `Computability.microRelHead`,
  `Computability.microRelCell`, `Computability.microRelFixSym`,
  `Computability.microRelWitnessCell`, `Computability.microRelWitnessBlank`,
  `Computability.microRelAccept`, `Computability.microAuxBound`, `Computability.microAuxBound_pos`.
- **Tableau parameters & gadget list**: `Computability.TableauParams`,
  `Computability.TableauParams.tableauGadgets`, `Computability.TableauParams.tableauGadgets_aux_le`,
  `Computability.TableauParams.tableauInstance`.
-/

@[expose] public section

namespace Computability

open Turing

/-! ### Section 1: Fixed-Width Binary Codecs for Finite Control and Symbol States -/

/-- Minimum number of bits `≥ 1` needed to encode `0, ..., N - 1`. -/
def bitWidth : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Nat.log2 (n + 1) + 1

/-- Definitional unfolding of `Computability.bitWidth`. -/
lemma bitWidth_def (N : ℕ) :
    bitWidth N = match N with | 0 | 1 => 1 | n + 2 => Nat.log2 (n + 1) + 1 := by
  cases N with | zero => rfl | succ n => cases n <;> rfl

/-- `bitWidth N` is always strictly positive. -/
lemma bitWidth_pos (N : ℕ) : 0 < bitWidth N := by
  cases N with
  | zero => decide
  | succ n => cases n with | zero => decide | succ _ => simp [bitWidth]

/-- Every natural number `x < N` satisfies `x < 2 ^ bitWidth N`. -/
theorem lt_two_pow_bitWidth {N x : ℕ} (hx : x < N) : x < 2 ^ bitWidth N := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := by omega
      decide
    | succ n =>
      dsimp only [bitWidth]
      have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      omega

/-- Decodes a `Fin w → Bool` bit-vector into a natural number `< 2 ^ w` (little-endian). -/
def decodeNatBits : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ)

/-- Definitional unfolding of `Computability.decodeNatBits` on `0` bits. -/
@[simp, grind =] lemma decodeNatBits_zero (f : Fin 0 → Bool) : decodeNatBits f = 0 := rfl

/-- Definitional unfolding of `Computability.decodeNatBits` on `w + 1` bits. -/
@[simp, grind =] lemma decodeNatBits_succ {w : ℕ} (f : Fin (w + 1) → Bool) :
    decodeNatBits f = (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ) := rfl

private lemma decodeNatBits_encode {w x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits (fun i : Fin w ↦ Nat.testBit x i.val) = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rfl
  | succ w ih =>
    rw [decodeNatBits_succ]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.val) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.val) := by
      funext i; simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this; simp; omega

/-- Fixed-width encoding of `Option (Fin N)` into `bitWidth (N + 1)` bits (`none` = `0`,
`some x` = `x.1 + 1`). -/
def encodeOptFinBits (N : ℕ) (o : Option (Fin N)) (i : Fin (bitWidth (N + 1))) : Bool :=
  Nat.testBit (match o with | none => 0 | some x => x.val + 1) i.val

/-- Definitional unfolding of `Computability.encodeOptFinBits`. -/
lemma encodeOptFinBits_def (N : ℕ) (o : Option (Fin N)) (i : Fin (bitWidth (N + 1))) :
    encodeOptFinBits N o i =
        Nat.testBit (match o with | none => 0 | some x => x.val + 1) i.val := rfl

/-- Decoding of `bitWidth (N + 1)` bits back to `Option (Fin N)`. -/
def decodeOptFinBits (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) : Option (Fin N) :=
  match decodeNatBits f with
  | 0 => none
  | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none

/-- Definitional unfolding of `Computability.decodeOptFinBits`. -/
lemma decodeOptFinBits_def (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) :
    decodeOptFinBits N f =
      match decodeNatBits f with
      | 0 => none
      | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl

/-- Left-inverse round-trip for `decodeOptFinBits` and `encodeOptFinBits`. -/
@[simp, grind =] theorem decodeOptFinBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    decodeOptFinBits N (encodeOptFinBits N o) = o := by
  cases o with
  | none =>
    have hd : decodeNatBits (encodeOptFinBits N none) = 0 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (Nat.zero_lt_succ N))
    rw [decodeOptFinBits_def, hd]
  | some x =>
    have hd : decodeNatBits (encodeOptFinBits N (some x)) = x.val + 1 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (Nat.succ_lt_succ x.isLt))
    rw [decodeOptFinBits_def, hd]; simp [x.isLt]

/-- Encodes `(opc, v)` into `bitWidth (nPC + 1) + bitWidth nσ` bits. -/
def encodeCtrlBits (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (bitWidth (nPC + 1) + bitWidth nσ)) : Bool :=
  if h : i.val < bitWidth (nPC + 1) then encodeOptFinBits nPC opc ⟨i.val, h⟩
  else Nat.testBit v.val (i.val - bitWidth (nPC + 1))

/-- Definitional unfolding of `Computability.encodeCtrlBits`. -/
lemma encodeCtrlBits_def (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (bitWidth (nPC + 1) + bitWidth nσ)) :
    encodeCtrlBits nPC nσ opc v i =
      if h : i.val < bitWidth (nPC + 1) then encodeOptFinBits nPC opc ⟨i.val, h⟩
      else Nat.testBit v.val (i.val - bitWidth (nPC + 1)) := rfl

/-- Decodes `bitWidth (nPC + 1) + bitWidth nσ` bits into `Option (Fin nPC) × Option (Fin nσ)`. -/
def decodeCtrlBits (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    Option (Fin nPC) × Option (Fin nσ) :=
  let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)
  let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
    f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩)
  (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none)

/-- Definitional unfolding of `Computability.decodeCtrlBits`. -/
lemma decodeCtrlBits_def (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    decodeCtrlBits nPC nσ f =
      let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt
          (Nat.le_add_right _ _)⟩)
      let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩)
      (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none) := rfl

/-- Left-inverse round-trip for `decodeCtrlBits` and `encodeCtrlBits`. -/
@[simp, grind =] theorem decodeCtrlBits_encodeCtrlBits {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    decodeCtrlBits nPC nσ (encodeCtrlBits nPC nσ opc v) = (opc, some v) := by
  have h1 : (fun i : Fin (bitWidth (nPC + 1)) ↦
      encodeCtrlBits nPC nσ opc v ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
      encodeOptFinBits nPC opc := by
    funext i; simp [encodeCtrlBits, i.isLt]
  have h2 : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
      encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
          v.val := by
    have hf : (fun i : Fin (bitWidth nσ) ↦
        encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.val, Nat.add_lt_add_left i.isLt _⟩) =
        (fun i : Fin (bitWidth nσ) ↦ Nat.testBit v.val i.val) := by
      funext i
      simp [encodeCtrlBits, show ¬ (bitWidth (nPC + 1) + i.val < bitWidth (nPC + 1)) by omega]
    rw [hf]; exact decodeNatBits_encode (lt_two_pow_bitWidth v.isLt)
  rw [decodeCtrlBits_def]; dsimp only
  rw [h1, decodeOptFinBits_encodeOptFinBits, h2]
  simp [v.isLt]

/-! ### Section 2: Machine-Static Local Boolean Relations and Uniform Auxiliary Bound -/

/-- Bit-width of a control slot `(opc, v)` of `M : MicroCompiled tm`. -/
abbrev microBCtrl {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.nPC + 1) + bitWidth M.nσ

/-- Definitional unfolding of `Computability.microBCtrl`. -/
lemma microBCtrl_def {tm : FinTM2} (M : MicroCompiled tm) :
    microBCtrl M = bitWidth (M.nPC + 1) + bitWidth M.nσ := rfl

/-- Bit-width of a symbol slot `Option (Fin M.C)` of `M : MicroCompiled tm`. -/
abbrev microBSym {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.C + 1)

/-- Definitional unfolding of `Computability.microBSym`. -/
lemma microBSym_def {tm : FinTM2} (M : MicroCompiled tm) :
    microBSym M = bitWidth (M.C + 1) := rfl

/-- Local relation forcing `ctrl(0)` to equal `(some M.pcMain, some M.vInit)`. -/
def microRelInitCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBCtrl M) → Bool) → Bool := fun w ↦
  decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit))

/-- Definitional unfolding of `Computability.microRelInitCtrl`. -/
lemma microRelInitCtrl_def {tm : FinTM2} (M : MicroCompiled tm) (w : Fin (microBCtrl M) → Bool) :
    microRelInitCtrl M w = decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit)) :=
  rfl

/-- Local relation enforcing `ctrl(t)` transitions to `ctrl(t+1)` under `headSym(t)`. -/
def microRelCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (2 * microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let c1 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.2, c1.2 with
  | some v0, some v1 =>
    let nxt := microStepCtrl M.prog c0.1 v0 hs
    decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
  | _, _ => false

/-- Definitional unfolding of `Computability.microRelCtrl`. -/
lemma microRelCtrl_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (2 * microBCtrl M + microBSym M) → Bool) :
    microRelCtrl M w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let c1 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := microStepCtrl M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := rfl

/-- Local relation enforcing `headSym(t) = cell(t, k, 0)` when `ctrl(t)` peeks or pops `k`. -/
def microRelHead {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) :
    (Fin (microBCtrl M + 2 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => true
  | some pc, some _ =>
    match M.prog pc with
    | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
    | _ => true
  | _, _ => false

/-- Definitional unfolding of `Computability.microRelHead`. -/
lemma microRelHead_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (w : Fin (microBCtrl M + 2 * microBSym M) → Bool) :
    microRelHead M k w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := rfl

/-- Local cell transition relation at `(t, k, j)` reading `(ctrl(t), left, cur, right, next)`. -/
def microRelCell {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool) :
    (Fin (microBCtrl M + 4 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let left := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let right := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let next := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => decide (next = cur)
  | some pc, some v0 =>
    match M.prog pc with
    | .push k' f _ =>
      if k' = k then decide (next = if isZero then some (f v0) else left)
      else decide (next = cur)
    | .pop k' _ _ =>
      if k' = k then decide (next = if isLast then none else right)
      else decide (next = cur)
    | _ => decide (next = cur)
  | _, _ => false

/-- Definitional unfolding of `Computability.microRelCell`. -/
lemma microRelCell_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool)
    (w : Fin (microBCtrl M + 4 * microBSym M) → Bool) :
    microRelCell M k isZero isLast w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let left := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let right := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let next := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.val,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if isZero then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if isLast then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := rfl

/-- Local relation forcing a symbol slot to equal `o : Option (Fin M.C)`. -/
def microRelFixSym {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C)) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  decide (decodeOptFinBits M.C w = o)

/-- Definitional unfolding of `Computability.microRelFixSym`. -/
lemma microRelFixSym_def {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C))
    (w : Fin (microBSym M) → Bool) :
    microRelFixSym M o w = decide (decodeOptFinBits M.C w = o) := rfl

/-- Local relation forcing a witness cell on `k₀` to be `none` or `some (inR b)`. -/
def microRelWitnessCell {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  match decodeOptFinBits M.C w with
  | none => true
  | some c => decide (c = inR false ∨ c = inR true)

/-- Definitional unfolding of `Computability.microRelWitnessCell`. -/
lemma microRelWitnessCell_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (w : Fin (microBSym M) → Bool) :
    microRelWitnessCell M inR w =
      match decodeOptFinBits M.C w with
      | none => true
      | some c => decide (c = inR false ∨ c = inR true) := rfl

/-- Local relation enforcing monotone blankness (`prev = none → cur = none`). -/
def microRelWitnessBlank {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBSym M + microBSym M) → Bool) → Bool := fun w ↦
  let prev := decodeOptFinBits M.C
    fun i ↦ w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBSym M + i.val, Nat.add_lt_add_left i.isLt _⟩
  match prev with
  | none => decide (cur = none)
  | some _ => true

/-- Definitional unfolding of `Computability.microRelWitnessBlank`. -/
lemma microRelWitnessBlank_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (microBSym M + microBSym M) → Bool) :
    microRelWitnessBlank M w =
      let prev := decodeOptFinBits M.C
        fun i ↦ w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBSym M + i.val, Nat.add_lt_add_left i.isLt _⟩
      match prev with
      | none => decide (cur = none)
      | some _ => true := rfl

/-- Local acceptance relation at `(ctrl(T), cell(T, k₁, 0))` given a Boolean predicate `isAcceptSym`
identifying symbols in `Fin M.C` that decode to the accepting output symbol. -/
def microRelAccept {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool) :
    (Fin (microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c.1, c.2, top with
  | none, some _, some sym => isAcceptSym sym
  | _, _, _ => false

/-- Definitional unfolding of `Computability.microRelAccept`. -/
lemma microRelAccept_def {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool)
    (w : Fin (microBCtrl M + microBSym M) → Bool) :
    microRelAccept M isAcceptSym w =
      let c := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.val, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.val, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c.1, c.2, top with
      | none, some _, some sym => isAcceptSym sym
      | _, _, _ => false := rfl

/-- Machine-static uniform upper bound `≥ 1` on the auxiliary variable count of all compiled
tableau gadgets. -/
def microAuxBound {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : ℕ :=
  let b1 := max (compileBoolRel (microRelInitCtrl M)).2 (compileBoolRel (microRelCtrl M)).2
  let b2 := max (compileBoolRel (microRelFixSym M none)).2
    (max (compileBoolRel (microRelWitnessCell M inR)).2
      (max (compileBoolRel (microRelWitnessBlank M)).2
        (compileBoolRel (microRelAccept M isAcceptSym)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (compileBoolRel (microRelHead M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (compileBoolRel (microRelFixSym M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

/-- `microAuxBound M inR isAcceptSym` is strictly positive. -/
lemma microAuxBound_pos {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : 0 < microAuxBound M inR isAcceptSym :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private lemma compile_initCtrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelInitCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma compile_ctrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma compile_fixNone_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelFixSym M none)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma compile_witnessCell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessCell M inR)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma compile_witnessBlank_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessBlank M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma compile_accept_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelAccept M acc)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma compile_head_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (compileBoolRel (microRelHead M k)).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup (f := fun k' ↦ (compileBoolRel (microRelHead M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma compile_fixSome_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (compileBoolRel (microRelFixSym M (some c))).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup (f := fun c' ↦ (compileBoolRel (microRelFixSym M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma compile_cell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (compileBoolRel (microRelCell M k z l)).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-! ### Section 3: Spacetime Tableau Parameters, Wire Addressing, and Gadget List -/

/-- Instance-level spacetime parameters of a Cook–Levin tableau for `M : MicroCompiled tm`. -/
structure TableauParams (tm : FinTM2) where
  /-- Compiled uniform finite-stack micro-machine. -/
  M : MicroCompiled tm
  /-- Witness-symbol injection `Bool → Fin M.C` (with `inR false ≠ inR true`). -/
  inR : Bool → Fin M.C
  /-- Injectivity of `inR`. -/
  inR_injective : Function.Injective inR
  /-- Predicate identifying symbols in `Fin M.C` that decode to the accepting output symbol. -/
  isAcceptSym : Fin M.C → Bool
  /-- Encoded input prefix on stack `k₀` (already mapped into `Fin M.C`). -/
  inSyms : List (Fin M.C)
  /-- Witness length budget `Q` (corresponding to `q.eval n`). -/
  Q : ℕ
  /-- Number of simulated micro-steps `T`. -/
  T : ℕ
  /-- Stack depth envelope `S`, satisfying `inSyms.length + Q + T + 1 ≤ S`. -/
  S : ℕ
  /-- Stack envelope condition ensuring neither initial input+witness nor `T` pushes can overflow
  `S` (leaving top cell `S - 1` strictly empty at every step `t ≤ T`). -/
  hS : inSyms.length + Q + T + 1 ≤ S

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

/-- `P.S` is strictly positive. -/
lemma S_pos : 0 < P.S := by have := P.hS; omega

/-- Bits per time row of `P`. -/
def rowStride : ℕ := microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M

/-- Definitional unfolding of `TableauParams.rowStride`. -/
lemma rowStride_def : P.rowStride = microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M :=
  rfl

/-- Total base Boolean variables `(P.T + 1) * P.rowStride`. -/
def numBaseVars : ℕ := (P.T + 1) * P.rowStride

/-- Definitional unfolding of `TableauParams.numBaseVars`. -/
lemma numBaseVars_def : P.numBaseVars = (P.T + 1) * P.rowStride := rfl

/-- Index of bit `b` of `ctrl(t)`. -/
def ctrlVar (t b : ℕ) : ℕ := t * P.rowStride + b

/-- Definitional unfolding of `TableauParams.ctrlVar`. -/
lemma ctrlVar_def (t b : ℕ) : P.ctrlVar t b = t * P.rowStride + b := rfl

/-- Index of bit `b` of `headSym(t)`. -/
def headVar (t b : ℕ) : ℕ := t * P.rowStride + microBCtrl P.M + b

/-- Definitional unfolding of `TableauParams.headVar`. -/
lemma headVar_def (t b : ℕ) : P.headVar t b = t * P.rowStride + microBCtrl P.M + b := rfl

/-- Index of bit `b` of `cell(t, k, j)`. -/
def cellVar (t k j b : ℕ) : ℕ :=
  t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b

/-- Definitional unfolding of `TableauParams.cellVar`. -/
lemma cellVar_def (t k j b : ℕ) :
    P.cellVar t k j b =
      t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b := rfl

/-- `P.ctrlVar t b` lies strictly below `P.numBaseVars` when `t ≤ P.T` and `b < microBCtrl P.M`. -/
lemma ctrlVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBCtrl P.M) :
    P.ctrlVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + b < (t + 1) * P.rowStride := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

/-- `P.headVar t b` lies strictly below `P.numBaseVars` when `t ≤ P.T` and `b < microBSym P.M`. -/
lemma headVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBSym P.M) :
    P.headVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M + microBSym P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + microBCtrl P.M + b < (t + 1) * P.rowStride := by
    rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

/-- `P.cellVar t k j b` lies strictly below `P.numBaseVars` when in bounds. -/
lemma cellVar_lt {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
    (hb : b < microBSym P.M) : P.cellVar t k j b < P.numBaseVars := by
  have hkj : k * P.S + j < P.M.nK * P.S := by
    calc k * P.S + j < k * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ hk
  have hkjb : (k * P.S + j) * microBSym P.M + b < P.M.nK * P.S * microBSym P.M := by
    calc (k * P.S + j) * microBSym P.M + b
        < (k * P.S + j) * microBSym P.M + microBSym P.M := Nat.add_lt_add_left hb _
      _ = (k * P.S + j + 1) * microBSym P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * microBSym P.M := Nat.mul_le_mul_right _ hkj
  have hrow : microBCtrl P.M + microBSym P.M + ((k * P.S + j) * microBSym P.M + b) <
      P.rowStride := by
    dsimp only [rowStride]; omega
  have h2 : P.cellVar t k j b < (t + 1) * P.rowStride := by
    dsimp only [cellVar]; rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

/-- Wire vector for `ctrl(t)`. -/
def wiresCtrl (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) : Fin P.numBaseVars :=
  ⟨P.ctrlVar t i.val, P.ctrlVar_lt ht i.isLt⟩

/-- Definitional unfolding of `TableauParams.wiresCtrl`. -/
lemma wiresCtrl_def (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) :
    P.wiresCtrl t ht i = ⟨P.ctrlVar t i.val, P.ctrlVar_lt ht i.isLt⟩ := rfl

@[simp]
lemma wiresCtrl_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) :
    (P.wiresCtrl t ht i).val = P.ctrlVar t i.val := rfl

/-- Wire vector for `headSym(t)`. -/
def wiresHead (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.headVar t i.val, P.headVar_lt ht i.isLt⟩

/-- Definitional unfolding of `TableauParams.wiresHead`. -/
lemma wiresHead_def (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) :
    P.wiresHead t ht i = ⟨P.headVar t i.val, P.headVar_lt ht i.isLt⟩ := rfl

@[simp]
lemma wiresHead_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) :
    (P.wiresHead t ht i).val = P.headVar t i.val := rfl

/-- Wire vector for `cell(t, k, j)`. -/
def wiresCell (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.cellVar t k.val j i.val, P.cellVar_lt ht k.isLt hj i.isLt⟩

/-- Definitional unfolding of `TableauParams.wiresCell`. -/
lemma wiresCell_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    P.wiresCell t ht k j hj i = ⟨P.cellVar t k.val j i.val, P.cellVar_lt ht k.isLt hj i.isLt⟩ := rfl

@[simp]
lemma wiresCell_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    (P.wiresCell t ht k j hj i).val = P.cellVar t k.val j i.val := rfl

/-- Concatenation of two `Fin`-indexed wire vectors. -/
def appendWires {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) : Fin N :=
  if h : i.val < m₁ then u ⟨i.val, h⟩ else v ⟨i.val - m₁, by omega⟩

/-- Definitional unfolding of `TableauParams.appendWires`. -/
lemma appendWires_def {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    appendWires u v i = if h : i.val < m₁ then u ⟨i.val, h⟩ else v ⟨i.val - m₁, by omega⟩ := rfl

@[simp]
lemma appendWires_val {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    (appendWires u v i).val =
      if h : i.val < m₁ then (u ⟨i.val, h⟩).val else (v ⟨i.val - m₁, by omega⟩).val := by
  dsimp only [appendWires]; split_ifs <;> rfl

/-- Left projection of `appendWires` composed with an assignment `base`. -/
lemma comp_appendWires_left {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
    (base ∘ appendWires u v) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ =
        base (u i) := by
  simp [Function.comp_apply, appendWires, i.isLt]

/-- Right projection of `appendWires` composed with an assignment `base`. -/
lemma comp_appendWires_right {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
    (base ∘ appendWires u v) ⟨m₁ + i.val, Nat.add_lt_add_left i.isLt _⟩ = base (v i) := by
  simp [Function.comp_apply, appendWires, show ¬ (m₁ + i.val < m₁) by omega]

/-- Wire vector `(ctrl(t), headSym(t), ctrl(t+1))` for `microRelCtrl`. -/
def wiresCtrlStep (t : ℕ) (ht : t < P.T) :
    Fin (2 * microBCtrl P.M + microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.val < microBCtrl P.M then P.wiresCtrl t (Nat.le_of_lt ht) ⟨i.val, h1⟩
  else if h2 : i.val < microBCtrl P.M + microBSym P.M then
    P.wiresHead t (Nat.le_of_lt ht) ⟨i.val - microBCtrl P.M, by omega⟩
  else P.wiresCtrl (t + 1) ht ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩

/-- Definitional unfolding of `TableauParams.wiresCtrlStep`. -/
lemma wiresCtrlStep_def (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    P.wiresCtrlStep t ht i =
      if h1 : i.val < microBCtrl P.M then P.wiresCtrl t (Nat.le_of_lt ht) ⟨i.val, h1⟩
      else if h2 : i.val < microBCtrl P.M + microBSym P.M then
        P.wiresHead t (Nat.le_of_lt ht) ⟨i.val - microBCtrl P.M, by omega⟩
      else P.wiresCtrl (t + 1) ht ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp]
lemma wiresCtrlStep_val (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    (P.wiresCtrlStep t ht i).val =
      if i.val < microBCtrl P.M then P.ctrlVar t i.val
      else if i.val < microBCtrl P.M + microBSym P.M then P.headVar t (i.val - microBCtrl P.M)
      else P.ctrlVar (t + 1) (i.val - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresCtrlStep, wiresCtrl, wiresHead]; split_ifs <;> rfl

/-- Wire vector `(ctrl(t), headSym(t), cell(t, k, 0))` for `microRelHead k`. -/
def wiresHeadCheck (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    Fin (microBCtrl P.M + 2 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.val < microBCtrl P.M then P.wiresCtrl t ht ⟨i.val, h1⟩
  else if h2 : i.val < microBCtrl P.M + microBSym P.M then
    P.wiresHead t ht ⟨i.val - microBCtrl P.M, by omega⟩
  else P.wiresCell t ht k 0 P.S_pos ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩

/-- Definitional unfolding of `TableauParams.wiresHeadCheck`. -/
lemma wiresHeadCheck_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    P.wiresHeadCheck t ht k i =
      if h1 : i.val < microBCtrl P.M then P.wiresCtrl t ht ⟨i.val, h1⟩
      else if h2 : i.val < microBCtrl P.M + microBSym P.M then
        P.wiresHead t ht ⟨i.val - microBCtrl P.M, by omega⟩
      else P.wiresCell t ht k 0 P.S_pos ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp]
lemma wiresHeadCheck_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    (P.wiresHeadCheck t ht k i).val =
      if i.val < microBCtrl P.M then P.ctrlVar t i.val
      else if i.val < microBCtrl P.M + microBSym P.M then P.headVar t (i.val - microBCtrl P.M)
      else P.cellVar t k.val 0 (i.val - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresHeadCheck, wiresCtrl, wiresHead, wiresCell]; split_ifs <;> rfl

/-- Wire vector `(ctrl(t), cell(t,k,j-1), cell(t,k,j), cell(t,k,min(j+1,S-1)), cell(t+1,k,j))`
for `microRelCell k (j == 0) (j + 1 == S)`. Note that when `j = 0`, `j - 1 = 0` is ignored by
`microRelCell` (`isZero = true`), and when `j + 1 = S`, `min (j + 1) (S - 1) = S - 1` is ignored
by `microRelCell` (`isLast = true`). -/
def wiresCellStep (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    Fin (microBCtrl P.M + 4 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  let ht0 := Nat.le_of_lt ht
  let jLeft := j - 1
  let jRight := if j + 1 < P.S then j + 1 else j
  have hjL : jLeft < P.S := by omega
  have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
  if h0 : i.val < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.val, h0⟩
  else if h1 : i.val < microBCtrl P.M + microBSym P.M then
    P.wiresCell t ht0 k jLeft hjL ⟨i.val - microBCtrl P.M, by omega⟩
  else if h2 : i.val < microBCtrl P.M + 2 * microBSym P.M then
    P.wiresCell t ht0 k j hj ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩
  else if h3 : i.val < microBCtrl P.M + 3 * microBSym P.M then
    P.wiresCell t ht0 k jRight hjR ⟨i.val - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
  else P.wiresCell (t + 1) ht k j hj ⟨i.val - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩

/-- Definitional unfolding of `TableauParams.wiresCellStep`. -/
lemma wiresCellStep_def (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    P.wiresCellStep t ht k j hj i =
      let ht0 := Nat.le_of_lt ht
      let jLeft := j - 1
      let jRight := if j + 1 < P.S then j + 1 else j
      have hjL : jLeft < P.S := by omega
      have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
      if h0 : i.val < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.val, h0⟩
      else if h1 : i.val < microBCtrl P.M + microBSym P.M then
        P.wiresCell t ht0 k jLeft hjL ⟨i.val - microBCtrl P.M, by omega⟩
      else if h2 : i.val < microBCtrl P.M + 2 * microBSym P.M then
        P.wiresCell t ht0 k j hj ⟨i.val - (microBCtrl P.M + microBSym P.M), by omega⟩
      else if h3 : i.val < microBCtrl P.M + 3 * microBSym P.M then
        P.wiresCell t ht0 k jRight hjR ⟨i.val - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
      else P.wiresCell (t + 1) ht k j hj ⟨i.val - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩ :=
  rfl

@[simp]
lemma wiresCellStep_val (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    (P.wiresCellStep t ht k j hj i).val =
      if i.val < microBCtrl P.M then P.ctrlVar t i.val
      else if i.val < microBCtrl P.M + microBSym P.M then
        P.cellVar t k.val (j - 1) (i.val - microBCtrl P.M)
      else if i.val < microBCtrl P.M + 2 * microBSym P.M then
        P.cellVar t k.val j (i.val - (microBCtrl P.M + microBSym P.M))
      else if i.val < microBCtrl P.M + 3 * microBSym P.M then
        P.cellVar t k.val (if j + 1 < P.S then j + 1 else j)
          (i.val - (microBCtrl P.M + 2 * microBSym P.M))
      else P.cellVar (t + 1) k.val j (i.val - (microBCtrl P.M + 3 * microBSym P.M)) := by
  dsimp only [wiresCellStep, wiresCtrl, wiresCell]; split_ifs <;> rfl

/-- Initial cell gadget for `(k, j)` at `t = 0`:
- on stack `k₀`:
  - `j < inSyms.length`: fixed to `some inSyms[j]`;
  - `inSyms.length ≤ j < inSyms.length + Q`: `microRelWitnessCell` (`none` or `some (inR b)`);
  - `inSyms.length + Q ≤ j`: fixed to `none`;
- on all other stacks `k ≠ k₀`: fixed to `none`. -/
def initCellGadget (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : GSpec P.numBaseVars :=
  let w := P.wiresCell 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.inSyms.length then
      ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
    else if j < P.inSyms.length + P.Q then
      ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
    else
      ⟨microBSym P.M, microRelFixSym P.M none, w⟩
  else
    ⟨microBSym P.M, microRelFixSym P.M none, w⟩

/-- Definitional unfolding of `TableauParams.initCellGadget`. -/
lemma initCellGadget_def (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.initCellGadget k j hj =
      let w := P.wiresCell 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.inSyms.length then
          ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
        else if j < P.inSyms.length + P.Q then
          ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
        else
          ⟨microBSym P.M, microRelFixSym P.M none, w⟩
      else
        ⟨microBSym P.M, microRelFixSym P.M none, w⟩ := rfl

/-- Monotone witness-blankness gadgets on `k₀` at `t = 0` for `r + 1 < Q`
(`cell(0, k₀, n + r) = none → cell(0, k₀, n + r + 1) = none`). -/
def witnessBlankGadget (r : ℕ) (hr : r + 1 < P.Q) : GSpec P.numBaseVars :=
  have hj0 : P.inSyms.length + r < P.S := by have := P.hS; omega
  have hj1 : P.inSyms.length + (r + 1) < P.S := by have := P.hS; omega
  ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
    appendWires (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj0)
      (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1)) hj1)⟩

/-- Definitional unfolding of `TableauParams.witnessBlankGadget`. -/
lemma witnessBlankGadget_def (r : ℕ) (hr : r + 1 < P.Q) :
    P.witnessBlankGadget r hr =
      ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
        appendWires (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega))
          (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1))
            (by have := P.hS; omega))⟩ := rfl

/-- Gadgets at time step `t < T`: one `microRelCtrl`, `nK` head checks, and `nK * S` cell steps. -/
def stepGadgets (t : ℕ) (ht : t < P.T) : List (GSpec P.numBaseVars) :=
  (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
      P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
        P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.val == 0) (j.val + 1 == P.S),
          P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars))

/-- Definitional unfolding of `TableauParams.stepGadgets`. -/
lemma stepGadgets_def (t : ℕ) (ht : t < P.T) :
    P.stepGadgets t ht =
      (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
          P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
            P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.val == 0) (j.val +
                1 == P.S),
              P.wiresCellStep t ht k j.val j.isLt⟩ : GSpec P.numBaseVars)) := rfl

/-- Complete ordered list of Boolean relation gadgets for the Cook–Levin tableau:
1. Initial control `ctrl(0)`
2. Initial stack cells `(0, k, j)` for `k < nK`, `j < S`
3. Monotone witness-blankness gadgets on `k₀` for `r < Q - 1`
4. Step transition gadgets for `t < T`
5. Final acceptance gadget at `(ctrl(T), cell(T, k₁, 0))`. -/
def tableauGadgets : List (GSpec P.numBaseVars) :=
  [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.initCellGadget k j.val j.isLt) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
    fun r _ ↦ by have := r.isLt; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.stepGadgets t.val t.isLt) ++
  [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
    appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩]

/-- Definitional unfolding of `TableauParams.tableauGadgets`. -/
lemma tableauGadgets_def :
    P.tableauGadgets =
      [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.initCellGadget k j.val j.isLt) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.val hr)
        fun r _ ↦ by have := r.isLt; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.stepGadgets t.val t.isLt) ++
      [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
        appendWires (P.wiresCtrl P.T le_rfl)
          (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩] := rfl

/-- Every gadget in `P.tableauGadgets` uses at most `microAuxBound P.M P.inR P.isAcceptSym`
auxiliary variables. -/
theorem tableauGadgets_aux_le :
    ∀ g ∈ P.tableauGadgets,
      (compileBoolRel g.2.1).2 ≤ microAuxBound P.M P.inR P.isAcceptSym := by
  intro g hg
  simp only [tableauGadgets, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · exact compile_initCtrl_le P.M P.inR P.isAcceptSym
  · dsimp only [initCellGadget]
    by_cases hk : k = P.M.eK tm.k₀
    · rw [ite_eq_left hk]
      by_cases h1 : j.val < P.inSyms.length
      · rw [dite_eq_left h1]; exact compile_fixSome_le P.M P.inR P.isAcceptSym _
      · rw [dite_eq_right h1]
        by_cases h2 : j.val < P.inSyms.length + P.Q
        · rw [ite_eq_left h2]; exact compile_witnessCell_le P.M P.inR P.isAcceptSym
        · rw [ite_eq_right h2]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
    · rw [ite_eq_right hk]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
  · exact compile_witnessBlank_le P.M P.inR P.isAcceptSym
  · simp only [stepGadgets, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact compile_ctrl_le P.M P.inR P.isAcceptSym
    · exact compile_head_le P.M P.inR P.isAcceptSym k
    · exact compile_cell_le P.M P.inR P.isAcceptSym k _ _
  · exact compile_accept_le P.M P.inR P.isAcceptSym

/-- The canonical 3-SAT instance produced by compiling `P.tableauGadgets`. -/
def tableauInstance : ThreeSATInstance :=
  instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets P.tableauGadgets_aux_le

/-- Definitional unfolding of `TableauParams.tableauInstance`. -/
lemma tableauInstance_def :
    P.tableauInstance =
      instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets
        P.tableauGadgets_aux_le := rfl

end TableauParams

end Computability
